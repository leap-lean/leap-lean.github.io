import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05
import Submission.ConwayDiagram.ZeroHandle.Part045

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2is_bdry_fullness_and_weighted_edge_bisect : ((∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m),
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
        (tris_susp.length : ℤ) = 2)) →
    (∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y : Fin n),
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
            ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)) →
    ((∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))),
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
          e' = {Fin.last n, y.castSucc})) →
    (∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) ∧
    (∀ (K : ZHCombMan3) (a b : Fin K.n) (lam : ℝ),
      IsFC1CombMan3 K →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      lam ∈ Set.Ioo (0 : ℝ) 1 →
      let K' := fc1iMidBisect K a b
      let π : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) := fun w i =>
        w i.castSucc + w (Fin.last K.n) * (if i = a then 1 - lam else if i = b then lam else 0)
      IsFC1CombMan3 K' ∧
      (∃ σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ),
        Continuous σ_inv ∧
        Set.MapsTo π K'.carrier K.carrier ∧
        Set.MapsTo σ_inv K.carrier K'.carrier ∧
        (∀ w ∈ K'.carrier, σ_inv (π w) = w) ∧
        (∀ z : Fin K.n → ℝ, π (σ_inv z) = z)) ∧
      (∀ w ∈ K'.carrier, π w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier) ∧
      (∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
         (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        t' ∈ fc1tBisectTets [t] a b →
        π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆
          zhSimplexCarrier K.n (zhTetFinset t))) :=
by
  intro hH1 hH2 hH3
  have hFull : ∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b := by
    intro K hFC1 t ht_mem
    have hEx : ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro _ hs_ne _
        exact False.elim (Finset.not_nonempty_empty hs_ne)
      · intro v₀ s' _ ih hs_sub _ hv
        have hv₀_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v₀ ∈ f :=
          hv v₀ (Finset.mem_insert_self v₀ s')
        by_cases hs'_ne : s'.Nonempty
        · have hs'_sub : s' ⊆ zhTetFinset t := (Finset.subset_insert v₀ s').trans hs_sub
          obtain ⟨f', hf'_bdry, hs'_f'⟩ :=
            ih hs'_sub hs'_ne (fun u hu => hv u (Finset.mem_insert_of_mem hu))
          let w : Fin K.n → ℝ := fun i => if i ∈ s' then (s'.card : ℝ)⁻¹ else 0
          have hcard_pos : (0 : ℝ) < (s'.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hs'_ne)
          have hcard_ne : (s'.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
          have hw_nonneg : ∀ i : Fin K.n, 0 ≤ w i := by
            intro i; dsimp only [w]; split_ifs
            · exact inv_nonneg.mpr (le_of_lt hcard_pos)
            · exact le_rfl
          have hw_sum : (∑ i : Fin K.n, w i) = 1 := by
            dsimp only [w]
            rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
          have hw_bdry : w ∈ K.bdryCarrier := by
            refine ⟨f', hf'_bdry, hw_nonneg, hw_sum, ?_⟩
            intro i hi_not
            dsimp only [w]
            exact if_neg (fun hi_s' => hi_not (hs'_f' hi_s'))
          have hw_star : w ∈ K.closedStar v₀ := by
            refine ⟨t, ht_mem, hs_sub (Finset.mem_insert_self v₀ s'), hw_nonneg, hw_sum, ?_⟩
            intro i hi_not
            dsimp only [w]
            exact if_neg (fun hi_s' => hi_not (hs'_sub hi_s'))
          have hStarEq := ((hFC1.2.2.2.2.2.2 v₀).2 hv₀_bdry).2.2
          have hw_inter : w ∈ K.closedStar v₀ ∩ K.bdryCarrier := ⟨hw_star, hw_bdry⟩
          rw [hStarEq] at hw_inter
          rcases hw_inter with ⟨f_b, hf_b, hv₀_fb, hw_fb⟩
          refine ⟨f_b, hf_b, Finset.insert_subset_iff.mpr ⟨hv₀_fb, ?_⟩⟩
          intro u hu_s'
          by_contra hu_not_fb
          have hwu0 : w u = 0 := hw_fb.2.2 u hu_not_fb
          dsimp only [w] at hwu0
          rw [if_pos hu_s'] at hwu0
          exact inv_ne_zero hcard_ne hwu0
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'_ne
          subst hs'_ne
          rcases hv₀_bdry with ⟨f_b, hf_b, hv₀_fb⟩
          exact ⟨f_b, hf_b, by simpa using hv₀_fb⟩
    intro s hs_sub hs_ne hv
    obtain ⟨f_b, hf_b, hs_fb⟩ := hEx s hs_sub hs_ne hv
    have hle : s.card ≤ f_b.card := Finset.card_le_card hs_fb
    rw [hf_b.1] at hle
    exact ⟨hle, f_b, hf_b, hs_fb⟩
  refine ⟨hFull, ?_⟩
  intro K a b lam hFC1 hab hEdge hlam K' π
  let m : Fin (K.n + 1) := Fin.last K.n
  let emit : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    fun t =>
      if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
        [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
      else
        [fc1iMapTet4 Fin.castSucc t]
  let tets' : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    K.tets.flatMap emit
  have hK_nodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1
  have hK_set_inj : ∀ t₁ ∈ K.tets, ∀ t₂ ∈ K.tets,
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on hK_nodup).mp hFC1.2.1

  
  have hRepInj : ∀ target : Fin K.n, Function.Injective (fc1iRepVert target) := by
    intro target x y hxy
    unfold fc1iRepVert at hxy
    split_ifs at hxy with hx hy
    · exact hx.trans hy.symm
    · exact absurd hxy.symm (Fin.castSucc_ne_last y)
    · exact absurd hxy (Fin.castSucc_ne_last x)
    · exact Fin.castSucc_inj.mp hxy

  have hMapTetSet : ∀ {k₁ k₂ : ℕ} (g : Fin k₁ → Fin k₂)
      (t : Fin k₁ × Fin k₁ × Fin k₁ × Fin k₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro k₁ k₂ g t
    simp [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]

  have hRepImage : ∀ (target : Fin K.n) (S : Finset (Fin K.n)),
      target ∈ S →
      S.image (fc1iRepVert target) = insert m ((S.erase target).image Fin.castSucc) := by
    intro target S ht
    conv_lhs => rw [← Finset.insert_erase ht]
    rw [Finset.image_insert]
    have hself : fc1iRepVert target target = m := if_pos rfl
    have hrest : (S.erase target).image (fc1iRepVert target) =
        (S.erase target).image Fin.castSucc := by
      refine Finset.image_congr (fun u hu => ?_)
      exact if_neg (Finset.ne_of_mem_erase hu)
    rw [hself, hrest]

  have hRepNotMem : ∀ (target : Fin K.n) (S : Finset (Fin K.n)),
      target ∉ S → S.image (fc1iRepVert target) = S.image Fin.castSucc := by
    intro target S ht
    refine Finset.image_congr (fun u hu => ?_)
    unfold fc1iRepVert
    exact if_neg (fun h : u = target => ht (h ▸ hu))

  have hTargetCastNotMem : ∀ (target : Fin K.n) (S : Finset (Fin K.n)),
      target.castSucc ∉ S.image (fc1iRepVert target) := by
    intro target S hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
    unfold fc1iRepVert at hu_eq
    split_ifs at hu_eq with hut
    · exact Fin.castSucc_ne_last target hu_eq.symm
    · exact hut (Fin.castSucc_inj.mp hu_eq)

  have hCastMemRepIff : ∀ (target : Fin K.n) (S : Finset (Fin K.n)) (u : Fin K.n),
      u.castSucc ∈ S.image (fc1iRepVert target) ↔ u ∈ S ∧ u ≠ target := by
    intro target S u
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hx_eq⟩
      unfold fc1iRepVert at hx_eq
      split_ifs at hx_eq with hxt
      · exact False.elim (Fin.castSucc_ne_last u hx_eq.symm)
      · have hxu : x = u := Fin.castSucc_inj.mp hx_eq
        subst hxu
        exact ⟨hx, hxt⟩
    · rintro ⟨hu, hut⟩
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      unfold fc1iRepVert
      exact if_neg hut

  have hNoBothAB : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      ∀ τ ∈ emit t, ¬ (a.castSucc ∈ zhTetFinset τ ∧ b.castSucc ∈ zhTetFinset τ) := by
    intro t τ hτ ⟨ha_τ, hb_τ⟩
    dsimp only [emit] at hτ
    split_ifs at hτ with hsplit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl
      · rw [hMapTetSet] at hb_τ
        exact hTargetCastNotMem b (zhTetFinset t) hb_τ
      · rw [hMapTetSet] at ha_τ
        exact hTargetCastNotMem a (zhTetFinset t) ha_τ
    · simp only [List.mem_singleton] at hτ
      subst hτ
      rw [hMapTetSet] at ha_τ hb_τ
      rcases Finset.mem_image.mp ha_τ with ⟨x, hx, hx_eq⟩
      rcases Finset.mem_image.mp hb_τ with ⟨y, hy, hy_eq⟩
      exact hsplit ⟨Fin.castSucc_inj.mp hx_eq ▸ hx, Fin.castSucc_inj.mp hy_eq ▸ hy⟩

  have hCastInEmit : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      ∀ τ ∈ emit t, ∀ i : Fin K.n, i.castSucc ∈ zhTetFinset τ → i ∈ zhTetFinset t := by
    intro t τ hτ i hi_τ
    dsimp only [emit] at hτ
    split_ifs at hτ with hsplit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl
      · rw [hMapTetSet] at hi_τ
        exact ((hCastMemRepIff b (zhTetFinset t) i).mp hi_τ).1
      · rw [hMapTetSet] at hi_τ
        exact ((hCastMemRepIff a (zhTetFinset t) i).mp hi_τ).1
    · simp only [List.mem_singleton] at hτ
      subst hτ
      rw [hMapTetSet] at hi_τ
      rcases Finset.mem_image.mp hi_τ with ⟨u, hu, hu_eq⟩
      exact Fin.castSucc_inj.mp hu_eq ▸ hu

  
  have hC1 : tets' ≠ [] := by
    rcases hEdge with ⟨t₀, ht₀, hab₀⟩
    intro hnil
    have hmem : fc1iMapTet4 (fc1iRepVert b) t₀ ∈ tets' := by
      refine List.mem_flatMap.mpr ⟨t₀, ht₀, ?_⟩
      dsimp only [emit]
      rw [if_pos hab₀]
      simp
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

  have hC3 : ∀ τ ∈ tets', (zhTetFinset τ).card = 4 := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_emit⟩
    have ht_card : (zhTetFinset t).card = 4 := hFC1.2.2.1 t ht
    dsimp only [emit] at hτ_emit
    split_ifs at hτ_emit with hsplit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_emit
      rcases hτ_emit with rfl | rfl
      · rw [hMapTetSet, Finset.card_image_of_injective _ (hRepInj b), ht_card]
      · rw [hMapTetSet, Finset.card_image_of_injective _ (hRepInj a), ht_card]
    · simp only [List.mem_singleton] at hτ_emit
      subst hτ_emit
      rw [hMapTetSet, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), ht_card]

  have hC4 : ∀ v' : Fin (K.n + 1), ∃ τ ∈ tets', v' ∈ zhTetFinset τ := by
    intro v'
    refine Fin.lastCases ?_ (fun i => ?_) v'
    · rcases hEdge with ⟨t₀, ht₀, ha₀, hb₀⟩
      refine ⟨fc1iMapTet4 (fc1iRepVert b) t₀,
        List.mem_flatMap.mpr ⟨t₀, ht₀, by dsimp only [emit]; rw [if_pos ⟨ha₀, hb₀⟩]; simp⟩, ?_⟩
      rw [hMapTetSet]
      exact Finset.mem_image.mpr ⟨b, hb₀, if_pos rfl⟩
    · obtain ⟨t, ht, hi_t⟩ := hFC1.2.2.2.1 i
      by_cases hsplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · by_cases hib : i = b
        · refine ⟨fc1iMapTet4 (fc1iRepVert a) t,
            List.mem_flatMap.mpr ⟨t, ht, by dsimp only [emit]; rw [if_pos hsplit]; simp⟩, ?_⟩
          rw [hMapTetSet]
          exact (hCastMemRepIff a (zhTetFinset t) i).mpr ⟨hi_t, hib ▸ hab.symm⟩
        · refine ⟨fc1iMapTet4 (fc1iRepVert b) t,
            List.mem_flatMap.mpr ⟨t, ht, by dsimp only [emit]; rw [if_pos hsplit]; simp⟩, ?_⟩
          rw [hMapTetSet]
          exact (hCastMemRepIff b (zhTetFinset t) i).mpr ⟨hi_t, hib⟩
      · refine ⟨fc1iMapTet4 Fin.castSucc t,
          List.mem_flatMap.mpr ⟨t, ht, by dsimp only [emit]; rw [if_neg hsplit]; simp⟩, ?_⟩
        rw [hMapTetSet]
        exact Finset.mem_image_of_mem Fin.castSucc hi_t

  have hC2 : (tets'.map zhTetFinset).Nodup := by
    dsimp only [tets']
    rw [List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro t ht
      dsimp only [emit]
      split_ifs with hsplit
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton]
        refine ⟨fun hEq => ?_, by simp⟩
        have ha_in : a.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
          rw [hMapTetSet]
          exact (hCastMemRepIff b (zhTetFinset t) a).mpr ⟨hsplit.1, hab⟩
        rw [hEq, hMapTetSet] at ha_in
        exact hTargetCastNotMem a (zhTetFinset t) ha_in
      · simp
    · refine hK_nodup.pairwise_of_forall_ne (fun t₁ ht₁ t₂ ht₂ hne => ?_)
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro S hS₁ hS₂
      have hm_iff : ∀ t, ∀ τ ∈ emit t,
          m ∈ zhTetFinset τ ↔ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := by
        intro t τ hτ
        dsimp only [emit] at hτ
        split_ifs at hτ with hsp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl
          · rw [iff_true_intro hsp, iff_true, hMapTetSet]
            exact Finset.mem_image.mpr ⟨b, hsp.2, if_pos rfl⟩
          · rw [iff_true_intro hsp, iff_true, hMapTetSet]
            exact Finset.mem_image.mpr ⟨a, hsp.1, if_pos rfl⟩
        · simp only [List.mem_singleton] at hτ
          subst hτ
          simp only [hsp, iff_false, hMapTetSet, Finset.mem_image, not_exists, not_and]
          intro u _ hu_eq
          exact Fin.castSucc_ne_last u hu_eq
      rcases List.mem_map.mp hS₁ with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp hS₂ with ⟨τ₂, hτ₂, hEqS⟩
      by_cases hm_in : m ∈ zhTetFinset τ₁
      · have hsp₁ : a ∈ zhTetFinset t₁ ∧ b ∈ zhTetFinset t₁ := (hm_iff t₁ τ₁ hτ₁).mp hm_in
        have hm_in₂ : m ∈ zhTetFinset τ₂ := hEqS.symm ▸ hm_in
        have hsp₂ : a ∈ zhTetFinset t₂ ∧ b ∈ zhTetFinset t₂ := (hm_iff t₂ τ₂ hτ₂).mp hm_in₂
        dsimp only [emit] at hτ₁ hτ₂
        rw [if_pos hsp₁] at hτ₁
        rw [if_pos hsp₂] at hτ₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ₁ hτ₂
        rcases hτ₁ with rfl | rfl <;> rcases hτ₂ with rfl | rfl
        · rw [hMapTetSet, hMapTetSet] at hEqS
          exact hne (hK_set_inj t₁ ht₁ t₂ ht₂ (Finset.image_injective (hRepInj b) hEqS.symm))
        · have ha_in : a.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t₁) := by
            rw [hMapTetSet]
            exact (hCastMemRepIff b (zhTetFinset t₁) a).mpr ⟨hsp₁.1, hab⟩
          rw [← hEqS, hMapTetSet] at ha_in
          exact hTargetCastNotMem a (zhTetFinset t₂) ha_in
        · have ha_in : a.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t₂) := by
            rw [hMapTetSet]
            exact (hCastMemRepIff b (zhTetFinset t₂) a).mpr ⟨hsp₂.1, hab⟩
          rw [hEqS, hMapTetSet] at ha_in
          exact hTargetCastNotMem a (zhTetFinset t₁) ha_in
        · rw [hMapTetSet, hMapTetSet] at hEqS
          exact hne (hK_set_inj t₁ ht₁ t₂ ht₂ (Finset.image_injective (hRepInj a) hEqS.symm))
      · have hsp₁ : ¬ (a ∈ zhTetFinset t₁ ∧ b ∈ zhTetFinset t₁) :=
          fun h => hm_in ((hm_iff t₁ τ₁ hτ₁).mpr h)
        have hm_not₂ : m ∉ zhTetFinset τ₂ := fun h => hm_in (hEqS ▸ h)
        have hsp₂ : ¬ (a ∈ zhTetFinset t₂ ∧ b ∈ zhTetFinset t₂) :=
          fun h => hm_not₂ ((hm_iff t₂ τ₂ hτ₂).mpr h)
        dsimp only [emit] at hτ₁ hτ₂
        rw [if_neg hsp₁, List.mem_singleton] at hτ₁
        rw [if_neg hsp₂, List.mem_singleton] at hτ₂
        subst hτ₁; subst hτ₂
        rw [hMapTetSet, hMapTetSet] at hEqS
        exact hne (hK_set_inj t₁ ht₁ t₂ ht₂
          (Finset.image_injective (Fin.castSucc_injective K.n) hEqS.symm))

  
  let preSet : Finset (Fin (K.n + 1)) → Finset (Fin K.n) :=
    fun s' => Finset.univ.filter (fun u => u.castSucc ∈ s')

  have hPreImageErase : ∀ s' : Finset (Fin (K.n + 1)),
      (preSet s').image Fin.castSucc = s'.erase m := by
    intro s'
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · dsimp only [m]
      simp only [Finset.mem_image, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        iff_false, not_exists, not_and]
      intro u _
      exact Fin.castSucc_ne_last u
    · dsimp only [m, preSet]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSucc_inj, exists_eq_right, Finset.mem_erase, ne_eq, Fin.castSucc_ne_last,
        not_false_eq_true, true_and]

  have hFlatFilterZero : ∀ {α β : Type} (L : List α) (g : α → List β) (p : β → Bool),
      (∀ x ∈ L, ((g x).filter p).length = 0) →
      ((L.flatMap g).filter p).length = 0 := by
    intro α β L g p hzero
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      rw [hzero x (List.mem_cons_self), ih (fun y hy => hzero y (List.mem_cons_of_mem x hy))]

  have hFlatFilterOne : ∀ {α β : Type} (L : List α) (g : α → List β)
      (p : β → Bool) (q : α → Bool),
      (∀ x ∈ L, ((g x).filter p).length = (if q x = true then 1 else 0)) →
      ((L.flatMap g).filter p).length = (L.filter q).length := by
    intro α β L g p q hone
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      rw [hone x (List.mem_cons_self), ih (fun y hy => hone y (List.mem_cons_of_mem x hy))]
      cases q x
      · simp
      · simp; omega

  have hFlatFilterTwoUnique : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
      (p : (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) → Bool)
      (Q : Finset (Fin K.n)),
      (L.map zhTetFinset).Nodup →
      (∀ t ∈ L, ((emit t).filter p).length = (if zhTetFinset t = Q then 2 else 0)) →
      ((L.flatMap emit).filter p).length = 0 ∨ ((L.flatMap emit).filter p).length = 2 := by
    intro L p Q hnd htwo
    induction L with
    | nil => left; simp
    | cons t ts ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨ht_not_mem, hts_nd⟩
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      rw [htwo t (List.mem_cons_self)]
      by_cases hQt : zhTetFinset t = Q
      · rw [if_pos hQt]
        have hrest0 : ((ts.flatMap emit).filter p).length = 0 := by
          refine hFlatFilterZero ts emit p (fun t' ht' => ?_)
          rw [htwo t' (List.mem_cons_of_mem t ht'), if_neg]
          intro hQt'
          exact ht_not_mem (List.mem_map.mpr ⟨t', ht', hQt'.trans hQt.symm⟩)
        rw [hrest0]
        exact Or.inr rfl
      · rw [if_neg hQt, Nat.zero_add]
        exact ih hts_nd (fun t' ht' => htwo t' (List.mem_cons_of_mem t ht'))

  have hSplitSubIff : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (target : Fin K.n) (e : Finset (Fin K.n)),
      target ∈ zhTetFinset t →
      (insert m (e.image Fin.castSucc) ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert target) t) ↔
        e ⊆ zhTetFinset t ∧ target ∉ e) := by
    intro t target e ht_in
    rw [hMapTetSet, hRepImage target (zhTetFinset t) ht_in]
    constructor
    · intro hsub
      refine ⟨?_, ?_⟩
      · intro u hu
        have hu_in : u.castSucc ∈ insert m (((zhTetFinset t).erase target).image Fin.castSucc) :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hu))
        rcases Finset.mem_insert.mp hu_in with h_last | hu_img
        · exact False.elim (Fin.castSucc_ne_last u h_last)
        · rcases Finset.mem_image.mp hu_img with ⟨x, hx, hx_eq⟩
          exact Fin.castSucc_inj.mp hx_eq ▸ Finset.mem_of_mem_erase hx
      · intro hte
        have ht_img : target.castSucc ∈
            insert m (((zhTetFinset t).erase target).image Fin.castSucc) :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hte))
        rcases Finset.mem_insert.mp ht_img with h_last | ht_er
        · exact Fin.castSucc_ne_last target h_last
        · rcases Finset.mem_image.mp ht_er with ⟨x, hx, hx_eq⟩
          exact Finset.ne_of_mem_erase hx (Fin.castSucc_inj.mp hx_eq)
    · rintro ⟨he_sub, ht_not⟩
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self m _, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc
        (Finset.mem_erase.mpr ⟨fun hut => ht_not (hut ▸ hu), he_sub hu⟩))

  have hMultNotMemLast : ∀ (f : Finset (Fin K.n)),
      f.card = 3 →
      ¬ (a ∈ f ∧ b ∈ f) →
      (tets'.filter (fun τ => decide (f.image Fin.castSucc ⊆ zhTetFinset τ))).length =
        (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
    intro f hf_card hnot_ab
    refine hFlatFilterOne K.tets emit
      (fun τ => decide (f.image Fin.castSucc ⊆ zhTetFinset τ))
      (fun t => decide (f ⊆ zhTetFinset t)) (fun t ht => ?_)
    have ht_card : (zhTetFinset t).card = 4 := hFC1.2.2.1 t ht
    by_cases hf_sub : f ⊆ zhTetFinset t
    · rw [decide_eq_true hf_sub, if_pos rfl]
      dsimp only [emit]
      split_ifs with hsp
      · by_cases hbf : b ∈ f
        · have haf : a ∉ f := fun ha => hnot_ab ⟨ha, hbf⟩
          have hf_eq : f = (zhTetFinset t).erase a := by
            refine Finset.eq_of_subset_of_card_le
              (fun u hu => Finset.mem_erase.mpr ⟨fun hua => haf (hua ▸ hu), hf_sub hu⟩) ?_
            rw [Finset.card_erase_of_mem hsp.1, ht_card, hf_card]
          have h1 : ¬ (f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
            intro hsub
            have hb_in := hsub (Finset.mem_image_of_mem Fin.castSucc hbf)
            rw [hMapTetSet] at hb_in
            exact hTargetCastNotMem b (zhTetFinset t) hb_in
          have h2 : f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
            rw [hMapTetSet, hRepImage a (zhTetFinset t) hsp.1, hf_eq]
            exact Finset.subset_insert m _
          simp [h1, h2]
        · have hf_eq : f = (zhTetFinset t).erase b := by
            refine Finset.eq_of_subset_of_card_le
              (fun u hu => Finset.mem_erase.mpr ⟨fun hub => hbf (hub ▸ hu), hf_sub hu⟩) ?_
            rw [Finset.card_erase_of_mem hsp.2, ht_card, hf_card]
          have haf : a ∈ f := by
            rw [hf_eq]
            exact Finset.mem_erase.mpr ⟨hab, hsp.1⟩
          have h1 : f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
            rw [hMapTetSet, hRepImage b (zhTetFinset t) hsp.2, hf_eq]
            exact Finset.subset_insert m _
          have h2 : ¬ (f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
            intro hsub
            have ha_in := hsub (Finset.mem_image_of_mem Fin.castSucc haf)
            rw [hMapTetSet] at ha_in
            exact hTargetCastNotMem a (zhTetFinset t) ha_in
          simp [h1, h2]
      · simp only [List.filter_cons, List.filter_nil]
        have h1 : f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
          rw [hMapTetSet]
          exact Finset.image_subset_image hf_sub
        simp [h1]
    · rw [decide_eq_false hf_sub]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
        decide_eq_true_eq]
      intro τ hτ hsub
      exact hf_sub (fun u hu => hCastInEmit t τ hτ u (hsub (Finset.mem_image_of_mem _ hu)))

  have hMultRepB : ∀ (F : Finset (Fin K.n)),
      a ∈ F → b ∈ F →
      (tets'.filter (fun τ => decide (F.image (fc1iRepVert b) ⊆ zhTetFinset τ))).length =
        (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
    intro F haF hbF
    have hF_img : F.image (fc1iRepVert b) = insert m ((F.erase b).image Fin.castSucc) :=
      hRepImage b F hbF
    rw [hF_img]
    refine hFlatFilterOne K.tets emit
      (fun τ => decide (insert m ((F.erase b).image Fin.castSucc) ⊆ zhTetFinset τ))
      (fun t => decide (F ⊆ zhTetFinset t)) (fun t _ => ?_)
    dsimp only [emit]
    by_cases hsp : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · rw [if_pos hsp]
      have h1_iff := hSplitSubIff t b (F.erase b) hsp.2
      have h2_iff := hSplitSubIff t a (F.erase b) hsp.1
      have ha_er : a ∈ F.erase b := Finset.mem_erase.mpr ⟨hab, haF⟩
      have hb_not_er : b ∉ F.erase b := Finset.notMem_erase b F
      have h2_false : ¬ (insert m ((F.erase b).image Fin.castSucc) ⊆
          zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) :=
        fun h => (h2_iff.mp h).2 ha_er
      by_cases hF_sub : F ⊆ zhTetFinset t
      · have h1_true : insert m ((F.erase b).image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) :=
          h1_iff.mpr ⟨(Finset.erase_subset b F).trans hF_sub, hb_not_er⟩
        simp [hF_sub, h1_true, h2_false]
      · have h1_false : ¬ (insert m ((F.erase b).image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
          intro h
          have her_sub := (h1_iff.mp h).1
          exact hF_sub (by
            rw [← Finset.insert_erase hbF]
            exact Finset.insert_subset_iff.mpr ⟨hsp.2, her_sub⟩)
        simp [hF_sub, h1_false, h2_false]
    · rw [if_neg hsp]
      have hF_not : ¬ (F ⊆ zhTetFinset t) := fun h => hsp ⟨h haF, h hbF⟩
      have h_not_m : ¬ (insert m ((F.erase b).image Fin.castSucc) ⊆
          zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
        intro h
        have hm_in := h (Finset.mem_insert_self m _)
        rw [hMapTetSet] at hm_in
        rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
        exact Fin.castSucc_ne_last u hu_eq
      simp [hF_not, h_not_m]

  have hMultRepA : ∀ (F : Finset (Fin K.n)),
      a ∈ F → b ∈ F →
      (tets'.filter (fun τ => decide (F.image (fc1iRepVert a) ⊆ zhTetFinset τ))).length =
        (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
    intro F haF hbF
    have hF_img : F.image (fc1iRepVert a) = insert m ((F.erase a).image Fin.castSucc) :=
      hRepImage a F haF
    rw [hF_img]
    refine hFlatFilterOne K.tets emit
      (fun τ => decide (insert m ((F.erase a).image Fin.castSucc) ⊆ zhTetFinset τ))
      (fun t => decide (F ⊆ zhTetFinset t)) (fun t _ => ?_)
    dsimp only [emit]
    by_cases hsp : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · rw [if_pos hsp]
      have h1_iff := hSplitSubIff t b (F.erase a) hsp.2
      have h2_iff := hSplitSubIff t a (F.erase a) hsp.1
      have hb_er : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbF⟩
      have ha_not_er : a ∉ F.erase a := Finset.notMem_erase a F
      have h1_false : ¬ (insert m ((F.erase a).image Fin.castSucc) ⊆
          zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) :=
        fun h => (h1_iff.mp h).2 hb_er
      by_cases hF_sub : F ⊆ zhTetFinset t
      · have h2_true : insert m ((F.erase a).image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) :=
          h2_iff.mpr ⟨(Finset.erase_subset a F).trans hF_sub, ha_not_er⟩
        simp [hF_sub, h1_false, h2_true]
      · have h2_false : ¬ (insert m ((F.erase a).image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
          intro h
          have her_sub := (h2_iff.mp h).1
          exact hF_sub (by
            rw [← Finset.insert_erase haF]
            exact Finset.insert_subset_iff.mpr ⟨hsp.1, her_sub⟩)
        simp [hF_sub, h1_false, h2_false]
    · rw [if_neg hsp]
      have hF_not : ¬ (F ⊆ zhTetFinset t) := fun h => hsp ⟨h haF, h hbF⟩
      have h_not_m : ¬ (insert m ((F.erase a).image Fin.castSucc) ⊆
          zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
        intro h
        have hm_in := h (Finset.mem_insert_self m _)
        rw [hMapTetSet] at hm_in
        rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
        exact Fin.castSucc_ne_last u hu_eq
      simp [hF_not, h_not_m]

  have hMultWall : ∀ (e : Finset (Fin K.n)),
      e.card = 2 → a ∉ e → b ∉ e →
      (tets'.filter (fun τ => decide (insert m (e.image Fin.castSucc) ⊆ zhTetFinset τ))).length = 0 ∨
      (tets'.filter (fun τ => decide (insert m (e.image Fin.castSucc) ⊆ zhTetFinset τ))).length = 2 := by
    intro e he_card ha_not hb_not
    let Q : Finset (Fin K.n) := insert a (insert b e)
    have hQ_card : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
          Finset.card_insert_of_notMem hb_not, he_card]
    refine hFlatFilterTwoUnique K.tets
      (fun τ => decide (insert m (e.image Fin.castSucc) ⊆ zhTetFinset τ))
      Q hFC1.2.1 (fun t ht => ?_)
    have ht_card : (zhTetFinset t).card = 4 := hFC1.2.2.1 t ht
    dsimp only [emit]
    by_cases hsp : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · rw [if_pos hsp]
      have h1_iff := hSplitSubIff t b e hsp.2
      have h2_iff := hSplitSubIff t a e hsp.1
      by_cases he_sub : e ⊆ zhTetFinset t
      · have hQ_sub : Q ⊆ zhTetFinset t :=
          Finset.insert_subset_iff.mpr ⟨hsp.1, Finset.insert_subset_iff.mpr ⟨hsp.2, he_sub⟩⟩
        have hQt : zhTetFinset t = Q :=
          (Finset.eq_of_subset_of_card_le hQ_sub (by rw [ht_card, hQ_card])).symm
        have h1_true := h1_iff.mpr ⟨he_sub, hb_not⟩
        have h2_true := h2_iff.mpr ⟨he_sub, ha_not⟩
        simp [hQt, h1_true, h2_true]
      · have hQt_ne : zhTetFinset t ≠ Q := by
          intro hEq
          apply he_sub
          rw [hEq]
          exact (Finset.subset_insert b e).trans (Finset.subset_insert a _)
        have h1_false : ¬ (insert m (e.image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) :=
          fun h => he_sub (h1_iff.mp h).1
        have h2_false : ¬ (insert m (e.image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) :=
          fun h => he_sub (h2_iff.mp h).1
        simp [hQt_ne, h1_false, h2_false]
    · rw [if_neg hsp]
      have hQt_ne : zhTetFinset t ≠ Q := by
        intro hEq
        apply hsp
        rw [hEq]
        exact ⟨Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b e)⟩
      have h_not_m : ¬ (insert m (e.image Fin.castSucc) ⊆
          zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
        intro h
        have hm_in := h (Finset.mem_insert_self m _)
        rw [hMapTetSet] at hm_in
        rcases Finset.mem_image.mp hm_in with ⟨u, _, hu_eq⟩
        exact Fin.castSucc_ne_last u hu_eq
      simp [hQt_ne, h_not_m]

  have hC5 : ∀ f' : Finset (Fin (K.n + 1)), f'.card = 3 →
      (∃ τ ∈ tets', f' ⊆ zhTetFinset τ) →
      (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 1 ∨
      (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 2 := by
    intro f' hf'_card ⟨τ₀, hτ₀, hf'₀⟩
    have hpos : 0 < (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length :=
      List.length_pos_iff_exists_mem.mpr
        ⟨τ₀, List.mem_filter.mpr ⟨hτ₀, decide_eq_true hf'₀⟩⟩
    by_cases hm_in : m ∈ f'
    · let e := preSet f'
      have hf'_eq : f' = insert m (e.image Fin.castSucc) := by
        rw [hPreImageErase, Finset.insert_erase hm_in]
      have he_card : e.card = 2 := by
        have h1 : (e.image Fin.castSucc).card = (f'.erase m).card := by rw [hPreImageErase]
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
            Finset.card_erase_of_mem hm_in, hf'_card] at h1
        exact h1
      by_cases hae : a ∈ e
      · by_cases hbe : b ∈ e
        · exfalso
          rcases List.mem_flatMap.mp hτ₀ with ⟨t₀, _, hτ₀_em⟩
          refine hNoBothAB t₀ τ₀ hτ₀_em ⟨?_, ?_⟩
          · exact hf'₀ (hf'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hae))
          · exact hf'₀ (hf'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hbe))
        · let F := insert b e
          have hF_card : F.card = 3 := by
            rw [Finset.card_insert_of_notMem hbe, he_card]
          have hF_img : f' = F.image (fc1iRepVert b) := by
            rw [hRepImage b F (Finset.mem_insert_self b e), Finset.erase_insert hbe, hf'_eq]
          have hlen_eq : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length =
              (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
            rw [hF_img]
            exact hMultRepB F (Finset.mem_insert_of_mem hae) (Finset.mem_insert_self b e)
          rw [hlen_eq] at hpos ⊢
          rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t₁, ht₁_f⟩
          rcases List.mem_filter.mp ht₁_f with ⟨ht₁, hF_t₁⟩
          exact hFC1.2.2.2.2.1 F hF_card ⟨t₁, ht₁, of_decide_eq_true hF_t₁⟩
      · by_cases hbe : b ∈ e
        · let F := insert a e
          have hF_card : F.card = 3 := by
            rw [Finset.card_insert_of_notMem hae, he_card]
          have hF_img : f' = F.image (fc1iRepVert a) := by
            rw [hRepImage a F (Finset.mem_insert_self a e), Finset.erase_insert hae, hf'_eq]
          have hlen_eq : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length =
              (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
            rw [hF_img]
            exact hMultRepA F (Finset.mem_insert_self a e) (Finset.mem_insert_of_mem hbe)
          rw [hlen_eq] at hpos ⊢
          rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t₁, ht₁_f⟩
          rcases List.mem_filter.mp ht₁_f with ⟨ht₁, hF_t₁⟩
          exact hFC1.2.2.2.2.1 F hF_card ⟨t₁, ht₁, of_decide_eq_true hF_t₁⟩
        · have h02 : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 0 ∨
              (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 2 := by
            rw [hf'_eq]
            exact hMultWall e he_card hae hbe
          rcases h02 with h0 | h2
          · omega
          · exact Or.inr h2
    · let f := preSet f'
      have hf'_eq : f' = f.image Fin.castSucc := by
        rw [hPreImageErase, Finset.erase_eq_of_notMem hm_in]
      have hf_card : f.card = 3 := by
        have h1 : (f.image Fin.castSucc).card = f'.card := by rw [← hf'_eq]
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hf'_card] at h1
        exact h1
      by_cases hab_f : a ∈ f ∧ b ∈ f
      · exfalso
        rcases List.mem_flatMap.mp hτ₀ with ⟨t₀, _, hτ₀_em⟩
        refine hNoBothAB t₀ τ₀ hτ₀_em ⟨?_, ?_⟩
        · exact hf'₀ (hf'_eq ▸ Finset.mem_image_of_mem _ hab_f.1)
        · exact hf'₀ (hf'_eq ▸ Finset.mem_image_of_mem _ hab_f.2)
      · have hlen_eq : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length =
            (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
          rw [hf'_eq]
          exact hMultNotMemLast f hf_card hab_f
        rw [hlen_eq] at hpos ⊢
        rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t₁, ht₁_f⟩
        rcases List.mem_filter.mp ht₁_f with ⟨ht₁, hf_t₁⟩
        exact hFC1.2.2.2.2.1 f hf_card ⟨t₁, ht₁, of_decide_eq_true hf_t₁⟩

  have hBdryIff : ∀ f' : Finset (Fin (K.n + 1)),
      K'.isBdryFace f' ↔
        ∃ f : Finset (Fin K.n), K.isBdryFace f ∧
          ((¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
           (a ∈ f ∧ b ∈ f ∧ (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)))) := by
    intro f'
    have hBdryDef : K'.isBdryFace f' ↔
        (f'.card = 3 ∧ (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 1) := Iff.rfl
    rw [hBdryDef]
    constructor
    · rintro ⟨hf'_card, hf'_mult⟩
      have hpos : 0 < (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length := by omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨τ₀, hτ₀_f⟩
      rcases List.mem_filter.mp hτ₀_f with ⟨hτ₀, hf'₀_b⟩
      have hf'₀ : f' ⊆ zhTetFinset τ₀ := of_decide_eq_true hf'₀_b
      by_cases hm_in : m ∈ f'
      · let e := preSet f'
        have hf'_eq : f' = insert m (e.image Fin.castSucc) := by
          rw [hPreImageErase, Finset.insert_erase hm_in]
        have he_card : e.card = 2 := by
          have h1 : (e.image Fin.castSucc).card = (f'.erase m).card := by rw [hPreImageErase]
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
              Finset.card_erase_of_mem hm_in, hf'_card] at h1
          exact h1
        by_cases hae : a ∈ e
        · by_cases hbe : b ∈ e
          · exfalso
            rcases List.mem_flatMap.mp hτ₀ with ⟨t₀, _, hτ₀_em⟩
            refine hNoBothAB t₀ τ₀ hτ₀_em ⟨?_, ?_⟩
            · exact hf'₀ (hf'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hae))
            · exact hf'₀ (hf'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hbe))
          · let F := insert b e
            have hF_card : F.card = 3 := by rw [Finset.card_insert_of_notMem hbe, he_card]
            have hF_img : f' = F.image (fc1iRepVert b) := by
              rw [hRepImage b F (Finset.mem_insert_self b e), Finset.erase_insert hbe, hf'_eq]
            have hlen_eq : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length =
                (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
              rw [hF_img]
              exact hMultRepB F (Finset.mem_insert_of_mem hae) (Finset.mem_insert_self b e)
            rw [hlen_eq] at hf'_mult
            exact ⟨F, ⟨hF_card, hf'_mult⟩, Or.inr ⟨Finset.mem_insert_of_mem hae,
              Finset.mem_insert_self b e, Or.inl hF_img⟩⟩
        · by_cases hbe : b ∈ e
          · let F := insert a e
            have hF_card : F.card = 3 := by rw [Finset.card_insert_of_notMem hae, he_card]
            have hF_img : f' = F.image (fc1iRepVert a) := by
              rw [hRepImage a F (Finset.mem_insert_self a e), Finset.erase_insert hae, hf'_eq]
            have hlen_eq : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length =
                (K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).length := by
              rw [hF_img]
              exact hMultRepA F (Finset.mem_insert_self a e) (Finset.mem_insert_of_mem hbe)
            rw [hlen_eq] at hf'_mult
            exact ⟨F, ⟨hF_card, hf'_mult⟩, Or.inr ⟨Finset.mem_insert_self a e,
              Finset.mem_insert_of_mem hbe, Or.inr hF_img⟩⟩
          · exfalso
            have h02 : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 0 ∨
                (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 2 := by
              rw [hf'_eq]
              exact hMultWall e he_card hae hbe
            omega
      · let f := preSet f'
        have hf'_eq : f' = f.image Fin.castSucc := by
          rw [hPreImageErase, Finset.erase_eq_of_notMem hm_in]
        have hf_card : f.card = 3 := by
          have h1 : (f.image Fin.castSucc).card = f'.card := by rw [← hf'_eq]
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hf'_card] at h1
          exact h1
        by_cases hab_f : a ∈ f ∧ b ∈ f
        · exfalso
          rcases List.mem_flatMap.mp hτ₀ with ⟨t₀, _, hτ₀_em⟩
          refine hNoBothAB t₀ τ₀ hτ₀_em ⟨?_, ?_⟩
          · exact hf'₀ (hf'_eq ▸ Finset.mem_image_of_mem _ hab_f.1)
          · exact hf'₀ (hf'_eq ▸ Finset.mem_image_of_mem _ hab_f.2)
        · have hlen_eq : (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length =
              (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
            rw [hf'_eq]
            exact hMultNotMemLast f hf_card hab_f
          rw [hlen_eq] at hf'_mult
          exact ⟨f, ⟨hf_card, hf'_mult⟩, Or.inl ⟨hab_f, hf'_eq⟩⟩
    · rintro ⟨f, ⟨hf_card, hf_mult⟩, ⟨hnot_ab, rfl⟩ | ⟨ha_f, hb_f, rfl | rfl⟩⟩
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hf_card]
        · rw [hMultNotMemLast f hf_card hnot_ab, hf_mult]
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (hRepInj b), hf_card]
        · rw [hMultRepB f ha_f hb_f, hf_mult]
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (hRepInj a), hf_card]
        · rw [hMultRepA f ha_f hb_f, hf_mult]

  
  have hEvenMap : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (g : α → β), Function.Injective g →
      ∀ x y z p q r : α,
        zhEvenCycle3 (g x) (g y) (g z) (g p) (g q) (g r) = zhEvenCycle3 x y z p q r := by
    intro α β _ _ g hg x y z p q r
    simp [zhEvenCycle3, hg.eq_iff]

  have hOriMap : ∀ {k₁ k₂ : ℕ} (g : Fin k₁ → Fin k₂), Function.Injective g →
      ∀ (t : Fin k₁ × Fin k₁ × Fin k₁ × Fin k₁) (p q r : Fin k₁),
        zhTetHasOrientedFace (fc1iMapTet4 g t) (g p) (g q) (g r) =
          zhTetHasOrientedFace t p q r := by
    intro k₁ k₂ g hg t p q r
    simp [zhTetHasOrientedFace, fc1iMapTet4, hEvenMap g hg]

  have hOriSub : ∀ {k : ℕ} (τ : Fin k × Fin k × Fin k × Fin k),
      (zhTetFinset τ).card = 4 →
      ∀ x y z : Fin k, zhTetHasOrientedFace τ x y z = true →
        ({x, y, z} : Finset (Fin k)) ⊆ zhTetFinset τ ∧
        ({x, y, z} : Finset (Fin k)).card = 3 := by
    intro k τ hcard4 x y z hori
    have hne_sub : ∀ s : Finset (Fin k), zhTetFinset τ ⊆ s → s.card ≤ 3 → False := by
      intro s hs hs3
      have hle := Finset.card_le_card hs
      omega
    have h01 : τ.1 ≠ τ.2.1 := fun h => hne_sub {τ.2.1, τ.2.2.1, τ.2.2.2}
      (by intro u hu; simp [zhTetFinset, h] at hu; simp [hu]) Finset.card_le_three
    have h02 : τ.1 ≠ τ.2.2.1 := fun h => hne_sub {τ.2.1, τ.2.2.1, τ.2.2.2}
      (by intro u hu; simp [zhTetFinset, h] at hu; simp [hu]) Finset.card_le_three
    have h03 : τ.1 ≠ τ.2.2.2 := fun h => hne_sub {τ.2.1, τ.2.2.1, τ.2.2.2}
      (by intro u hu; simp [zhTetFinset, h] at hu; simp [hu]) Finset.card_le_three
    have h12 : τ.2.1 ≠ τ.2.2.1 := fun h => hne_sub {τ.1, τ.2.2.1, τ.2.2.2}
      (by intro u hu; simp [zhTetFinset, h] at hu; simp [hu]) Finset.card_le_three
    have h13 : τ.2.1 ≠ τ.2.2.2 := fun h => hne_sub {τ.1, τ.2.2.1, τ.2.2.2}
      (by intro u hu; simp [zhTetFinset, h] at hu; simp [hu]) Finset.card_le_three
    have h23 : τ.2.2.1 ≠ τ.2.2.2 := fun h => hne_sub {τ.1, τ.2.1, τ.2.2.2}
      (by intro u hu; simp [zhTetFinset, h] at hu; simp [hu]) Finset.card_le_three
    have hDistinct3 : ∀ u v w : Fin k, u ≠ v → v ≠ w → u ≠ w →
        zhEvenCycle3 u v w x y z = true →
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Finset (Fin k)) = {u, v, w} := by
      intro u v w huv hvw huw hev
      simp only [zhEvenCycle3, decide_eq_true_eq] at hev
      rcases hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨huv, hvw, huw, rfl⟩
      · refine ⟨hvw, huw.symm, huv.symm, ?_⟩
        ext q; simp; tauto
      · refine ⟨huw.symm, huv, hvw.symm, ?_⟩
        ext q; simp; tauto
    unfold zhTetHasOrientedFace at hori
    simp only [Bool.or_eq_true] at hori
    have hcases : (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Finset (Fin k)) ⊆ zhTetFinset τ) := by
      rcases hori with ((hA | hB) | hC) | hD
      · obtain ⟨hxy, hyz, hxz, heq⟩ := hDistinct3 _ _ _ h12 h23 h13 hA
        exact ⟨hxy, hyz, hxz, heq ▸ by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
      · obtain ⟨hxy, hyz, hxz, heq⟩ := hDistinct3 _ _ _ h03 h23.symm h02 hB
        exact ⟨hxy, hyz, hxz, heq ▸ by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
      · obtain ⟨hxy, hyz, hxz, heq⟩ := hDistinct3 _ _ _ h01 h13 h03 hC
        exact ⟨hxy, hyz, hxz, heq ▸ by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
      · obtain ⟨hxy, hyz, hxz, heq⟩ := hDistinct3 _ _ _ h02 h12.symm h01 hD
        exact ⟨hxy, hyz, hxz, heq ▸ by intro u hu; simp [zhTetFinset] at hu ⊢; tauto⟩
    rcases hcases with ⟨hxy, hyz, hxz, hsub⟩
    refine ⟨hsub, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]

  have hStdOrient : ∀ (i_a i_b : Fin 4) (p q r : Fin 5), i_a ≠ i_b →
      ¬ (zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert i_b) (0, 1, 2, 3)) p q r = true ∧
         zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert i_a) (0, 1, 2, 3)) p q r = true) := by
    clear *-
    decide

  have hC6 : ∀ τ₁ ∈ tets', ∀ τ₂ ∈ tets', τ₁ ≠ τ₂ → ∀ x y z : Fin (K.n + 1),
      ¬ (zhTetHasOrientedFace τ₁ x y z = true ∧ zhTetHasOrientedFace τ₂ x y z = true) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ_ne x y z ⟨hori₁, hori₂⟩
    obtain ⟨hsub₁, hcard3⟩ := hOriSub τ₁ (hC3 τ₁ hτ₁) x y z hori₁
    obtain ⟨hsub₂, _⟩ := hOriSub τ₂ (hC3 τ₂ hτ₂) x y z hori₂
    rcases List.mem_flatMap.mp hτ₁ with ⟨p₁, hp₁, hτ₁_em⟩
    rcases List.mem_flatMap.mp hτ₂ with ⟨p₂, hp₂, hτ₂_em⟩
    by_cases hp_eq : p₁ = p₂
    · subst hp_eq
      dsimp only [emit] at hτ₁_em hτ₂_em
      split_ifs at hτ₁_em hτ₂_em with hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ₁_em hτ₂_em
        have hBoth : zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert b) p₁) x y z = true ∧
            zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert a) p₁) x y z = true := by
          rcases hτ₁_em with rfl | rfl <;> rcases hτ₂_em with rfl | rfl
          · exact False.elim (hτ_ne rfl)
          · exact ⟨hori₁, hori₂⟩
          · exact ⟨hori₂, hori₁⟩
          · exact False.elim (hτ_ne rfl)
        let idx : Fin 4 → Fin K.n := ![p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2]
        have hImgIdx : (Finset.univ : Finset (Fin 4)).image idx = zhTetFinset p₁ := by
          ext u
          simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
            Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, idx,
            Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff,
            or_false]
          tauto
        have hIdxInjOn : Set.InjOn idx (Finset.univ : Finset (Fin 4)) := by
          refine Finset.injOn_of_card_image_eq ?_
          rw [hImgIdx, hFC1.2.2.1 p₁ hp₁]
          rfl
        have hIdxInj : Function.Injective idx :=
          fun j₁ j₂ hj => hIdxInjOn (Finset.mem_univ j₁) (Finset.mem_univ j₂) hj
        have ha_img : a ∈ (Finset.univ : Finset (Fin 4)).image idx := hImgIdx ▸ hsp.1
        have hb_img : b ∈ (Finset.univ : Finset (Fin 4)).image idx := hImgIdx ▸ hsp.2
        rcases Finset.mem_image.mp ha_img with ⟨i_a, _, hia_eq⟩
        rcases Finset.mem_image.mp hb_img with ⟨i_b, _, hib_eq⟩
        have hi_ab : i_a ≠ i_b := fun h => hab (hia_eq ▸ hib_eq ▸ congrArg idx h)
        let idx5 : Fin 5 → Fin (K.n + 1) := Fin.lastCases m (fun j : Fin 4 => (idx j).castSucc)
        have hIdx5Inj : Function.Injective idx5 := by
          intro q₁ q₂
          refine Fin.lastCases ?_ (fun j₁ => ?_) q₁
          · refine Fin.lastCases ?_ (fun j₂ => ?_) q₂
            · intro _; rfl
            · intro hq'
              simp only [idx5, Fin.lastCases_last, Fin.lastCases_castSucc] at hq'
              exact False.elim (Fin.castSucc_ne_last (idx j₂) hq'.symm)
          · refine Fin.lastCases ?_ (fun j₂ => ?_) q₂
            · intro hq'
              simp only [idx5, Fin.lastCases_last, Fin.lastCases_castSucc] at hq'
              exact False.elim (Fin.castSucc_ne_last (idx j₁) hq')
            · intro hq'
              simp only [idx5, Fin.lastCases_castSucc] at hq'
              exact congrArg Fin.castSucc (hIdxInj (Fin.castSucc_inj.mp hq'))
        have hIntertwine : ∀ (i_t : Fin 4) (target : Fin K.n), idx i_t = target →
            ∀ j : Fin 4, idx5 (fc1iRepVert i_t j) = fc1iRepVert target (idx j) := by
          intro i_t target hit j
          unfold fc1iRepVert
          by_cases hjt : j = i_t
          · rw [if_pos hjt, if_pos (hjt ▸ hit)]
            change Fin.lastCases m (fun j : Fin 4 => (idx j).castSucc) (Fin.last 4) = m
            exact Fin.lastCases_last
          · have hij : idx j ≠ target := fun h => hjt (hIdxInj (h.trans hit.symm))
            rw [if_neg hjt, if_neg hij]
            simp [idx5]
        have hTetEq : ∀ (i_t : Fin 4) (target : Fin K.n), idx i_t = target →
            fc1iMapTet4 (fc1iRepVert target) p₁ =
              fc1iMapTet4 idx5 (fc1iMapTet4 (fc1iRepVert i_t) (0, 1, 2, 3)) := by
          intro i_t target hit
          have h0 : idx5 (fc1iRepVert i_t 0) = fc1iRepVert target p₁.1 := hIntertwine i_t target hit 0
          have h1 : idx5 (fc1iRepVert i_t 1) = fc1iRepVert target p₁.2.1 := hIntertwine i_t target hit 1
          have h2 : idx5 (fc1iRepVert i_t 2) = fc1iRepVert target p₁.2.2.1 := hIntertwine i_t target hit 2
          have h3 : idx5 (fc1iRepVert i_t 3) = fc1iRepVert target p₁.2.2.2 := hIntertwine i_t target hit 3
          dsimp only [fc1iMapTet4]
          rw [h0, h1, h2, h3]
        have hRangeSub : ∀ w ∈ ({x, y, z} : Finset (Fin (K.n + 1))), ∃ q : Fin 5, idx5 q = w := by
          intro w hw
          have hw_tet : w ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) p₁) := by
            rcases hτ₁_em with rfl | rfl
            · exact hsub₁ hw
            · rcases hτ₂_em with rfl | rfl
              · exact hsub₂ hw
              · exact False.elim (hτ_ne rfl)
          rw [hTetEq i_b b hib_eq, hMapTetSet] at hw_tet
          rcases Finset.mem_image.mp hw_tet with ⟨q, _, hq⟩
          exact ⟨q, hq⟩
        obtain ⟨qx, hqx⟩ := hRangeSub x (by simp)
        obtain ⟨qy, hqy⟩ := hRangeSub y (by simp)
        obtain ⟨qz, hqz⟩ := hRangeSub z (by simp)
        rw [← hqx, ← hqy, ← hqz, hTetEq i_b b hib_eq, hTetEq i_a a hia_eq,
            hOriMap idx5 hIdx5Inj, hOriMap idx5 hIdx5Inj] at hBoth
        exact hStdOrient i_a i_b qx qy qz hi_ab hBoth
      · simp only [List.mem_singleton] at hτ₁_em hτ₂_em
        exact hτ_ne (hτ₁_em.trans hτ₂_em.symm)
    · let f' : Finset (Fin (K.n + 1)) := {x, y, z}
      have hEmitForm : ∀ (p : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (τ : _),
          τ ∈ emit p →
          (τ = fc1iMapTet4 Fin.castSucc p) ∨
          (a ∈ zhTetFinset p ∧ b ∈ zhTetFinset p ∧
            (τ = fc1iMapTet4 (fc1iRepVert b) p ∨ τ = fc1iMapTet4 (fc1iRepVert a) p)) := by
        intro p τ hτ
        dsimp only [emit] at hτ
        split_ifs at hτ with hsp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
          exact Or.inr ⟨hsp.1, hsp.2, hτ⟩
        · simp only [List.mem_singleton] at hτ
          exact Or.inl hτ
      by_cases hm_in : m ∈ f'
      · have hSplitOnly : ∀ (p : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (τ : _),
            τ ∈ emit p → f' ⊆ zhTetFinset τ →
            a ∈ zhTetFinset p ∧ b ∈ zhTetFinset p ∧
              (τ = fc1iMapTet4 (fc1iRepVert b) p ∨ τ = fc1iMapTet4 (fc1iRepVert a) p) := by
          intro p τ hτ hf'_sub
          rcases hEmitForm p τ hτ with rfl | hsp
          · exfalso
            have hm_tet := hf'_sub hm_in
            rw [hMapTetSet] at hm_tet
            rcases Finset.mem_image.mp hm_tet with ⟨u, _, hu_eq⟩
            exact Fin.castSucc_ne_last u hu_eq
          · exact hsp
        obtain ⟨ha₁, hb₁, hτ₁_ch⟩ := hSplitOnly p₁ τ₁ hτ₁_em hsub₁
        obtain ⟨ha₂, hb₂, hτ₂_ch⟩ := hSplitOnly p₂ τ₂ hτ₂_em hsub₂
        let e := preSet f'
        have hf'_eq : f' = insert m (e.image Fin.castSucc) := by
          rw [hPreImageErase, Finset.insert_erase hm_in]
        have he_card : e.card = 2 := by
          have h1 : (e.image Fin.castSucc).card = (f'.erase m).card := by rw [hPreImageErase]
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
              Finset.card_erase_of_mem hm_in, hcard3] at h1
          exact h1
        have hNotDisj : ¬ (a ∉ e ∧ b ∉ e) := by
          rintro ⟨hae, hbe⟩
          have he₁ : e ⊆ zhTetFinset p₁ := by
            rcases hτ₁_ch with rfl | rfl
            · exact ((hSplitSubIff p₁ b e hb₁).mp (hf'_eq ▸ hsub₁)).1
            · exact ((hSplitSubIff p₁ a e ha₁).mp (hf'_eq ▸ hsub₁)).1
          have he₂ : e ⊆ zhTetFinset p₂ := by
            rcases hτ₂_ch with rfl | rfl
            · exact ((hSplitSubIff p₂ b e hb₂).mp (hf'_eq ▸ hsub₂)).1
            · exact ((hSplitSubIff p₂ a e ha₂).mp (hf'_eq ▸ hsub₂)).1
          let Q := insert a (insert b e)
          have hQ_card : Q.card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hae]),
                Finset.card_insert_of_notMem hbe, he_card]
          have hQ₁ : zhTetFinset p₁ = Q :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨ha₁, Finset.insert_subset_iff.mpr ⟨hb₁, he₁⟩⟩)
              (by rw [hFC1.2.2.1 p₁ hp₁, hQ_card])).symm
          have hQ₂ : zhTetFinset p₂ = Q :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨ha₂, Finset.insert_subset_iff.mpr ⟨hb₂, he₂⟩⟩)
              (by rw [hFC1.2.2.1 p₂ hp₂, hQ_card])).symm
          exact hp_eq (hK_set_inj p₁ hp₁ p₂ hp₂ (hQ₁.trans hQ₂.symm))
        have hPullSameTarget : ∀ target : Fin K.n,
            τ₁ = fc1iMapTet4 (fc1iRepVert target) p₁ →
            τ₂ = fc1iMapTet4 (fc1iRepVert target) p₂ → False := by
          intro target h1_eq h2_eq
          let pre : Fin (K.n + 1) → Fin K.n := Fin.lastCases target id
          have hSec : ∀ w ∈ zhTetFinset τ₁, fc1iRepVert target (pre w) = w := by
            intro w hw
            rw [h1_eq, hMapTetSet] at hw
            rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
            unfold fc1iRepVert
            by_cases hut : u = target
            · subst hut; simp [pre]
            · rw [if_neg hut]; simp [pre, if_neg hut]
          have hx_eq := hSec x (hsub₁ (by simp))
          have hy_eq := hSec y (hsub₁ (by simp))
          have hz_eq := hSec z (hsub₁ (by simp))
          rw [← hx_eq, ← hy_eq, ← hz_eq, h1_eq, hOriMap _ (hRepInj target)] at hori₁
          rw [← hx_eq, ← hy_eq, ← hz_eq, h2_eq, hOriMap _ (hRepInj target)] at hori₂
          exact hFC1.2.2.2.2.2.1 p₁ hp₁ p₂ hp₂ hp_eq (pre x) (pre y) (pre z) ⟨hori₁, hori₂⟩
        rcases hτ₁_ch with h1_b | h1_a <;> rcases hτ₂_ch with h2_b | h2_a
        · exact hPullSameTarget b h1_b h2_b
        · have hb_not : b ∉ e :=
            ((hSplitSubIff p₁ b e hb₁).mp (hf'_eq ▸ h1_b ▸ hsub₁)).2
          have ha_not : a ∉ e :=
            ((hSplitSubIff p₂ a e ha₂).mp (hf'_eq ▸ h2_a ▸ hsub₂)).2
          exact hNotDisj ⟨ha_not, hb_not⟩
        · have ha_not : a ∉ e :=
            ((hSplitSubIff p₁ a e ha₁).mp (hf'_eq ▸ h1_a ▸ hsub₁)).2
          have hb_not : b ∉ e :=
            ((hSplitSubIff p₂ b e hb₂).mp (hf'_eq ▸ h2_b ▸ hsub₂)).2
          exact hNotDisj ⟨ha_not, hb_not⟩
        · exact hPullSameTarget a h1_a h2_a
      · have hUnCast : ∀ w ∈ f', ∃ u : Fin K.n, u.castSucc = w := by
          intro w
          refine Fin.lastCases ?_ (fun u => ?_) w
          · intro hm_w; exact False.elim (hm_in hm_w)
          · intro _; exact ⟨u, rfl⟩
        obtain ⟨x₀, rfl⟩ := hUnCast x (by simp [f'])
        obtain ⟨y₀, rfl⟩ := hUnCast y (by simp [f'])
        obtain ⟨z₀, rfl⟩ := hUnCast z (by simp [f'])
        have hOriPullCast : ∀ (p : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (τ : _),
            τ ∈ emit p → f' ⊆ zhTetFinset τ →
            zhTetHasOrientedFace τ x₀.castSucc y₀.castSucc z₀.castSucc =
              zhTetHasOrientedFace p x₀ y₀ z₀ := by
          intro p τ hτ hf'_sub
          rcases hEmitForm p τ hτ with rfl | ⟨_, _, rfl | rfl⟩
          · exact hOriMap Fin.castSucc (Fin.castSucc_injective K.n) p x₀ y₀ z₀
          · have hx_ne : x₀ ≠ b :=
              ((hCastMemRepIff b (zhTetFinset p) x₀).mp
                (hMapTetSet (fc1iRepVert b) p ▸ hf'_sub (by simp [f']))).2
            have hy_ne : y₀ ≠ b :=
              ((hCastMemRepIff b (zhTetFinset p) y₀).mp
                (hMapTetSet (fc1iRepVert b) p ▸ hf'_sub (by simp [f']))).2
            have hz_ne : z₀ ≠ b :=
              ((hCastMemRepIff b (zhTetFinset p) z₀).mp
                (hMapTetSet (fc1iRepVert b) p ▸ hf'_sub (by simp [f']))).2
            have hx_g : fc1iRepVert b x₀ = x₀.castSucc := if_neg hx_ne
            have hy_g : fc1iRepVert b y₀ = y₀.castSucc := if_neg hy_ne
            have hz_g : fc1iRepVert b z₀ = z₀.castSucc := if_neg hz_ne
            rw [← hx_g, ← hy_g, ← hz_g]
            exact hOriMap (fc1iRepVert b) (hRepInj b) p x₀ y₀ z₀
          · have hx_ne : x₀ ≠ a :=
              ((hCastMemRepIff a (zhTetFinset p) x₀).mp
                (hMapTetSet (fc1iRepVert a) p ▸ hf'_sub (by simp [f']))).2
            have hy_ne : y₀ ≠ a :=
              ((hCastMemRepIff a (zhTetFinset p) y₀).mp
                (hMapTetSet (fc1iRepVert a) p ▸ hf'_sub (by simp [f']))).2
            have hz_ne : z₀ ≠ a :=
              ((hCastMemRepIff a (zhTetFinset p) z₀).mp
                (hMapTetSet (fc1iRepVert a) p ▸ hf'_sub (by simp [f']))).2
            have hx_g : fc1iRepVert a x₀ = x₀.castSucc := if_neg hx_ne
            have hy_g : fc1iRepVert a y₀ = y₀.castSucc := if_neg hy_ne
            have hz_g : fc1iRepVert a z₀ = z₀.castSucc := if_neg hz_ne
            rw [← hx_g, ← hy_g, ← hz_g]
            exact hOriMap (fc1iRepVert a) (hRepInj a) p x₀ y₀ z₀
        rw [hOriPullCast p₁ τ₁ hτ₁_em hsub₁] at hori₁
        rw [hOriPullCast p₂ τ₂ hτ₂_em hsub₂] at hori₂
        exact hFC1.2.2.2.2.2.1 p₁ hp₁ p₂ hp₂ hp_eq x₀ y₀ z₀ ⟨hori₁, hori₂⟩

  
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : 0 < 1 - lam := sub_pos.mpr hlam.2
  let c_fn : Fin K.n → ℝ := fun i => if i = a then 1 - lam else if i = b then lam else 0
  have hc_nonneg : ∀ i : Fin K.n, 0 ≤ c_fn i := by
    intro i; dsimp only [c_fn]; split_ifs <;> linarith
  have hc_split : ∀ i : Fin K.n,
      c_fn i = (if i = a then 1 - lam else 0) + (if i = b then lam else 0) := by
    intro i
    dsimp only [c_fn]
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]
  have hc_sum : (∑ i : Fin K.n, c_fn i) = 1 := by
    simp_rw [hc_split]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hPiSum : ∀ w : Fin (K.n + 1) → ℝ,
      (∑ i : Fin K.n, π w i) = ∑ j : Fin (K.n + 1), w j := by
    intro w
    change (∑ i : Fin K.n, (w i.castSucc + w m * c_fn i)) = ∑ j : Fin (K.n + 1), w j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum, mul_one, Fin.sum_univ_castSucc]

  let theta : (Fin K.n → ℝ) → ℝ := fun z => min (z a / (1 - lam)) (z b / lam)
  let σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) :=
    fun z => Fin.lastCases (theta z) (fun i => z i - theta z * c_fn i)

  have hCont_theta : Continuous theta :=
    ((continuous_apply a : Continuous (fun z : Fin K.n → ℝ => z a)).div_const (1 - lam)).min
      ((continuous_apply b : Continuous (fun z : Fin K.n → ℝ => z b)).div_const lam)

  let carr' : Set (Fin (K.n + 1) → ℝ) :=
    {w | ∃ τ ∈ tets', w ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset τ)}
  let isBdry' : Finset (Fin (K.n + 1)) → Prop :=
    fun f' => f'.card = 3 ∧ (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length = 1
  let bdryCarr' : Set (Fin (K.n + 1) → ℝ) :=
    {w | ∃ f' : Finset (Fin (K.n + 1)), isBdry' f' ∧ w ∈ zhSimplexCarrier (K.n + 1) f'}
  let star' : Fin (K.n + 1) → Set (Fin (K.n + 1) → ℝ) :=
    fun v' => {w | ∃ τ ∈ tets', v' ∈ zhTetFinset τ ∧
      w ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset τ)}

  have hCont_σ : Continuous σ_inv := by
    refine continuous_pi (fun j => Fin.lastCases ?_ (fun i => ?_) j)
    · simpa only [σ_inv, Fin.lastCases_last] using hCont_theta
    · dsimp only [σ_inv]
      simp only [Fin.lastCases_castSucc]
      exact (continuous_apply i : Continuous (fun z : Fin K.n → ℝ => z i)).sub
        (hCont_theta.mul continuous_const)

  have hRightInv : ∀ z : Fin K.n → ℝ, π (σ_inv z) = z := by
    intro z
    funext i
    change σ_inv z i.castSucc + σ_inv z m * c_fn i = z i
    dsimp only [σ_inv, m]
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact sub_add_cancel _ _

  have hPush : ∀ (S : Finset (Fin K.n)) (S' : Finset (Fin (K.n + 1))),
      (S' = S.image Fin.castSucc ∨
        (a ∈ S ∧ b ∈ S ∧ (S' = S.image (fc1iRepVert b) ∨ S' = S.image (fc1iRepVert a)))) →
      ∀ w ∈ zhSimplexCarrier (K.n + 1) S', π w ∈ zhSimplexCarrier K.n S := by
    intro S S' hS' w hw
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (hw.1 i.castSucc) (mul_nonneg (hw.1 m) (hc_nonneg i))
    · rw [hPiSum, hw.2.1]
    · intro i hi_not
      change w i.castSucc + w m * c_fn i = 0
      rcases hS' with rfl | ⟨ha_S, hb_S, rfl | rfl⟩
      · have hi_c : i.castSucc ∉ S.image Fin.castSucc := by
          simp [Fin.castSucc_inj, hi_not]
        have hm_c : m ∉ S.image Fin.castSucc := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro u _; exact Fin.castSucc_ne_last u
        rw [hw.2.2 i.castSucc hi_c, hw.2.2 m hm_c]
        ring
      · have hi_c : i.castSucc ∉ S.image (fc1iRepVert b) :=
          fun h => hi_not ((hCastMemRepIff b S i).mp h).1
        have hia : i ≠ a := fun h => hi_not (h ▸ ha_S)
        have hib : i ≠ b := fun h => hi_not (h ▸ hb_S)
        have hc0 : c_fn i = 0 := by dsimp only [c_fn]; rw [if_neg hia, if_neg hib]
        rw [hw.2.2 i.castSucc hi_c, hc0]
        ring
      · have hi_c : i.castSucc ∉ S.image (fc1iRepVert a) :=
          fun h => hi_not ((hCastMemRepIff a S i).mp h).1
        have hia : i ≠ a := fun h => hi_not (h ▸ ha_S)
        have hib : i ≠ b := fun h => hi_not (h ▸ hb_S)
        have hc0 : c_fn i = 0 := by dsimp only [c_fn]; rw [if_neg hia, if_neg hib]
        rw [hw.2.2 i.castSucc hi_c, hc0]
        ring

  have hParent : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
      t' ∈ fc1tBisectTets [t] a b →
      π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := by
    rintro t t' ht' _ ⟨w, hw, rfl⟩
    simp only [fc1tBisectTets, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ht'
    split_ifs at ht' with hsp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl
      · exact hPush (zhTetFinset t) _ (Or.inr ⟨hsp.1, hsp.2, Or.inl (hMapTetSet _ _)⟩) w hw
      · exact hPush (zhTetFinset t) _ (Or.inr ⟨hsp.1, hsp.2, Or.inr (hMapTetSet _ _)⟩) w hw
    · simp only [List.mem_singleton] at ht'
      subst ht'
      exact hPush (zhTetFinset t) _ (Or.inl (hMapTetSet _ _)) w hw

  have hMaps_π : Set.MapsTo π carr' K.carrier := by
    rintro w ⟨τ, hτ, hw⟩
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_em⟩
    have hτ_bi : τ ∈ fc1tBisectTets [t] a b := by
      simpa only [fc1tBisectTets, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hτ_em
    exact ⟨t, ht, hParent t τ hτ_bi ⟨w, hw, rfl⟩⟩

  have hPull : ∀ (S : Finset (Fin K.n)) (z : Fin K.n → ℝ),
      z ∈ zhSimplexCarrier K.n S →
      ((¬ (a ∈ S ∧ b ∈ S) ∧ σ_inv z ∈ zhSimplexCarrier (K.n + 1) (S.image Fin.castSucc)) ∨
       (a ∈ S ∧ b ∈ S ∧
         (σ_inv z ∈ zhSimplexCarrier (K.n + 1) (S.image (fc1iRepVert b)) ∨
          σ_inv z ∈ zhSimplexCarrier (K.n + 1) (S.image (fc1iRepVert a))))) := by
    intro S z hz
    have hth_nonneg : 0 ≤ theta z :=
      le_min (div_nonneg (hz.1 a) (le_of_lt hlam1)) (div_nonneg (hz.1 b) (le_of_lt hlam0))
    have hσ_nonneg : ∀ j : Fin (K.n + 1), 0 ≤ σ_inv z j := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [σ_inv, Fin.lastCases_last] using hth_nonneg
      · dsimp only [σ_inv]
        rw [Fin.lastCases_castSucc]
        dsimp only [c_fn]
        by_cases hia : i = a
        · rw [hia, if_pos rfl]
          have hle : theta z * (1 - lam) ≤ z a :=
            (le_div_iff₀ hlam1).mp (min_le_left _ _)
          linarith
        · rw [if_neg hia]
          by_cases hib : i = b
          · rw [hib, if_pos rfl]
            have hle : theta z * lam ≤ z b :=
              (le_div_iff₀ hlam0).mp (min_le_right _ _)
            linarith
          · rw [if_neg hib, mul_zero, sub_zero]
            exact hz.1 i
    have hσ_sum : (∑ j : Fin (K.n + 1), σ_inv z j) = 1 := by
      rw [← hPiSum (σ_inv z), hRightInv z, hz.2.1]
    have hσ_out : ∀ i : Fin K.n, i ∉ S → σ_inv z i.castSucc = 0 := by
      intro i hi_not
      have h0 : 0 ≤ σ_inv z i.castSucc := hσ_nonneg i.castSucc
      have hle0 : σ_inv z i.castSucc ≤ 0 := by
        dsimp only [σ_inv]
        rw [Fin.lastCases_castSucc, hz.2.2 i hi_not]
        linarith [mul_nonneg hth_nonneg (hc_nonneg i)]
      exact le_antisymm hle0 h0
    by_cases hab_S : a ∈ S ∧ b ∈ S
    · right
      refine ⟨hab_S.1, hab_S.2, ?_⟩
      rcases le_total (z b / lam) (z a / (1 - lam)) with hle_b | hle_a
      · left
        have hth_eq : theta z = z b / lam := min_eq_right hle_b
        have hσ_b0 : σ_inv z b.castSucc = 0 := by
          dsimp only [σ_inv, c_fn]
          rw [Fin.lastCases_castSucc, hth_eq, if_neg hab.symm, if_pos rfl,
              div_mul_cancel₀ _ (ne_of_gt hlam0), sub_self]
        refine ⟨hσ_nonneg, hσ_sum, ?_⟩
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · intro hm_not
          exact False.elim (hm_not (Finset.mem_image.mpr ⟨b, hab_S.2, if_pos rfl⟩))
        · intro hi_not
          by_cases hib : i = b
          · exact hib ▸ hσ_b0
          · exact hσ_out i (fun hi_S =>
              hi_not ((hCastMemRepIff b S i).mpr ⟨hi_S, hib⟩))
      · right
        have hth_eq : theta z = z a / (1 - lam) := min_eq_left hle_a
        have hσ_a0 : σ_inv z a.castSucc = 0 := by
          dsimp only [σ_inv, c_fn]
          rw [Fin.lastCases_castSucc, hth_eq, if_pos rfl,
              div_mul_cancel₀ _ (ne_of_gt hlam1), sub_self]
        refine ⟨hσ_nonneg, hσ_sum, ?_⟩
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · intro hm_not
          exact False.elim (hm_not (Finset.mem_image.mpr ⟨a, hab_S.1, if_pos rfl⟩))
        · intro hi_not
          by_cases hia : i = a
          · exact hia ▸ hσ_a0
          · exact hσ_out i (fun hi_S =>
              hi_not ((hCastMemRepIff a S i).mpr ⟨hi_S, hia⟩))
    · left
      have hth0 : theta z = 0 := by
        have hle0 : theta z ≤ 0 := by
          by_cases ha_S : a ∈ S
          · have hb_not : b ∉ S := fun hb_S => hab_S ⟨ha_S, hb_S⟩
            calc theta z ≤ z b / lam := min_le_right _ _
              _ = 0 := by rw [hz.2.2 b hb_not, zero_div]
          · calc theta z ≤ z a / (1 - lam) := min_le_left _ _
              _ = 0 := by rw [hz.2.2 a ha_S, zero_div]
        exact le_antisymm hle0 hth_nonneg
      refine ⟨hab_S, hσ_nonneg, hσ_sum, ?_⟩
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _
        dsimp only [σ_inv]
        rw [Fin.lastCases_last, hth0]
      · intro hi_not
        exact hσ_out i (fun hi_S => hi_not (Finset.mem_image_of_mem Fin.castSucc hi_S))

  have hMaps_σ : Set.MapsTo σ_inv K.carrier carr' := by
    rintro z ⟨t, ht, hz⟩
    rcases hPull (zhTetFinset t) z hz with ⟨hnot_ab, hσ_mem⟩ | ⟨ha_t, hb_t, hσ_b | hσ_a⟩
    · refine ⟨fc1iMapTet4 Fin.castSucc t,
        List.mem_flatMap.mpr ⟨t, ht, by dsimp only [emit]; rw [if_neg hnot_ab]; simp⟩, ?_⟩
      rwa [hMapTetSet]
    · refine ⟨fc1iMapTet4 (fc1iRepVert b) t,
        List.mem_flatMap.mpr ⟨t, ht, by dsimp only [emit]; rw [if_pos ⟨ha_t, hb_t⟩]; simp⟩, ?_⟩
      rwa [hMapTetSet]
    · refine ⟨fc1iMapTet4 (fc1iRepVert a) t,
        List.mem_flatMap.mpr ⟨t, ht, by dsimp only [emit]; rw [if_pos ⟨ha_t, hb_t⟩]; simp⟩, ?_⟩
      rwa [hMapTetSet]

  have hLeftInv : ∀ w ∈ carr', σ_inv (π w) = w := by
    rintro w ⟨τ, hτ, hw⟩
    rcases List.mem_flatMap.mp hτ with ⟨t, _, hτ_em⟩
    have hnot_both := hNoBothAB t τ hτ_em
    have hzero_ab : w a.castSucc = 0 ∨ w b.castSucc = 0 := by
      by_cases ha_in : a.castSucc ∈ zhTetFinset τ
      · right
        exact hw.2.2 b.castSucc (fun hb_in => hnot_both ⟨ha_in, hb_in⟩)
      · left
        exact hw.2.2 a.castSucc ha_in
    have hdiv_a : π w a / (1 - lam) = w a.castSucc / (1 - lam) + w m := by
      change (w a.castSucc + w m * (if a = a then 1 - lam else if a = b then lam else 0)) /
          (1 - lam) = _
      rw [if_pos rfl, add_div, mul_div_cancel_right₀ _ (ne_of_gt hlam1)]
    have hdiv_b : π w b / lam = w b.castSucc / lam + w m := by
      change (w b.castSucc + w m * (if b = a then 1 - lam else if b = b then lam else 0)) /
          lam = _
      rw [if_neg hab.symm, if_pos rfl, add_div, mul_div_cancel_right₀ _ (ne_of_gt hlam0)]
    have hth_eq : theta (π w) = w m := by
      dsimp only [theta]
      rw [hdiv_a, hdiv_b]
      rcases hzero_ab with hwa0 | hwb0
      · rw [hwa0, zero_div, zero_add]
        exact min_eq_left (by linarith [div_nonneg (hw.1 b.castSucc) (le_of_lt hlam0)])
      · rw [hwb0, zero_div, zero_add]
        exact min_eq_right (by linarith [div_nonneg (hw.1 a.castSucc) (le_of_lt hlam1)])
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp only [σ_inv]
      rw [Fin.lastCases_last, hth_eq]
    · dsimp only [σ_inv]
      rw [Fin.lastCases_castSucc, hth_eq]
      change (w i.castSucc + w m * c_fn i) - w m * c_fn i = w i.castSucc
      ring

  have hBdryIff' : ∀ f' : Finset (Fin (K.n + 1)),
      isBdry' f' ↔
        ∃ f : Finset (Fin K.n), K.isBdryFace f ∧
          ((¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
           (a ∈ f ∧ b ∈ f ∧ (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)))) :=
    hBdryIff

  have hBdryCarr : ∀ w ∈ carr', π w ∈ K.bdryCarrier ↔ w ∈ bdryCarr' := by
    intro w hw_carr
    constructor
    · rintro ⟨f, hf_bdry, hπw_f⟩
      have hσ_bdry : σ_inv (π w) ∈ bdryCarr' := by
        rcases hPull f (π w) hπw_f with ⟨hnot_ab, hσ_mem⟩ | ⟨ha_f, hb_f, hσ_b | hσ_a⟩
        · exact ⟨f.image Fin.castSucc,
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inl ⟨hnot_ab, rfl⟩⟩, hσ_mem⟩
        · exact ⟨f.image (fc1iRepVert b),
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨ha_f, hb_f, Or.inl rfl⟩⟩, hσ_b⟩
        · exact ⟨f.image (fc1iRepVert a),
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨ha_f, hb_f, Or.inr rfl⟩⟩, hσ_a⟩
      rwa [hLeftInv w hw_carr] at hσ_bdry
    · rintro ⟨f', hf'_bdry, hw_f'⟩
      rcases (hBdryIff' f').mp hf'_bdry with ⟨f, hf_bdry, ⟨_, rfl⟩ | ⟨ha_f, hb_f, rfl | rfl⟩⟩
      · exact ⟨f, hf_bdry, hPush f _ (Or.inl rfl) w hw_f'⟩
      · exact ⟨f, hf_bdry, hPush f _ (Or.inr ⟨ha_f, hb_f, Or.inl rfl⟩) w hw_f'⟩
      · exact ⟨f, hf_bdry, hPush f _ (Or.inr ⟨ha_f, hb_f, Or.inr rfl⟩) w hw_f'⟩

  
  have hMemSplitSimplex : ∀ (f : Finset (Fin K.n)) (target : Fin K.n) (w' : Fin (K.n + 1) → ℝ),
      a ∈ f → b ∈ f → target ∈ f →
      (∀ j : Fin (K.n + 1), 0 ≤ w' j) →
      (∑ j : Fin (K.n + 1), w' j = 1) →
      (∀ i : Fin K.n, i ∉ f → π w' i = 0) →
      w' target.castSucc = 0 →
      w' ∈ zhSimplexCarrier (K.n + 1) (f.image (fc1iRepVert target)) := by
    intro f target w' ha_f hb_f ht_f hw'_nn hw'_sum hz_out hw'_t0
    refine ⟨hw'_nn, hw'_sum, ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_image.mpr ⟨target, ht_f, if_pos rfl⟩))
    · intro hi_not
      by_cases hit : i = target
      · exact hit ▸ hw'_t0
      · have hi_not_f : i ∉ f :=
          fun hi_f => hi_not ((hCastMemRepIff target f i).mpr ⟨hi_f, hit⟩)
        have hia : i ≠ a := fun h => hi_not_f (h ▸ ha_f)
        have hib : i ≠ b := fun h => hi_not_f (h ▸ hb_f)
        have hzi0 : w' i.castSucc +
            w' m * (if i = a then 1 - lam else if i = b then lam else 0) = 0 :=
          hz_out i hi_not_f
        rw [if_neg hia, if_neg hib, mul_zero, add_zero] at hzi0
        exact hzi0

  have hBdryLastIff : (∃ f' : Finset (Fin (K.n + 1)), isBdry' f' ∧ m ∈ f') ↔
      (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f) := by
    constructor
    · rintro ⟨f', hf'_bdry, hm_f'⟩
      rcases (hBdryIff' f').mp hf'_bdry with ⟨f, hf_bdry, ⟨_, rfl⟩ | ⟨ha_f, hb_f, _⟩⟩
      · rcases Finset.mem_image.mp hm_f' with ⟨u, _, hu_eq⟩
        exact False.elim (Fin.castSucc_ne_last u hu_eq)
      · exact ⟨f, hf_bdry, ha_f, hb_f⟩
    · rintro ⟨f, hf_bdry, ha_f, hb_f⟩
      exact ⟨f.image (fc1iRepVert b),
        (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨ha_f, hb_f, Or.inl rfl⟩⟩,
        Finset.mem_image.mpr ⟨b, hb_f, if_pos rfl⟩⟩

  have hBdryCastIff : ∀ v : Fin K.n,
      (∃ f' : Finset (Fin (K.n + 1)), isBdry' f' ∧ v.castSucc ∈ f') ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) := by
    intro v
    constructor
    · rintro ⟨f', hf'_bdry, hv_f'⟩
      rcases (hBdryIff' f').mp hf'_bdry with ⟨f, hf_bdry, ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩⟩
      · rcases Finset.mem_image.mp hv_f' with ⟨u, hu, hu_eq⟩
        exact ⟨f, hf_bdry, Fin.castSucc_inj.mp hu_eq ▸ hu⟩
      · exact ⟨f, hf_bdry, ((hCastMemRepIff b f v).mp hv_f').1⟩
      · exact ⟨f, hf_bdry, ((hCastMemRepIff a f v).mp hv_f').1⟩
    · rintro ⟨f, hf_bdry, hv_f⟩
      by_cases hab_f : a ∈ f ∧ b ∈ f
      · by_cases hvb : v = b
        · exact ⟨f.image (fc1iRepVert a),
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨hab_f.1, hab_f.2, Or.inr rfl⟩⟩,
            (hCastMemRepIff a f v).mpr ⟨hv_f, hvb ▸ hab.symm⟩⟩
        · exact ⟨f.image (fc1iRepVert b),
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨hab_f.1, hab_f.2, Or.inl rfl⟩⟩,
            (hCastMemRepIff b f v).mpr ⟨hv_f, hvb⟩⟩
      · exact ⟨f.image Fin.castSucc,
          (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inl ⟨hab_f, rfl⟩⟩,
          Finset.mem_image_of_mem Fin.castSucc hv_f⟩

  have hStar : ∀ v' : Fin (K.n + 1),
      (∃ f' : Finset (Fin (K.n + 1)), isBdry' f' ∧ v' ∈ f') →
      star' v' ∩ bdryCarr' =
        {w' : Fin (K.n + 1) → ℝ | ∃ f' : Finset (Fin (K.n + 1)),
          isBdry' f' ∧ v' ∈ f' ∧ w' ∈ zhSimplexCarrier (K.n + 1) f'} := by
    intro v' hv'_bdry
    ext w'
    constructor
    · rintro ⟨⟨τ, hτ, hv'_τ, hw'_τ⟩, hw'_bdry⟩
      have hw'_carr : w' ∈ carr' := ⟨τ, hτ, hw'_τ⟩
      have hz_bdry : π w' ∈ K.bdryCarrier := (hBdryCarr w' hw'_carr).mpr hw'_bdry
      rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_em⟩
      have hτ_bi : τ ∈ fc1tBisectTets [t] a b := by
        simpa only [fc1tBisectTets, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          using hτ_em
      have hz_tet : π w' ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
        hParent t τ hτ_bi ⟨w', hw'_τ, rfl⟩
      have hnot_both := hNoBothAB t τ hτ_em
      have hzero_ab : w' a.castSucc = 0 ∨ w' b.castSucc = 0 := by
        by_cases ha_in : a.castSucc ∈ zhTetFinset τ
        · exact Or.inr (hw'_τ.2.2 b.castSucc (fun hb_in => hnot_both ⟨ha_in, hb_in⟩))
        · exact Or.inl (hw'_τ.2.2 a.castSucc ha_in)
      revert hv'_bdry hv'_τ
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · intro hm_bdry hm_τ
        obtain ⟨f₁, hf₁_bdry, ha_f₁, hb_f₁⟩ := hBdryLastIff.mp hm_bdry
        have hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t := by
          by_contra hnot_sp
          dsimp only [emit] at hτ_em
          rw [if_neg hnot_sp, List.mem_singleton] at hτ_em
          subst hτ_em
          rw [hMapTetSet] at hm_τ
          rcases Finset.mem_image.mp hm_τ with ⟨u, _, hu_eq⟩
          exact Fin.castSucc_ne_last u hu_eq
        have ha_bdry_v : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f := ⟨f₁, hf₁_bdry, ha_f₁⟩
        have hz_star_a : π w' ∈ K.closedStar a ∩ K.bdryCarrier :=
          ⟨⟨t, ht, hab_t.1, hz_tet⟩, hz_bdry⟩
        rw [((hFC1.2.2.2.2.2.2 a).2 ha_bdry_v).2.2] at hz_star_a
        rcases hz_star_a with ⟨f_a, hfa_bdry, _, hz_fa⟩
        let supp_z : Finset (Fin K.n) :=
          (zhTetFinset t).filter (fun u => @decide (π w' u ≠ 0) (Classical.propDecidable _))
        let s : Finset (Fin K.n) := insert a (insert b supp_z)
        have hs_sub : s ⊆ zhTetFinset t :=
          Finset.insert_subset_iff.mpr ⟨hab_t.1,
            Finset.insert_subset_iff.mpr ⟨hab_t.2, Finset.filter_subset _ _⟩⟩
        have hs_ne : s.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
        have hs_bdry : ∀ u ∈ s, ∃ g : Finset (Fin K.n), K.isBdryFace g ∧ u ∈ g := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨f₁, hf₁_bdry, ha_f₁⟩
          · rcases Finset.mem_insert.mp hu' with rfl | hu_supp
            · exact ⟨f₁, hf₁_bdry, hb_f₁⟩
            · have hzu_ne : π w' u ≠ 0 := by
                have hmem := (Finset.mem_filter.mp hu_supp).2
                exact @of_decide_eq_true _ (Classical.propDecidable _) hmem
              have hu_fa : u ∈ f_a := by
                by_contra hu_not
                exact hzu_ne (hz_fa.2.2 u hu_not)
              exact ⟨f_a, hfa_bdry, hu_fa⟩
        obtain ⟨_, f, hf_bdry, hs_f⟩ := hFull K hFC1 t ht s hs_sub hs_ne hs_bdry
        have ha_f : a ∈ f := hs_f (Finset.mem_insert_self a _)
        have hb_f : b ∈ f := hs_f (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        have hz_out_f : ∀ i : Fin K.n, i ∉ f → π w' i = 0 := by
          intro i hi_not_f
          by_cases hi_t : i ∈ zhTetFinset t
          · by_contra hzi_ne
            have hi_supp : i ∈ supp_z := Finset.mem_filter.mpr ⟨hi_t,
              @decide_eq_true _ (Classical.propDecidable _) hzi_ne⟩
            exact hi_not_f (hs_f (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem hi_supp)))
          · exact hz_tet.2.2 i hi_t
        rcases hzero_ab with hwa0 | hwb0
        · exact ⟨f.image (fc1iRepVert a),
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨ha_f, hb_f, Or.inr rfl⟩⟩,
            Finset.mem_image.mpr ⟨a, ha_f, if_pos rfl⟩,
            hMemSplitSimplex f a w' ha_f hb_f ha_f hw'_τ.1 hw'_τ.2.1 hz_out_f hwa0⟩
        · exact ⟨f.image (fc1iRepVert b),
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨ha_f, hb_f, Or.inl rfl⟩⟩,
            Finset.mem_image.mpr ⟨b, hb_f, if_pos rfl⟩,
            hMemSplitSimplex f b w' ha_f hb_f hb_f hw'_τ.1 hw'_τ.2.1 hz_out_f hwb0⟩
      · intro hv_bdry' hv_τ
        have hv_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
          (hBdryCastIff v).mp hv_bdry'
        have hv_t : v ∈ zhTetFinset t := hCastInEmit t τ hτ_em v hv_τ
        have hz_star_v : π w' ∈ K.closedStar v ∩ K.bdryCarrier :=
          ⟨⟨t, ht, hv_t, hz_tet⟩, hz_bdry⟩
        rw [((hFC1.2.2.2.2.2.2 v).2 hv_bdry).2.2] at hz_star_v
        rcases hz_star_v with ⟨f, hf_bdry, hv_f, hz_f⟩
        by_cases hab_f : a ∈ f ∧ b ∈ f
        · by_cases hva : v = a
          · have hwb0 : w' b.castSucc = 0 :=
              hw'_τ.2.2 b.castSucc (fun hb_τ => hnot_both ⟨hva ▸ hv_τ, hb_τ⟩)
            exact ⟨f.image (fc1iRepVert b),
              (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨hab_f.1, hab_f.2, Or.inl rfl⟩⟩,
              (hCastMemRepIff b f v).mpr ⟨hv_f, hva ▸ hab⟩,
              hMemSplitSimplex f b w' hab_f.1 hab_f.2 hab_f.2 hw'_τ.1 hw'_τ.2.1 hz_f.2.2 hwb0⟩
          · by_cases hvb : v = b
            · have hwa0 : w' a.castSucc = 0 :=
                hw'_τ.2.2 a.castSucc (fun ha_τ => hnot_both ⟨ha_τ, hvb ▸ hv_τ⟩)
              exact ⟨f.image (fc1iRepVert a),
                (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨hab_f.1, hab_f.2, Or.inr rfl⟩⟩,
                (hCastMemRepIff a f v).mpr ⟨hv_f, hvb ▸ hab.symm⟩,
                hMemSplitSimplex f a w' hab_f.1 hab_f.2 hab_f.1 hw'_τ.1 hw'_τ.2.1 hz_f.2.2 hwa0⟩
            · rcases hzero_ab with hwa0 | hwb0
              · exact ⟨f.image (fc1iRepVert a),
                  (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨hab_f.1, hab_f.2, Or.inr rfl⟩⟩,
                  (hCastMemRepIff a f v).mpr ⟨hv_f, hva⟩,
                  hMemSplitSimplex f a w' hab_f.1 hab_f.2 hab_f.1 hw'_τ.1 hw'_τ.2.1 hz_f.2.2 hwa0⟩
              · exact ⟨f.image (fc1iRepVert b),
                  (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inr ⟨hab_f.1, hab_f.2, Or.inl rfl⟩⟩,
                  (hCastMemRepIff b f v).mpr ⟨hv_f, hvb⟩,
                  hMemSplitSimplex f b w' hab_f.1 hab_f.2 hab_f.2 hw'_τ.1 hw'_τ.2.1 hz_f.2.2 hwb0⟩
        · have hwm0 : w' m = 0 := by
            by_cases ha_f : a ∈ f
            · have hb_not_f : b ∉ f := fun hb_f => hab_f ⟨ha_f, hb_f⟩
              have hzb0 : w' b.castSucc +
                  w' m * (if b = a then 1 - lam else if b = b then lam else 0) = 0 :=
                hz_f.2.2 b hb_not_f
              rw [if_neg hab.symm, if_pos rfl] at hzb0
              nlinarith [hw'_τ.1 b.castSucc, hw'_τ.1 m, hlam0]
            · have hza0 : w' a.castSucc +
                  w' m * (if a = a then 1 - lam else if a = b then lam else 0) = 0 :=
                hz_f.2.2 a ha_f
              rw [if_pos rfl] at hza0
              nlinarith [hw'_τ.1 a.castSucc, hw'_τ.1 m, hlam1]
          refine ⟨f.image Fin.castSucc,
            (hBdryIff' _).mpr ⟨f, hf_bdry, Or.inl ⟨hab_f, rfl⟩⟩,
            Finset.mem_image_of_mem Fin.castSucc hv_f, hw'_τ.1, hw'_τ.2.1, ?_⟩
          intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro _; exact hwm0
          · intro hi_not
            have hi_not_f : i ∉ f := fun hi_f => hi_not (Finset.mem_image_of_mem _ hi_f)
            have hzi0 : w' i.castSucc + w' m * c_fn i = 0 := hz_f.2.2 i hi_not_f
            rw [hwm0, zero_mul, add_zero] at hzi0
            exact hzi0
    · rintro ⟨f', hf'_bdry, hv'_f', hw'_f'⟩
      have hpos : 0 < (tets'.filter (fun τ => decide (f' ⊆ zhTetFinset τ))).length := by
        rw [hf'_bdry.2]; omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨τ, hτ_f⟩
      rcases List.mem_filter.mp hτ_f with ⟨hτ, hf'_sub_b⟩
      have hf'_sub : f' ⊆ zhTetFinset τ := of_decide_eq_true hf'_sub_b
      refine ⟨⟨τ, hτ, hf'_sub hv'_f', hw'_f'.1, hw'_f'.2.1, ?_⟩, ⟨f', hf'_bdry, hw'_f'⟩⟩
      intro j hj_not
      exact hw'_f'.2.2 j (fun hj_f' => hj_not (hf'_sub hj_f'))

  
  let lkK : Fin K.n → List (Finset (Fin K.n)) :=
    fun v => (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v})
  let lkK' : Fin (K.n + 1) → List (Finset (Fin (K.n + 1))) :=
    fun v' => (tets'.filter (fun τ => decide (v' ∈ zhTetFinset τ))).map
      (fun τ => zhTetFinset τ \ {v'})

  have hLkBdryEdges : ∀ (v' : Fin (K.n + 1)) (e' : Finset (Fin (K.n + 1))),
      e' ∈ surf2BdryEdges (K.n + 1) (lkK' v') ↔
        (e'.card = 2 ∧ v' ∉ e' ∧ isBdry' (insert v' e')) := by
    intro v' e'
    have hFilterLen : v' ∉ e' →
        ((lkK' v').filter (fun f => decide (e' ⊆ f))).length =
          (tets'.filter (fun τ => decide (insert v' e' ⊆ zhTetFinset τ))).length := by
      intro hv'_not
      dsimp only [lkK']
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr (fun τ _ => ?_)
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he_sub, hv_in⟩
        exact Finset.insert_subset_iff.mpr ⟨hv_in, he_sub.trans Finset.sdiff_subset⟩
      · intro h_rhs
        exact ⟨fun u hu => Finset.mem_sdiff.mpr ⟨h_rhs (Finset.mem_insert_of_mem hu),
            Finset.notMem_singleton.mpr (fun huv => hv'_not (huv ▸ hu))⟩,
          h_rhs (Finset.mem_insert_self v' e')⟩
    constructor
    · intro he'_bdry
      rcases Finset.mem_filter.mp he'_bdry with ⟨he'_edge, he'_len⟩
      rcases (Finset.mem_filter.mp he'_edge).2 with ⟨he'_card, f₀, hf₀_lk, he'_sub⟩
      rcases List.mem_map.mp hf₀_lk with ⟨τ₀, _, rfl⟩
      have hv'_not : v' ∉ e' := by
        intro hv'_in
        have := he'_sub hv'_in
        simp at this
      rw [hFilterLen hv'_not] at he'_len
      refine ⟨he'_card, hv'_not, ?_, he'_len⟩
      rw [Finset.card_insert_of_notMem hv'_not, he'_card]
    · rintro ⟨he'_card, hv'_not, _, hins_len⟩
      have hlen1 : ((lkK' v').filter (fun f => decide (e' ⊆ f))).length = 1 := by
        rw [hFilterLen hv'_not]; exact hins_len
      have hpos : 0 < ((lkK' v').filter (fun f => decide (e' ⊆ f))).length := by omega
      rcases List.length_pos_iff_exists_mem.mp hpos with ⟨f₀, hf₀_f⟩
      rcases List.mem_filter.mp hf₀_f with ⟨hf₀_lk, he'_sub_b⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ e', he'_card, f₀, hf₀_lk, of_decide_eq_true he'_sub_b⟩, hlen1⟩

  
  let C₀ : List (Finset (Fin K.n)) :=
    (K.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {a, b})
  let C_ab : List (Finset (Fin (K.n + 1))) := C₀.map (fun s => s.image Fin.castSucc)

  have hLkMidList : lkK' m =
      C_ab.flatMap (fun s => [insert a.castSucc s, insert b.castSucc s]) := by
    dsimp only [lkK', tets', C_ab, C₀]
    have hGen : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ((L.flatMap emit).filter (fun τ => decide (m ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {m}) =
        (((L.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a, b})).map (fun s => s.image Fin.castSucc)).flatMap
          (fun s => [insert a.castSucc s, insert b.castSucc s]) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.filter_append, List.map_append]
        rw [ih]
        dsimp only [emit]
        split_ifs with hsp
        · have hm_b : m ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
            rw [hMapTetSet]
            exact Finset.mem_image.mpr ⟨b, hsp.2, if_pos rfl⟩
          have hm_a : m ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
            rw [hMapTetSet]
            exact Finset.mem_image.mpr ⟨a, hsp.1, if_pos rfl⟩
          have hs_b : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) \ {m} =
              insert a.castSucc ((zhTetFinset t \ {a, b}).image Fin.castSucc) := by
            rw [hMapTetSet, hRepImage b (zhTetFinset t) hsp.2]
            have hm_not : m ∉ ((zhTetFinset t).erase b).image Fin.castSucc := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro u _; exact Fin.castSucc_ne_last u
            have her_eq : (zhTetFinset t).erase b = insert a (zhTetFinset t \ {a, b}) := by
              ext u
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff,
                Finset.mem_singleton]
              by_cases hua : u = a
              · subst hua; simp [hab, hsp.1]
              · simp [hua, and_comm]
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hm_not, her_eq,
                Finset.image_insert]
          have hs_a : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) \ {m} =
              insert b.castSucc ((zhTetFinset t \ {a, b}).image Fin.castSucc) := by
            rw [hMapTetSet, hRepImage a (zhTetFinset t) hsp.1]
            have hm_not : m ∉ ((zhTetFinset t).erase a).image Fin.castSucc := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro u _; exact Fin.castSucc_ne_last u
            have her_eq : (zhTetFinset t).erase a = insert b (zhTetFinset t \ {a, b}) := by
              ext u
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff,
                Finset.mem_singleton]
              by_cases hub : u = b
              · subst hub; simp [hab.symm, hsp.2]
              · simp [hub, and_comm]
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hm_not, her_eq,
                Finset.image_insert]
          simp [hsp, hm_b, hm_a, hs_b, hs_a]
        · have hm_not : m ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
            rw [hMapTetSet]
            simp only [Finset.mem_image, not_exists, not_and]
            intro u _; exact Fin.castSucc_ne_last u
          simp [hsp, hm_not]
    exact hGen K.tets

  have hC0EqLkB : ((lkK a).filter (fun f => decide (b ∈ f))).map (fun f => f \ {b}) = C₀ := by
    dsimp only [lkK, C₀]
    have hGen : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (((L.filter (fun t => decide (a ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a})).filter (fun f => decide (b ∈ f))).map
          (fun f => f \ {b}) =
        (L.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a, b}) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        by_cases ha_in : a ∈ zhTetFinset t
        · by_cases hb_in : b ∈ zhTetFinset t
          · have hb_sdiff : b ∈ zhTetFinset t \ {a} :=
              Finset.mem_sdiff.mpr ⟨hb_in, Finset.notMem_singleton.mpr hab.symm⟩
            have hsdiff_eq : (zhTetFinset t \ {a}) \ {b} = zhTetFinset t \ {a, b} := by
              ext u; simp [and_assoc]
            simp [ha_in, hb_in, hb_sdiff, hsdiff_eq, ih]
          · have hb_not_sdiff : b ∉ zhTetFinset t \ {a} :=
              fun h => hb_in (Finset.sdiff_subset h)
            simp [ha_in, hb_in, hb_not_sdiff, ih]
        · simp [ha_in, ih]
    exact hGen K.tets

  have hLkA_list : lkK' a.castSucc = (lkK a).map (fun f => f.image (fc1iRepVert b)) := by
    dsimp only [lkK', lkK, tets']
    have hGen : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ((L.flatMap emit).filter (fun τ => decide (a.castSucc ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {a.castSucc}) =
        ((L.filter (fun t => decide (a ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {a})).map (fun f => f.image (fc1iRepVert b)) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.filter_append, List.map_append]
        rw [ih]
        dsimp only [emit]
        split_ifs with hsp
        · have ha_1 : a.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
            rw [hMapTetSet]
            exact (hCastMemRepIff b (zhTetFinset t) a).mpr ⟨hsp.1, hab⟩
          have ha_2 : a.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
            rw [hMapTetSet]
            exact hTargetCastNotMem a (zhTetFinset t)
          have hs_eq : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) \ {a.castSucc} =
              (zhTetFinset t \ {a}).image (fc1iRepVert b) := by
            rw [hMapTetSet]
            have ha_rep : ({a.castSucc} : Finset _) = ({a} : Finset _).image (fc1iRepVert b) := by
              rw [Finset.image_singleton, fc1iRepVert, if_neg hab]
            rw [ha_rep, ← Finset.image_sdiff _ _ (hRepInj b)]
          simp [hsp.1, ha_1, ha_2, hs_eq]
        · by_cases ha_in : a ∈ zhTetFinset t
          · have hb_not : b ∉ zhTetFinset t := fun hb_in => hsp ⟨ha_in, hb_in⟩
            have ha_c : a.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hMapTetSet]
              exact Finset.mem_image_of_mem Fin.castSucc ha_in
            have hs_eq : zhTetFinset (fc1iMapTet4 Fin.castSucc t) \ {a.castSucc} =
                (zhTetFinset t \ {a}).image (fc1iRepVert b) := by
              rw [hMapTetSet, ← Finset.image_singleton Fin.castSucc a,
                  ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n),
                  hRepNotMem b (zhTetFinset t \ {a})
                    (fun hb_s => hb_not (Finset.sdiff_subset hb_s))]
            simp [ha_in, ha_c, hs_eq]
          · have ha_not_c : a.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hMapTetSet]
              simp [Fin.castSucc_inj, ha_in]
            simp [ha_in, ha_not_c]
    exact hGen K.tets

  have hLkB_list : lkK' b.castSucc = (lkK b).map (fun f => f.image (fc1iRepVert a)) := by
    dsimp only [lkK', lkK, tets']
    have hGen : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ((L.flatMap emit).filter (fun τ => decide (b.castSucc ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {b.castSucc}) =
        ((L.filter (fun t => decide (b ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {b})).map (fun f => f.image (fc1iRepVert a)) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.filter_append, List.map_append]
        rw [ih]
        dsimp only [emit]
        split_ifs with hsp
        · have hb_1 : b.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
            rw [hMapTetSet]
            exact hTargetCastNotMem b (zhTetFinset t)
          have hb_2 : b.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
            rw [hMapTetSet]
            exact (hCastMemRepIff a (zhTetFinset t) b).mpr ⟨hsp.2, hab.symm⟩
          have hs_eq : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) \ {b.castSucc} =
              (zhTetFinset t \ {b}).image (fc1iRepVert a) := by
            rw [hMapTetSet]
            have hb_rep : ({b.castSucc} : Finset _) = ({b} : Finset _).image (fc1iRepVert a) := by
              rw [Finset.image_singleton, fc1iRepVert, if_neg hab.symm]
            rw [hb_rep, ← Finset.image_sdiff _ _ (hRepInj a)]
          simp [hsp.2, hb_1, hb_2, hs_eq]
        · by_cases hb_in : b ∈ zhTetFinset t
          · have ha_not : a ∉ zhTetFinset t := fun ha_in => hsp ⟨ha_in, hb_in⟩
            have hb_c : b.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hMapTetSet]
              exact Finset.mem_image_of_mem Fin.castSucc hb_in
            have hs_eq : zhTetFinset (fc1iMapTet4 Fin.castSucc t) \ {b.castSucc} =
                (zhTetFinset t \ {b}).image (fc1iRepVert a) := by
              rw [hMapTetSet, ← Finset.image_singleton Fin.castSucc b,
                  ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n),
                  hRepNotMem a (zhTetFinset t \ {b})
                    (fun ha_s => ha_not (Finset.sdiff_subset ha_s))]
            simp [hb_in, hb_c, hs_eq]
          · have hb_not_c : b.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hMapTetSet]
              simp [Fin.castSucc_inj, hb_in]
            simp [hb_in, hb_not_c]
    exact hGen K.tets

  have hLkOther_list : ∀ v : Fin K.n, v ≠ a → v ≠ b →
      lkK' v.castSucc = (lkK v).flatMap (fun f =>
        if a ∈ f ∧ b ∈ f then
          [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
        else
          [f.image Fin.castSucc]) := by
    intro v hva hvb
    dsimp only [lkK', lkK, tets']
    have hGen : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        ((L.flatMap emit).filter (fun τ => decide (v.castSucc ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {v.castSucc}) =
        ((L.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})).flatMap (fun f =>
            if a ∈ f ∧ b ∈ f then
              [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
            else
              [f.image Fin.castSucc]) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.filter_append, List.map_append]
        rw [ih]
        dsimp only [emit]
        split_ifs with hsp
        · by_cases hv_in : v ∈ zhTetFinset t
          · have hv_1 : v.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := by
              rw [hMapTetSet]
              exact (hCastMemRepIff b (zhTetFinset t) v).mpr ⟨hv_in, hvb⟩
            have hv_2 : v.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := by
              rw [hMapTetSet]
              exact (hCastMemRepIff a (zhTetFinset t) v).mpr ⟨hv_in, hva⟩
            have hab_sd : a ∈ zhTetFinset t \ {v} ∧ b ∈ zhTetFinset t \ {v} :=
              ⟨Finset.mem_sdiff.mpr ⟨hsp.1, Finset.notMem_singleton.mpr hva.symm⟩,
               Finset.mem_sdiff.mpr ⟨hsp.2, Finset.notMem_singleton.mpr hvb.symm⟩⟩
            have hs_1 : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) \ {v.castSucc} =
                (zhTetFinset t \ {v}).image (fc1iRepVert b) := by
              rw [hMapTetSet]
              have hv_rep : ({v.castSucc} : Finset _) = ({v} : Finset _).image (fc1iRepVert b) := by
                rw [Finset.image_singleton, fc1iRepVert, if_neg hvb]
              rw [hv_rep, ← Finset.image_sdiff _ _ (hRepInj b)]
            have hs_2 : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) \ {v.castSucc} =
                (zhTetFinset t \ {v}).image (fc1iRepVert a) := by
              rw [hMapTetSet]
              have hv_rep : ({v.castSucc} : Finset _) = ({v} : Finset _).image (fc1iRepVert a) := by
                rw [Finset.image_singleton, fc1iRepVert, if_neg hva]
              rw [hv_rep, ← Finset.image_sdiff _ _ (hRepInj a)]
            simp [hv_in, hv_1, hv_2, hab_sd, hs_1, hs_2]
          · have hv_not_1 : v.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) :=
              fun h => hv_in ((hCastMemRepIff b (zhTetFinset t) v).mp (hMapTetSet _ _ ▸ h)).1
            have hv_not_2 : v.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) :=
              fun h => hv_in ((hCastMemRepIff a (zhTetFinset t) v).mp (hMapTetSet _ _ ▸ h)).1
            simp [hv_in, hv_not_1, hv_not_2]
        · by_cases hv_in : v ∈ zhTetFinset t
          · have hv_c : v.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hMapTetSet]
              exact Finset.mem_image_of_mem Fin.castSucc hv_in
            have hnot_sd : ¬ (a ∈ zhTetFinset t \ {v} ∧ b ∈ zhTetFinset t \ {v}) :=
              fun ⟨ha_s, hb_s⟩ => hsp ⟨Finset.sdiff_subset ha_s, Finset.sdiff_subset hb_s⟩
            have hs_c : zhTetFinset (fc1iMapTet4 Fin.castSucc t) \ {v.castSucc} =
                (zhTetFinset t \ {v}).image Fin.castSucc := by
              rw [hMapTetSet, ← Finset.image_singleton Fin.castSucc v,
                  ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
            simp only [List.filter_cons, List.filter_nil, hv_c, hv_in, decide_true, ↓reduceIte,
              List.map_cons, List.map_nil, List.flatMap_cons, if_neg hnot_sd, hs_c,
              List.cons_append, List.nil_append]
          · have hv_not_c : v.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hMapTetSet]
              simp [Fin.castSucc_inj, hv_in]
            simp [hv_in, hv_not_c]
    exact hGen K.tets

  
  have hC7 : ∀ v' : Fin (K.n + 1),
      let lkTris := lkK' v'
      ((∀ f' : Finset (Fin (K.n + 1)), isBdry' f' → v' ∉ f') →
        IsClosedCombSurf2 (K.n + 1) lkTris ∧
        IsSimpleGraphConn (surf2Verts (K.n + 1) lkTris) lkTris ∧
        ((surf2Verts (K.n + 1) lkTris).card : ℤ) -
          ((surf2Edges (K.n + 1) lkTris).card : ℤ) + (lkTris.length : ℤ) = 2) ∧
      ((∃ f' : Finset (Fin (K.n + 1)), isBdry' f' ∧ v' ∈ f') →
        IsCombDisk2 (K.n + 1) lkTris ∧
        (∀ e' : Finset (Fin (K.n + 1)),
          e' ∈ surf2BdryEdges (K.n + 1) lkTris ↔
            (e'.card = 2 ∧ v' ∉ e' ∧ isBdry' (insert v' e'))) ∧
        star' v' ∩ bdryCarr' =
          {w' : Fin (K.n + 1) → ℝ | ∃ f' : Finset (Fin (K.n + 1)),
            isBdry' f' ∧ v' ∈ f' ∧ w' ∈ zhSimplexCarrier (K.n + 1) f'}) := by
    intro v'
    refine Fin.lastCases ?_ (fun v => ?_) v'
    · 
      have hp_ne : a.castSucc ≠ b.castSucc := Fin.castSucc_inj.not.mpr hab
      have hCab_ne : C_ab ≠ [] := by
        rcases hEdge with ⟨t₀, ht₀, ha₀, hb₀⟩
        intro hnil
        have hmem : (zhTetFinset t₀ \ {a, b}).image Fin.castSucc ∈ C_ab :=
          List.mem_map_of_mem (List.mem_map_of_mem
            (List.mem_filter.mpr ⟨ht₀, decide_eq_true ⟨ha₀, hb₀⟩⟩))
        rw [hnil] at hmem
        exact List.not_mem_nil hmem
      have hC0_nd : C₀.Nodup := by
        dsimp only [C₀]
        refine (List.nodup_map_iff_inj_on (hK_nodup.filter _)).mpr ?_
        intro t₁ ht₁_f t₂ ht₂_f hs_eq
        rcases List.mem_filter.mp ht₁_f with ⟨ht₁, hab₁_b⟩
        rcases List.mem_filter.mp ht₂_f with ⟨ht₂, hab₂_b⟩
        have hab₁ : a ∈ zhTetFinset t₁ ∧ b ∈ zhTetFinset t₁ := of_decide_eq_true hab₁_b
        have hab₂ : a ∈ zhTetFinset t₂ ∧ b ∈ zhTetFinset t₂ := of_decide_eq_true hab₂_b
        have hrec : ∀ t, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t →
            insert a (insert b (zhTetFinset t \ {a, b})) = zhTetFinset t := by
          intro t h
          ext u
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          by_cases hua : u = a
          · subst hua; simp [h.1]
          · by_cases hub : u = b
            · subst hub; simp [h.2]
            · simp [hua, hub]
        exact hK_set_inj t₁ ht₁ t₂ ht₂
          ((hrec t₁ hab₁).symm.trans ((congrArg (fun s => insert a (insert b s)) hs_eq).trans
            (hrec t₂ hab₂)))
      have hCab_nd : C_ab.Nodup :=
        hC0_nd.map (Finset.image_injective (Fin.castSucc_injective K.n))
      have hCab_cards : ∀ s ∈ C_ab, s.card = 2 ∧ a.castSucc ∉ s ∧ b.castSucc ∉ s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
        rcases List.mem_map.mp hs₀ with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hab_b⟩
        rcases of_decide_eq_true hab_b with ⟨ha_t, hb_t⟩
        have hs0_eq : zhTetFinset t \ {a, b} = ((zhTetFinset t).erase a).erase b := by
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
            Finset.mem_erase]
          tauto
        have hs0_card : (zhTetFinset t \ {a, b}).card = 2 := by
          rw [hs0_eq,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb_t⟩),
              Finset.card_erase_of_mem ha_t, hFC1.2.2.1 t ht]
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs0_card]
        · simp [Fin.castSucc_inj]
        · simp [Fin.castSucc_inj]
      have hb_in_lkA : b ∈ surf2Verts K.n (lkK a) := by
        rcases hEdge with ⟨t₀, ht₀, ha₀, hb₀⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, zhTetFinset t₀ \ {a},
          List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀, decide_eq_true ha₀⟩),
          Finset.mem_sdiff.mpr ⟨hb₀, Finset.notMem_singleton.mpr hab.symm⟩⟩
      let V₀ : Finset (Fin K.n) := Finset.univ.filter (fun u => ∃ s₀ ∈ C₀, u ∈ s₀)
      let V_C : Finset (Fin (K.n + 1)) := Finset.univ.filter (fun u' => ∃ s ∈ C_ab, u' ∈ s)
      have hVC_eq : V_C = V₀.image Fin.castSucc := by
        ext u'
        refine Fin.lastCases ?_ (fun u => ?_) u'
        · constructor
          · intro hmem
            rcases (Finset.mem_filter.mp hmem).2 with ⟨s, hs, hlast⟩
            rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hlast with ⟨x, _, hx⟩
            exact False.elim (Fin.castSucc_ne_last x hx)
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
            exact False.elim (Fin.castSucc_ne_last x hx)
        · simp [V_C, V₀, C_ab, Fin.castSucc_inj]
      have hDegEq : ∀ u : Fin K.n,
          (C_ab.filter (fun s => decide (u.castSucc ∈ s))).length =
            (C₀.filter (fun s₀ => decide (u ∈ s₀))).length := by
        intro u
        dsimp only [C_ab]
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr (fun s₀ _ => ?_)
        simp [Fin.castSucc_inj]
      have hConnPush : IsSimpleGraphConn V₀ C₀ → IsSimpleGraphConn V_C C_ab := by
        rintro ⟨hV0_ne, hWalk⟩
        refine ⟨hVC_eq ▸ hV0_ne.image Fin.castSucc, ?_⟩
        intro x' hx' y' hy'
        rw [hVC_eq] at hx' hy'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        have hrel := hWalk x hx y hy
        refine Relation.ReflTransGen.head_induction_on hrel .refl ?_
        rintro p q ⟨s₀, hs₀, hp, hq⟩ _ ih
        exact Relation.ReflTransGen.head
          ⟨s₀.image Fin.castSucc, List.mem_map_of_mem hs₀,
            Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩ ih
      refine ⟨?_, ?_⟩
      · intro hm_int
        have hNoAB : ¬ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f :=
          fun h => (hm_int _ (hBdryLastIff.mpr h).choose_spec.1) (hBdryLastIff.mpr h).choose_spec.2
        have hC0_cyc : IsSimpleGraphConn V₀ C₀ ∧
            ∀ u ∈ V₀, (C₀.filter (fun s₀ => decide (u ∈ s₀))).length = 2 := by
          by_cases ha_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f
          · obtain ⟨hdisk_a, h7b2_a, _⟩ := (hFC1.2.2.2.2.2.2 a).2 ha_bdry
            have hb_not_bdry_edge : ¬ ∃ e ∈ surf2BdryEdges K.n (lkK a), b ∈ e := by
              rintro ⟨e, he_bdry, hb_e⟩
              obtain ⟨_, _, hf_ins⟩ := (h7b2_a e).mp he_bdry
              exact hNoAB ⟨insert a e, hf_ins, Finset.mem_insert_self a e,
                Finset.mem_insert_of_mem hb_e⟩
            have h5 := hdisk_a.2.2.2.2.1 b hb_in_lkA
            dsimp only at h5
            rw [hC0EqLkB] at h5
            exact ⟨h5.1, h5.2.2 hb_not_bdry_edge⟩
          · have ha_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → a ∉ f :=
              fun f hf ha => ha_bdry ⟨f, hf, ha⟩
            have hsphere_a := ((hFC1.2.2.2.2.2.2 a).1 ha_int).1
            have h5 := hsphere_a.2.2.2.2 b hb_in_lkA
            dsimp only at h5
            rw [hC0EqLkB] at h5
            exact h5
        have hDeg2 : ∀ u' ∈ V_C, (C_ab.filter (fun s => decide (u' ∈ s))).length = 2 := by
          intro u' hu'
          rw [hVC_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegEq u]
          exact hC0_cyc.2 u hu
        rw [hLkMidList]
        exact hH1.2 (K.n + 1) a.castSucc b.castSucc C_ab hp_ne hCab_ne hCab_nd
          hCab_cards (hConnPush hC0_cyc.1) hDeg2
      · intro hm_bdry
        obtain ⟨f₀, hf₀_bdry, ha_f₀, hb_f₀⟩ := hBdryLastIff.mp hm_bdry
        have ha_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f := ⟨f₀, hf₀_bdry, ha_f₀⟩
        obtain ⟨hdisk_a, h7b2_a, _⟩ := (hFC1.2.2.2.2.2.2 a).2 ha_bdry
        have hb_in_bdry_edge : ∃ e ∈ surf2BdryEdges K.n (lkK a), b ∈ e := by
          let e₀ := f₀.erase a
          have he₀_card : e₀.card = 2 := by
            rw [Finset.card_erase_of_mem ha_f₀, hf₀_bdry.1]
          have ha_not_e₀ : a ∉ e₀ := Finset.notMem_erase a f₀
          have hins_e₀ : insert a e₀ = f₀ := Finset.insert_erase ha_f₀
          exact ⟨e₀, (h7b2_a e₀).mpr ⟨he₀_card, ha_not_e₀, hins_e₀ ▸ hf₀_bdry⟩,
            Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩⟩
        have h5 := hdisk_a.2.2.2.2.1 b hb_in_lkA
        dsimp only at h5
        rw [hC0EqLkB] at h5
        obtain ⟨hdeg1_cnt, hdeg12⟩ := h5.2.1 hb_in_bdry_edge
        have hDeg1Card : (V_C.filter (fun u' =>
            (C_ab.filter (fun s => decide (u' ∈ s))).length = 1)).card = 2 := by
          have hFilterImg : V_C.filter (fun u' =>
              (C_ab.filter (fun s => decide (u' ∈ s))).length = 1) =
              (V₀.filter (fun u =>
                (C₀.filter (fun s₀ => decide (u ∈ s₀))).length = 1)).image Fin.castSucc := by
            ext u'
            rw [hVC_eq]
            refine Fin.lastCases ?_ (fun u => ?_) u'
            · constructor
              · intro hmem
                rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨x, _, hx⟩
                exact False.elim (Fin.castSucc_ne_last x hx)
              · intro hmem
                rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
                exact False.elim (Fin.castSucc_ne_last x hx)
            · simp [Fin.castSucc_inj, hDegEq u]
          rw [hFilterImg, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hdeg1_cnt]
        have hDeg12' : ∀ u' ∈ V_C,
            (C_ab.filter (fun s => decide (u' ∈ s))).length = 1 ∨
            (C_ab.filter (fun s => decide (u' ∈ s))).length = 2 := by
          intro u' hu'
          rw [hVC_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegEq u]
          exact hdeg12 u hu
        refine ⟨?_, fun e' => hLkBdryEdges m e', hStar m hm_bdry⟩
        rw [hLkMidList]
        exact hH3.1 (K.n + 1) a.castSucc b.castSucc C_ab hp_ne hCab_ne hCab_nd
          hCab_cards (hConnPush h5.1) hDeg1Card hDeg12'
    · 
      by_cases hva : v = a
      · subst hva
        refine ⟨?_, ?_⟩
        · intro hv_int'
          have hv_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f :=
            fun f hf hv_f => (hv_int' _ ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.1)
              ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.2
          rw [hLkA_list]
          exact (hH1.1 K.n (K.n + 1) (lkK v) (fc1iRepVert b) (hRepInj b)).1
            ((hFC1.2.2.2.2.2.2 v).1 hv_int)
        · intro hv_bdry'
          have hv_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
            (hBdryCastIff v).mp hv_bdry'
          refine ⟨?_, fun e' => hLkBdryEdges v.castSucc e', hStar v.castSucc hv_bdry'⟩
          rw [hLkA_list]
          exact ((hH1.1 K.n (K.n + 1) (lkK v) (fc1iRepVert b) (hRepInj b)).2
            ((hFC1.2.2.2.2.2.2 v).2 hv_bdry).1).1
      · by_cases hvb : v = b
        · subst hvb
          refine ⟨?_, ?_⟩
          · intro hv_int'
            have hv_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f :=
              fun f hf hv_f => (hv_int' _ ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.1)
                ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.2
            rw [hLkB_list]
            exact (hH1.1 K.n (K.n + 1) (lkK v) (fc1iRepVert a) (hRepInj a)).1
              ((hFC1.2.2.2.2.2.2 v).1 hv_int)
          · intro hv_bdry'
            have hv_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
              (hBdryCastIff v).mp hv_bdry'
            refine ⟨?_, fun e' => hLkBdryEdges v.castSucc e', hStar v.castSucc hv_bdry'⟩
            rw [hLkB_list]
            exact ((hH1.1 K.n (K.n + 1) (lkK v) (fc1iRepVert a) (hRepInj a)).2
              ((hFC1.2.2.2.2.2.2 v).2 hv_bdry).1).1
        · 
          let L_ab := (lkK v).filter (fun f => decide ({a, b} ⊆ f))
          by_cases hLab_nil : L_ab = []
          · have hMapEq : (lkK v).flatMap (fun f =>
                if a ∈ f ∧ b ∈ f then
                  [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
                else
                  [f.image Fin.castSucc]) =
                (lkK v).map (fun f => f.image Fin.castSucc) := by
              have hNoAB_f : ∀ f ∈ lkK v, ¬ (a ∈ f ∧ b ∈ f) := by
                intro f hf ⟨ha_f, hb_f⟩
                have hmem : f ∈ L_ab := List.mem_filter.mpr ⟨hf, decide_eq_true
                  (Finset.insert_subset_iff.mpr ⟨ha_f, Finset.singleton_subset_iff.mpr hb_f⟩)⟩
                rw [hLab_nil] at hmem
                exact List.not_mem_nil hmem
              have hGenMap : ∀ L : List (Finset (Fin K.n)),
                  (∀ f ∈ L, ¬ (a ∈ f ∧ b ∈ f)) →
                  L.flatMap (fun f =>
                    if a ∈ f ∧ b ∈ f then
                      [f.image (fc1iRepVert b), f.image (fc1iRepVert a)]
                    else
                      [f.image Fin.castSucc]) =
                  L.map (fun f => f.image Fin.castSucc) := by
                intro L hno
                induction L with
                | nil => simp
                | cons f fs ih =>
                  simp [hno f List.mem_cons_self,
                    ih (fun g hg => hno g (List.mem_cons_of_mem f hg))]
              exact hGenMap (lkK v) hNoAB_f
            refine ⟨?_, ?_⟩
            · intro hv_int'
              have hv_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f :=
                fun f hf hv_f => (hv_int' _ ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.1)
                  ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.2
              rw [hLkOther_list v hva hvb, hMapEq]
              exact (hH1.1 K.n (K.n + 1) (lkK v) Fin.castSucc
                (Fin.castSucc_injective K.n)).1 ((hFC1.2.2.2.2.2.2 v).1 hv_int)
            · intro hv_bdry'
              have hv_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
                (hBdryCastIff v).mp hv_bdry'
              refine ⟨?_, fun e' => hLkBdryEdges v.castSucc e', hStar v.castSucc hv_bdry'⟩
              rw [hLkOther_list v hva hvb, hMapEq]
              exact ((hH1.1 K.n (K.n + 1) (lkK v) Fin.castSucc
                (Fin.castSucc_injective K.n)).2 ((hFC1.2.2.2.2.2.2 v).2 hv_bdry).1).1
          · obtain ⟨f₀, hf₀_Lab⟩ := List.exists_mem_of_ne_nil L_ab hLab_nil
            rcases List.mem_filter.mp hf₀_Lab with ⟨hf₀_lk, hab_f₀_b⟩
            have hab_edge : ({a, b} : Finset (Fin K.n)) ∈ surf2Edges K.n (lkK v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab,
                f₀, hf₀_lk, of_decide_eq_true hab_f₀_b⟩
            refine ⟨?_, ?_⟩
            · intro hv_int'
              have hv_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → v ∉ f :=
                fun f hf hv_f => (hv_int' _ ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.1)
                  ((hBdryCastIff v).mpr ⟨f, hf, hv_f⟩).choose_spec.2
              have hsphere_v := (hFC1.2.2.2.2.2.2 v).1 hv_int
              have hlen2 : L_ab.length = 2 := hsphere_v.1.2.2.2.1 {a, b} hab_edge
              rw [hLkOther_list v hva hvb]
              exact (hH2 K.n (lkK v) a b hab hlen2).1 hsphere_v
            · intro hv_bdry'
              have hv_bdry : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
                (hBdryCastIff v).mp hv_bdry'
              have hdisk_v := ((hFC1.2.2.2.2.2.2 v).2 hv_bdry).1
              refine ⟨?_, fun e' => hLkBdryEdges v.castSucc e', hStar v.castSucc hv_bdry'⟩
              rw [hLkOther_list v hva hvb]
              rcases hdisk_v.2.2.2.1 {a, b} hab_edge with hlen1 | hlen2
              · have hab_bdry_e : ({a, b} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n (lkK v) :=
                  Finset.mem_filter.mpr ⟨hab_edge, hlen1⟩
                exact (hH3.2 K.n (lkK v) a b hab hab_bdry_e hdisk_v).1
              · exact ((hH2 K.n (lkK v) a b hab hlen2).2 hdisk_v).1

  have hFC1' : IsFC1CombMan3 K' := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩
  exact ⟨hFC1', ⟨σ_inv, hCont_σ, hMaps_π, hMaps_σ, hLeftInv, hRightInv⟩, hBdryCarr, hParent⟩


theorem pecs_unconditional_edge_mid_bisect_step : ∀ (K : ZHCombMan3)
      (Q : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
      (a b : Fin K.n),
      IsFC1CombMan3 K →
      (∀ t ∈ Q, t ∈ K.tets) →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      (∀ t ∈ Q, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t)) →
      let K' := fc1iMidBisect K a b
      let Q' := Q.map (pbtcMapTet Fin.castSucc)
      let π_ab := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      IsFC1CombMan3 K' ∧
      Set.InjOn π_ab K'.carrier ∧
      π_ab '' K'.carrier = K.carrier ∧
      π_ab '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ t' ∈ Q', t' ∈ K'.tets) ∧
      π_ab '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} ∧
      (∀ i : Fin K.n, π_ab (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
      π_ab (Pi.single (Fin.last K.n) 1) =
        (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 :=
by
  intro K Q a b hMan hQ_sub hab hEdge hQ_disj K' Q' π_ab
  have hHalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [Set.mem_Ioo]
    norm_num
  let π : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) := fun w i =>
    w i.castSucc + w (Fin.last K.n) *
      (if i = a then 1 - (1 / 2 : ℝ) else if i = b then (1 / 2 : ℝ) else 0)
  have hWeighted :
      IsFC1CombMan3 K' ∧
      (∃ σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ),
        Continuous σ_inv ∧
        Set.MapsTo π K'.carrier K.carrier ∧
        Set.MapsTo σ_inv K.carrier K'.carrier ∧
        (∀ w ∈ K'.carrier, σ_inv (π w) = w) ∧
        (∀ z : Fin K.n → ℝ, π (σ_inv z) = z)) ∧
      (∀ w ∈ K'.carrier, π w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier) ∧
      (∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
         (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        t' ∈ fc1tBisectTets [t] a b →
        π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆
          zhSimplexCarrier K.n (zhTetFinset t)) :=
    (c2is_bdry_fullness_and_weighted_edge_bisect
      fc1imb_surf2_relabel_and_cycle_susp
      fc1imb_surf2_interior_edge_subdiv
      c2is_surf2_path_susp_and_bdry_edge_subdiv).2 K a b (1 / 2) hMan hab hEdge hHalf
  obtain ⟨hMan', ⟨σ_inv, _hCont_σ, hMaps_π, hMaps_σ, hLeftInv, hRightInv⟩, hBdryIff, hSimpSub⟩ :=
    hWeighted

  have hπ_eq : ∀ w : Fin (K.n + 1) → ℝ, π_ab w = π w := by
    intro w
    ext i
    change ((∑ j : Fin K.n, w j.castSucc • (Pi.single j (1 : ℝ) : Fin K.n → ℝ)) +
        w (Fin.last K.n) • ((1 / 2 : ℝ) • (Pi.single a (1 : ℝ) : Fin K.n → ℝ) +
          (1 / 2 : ℝ) • (Pi.single b (1 : ℝ) : Fin K.n → ℝ))) i =
      w i.castSucc + w (Fin.last K.n) *
        (if i = a then 1 - (1 / 2 : ℝ) else if i = b then (1 / 2 : ℝ) else 0)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hSum : (∑ j : Fin K.n, w j.castSucc * (Pi.single j (1 : ℝ) : Fin K.n → ℝ) i) =
        w i.castSucc := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, mul_one]
      · intro j _ hij
        rw [Pi.single_eq_of_ne hij.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hSum]
    by_cases hia : i = a
    · simp only [hia, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hab]
      ring
    · by_cases hib : i = b
      · simp only [hib, hab.symm, ↓reduceIte, Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]
        ring
      · simp only [hia, hib, ↓reduceIte, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
        ring

  have hBdry_sub : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    intro M z ⟨f, hf_bdry, hz_f⟩
    have hpos : 0 < (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; omega
    rcases List.length_pos_iff_exists_mem.mp hpos with ⟨t, ht_filt⟩
    have ht_mem : t ∈ M.tets := (List.mem_filter.mp ht_filt).1
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    exact ⟨t, ht_mem, hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hInjOn : Set.InjOn π_ab K'.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq' : π w₁ = π w₂ := by
      calc π w₁ = π_ab w₁ := (hπ_eq w₁).symm
        _ = π_ab w₂ := hEq
        _ = π w₂ := hπ_eq w₂
    calc w₁ = σ_inv (π w₁) := (hLeftInv w₁ hw₁).symm
      _ = σ_inv (π w₂) := congrArg σ_inv hEq'
      _ = w₂ := hLeftInv w₂ hw₂

  have hCarrEq : π_ab '' K'.carrier = K.carrier := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w', hw', rfl⟩
      exact (hπ_eq w').symm ▸ hMaps_π hw'
    · intro w hw
      exact ⟨σ_inv w, hMaps_σ hw, (hπ_eq (σ_inv w)).trans (hRightInv w)⟩

  have hBdryEq : π_ab '' K'.bdryCarrier = K.bdryCarrier := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w', hw'_b, rfl⟩
      have hw'_c : w' ∈ K'.carrier := hBdry_sub K' hw'_b
      have hπ_b : π w' ∈ K.bdryCarrier := (hBdryIff w' hw'_c).mpr hw'_b
      exact (hπ_eq w').symm ▸ hπ_b
    · intro w hw_b
      have hw_c : w ∈ K.carrier := hBdry_sub K hw_b
      have hw'_c : σ_inv w ∈ K'.carrier := hMaps_σ hw_c
      have hw'_b : σ_inv w ∈ K'.bdryCarrier := by
        apply (hBdryIff (σ_inv w) hw'_c).mp
        rw [hRightInv w]
        exact hw_b
      exact ⟨σ_inv w, hw'_b, (hπ_eq (σ_inv w)).trans (hRightInv w)⟩

  have hQ'_sub : ∀ t' ∈ Q', t' ∈ K'.tets := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht_Q, rfl⟩
    have ht_K : t ∈ K.tets := hQ_sub t ht_Q
    have hnot : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := hQ_disj t ht_Q
    change pbtcMapTet Fin.castSucc t ∈ K.tets.flatMap (fun s =>
      if a ∈ zhTetFinset s ∧ b ∈ zhTetFinset s then
        [fc1iMapTet4 (fc1iRepVert b) s, fc1iMapTet4 (fc1iRepVert a) s]
      else
        [fc1iMapTet4 Fin.castSucc s])
    refine List.mem_flatMap.mpr ⟨t, ht_K, ?_⟩
    simp only [hnot, ↓reduceIte]
    exact List.mem_singleton.mpr rfl

  have hMapTet_finset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (s : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g s) = (zhTetFinset s).image g := by
    intro m₁ m₂ g s
    ext x
    simp [zhTetFinset, fc1iMapTet4]

  have hCastMap_inj :
      Function.Injective (pbtcMapTet (Fin.castSucc : Fin K.n → Fin (K.n + 1))) := by
    rintro ⟨x₁, y₁, z₁, u₁⟩ ⟨x₂, y₂, z₂, u₂⟩ hEq
    dsimp only [pbtcMapTet] at hEq
    simp only [Prod.mk.injEq, Fin.castSucc_inj] at hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    rfl

  have hLast_not_Q' : ∀ q' ∈ Q', Fin.last K.n ∉ zhTetFinset q' := by
    intro q' hq' hmem
    rcases List.mem_map.mp hq' with ⟨q, _, rfl⟩
    have hEq : zhTetFinset (pbtcMapTet (Fin.castSucc : Fin K.n → Fin (K.n + 1)) q) =
        (zhTetFinset q).image Fin.castSucc := hMapTet_finset Fin.castSucc q
    rw [hEq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
    exact Fin.castSucc_ne_last u hu_eq

  have hEextEq :
      π_ab '' {w' : Fin K'.n → ℝ |
          ∃ t' ∈ K'.tets, t' ∉ Q' ∧ w' ∈ zhSimplexCarrier K'.n (zhTetFinset t')} =
        {w : Fin K.n → ℝ |
          ∃ t ∈ K.tets, t ∉ Q ∧ w ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w', ⟨t', ht'_in, ht'_not_Q', hw'_simp⟩, rfl⟩
      let t₁' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) := t'
      have ht'_flat : t₁' ∈ K.tets.flatMap (fun s =>
          if a ∈ zhTetFinset s ∧ b ∈ zhTetFinset s then
            [fc1iMapTet4 (fc1iRepVert b) s, fc1iMapTet4 (fc1iRepVert a) s]
          else
            [fc1iMapTet4 Fin.castSucc s]) := ht'_in
      rcases List.mem_flatMap.mp ht'_flat with ⟨t, ht_in, ht'_emit⟩
      have ht_not_Q : t ∉ Q := by
        intro ht_Q
        have hnot : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := hQ_disj t ht_Q
        simp only [hnot, ↓reduceIte, List.mem_singleton] at ht'_emit
        have ht'_not_Q'1 : t₁' ∉ Q' := ht'_not_Q'
        exact ht'_not_Q'1 (ht'_emit ▸ List.mem_map.mpr ⟨t, ht_Q, rfl⟩)
      have ht'_bis : t₁' ∈ fc1tBisectTets [t] a b := by
        simpa only [fc1tBisectTets, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
          ht'_emit
      have hπ_mem : π w' ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
        hSimpSub t t₁' ht'_bis ⟨w', hw'_simp, rfl⟩
      exact ⟨t, ht_in, ht_not_Q, (hπ_eq w').symm ▸ hπ_mem⟩
    · rintro w ⟨t, ht_in, ht_not_Q, hw_simp⟩
      rcases hw_simp with ⟨hw_nn, hw_sum, hw_supp⟩
      let m : ℝ := min (w a) (w b)
      let w' : Fin (K.n + 1) → ℝ :=
        Fin.lastCases (2 * m) (fun i : Fin K.n =>
          w i - (if i = a then m else if i = b then m else 0))
      have hm_nn : 0 ≤ m := le_min (hw_nn a) (hw_nn b)
      have hm_le_a : m ≤ w a := min_le_left (w a) (w b)
      have hm_le_b : m ≤ w b := min_le_right (w a) (w b)
      have hπ_w' : π_ab w' = w := by
        rw [hπ_eq w']
        ext i
        dsimp only [π, w']
        rw [Fin.lastCases_castSucc, Fin.lastCases_last]
        by_cases hia : i = a
        · simp only [hia, ↓reduceIte]
          ring
        · by_cases hib : i = b
          · simp only [hib, hab.symm, ↓reduceIte]
            ring
          · simp only [hia, hib, ↓reduceIte]
            ring
      have hw'_nn : ∀ k : Fin (K.n + 1), 0 ≤ w' k := by
        intro k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · dsimp only [w']
          rw [Fin.lastCases_last]
          linarith
        · dsimp only [w']
          rw [Fin.lastCases_castSucc]
          by_cases hia : i = a
          · simp only [hia, ↓reduceIte]
            linarith
          · by_cases hib : i = b
            · simp only [hib, hab.symm, ↓reduceIte]
              linarith
            · simp only [hia, hib, ↓reduceIte, sub_zero]
              exact hw_nn i
      have hw'_sum : ∑ k : Fin (K.n + 1), w' k = 1 := by
        rw [Fin.sum_univ_castSucc]
        dsimp only [w']
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have hSplit_ite : ∀ i : Fin K.n,
            w i - (if i = a then m else if i = b then m else 0) =
              w i - (if i = a then m else 0) - (if i = b then m else 0) := by
          intro i
          by_cases hia : i = a
          · simp only [hia, hab, ↓reduceIte]
            ring
          · by_cases hib : i = b
            · simp only [hib, hab.symm, ↓reduceIte]
              ring
            · simp only [hia, hib, ↓reduceIte]
              ring
        simp only [hSplit_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hw_sum]
        ring
      by_cases hSplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · rcases le_total (w b) (w a) with hba | hab_w
        · have hm_eq : m = w b := min_eq_right hba
          let t' := fc1iMapTet4 (fc1iRepVert b) t
          have ht'_in : t' ∈ K'.tets := by
            change t' ∈ K.tets.flatMap _
            refine List.mem_flatMap.mpr ⟨t, ht_in, ?_⟩
            simp [hSplit, t']
          have hLast_in : Fin.last K.n ∈ zhTetFinset t' := by
            rw [hMapTet_finset]
            refine Finset.mem_image.mpr ⟨b, hSplit.2, ?_⟩
            simp [fc1iRepVert]
          have ht'_not_Q' : t' ∉ Q' := fun hq' => hLast_not_Q' t' hq' hLast_in
          have hw'_supp : ∀ k : Fin (K.n + 1), k ∉ zhTetFinset t' → w' k = 0 := by
            intro k
            refine Fin.lastCases ?_ (fun i => ?_) k
            · intro hk_last
              exact absurd hLast_in hk_last
            · intro hk_cast
              dsimp only [w']
              rw [Fin.lastCases_castSucc]
              by_cases hib : i = b
              · simp only [hib, hab.symm, ↓reduceIte, hm_eq, sub_self]
              · have hi_not_t : i ∉ zhTetFinset t := by
                  intro hi_t
                  apply hk_cast
                  dsimp only [t']
                  rw [hMapTet_finset]
                  refine Finset.mem_image.mpr ⟨i, hi_t, ?_⟩
                  simp [fc1iRepVert, hib]
                have hia : i ≠ a := fun h => hi_not_t (h ▸ hSplit.1)
                simp only [hia, hib, ↓reduceIte, sub_zero]
                exact hw_supp i hi_not_t
          exact ⟨w', ⟨t', ht'_in, ht'_not_Q', hw'_nn, hw'_sum, hw'_supp⟩, hπ_w'⟩
        · have hm_eq : m = w a := min_eq_left hab_w
          let t' := fc1iMapTet4 (fc1iRepVert a) t
          have ht'_in : t' ∈ K'.tets := by
            change t' ∈ K.tets.flatMap _
            refine List.mem_flatMap.mpr ⟨t, ht_in, ?_⟩
            simp [hSplit, t']
          have hLast_in : Fin.last K.n ∈ zhTetFinset t' := by
            rw [hMapTet_finset]
            refine Finset.mem_image.mpr ⟨a, hSplit.1, ?_⟩
            simp [fc1iRepVert]
          have ht'_not_Q' : t' ∉ Q' := fun hq' => hLast_not_Q' t' hq' hLast_in
          have hw'_supp : ∀ k : Fin (K.n + 1), k ∉ zhTetFinset t' → w' k = 0 := by
            intro k
            refine Fin.lastCases ?_ (fun i => ?_) k
            · intro hk_last
              exact absurd hLast_in hk_last
            · intro hk_cast
              dsimp only [w']
              rw [Fin.lastCases_castSucc]
              by_cases hia : i = a
              · simp only [hia, ↓reduceIte, hm_eq, sub_self]
              · have hi_not_t : i ∉ zhTetFinset t := by
                  intro hi_t
                  apply hk_cast
                  dsimp only [t']
                  rw [hMapTet_finset]
                  refine Finset.mem_image.mpr ⟨i, hi_t, ?_⟩
                  simp [fc1iRepVert, hia]
                have hib : i ≠ b := fun h => hi_not_t (h ▸ hSplit.2)
                simp only [hia, hib, ↓reduceIte, sub_zero]
                exact hw_supp i hi_not_t
          exact ⟨w', ⟨t', ht'_in, ht'_not_Q', hw'_nn, hw'_sum, hw'_supp⟩, hπ_w'⟩
      · let t' := fc1iMapTet4 Fin.castSucc t
        have ht'_in : t' ∈ K'.tets := by
          change t' ∈ K.tets.flatMap _
          refine List.mem_flatMap.mpr ⟨t, ht_in, ?_⟩
          simp only [hSplit, ↓reduceIte, t', List.mem_singleton]
        have ht'_not_Q' : t' ∉ Q' := by
          intro hq'
          rcases List.mem_map.mp hq' with ⟨q, hq_Q, hq_eq⟩
          have hqt : q = t := hCastMap_inj hq_eq
          exact ht_not_Q (hqt ▸ hq_Q)
        have hm_zero : m = 0 := by
          by_cases ha_in : a ∈ zhTetFinset t
          · have hb_not : b ∉ zhTetFinset t := fun hb_in => hSplit ⟨ha_in, hb_in⟩
            have hwb0 : w b = 0 := hw_supp b hb_not
            linarith
          · have hwa0 : w a = 0 := hw_supp a ha_in
            linarith
        have hw'_supp : ∀ k : Fin (K.n + 1), k ∉ zhTetFinset t' → w' k = 0 := by
          intro k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · intro _
            dsimp only [w']
            rw [Fin.lastCases_last, hm_zero, mul_zero]
          · intro hk_cast
            dsimp only [w']
            simp only [Fin.lastCases_castSucc, hm_zero, ite_self, sub_zero]
            have hi_not_t : i ∉ zhTetFinset t := by
              intro hi_t
              apply hk_cast
              dsimp only [t']
              rw [hMapTet_finset]
              exact Finset.mem_image_of_mem Fin.castSucc hi_t
            exact hw_supp i hi_not_t
        exact ⟨w', ⟨t', ht'_in, ht'_not_Q', hw'_nn, hw'_sum, hw'_supp⟩, hπ_w'⟩

  have hSingleCast : ∀ i : Fin K.n, π_ab (Pi.single (Fin.castSucc i) 1) = Pi.single i 1 := by
    intro i
    rw [hπ_eq]
    ext j
    dsimp only [π]
    have hLast0 : (Pi.single (Fin.castSucc i) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm 1
    rw [hLast0, zero_mul, add_zero]
    by_cases hji : j = i
    · rw [hji, Pi.single_eq_same, Pi.single_eq_same]
    · have hjc : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
      rw [Pi.single_eq_of_ne hjc, Pi.single_eq_of_ne hji]

  have hSingleLast : π_ab (Pi.single (Fin.last K.n) 1) =
      (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
    change (∑ j : Fin K.n,
        ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) j.castSucc) •
          (Pi.single j (1 : ℝ) : Fin K.n → ℝ)) +
      ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n)) •
        ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) =
      (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1
    have hSum0 : (∑ j : Fin K.n,
        ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) j.castSucc) •
          (Pi.single j (1 : ℝ) : Fin K.n → ℝ)) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j), zero_smul]
    rw [hSum0, zero_add, Pi.single_eq_same, one_smul]

  exact ⟨hMan', hInjOn, hCarrEq, hBdryEq, hQ'_sub, hEextEq, hSingleCast, hSingleLast⟩


theorem fc1spg_star_facets_bdry_and_orient : ∀ (K : ZHCombMan3) (a b c : Fin K.n),
      IsFC1CombMan3 K →
      a ≠ b → b ≠ c → c ≠ a →
      (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
      let K_plus := fc1spgStellarTri K a b c
      let v_last := Fin.last K.n
      (∃ t₁ ∈ K.tets, ∃ t₂ ∈ K.tets, ∃ u₁ u₂ : Fin K.n,
        t₁ ≠ t₂ ∧ u₁ ≠ u₂ ∧
        u₁ ∉ ({a, b, c} : Finset (Fin K.n)) ∧ u₂ ∉ ({a, b, c} : Finset (Fin K.n)) ∧
        zhTetFinset t₁ = insert u₁ {a, b, c} ∧ zhTetFinset t₂ = insert u₂ {a, b, c} ∧
        (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ↔ t = t₁ ∨ t = t₂)) ∧
      (∀ s_plus : Finset (Fin (K.n + 1)),
        (∃ t_plus ∈ K_plus.tets, zhTetFinset t_plus = s_plus) ↔
          ((∃ t ∈ K.tets, ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
              s_plus = (zhTetFinset t).image Fin.castSucc) ∨
           (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧
              (s_plus = insert v_last ((zhTetFinset t \ {a}).image Fin.castSucc) ∨
               s_plus = insert v_last ((zhTetFinset t \ {b}).image Fin.castSucc) ∨
               s_plus = insert v_last ((zhTetFinset t \ {c}).image Fin.castSucc))))) ∧
      K_plus.tets ≠ [] ∧
      (K_plus.tets.map zhTetFinset).Nodup ∧
      (∀ t_plus ∈ K_plus.tets, (zhTetFinset t_plus).card = 4) ∧
      (∀ v_plus : Fin (K.n + 1), ∃ t_plus ∈ K_plus.tets, v_plus ∈ zhTetFinset t_plus) ∧
      (∀ f_plus : Finset (Fin (K.n + 1)), f_plus.card = 3 →
        (∃ t_plus ∈ K_plus.tets, f_plus ⊆ zhTetFinset t_plus) →
        (K_plus.tets.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 1 ∨
        (K_plus.tets.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 2) ∧
      (∀ s₁ ∈ K_plus.tets, ∀ s₂ ∈ K_plus.tets, s₁ ≠ s₂ → ∀ p q r : Fin (K.n + 1),
        ¬ (zhTetHasOrientedFace s₁ p q r = true ∧ zhTetHasOrientedFace s₂ p q r = true)) ∧
      (∀ f_plus : Finset (Fin (K.n + 1)),
        K_plus.isBdryFace f_plus ↔
          ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) ∧
      (∀ e : Finset (Fin K.n), e.card ≤ 2 → (∃ t ∈ K.tets, e ⊆ zhTetFinset t) →
        ∃ t_plus ∈ K_plus.tets, e.image Fin.castSucc ⊆ zhTetFinset t_plus) :=
by
  intro K a b c hFC1 hab hbc hca hEx hNoBdry
  rcases hFC1 with ⟨hNeK, hNodupK, hCard4K, hCoverK, hMultK, hOrientK, _⟩
  let f₀ : Finset (Fin K.n) := {a, b, c}
  let v_last : Fin (K.n + 1) := Fin.last K.n
  let emit : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    fun t =>
      if f₀ ⊆ zhTetFinset t then
        [zhRefMapTet4 (fc1spgSubstVert a) t,
         zhRefMapTet4 (fc1spgSubstVert b) t,
         zhRefMapTet4 (fc1spgSubstVert c) t]
      else
        [zhRefMapTet4 Fin.castSucc t]
  let tets_plus : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    K.tets.flatMap emit
  change
    (∃ t₁ ∈ K.tets, ∃ t₂ ∈ K.tets, ∃ u₁ u₂ : Fin K.n,
      t₁ ≠ t₂ ∧ u₁ ≠ u₂ ∧
      u₁ ∉ f₀ ∧ u₂ ∉ f₀ ∧
      zhTetFinset t₁ = insert u₁ f₀ ∧ zhTetFinset t₂ = insert u₂ f₀ ∧
      (∀ t ∈ K.tets, f₀ ⊆ zhTetFinset t ↔ t = t₁ ∨ t = t₂)) ∧
    (∀ s_plus : Finset (Fin (K.n + 1)),
      (∃ t_plus ∈ tets_plus, zhTetFinset t_plus = s_plus) ↔
        ((∃ t ∈ K.tets, ¬ (f₀ ⊆ zhTetFinset t) ∧
            s_plus = (zhTetFinset t).image Fin.castSucc) ∨
         (∃ t ∈ K.tets, f₀ ⊆ zhTetFinset t ∧
            (s_plus = insert v_last ((zhTetFinset t \ {a}).image Fin.castSucc) ∨
             s_plus = insert v_last ((zhTetFinset t \ {b}).image Fin.castSucc) ∨
             s_plus = insert v_last ((zhTetFinset t \ {c}).image Fin.castSucc))))) ∧
    tets_plus ≠ [] ∧
    (tets_plus.map zhTetFinset).Nodup ∧
    (∀ t_plus ∈ tets_plus, (zhTetFinset t_plus).card = 4) ∧
    (∀ v_plus : Fin (K.n + 1), ∃ t_plus ∈ tets_plus, v_plus ∈ zhTetFinset t_plus) ∧
    (∀ f_plus : Finset (Fin (K.n + 1)), f_plus.card = 3 →
      (∃ t_plus ∈ tets_plus, f_plus ⊆ zhTetFinset t_plus) →
      (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 1 ∨
      (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 2) ∧
    (∀ s₁ ∈ tets_plus, ∀ s₂ ∈ tets_plus, s₁ ≠ s₂ → ∀ p q r : Fin (K.n + 1),
      ¬ (zhTetHasOrientedFace s₁ p q r = true ∧ zhTetHasOrientedFace s₂ p q r = true)) ∧
    (∀ f_plus : Finset (Fin (K.n + 1)),
      (f_plus.card = 3 ∧
        (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 1) ↔
        ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) ∧
    (∀ e : Finset (Fin K.n), e.card ≤ 2 → (∃ t ∈ K.tets, e ⊆ zhTetFinset t) →
      ∃ t_plus ∈ tets_plus, e.image Fin.castSucc ⊆ zhTetFinset t_plus)

  have hac : a ≠ c := hca.symm
  have ha_f₀ : a ∈ f₀ := by simp [f₀]
  have hb_f₀ : b ∈ f₀ := by simp [f₀]
  have hc_f₀ : c ∈ f₀ := by simp [f₀]
  have hf₀_card : f₀.card = 3 := by
    have ha_not : a ∉ ({b, c} : Finset (Fin K.n)) := by simp [hab, hac]
    have hb_not : b ∉ ({c} : Finset (Fin K.n)) := by simp [hbc]
    change (insert a (insert b ({c} : Finset (Fin K.n)))).card = 3
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_singleton]
  have hNodupTets : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodupK
  have hFinsetInj : ∀ t_a ∈ K.tets, ∀ t_b ∈ K.tets,
      zhTetFinset t_a = zhTetFinset t_b → t_a = t_b :=
    fun t_a hta t_b htb hEq =>
      (List.nodup_map_iff_inj_on hNodupTets).mp hNodupK t_a hta t_b htb hEq
  have hNotBdryF0 : ¬ K.isBdryFace f₀ := by
    intro hf₀_bdry
    obtain ⟨t₀', ht₀', hf₀_sub'⟩ := hEx
    exact hNoBdry t₀' ht₀' hf₀_sub' a (hf₀_sub' ha_f₀) f₀ hf₀_bdry ha_f₀

  
  have hMapFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (zhRefMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    simp only [zhTetFinset, zhRefMapTet4, Finset.image_insert, Finset.image_singleton]
  have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
    Fin.castSucc_injective K.n
  have hInjSubst : ∀ target : Fin K.n, Function.Injective (fc1spgSubstVert target) := by
    intro target w₁ w₂ hEq
    dsimp only [fc1spgSubstVert] at hEq
    by_cases hw₁ : w₁ = target <;> by_cases hw₂ : w₂ = target
    · rw [hw₁, hw₂]
    · simp only [hw₁, hw₂, ↓reduceIte] at hEq
      exact absurd hEq.symm (Fin.castSucc_ne_last w₂)
    · simp only [hw₁, hw₂, ↓reduceIte] at hEq
      exact absurd hEq (Fin.castSucc_ne_last w₁)
    · simp only [hw₁, hw₂, ↓reduceIte] at hEq
      exact Fin.castSucc_inj.mp hEq
  have hLastNotCast : ∀ s : Finset (Fin K.n), v_last ∉ s.image Fin.castSucc := by
    intro s hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last w hw
  have hLastMemSubst : ∀ (s : Finset (Fin K.n)) (target : Fin K.n),
      v_last ∈ s.image (fc1spgSubstVert target) ↔ target ∈ s := by
    intro s target
    constructor
    · intro hmem
      obtain ⟨w, hw_s, hw_eq⟩ := Finset.mem_image.mp hmem
      dsimp only [fc1spgSubstVert] at hw_eq
      by_cases hw : w = target
      · exact hw ▸ hw_s
      · simp only [hw, ↓reduceIte] at hw_eq
        exact absurd hw_eq (Fin.castSucc_ne_last w)
    · intro ht
      exact Finset.mem_image.mpr ⟨target, ht, by simp [fc1spgSubstVert, v_last]⟩
  have hCastMemSubst : ∀ (s : Finset (Fin K.n)) (target u : Fin K.n),
      Fin.castSucc u ∈ s.image (fc1spgSubstVert target) ↔ u ∈ s ∧ u ≠ target := by
    intro s target u
    constructor
    · intro hmem
      obtain ⟨w, hw_s, hw_eq⟩ := Finset.mem_image.mp hmem
      dsimp only [fc1spgSubstVert] at hw_eq
      by_cases hw : w = target
      · simp only [hw, ↓reduceIte] at hw_eq
        exact absurd hw_eq.symm (Fin.castSucc_ne_last u)
      · simp only [hw, ↓reduceIte] at hw_eq
        have hwu : w = u := Fin.castSucc_inj.mp hw_eq
        exact ⟨hwu ▸ hw_s, hwu ▸ hw⟩
    · rintro ⟨hu_s, hu_ne⟩
      exact Finset.mem_image.mpr ⟨u, hu_s, by simp [fc1spgSubstVert, hu_ne]⟩
  have hSubstSdiff : ∀ (s : Finset (Fin K.n)) (target : Fin K.n),
      target ∈ s →
      s.image (fc1spgSubstVert target) = insert v_last ((s \ {target}).image Fin.castSucc) := by
    intro s target ht
    ext y
    refine Fin.lastCases ?_ ?_ y
    · change v_last ∈ s.image (fc1spgSubstVert target) ↔
        v_last ∈ insert v_last ((s \ {target}).image Fin.castSucc)
      simp [(hLastMemSubst s target).mpr ht]
    · intro u
      rw [hCastMemSubst, Finset.mem_insert]
      have hne_last : Fin.castSucc u ≠ v_last := Fin.castSucc_ne_last u
      simp only [hne_last, false_or, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
        Finset.mem_sdiff, Finset.mem_singleton]
  have hImageCastSubSubst : ∀ (A s : Finset (Fin K.n)) (target : Fin K.n),
      A.image Fin.castSucc ⊆ s.image (fc1spgSubstVert target) ↔ A ⊆ s ∧ target ∉ A := by
    intro A s target
    constructor
    · intro hsub
      refine ⟨fun u hu => ?_, fun ht => ?_⟩
      · exact ((hCastMemSubst s target u).mp (hsub (Finset.mem_image_of_mem _ hu))).1
      · exact ((hCastMemSubst s target target).mp (hsub (Finset.mem_image_of_mem _ ht))).2 rfl
    · rintro ⟨hsub, hnot⟩ y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact (hCastMemSubst s target u).mpr ⟨hsub hu, fun hEq => hnot (hEq ▸ hu)⟩

  
  
  let L_star := K.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))
  have hL_len2 : L_star.length = 2 := by
    rcases hMultK f₀ hf₀_card hEx with h1 | h2
    · exact absurd ⟨hf₀_card, h1⟩ hNotBdryF0
    · exact h2
  obtain ⟨t₁, t₂, hL_eq⟩ := List.length_eq_two.mp hL_len2
  have hL_nodup : L_star.Nodup := hNodupTets.filter _
  rw [hL_eq] at hL_nodup
  have ht_ne : t₁ ≠ t₂ := by
    have hnot : t₁ ∉ ([t₂] : List _) := (List.nodup_cons.mp hL_nodup).1
    simpa using hnot
  have hMemL : ∀ t, (t ∈ K.tets ∧ f₀ ⊆ zhTetFinset t) ↔ (t = t₁ ∨ t = t₂) := by
    intro t
    have hiff : t ∈ L_star ↔ t = t₁ ∨ t = t₂ := by
      rw [hL_eq]
      simp
    simpa only [L_star, List.mem_filter, decide_eq_true_eq] using hiff
  have ht₁_pair : t₁ ∈ K.tets ∧ f₀ ⊆ zhTetFinset t₁ := (hMemL t₁).mpr (Or.inl rfl)
  have ht₂_pair : t₂ ∈ K.tets ∧ f₀ ⊆ zhTetFinset t₂ := (hMemL t₂).mpr (Or.inr rfl)
  have hApexOf : ∀ t ∈ K.tets, f₀ ⊆ zhTetFinset t →
      ∃ u : Fin K.n, u ∉ f₀ ∧ zhTetFinset t = insert u f₀ := by
    intro t ht hsub
    have hcard1 : (zhTetFinset t \ f₀).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hCard4K t ht, hf₀_card]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
    have hu_mem : u ∈ zhTetFinset t \ f₀ := by
      rw [hu_eq]
      exact Finset.mem_singleton_self u
    have hu_not : u ∉ f₀ := (Finset.mem_sdiff.mp hu_mem).2
    have hunion : (zhTetFinset t \ f₀) ∪ f₀ = zhTetFinset t :=
      Finset.sdiff_union_of_subset hsub
    rw [hu_eq, Finset.singleton_union] at hunion
    exact ⟨u, hu_not, hunion.symm⟩
  obtain ⟨u₁, hu₁, hSet₁⟩ := hApexOf t₁ ht₁_pair.1 ht₁_pair.2
  obtain ⟨u₂, hu₂, hSet₂⟩ := hApexOf t₂ ht₂_pair.1 ht₂_pair.2
  have hu_ne : u₁ ≠ u₂ := by
    intro hEq
    apply ht_ne
    apply hFinsetInj t₁ ht₁_pair.1 t₂ ht₂_pair.1
    rw [hSet₁, hSet₂, hEq]
  have hS1 : ∃ t₁ ∈ K.tets, ∃ t₂ ∈ K.tets, ∃ u₁ u₂ : Fin K.n,
      t₁ ≠ t₂ ∧ u₁ ≠ u₂ ∧ u₁ ∉ f₀ ∧ u₂ ∉ f₀ ∧
      zhTetFinset t₁ = insert u₁ f₀ ∧ zhTetFinset t₂ = insert u₂ f₀ ∧
      (∀ t ∈ K.tets, f₀ ⊆ zhTetFinset t ↔ t = t₁ ∨ t = t₂) :=
    ⟨t₁, ht₁_pair.1, t₂, ht₂_pair.1, u₁, u₂, ht_ne, hu_ne, hu₁, hu₂, hSet₁, hSet₂,
      fun t ht => ⟨fun hsub => (hMemL t).mp ⟨ht, hsub⟩, fun hor => ((hMemL t).mpr hor).2⟩⟩

  have hS2 : ∀ s_plus : Finset (Fin (K.n + 1)),
      (∃ t_plus ∈ tets_plus, zhTetFinset t_plus = s_plus) ↔
        ((∃ t ∈ K.tets, ¬ (f₀ ⊆ zhTetFinset t) ∧
            s_plus = (zhTetFinset t).image Fin.castSucc) ∨
         (∃ t ∈ K.tets, f₀ ⊆ zhTetFinset t ∧
            (s_plus = insert v_last ((zhTetFinset t \ {a}).image Fin.castSucc) ∨
             s_plus = insert v_last ((zhTetFinset t \ {b}).image Fin.castSucc) ∨
             s_plus = insert v_last ((zhTetFinset t \ {c}).image Fin.castSucc)))) := by
    intro s_plus
    constructor
    · rintro ⟨t_plus, ht_plus, rfl⟩
      obtain ⟨t, ht, hmem_emit⟩ := List.mem_flatMap.mp ht_plus
      dsimp only [emit] at hmem_emit
      by_cases hsub : f₀ ⊆ zhTetFinset t
      · simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_emit
        right
        refine ⟨t, ht, hsub, ?_⟩
        rcases hmem_emit with rfl | rfl | rfl
        · left; rw [hMapFinset, hSubstSdiff _ a (hsub ha_f₀)]
        · right; left; rw [hMapFinset, hSubstSdiff _ b (hsub hb_f₀)]
        · right; right; rw [hMapFinset, hSubstSdiff _ c (hsub hc_f₀)]
      · simp only [hsub, ↓reduceIte, List.mem_singleton] at hmem_emit
        subst hmem_emit
        exact Or.inl ⟨t, ht, hsub, hMapFinset Fin.castSucc t⟩
    · rintro (⟨t, ht, hnot, rfl⟩ | ⟨t, ht, hsub, h3⟩)
      · refine ⟨zhRefMapTet4 Fin.castSucc t,
          List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hnot]⟩, hMapFinset Fin.castSucc t⟩
      · rcases h3 with rfl | rfl | rfl
        · refine ⟨zhRefMapTet4 (fc1spgSubstVert a) t,
            List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hsub]⟩, ?_⟩
          rw [hMapFinset, hSubstSdiff _ a (hsub ha_f₀)]
        · refine ⟨zhRefMapTet4 (fc1spgSubstVert b) t,
            List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hsub]⟩, ?_⟩
          rw [hMapFinset, hSubstSdiff _ b (hsub hb_f₀)]
        · refine ⟨zhRefMapTet4 (fc1spgSubstVert c) t,
            List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hsub]⟩, ?_⟩
          rw [hMapFinset, hSubstSdiff _ c (hsub hc_f₀)]

  have hS3 : tets_plus ≠ [] := by
    intro hEmpty
    have hEmitNil : emit t₁ = [] := List.flatMap_eq_nil_iff.mp hEmpty t₁ ht₁_pair.1
    dsimp only [emit] at hEmitNil
    simp [ht₁_pair.2] at hEmitNil

  have hS5 : ∀ t_plus ∈ tets_plus, (zhTetFinset t_plus).card = 4 := by
    intro t_plus ht_plus
    obtain ⟨t, ht, hmem_emit⟩ := List.mem_flatMap.mp ht_plus
    dsimp only [emit] at hmem_emit
    by_cases hsub : f₀ ⊆ zhTetFinset t
    · simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_emit
      rcases hmem_emit with rfl | rfl | rfl
      · rw [hMapFinset, Finset.card_image_of_injective _ (hInjSubst a), hCard4K t ht]
      · rw [hMapFinset, Finset.card_image_of_injective _ (hInjSubst b), hCard4K t ht]
      · rw [hMapFinset, Finset.card_image_of_injective _ (hInjSubst c), hCard4K t ht]
    · simp only [hsub, ↓reduceIte, List.mem_singleton] at hmem_emit
      subst hmem_emit
      rw [hMapFinset, Finset.card_image_of_injective _ hInjCS, hCard4K t ht]

  have hS10 : ∀ e : Finset (Fin K.n), e.card ≤ 2 → (∃ t ∈ K.tets, e ⊆ zhTetFinset t) →
      ∃ t_plus ∈ tets_plus, e.image Fin.castSucc ⊆ zhTetFinset t_plus := by
    rintro e he_card ⟨t, ht, he_sub⟩
    by_cases hsub : f₀ ⊆ zhTetFinset t
    · have hnot_f0_e : ¬ (f₀ ⊆ e) := by
        intro hf0_e
        have hle : f₀.card ≤ e.card := Finset.card_le_card hf0_e
        omega
      obtain ⟨x, hx_f0, hx_not_e⟩ := Finset.not_subset.mp hnot_f0_e
      have hx_abc : x = a ∨ x = b ∨ x = c := by simpa [f₀] using hx_f0
      refine ⟨zhRefMapTet4 (fc1spgSubstVert x) t,
        List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
      · dsimp only [emit]
        simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        rcases hx_abc with rfl | rfl | rfl <;> simp
      · rw [hMapFinset]
        exact (hImageCastSubSubst e (zhTetFinset t) x).mpr ⟨he_sub, hx_not_e⟩
    · refine ⟨zhRefMapTet4 Fin.castSucc t,
        List.mem_flatMap.mpr ⟨t, ht, by simp [emit, hsub]⟩, ?_⟩
      rw [hMapFinset]
      exact Finset.image_subset_image he_sub

  have hS6 : ∀ v_plus : Fin (K.n + 1), ∃ t_plus ∈ tets_plus, v_plus ∈ zhTetFinset t_plus := by
    intro v_plus
    refine Fin.lastCases ?_ ?_ v_plus
    · refine ⟨zhRefMapTet4 (fc1spgSubstVert a) t₁,
        List.mem_flatMap.mpr ⟨t₁, ht₁_pair.1, by simp [emit, ht₁_pair.2]⟩, ?_⟩
      rw [hMapFinset]
      exact (hLastMemSubst _ a).mpr (ht₁_pair.2 ha_f₀)
    · intro v
      obtain ⟨t, ht, hv⟩ := hCoverK v
      obtain ⟨t_plus, ht_plus, hsub⟩ :=
        hS10 {v} (by simp) ⟨t, ht, Finset.singleton_subset_iff.mpr hv⟩
      rw [Finset.image_singleton, Finset.singleton_subset_iff] at hsub
      exact ⟨t_plus, ht_plus, hsub⟩

  have hS4 : (tets_plus.map zhTetFinset).Nodup := by
    change ((K.tets.flatMap emit).map zhTetFinset).Nodup
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro t ht
      dsimp only [emit]
      by_cases hsub : f₀ ⊆ zhTetFinset t
      · simp only [hsub, ↓reduceIte, List.map_cons, List.map_nil]
        have hNeSubst : ∀ x y : Fin K.n, x ∈ zhTetFinset t → x ≠ y →
            zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t) ≠
              zhTetFinset (zhRefMapTet4 (fc1spgSubstVert y) t) := by
          intro x y hx hxy hEq
          rw [hMapFinset, hMapFinset] at hEq
          have hmem_y : Fin.castSucc x ∈ (zhTetFinset t).image (fc1spgSubstVert y) :=
            (hCastMemSubst _ y x).mpr ⟨hx, hxy⟩
          rw [← hEq] at hmem_y
          exact ((hCastMemSubst _ x x).mp hmem_y).2 rfl
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp [hNeSubst a b (hsub ha_f₀) hab, hNeSubst a c (hsub ha_f₀) hac]
        · simp [hNeSubst b c (hsub hb_f₀) hbc]
      · simp only [hsub, ↓reduceIte, List.map_cons, List.map_nil]
        exact List.nodup_singleton _
    · refine List.Pairwise.imp_of_mem ?_ hNodupTets
      intro t_a t_b hta htb ht_ab
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro S hSa hSb
      by_cases hv : v_last ∈ S
      · have hExTarget : ∀ t_r : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
            S ∈ (emit t_r).map zhTetFinset →
            f₀ ⊆ zhTetFinset t_r ∧
              ∃ x ∈ f₀, S = (zhTetFinset t_r).image (fc1spgSubstVert x) := by
          intro t_r hSr
          dsimp only [emit] at hSr
          by_cases hsub_r : f₀ ⊆ zhTetFinset t_r
          · simp only [hsub_r, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hSr
            refine ⟨hsub_r, ?_⟩
            rcases hSr with rfl | rfl | rfl
            · exact ⟨a, ha_f₀, hMapFinset _ _⟩
            · exact ⟨b, hb_f₀, hMapFinset _ _⟩
            · exact ⟨c, hc_f₀, hMapFinset _ _⟩
          · simp only [hsub_r, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_singleton] at hSr
            rw [hMapFinset] at hSr
            exact absurd (hSr ▸ hv) (hLastNotCast _)
        obtain ⟨hsub_a, x_a, hxa_f0, hEq_a⟩ := hExTarget t_a hSa
        obtain ⟨hsub_b, x_b, _, hEq_b⟩ := hExTarget t_b hSb
        have hx_eq : x_a = x_b := by
          by_contra hx_ne
          have hmem : Fin.castSucc x_a ∈ S := by
            rw [hEq_b]
            exact (hCastMemSubst _ x_b x_a).mpr ⟨hsub_b hxa_f0, hx_ne⟩
          rw [hEq_a] at hmem
          exact ((hCastMemSubst _ x_a x_a).mp hmem).2 rfl
        rw [hx_eq] at hEq_a
        have hSetEq : zhTetFinset t_a = zhTetFinset t_b :=
          Finset.image_injective (hInjSubst x_b) (hEq_a.symm.trans hEq_b)
        exact ht_ab (hFinsetInj t_a hta t_b htb hSetEq)
      · have hCastBranch : ∀ t_r : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
            S ∈ (emit t_r).map zhTetFinset →
            S = (zhTetFinset t_r).image Fin.castSucc := by
          intro t_r hSr
          dsimp only [emit] at hSr
          by_cases hsub_r : f₀ ⊆ zhTetFinset t_r
          · simp only [hsub_r, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hSr
            exfalso
            rcases hSr with rfl | rfl | rfl
            · exact hv (by rw [hMapFinset]; exact (hLastMemSubst _ a).mpr (hsub_r ha_f₀))
            · exact hv (by rw [hMapFinset]; exact (hLastMemSubst _ b).mpr (hsub_r hb_f₀))
            · exact hv (by rw [hMapFinset]; exact (hLastMemSubst _ c).mpr (hsub_r hc_f₀))
          · simp only [hsub_r, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_singleton] at hSr
            exact hSr.trans (hMapFinset _ _)
        have hEq_a := hCastBranch t_a hSa
        have hEq_b := hCastBranch t_b hSb
        have hSetEq : zhTetFinset t_a = zhTetFinset t_b :=
          Finset.image_injective hInjCS (hEq_a.symm.trans hEq_b)
        exact ht_ab (hFinsetInj t_a hta t_b htb hSetEq)

  
  let preSet (s_plus : Finset (Fin (K.n + 1))) : Finset (Fin K.n) :=
    Finset.univ.filter (fun u : Fin K.n => Fin.castSucc u ∈ s_plus)
  have hPreImageErase : ∀ s_plus : Finset (Fin (K.n + 1)),
      (preSet s_plus).image Fin.castSucc = s_plus.erase v_last := by
    intro s_plus
    ext y
    refine Fin.lastCases ?_ ?_ y
    · change v_last ∈ (preSet s_plus).image Fin.castSucc ↔ v_last ∈ s_plus.erase v_last
      simp [hLastNotCast (preSet s_plus)]
    · intro u
      have hne_last : Fin.castSucc u ≠ v_last := Fin.castSucc_ne_last u
      simp [preSet, Fin.castSucc_inj, hne_last]
  have hPreSetImage : ∀ s : Finset (Fin K.n), preSet (s.image Fin.castSucc) = s := by
    intro s
    ext u
    simp [preSet, Fin.castSucc_inj]

  have hFlatMapFilterEq : ∀ {α β : Type} (L : List α) (g : α → List β)
      (p' : β → Bool) (q : α → Bool),
      (∀ x ∈ L, ((g x).filter p').length = if q x = true then 1 else 0) →
      ((L.flatMap g).filter p').length = (L.filter q).length := by
    intro α β L g p' q h
    rw [List.filter_flatMap]
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.filter_cons]
      (cases q x <;> simp); omega

  have hFlatMapFilterTwo : ∀ {α β : Type} [DecidableEq α] (L : List α) (g : α → List β)
      (p' : β → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L →
      ((g x₀).filter p').length = 2 →
      (∀ x ∈ L, x ≠ x₀ → ((g x).filter p').length = 0) →
      ((L.flatMap g).filter p').length = 2 := by
    intro α β _ L g p' x₀ hNodup hx₀ hTwo hZero
    rw [List.filter_flatMap]
    induction L with
    | nil => exact absurd hx₀ List.not_mem_nil
    | cons x xs ih =>
      obtain ⟨hx_not_xs, hxs_nodup⟩ := List.nodup_cons.mp hNodup
      rw [List.flatMap_cons, List.length_append]
      by_cases hx : x = x₀
      · subst hx
        have hTailNil : xs.flatMap (fun y => (g y).filter p') = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro y hy
          have hne : y ≠ x := fun hEq => hx_not_xs (hEq ▸ hy)
          exact List.length_eq_zero_iff.mp (hZero y (List.mem_cons_of_mem x hy) hne)
        rw [hTwo, hTailNil]
        rfl
      · have hx₀_xs : x₀ ∈ xs := by
          rcases List.mem_cons.mp hx₀ with hEq | hmem
          · exact absurd hEq.symm hx
          · exact hmem
        rw [hZero x List.mem_cons_self hx,
          ih hxs_nodup hx₀_xs (fun y hy => hZero y (List.mem_cons_of_mem x hy))]

  have hExactlyOneOut : ∀ (P_a P_b P_c : Prop) [Decidable P_a] [Decidable P_b] [Decidable P_c],
      ¬ (P_a ∧ P_b ∧ P_c) →
      ¬ (¬ P_a ∧ ¬ P_b) →
      ¬ (¬ P_a ∧ ¬ P_c) →
      ¬ (¬ P_b ∧ ¬ P_c) →
      (if ¬ P_a then 1 else 0) + (if ¬ P_b then 1 else 0) + (if ¬ P_c then 1 else 0) = 1 := by
    intro P_a P_b P_c _ _ _ hAll h12 h13 h23
    by_cases ha : P_a <;> by_cases hb : P_b <;> by_cases hc : P_c <;>
      simp [ha, hb, hc] at hAll h12 h13 h23 ⊢

  have hFilterLen3 : ∀ {β : Type} (τ₁ τ₂ τ₃ : β) (p' : β → Bool),
      (([τ₁, τ₂, τ₃]).filter p').length =
        (if p' τ₁ = true then 1 else 0) +
        (if p' τ₂ = true then 1 else 0) +
        (if p' τ₃ = true then 1 else 0) := by
    intro β τ₁ τ₂ τ₃ p'
    simp only [List.filter_cons, List.filter_nil]
    cases p' τ₁ <;> cases p' τ₂ <;> cases p' τ₃ <;> rfl

  have hExOfFilterNeZero : ∀ {α : Type} (L : List α) (P : α → Prop) [DecidablePred P],
      (L.filter (fun x => decide (P x))).length ≠ 0 → ∃ x ∈ L, P x := by
    intro α L P _ hne
    cases hfl : L.filter (fun x => decide (P x)) with
    | nil => rw [hfl] at hne; exact absurd rfl hne
    | cons x xs =>
      have hx : x ∈ L.filter (fun x => decide (P x)) := by
        rw [hfl]; exact List.mem_cons_self
      obtain ⟨hxL, hPx⟩ := List.mem_filter.mp hx
      exact ⟨x, hxL, of_decide_eq_true hPx⟩

  have hBranchNotMem : ∀ f_plus : Finset (Fin (K.n + 1)),
      f_plus.card = 3 → v_last ∉ f_plus →
      (preSet f_plus = f₀ ∧
        (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 0) ∨
      (preSet f_plus ≠ f₀ ∧ (preSet f_plus).card = 3 ∧
        (preSet f_plus).image Fin.castSucc = f_plus ∧
        (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length =
          (K.tets.filter (fun t => decide (preSet f_plus ⊆ zhTetFinset t))).length) := by
    intro f_plus hf_plus3 hv_not
    let f := preSet f_plus
    have hf_img : f.image Fin.castSucc = f_plus := by
      dsimp only [f]
      rw [hPreImageErase, Finset.erase_eq_of_notMem hv_not]
    have hf3 : f.card = 3 := by
      rw [← Finset.card_image_of_injective f hInjCS, hf_img]
      exact hf_plus3
    by_cases hf_eq : f = f₀
    · left
      refine ⟨hf_eq, ?_⟩
      apply List.length_eq_zero_iff.mpr
      rw [List.filter_eq_nil_iff]
      intro t_plus ht_plus
      rw [decide_eq_true_eq, ← hf_img, hf_eq]
      obtain ⟨t, _, hmem_emit⟩ := List.mem_flatMap.mp ht_plus
      dsimp only [emit] at hmem_emit
      by_cases hsub : f₀ ⊆ zhTetFinset t
      · simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem_emit
        rcases hmem_emit with rfl | rfl | rfl
        · rw [hMapFinset, hImageCastSubSubst]; exact fun h => h.2 ha_f₀
        · rw [hMapFinset, hImageCastSubSubst]; exact fun h => h.2 hb_f₀
        · rw [hMapFinset, hImageCastSubSubst]; exact fun h => h.2 hc_f₀
      · simp only [hsub, ↓reduceIte, List.mem_singleton] at hmem_emit
        subst hmem_emit
        rw [hMapFinset, Finset.image_subset_image_iff hInjCS]
        exact hsub
    · right
      refine ⟨hf_eq, hf3, hf_img, ?_⟩
      refine hFlatMapFilterEq K.tets emit
        (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))
        (fun t => decide (f ⊆ zhTetFinset t)) ?_
      intro t ht
      rw [← hf_img]
      dsimp only [emit]
      by_cases hsub_f0 : f₀ ⊆ zhTetFinset t
      · simp only [hsub_f0, ↓reduceIte]
        rw [hFilterLen3]
        have hSubIff : ∀ x : Fin K.n,
            (decide (f.image Fin.castSucc ⊆
              zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t)) = true) ↔
            (f ⊆ zhTetFinset t ∧ x ∉ f) := by
          intro x
          rw [decide_eq_true_eq, hMapFinset, hImageCastSubSubst]
        by_cases hf_sub : f ⊆ zhTetFinset t
        · rw [decide_eq_true hf_sub]
          simp only [↓reduceIte, hSubIff, hf_sub, true_and]
          have hNotAll : ¬ (a ∈ f ∧ b ∈ f ∧ c ∈ f) := by
            rintro ⟨ha, hb, hc⟩
            have hf0_sub_f : f₀ ⊆ f := by
              intro w hw
              rcases (by simpa [f₀] using hw : w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
              · exact ha
              · exact hb
              · exact hc
            exact hf_eq (Finset.eq_of_subset_of_card_le hf0_sub_f (by omega)).symm
          have hNoTwoOut : ∀ x₁ x₂ : Fin K.n, x₁ ∈ f₀ → x₂ ∈ f₀ → x₁ ≠ x₂ →
              ¬ (x₁ ∉ f ∧ x₂ ∉ f) := by
            rintro x₁ x₂ hx₁ hx₂ hx₁₂ ⟨hn₁, hn₂⟩
            have hsub5 : insert x₁ (insert x₂ f) ⊆ zhTetFinset t :=
              Finset.insert_subset_iff.mpr ⟨hsub_f0 hx₁,
                Finset.insert_subset_iff.mpr ⟨hsub_f0 hx₂, hf_sub⟩⟩
            have hn₁' : x₁ ∉ insert x₂ f := by simp [hx₁₂, hn₁]
            have hcard5 : (insert x₁ (insert x₂ f)).card = 5 := by
              rw [Finset.card_insert_of_notMem hn₁', Finset.card_insert_of_notMem hn₂, hf3]
            have hle := Finset.card_le_card hsub5
            rw [hcard5, hCard4K t ht] at hle
            omega
          have hno_ab := hNoTwoOut a b ha_f₀ hb_f₀ hab
          have hno_ac := hNoTwoOut a c ha_f₀ hc_f₀ hac
          have hno_bc := hNoTwoOut b c hb_f₀ hc_f₀ hbc
          exact hExactlyOneOut (a ∈ f) (b ∈ f) (c ∈ f) hNotAll hno_ab hno_ac hno_bc
        · rw [decide_eq_false hf_sub]
          simp only [Bool.false_eq_true, ↓reduceIte, hSubIff, hf_sub, false_and]
      · simp only [hsub_f0, ↓reduceIte, List.filter_cons, List.filter_nil]
        have hIff : (f.image Fin.castSucc ⊆ zhTetFinset (zhRefMapTet4 Fin.castSucc t)) ↔
            (f ⊆ zhTetFinset t) := by
          rw [hMapFinset, Finset.image_subset_image_iff hInjCS]
        by_cases hf_sub : f ⊆ zhTetFinset t
        · simp [hIff.mpr hf_sub, hf_sub]
        · simp [mt hIff.mp hf_sub, hf_sub]

  have hBranchMem : ∀ f_plus : Finset (Fin (K.n + 1)),
      f_plus.card = 3 → v_last ∈ f_plus →
      (∃ t_plus ∈ tets_plus, f_plus ⊆ zhTetFinset t_plus) →
      (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 2 := by
    rintro f_plus hf_plus3 hv_in ⟨τ₀, hτ₀_mem, hf_τ₀⟩
    let e := preSet f_plus
    have hf_eq_ins : f_plus = insert v_last (e.image Fin.castSucc) := by
      dsimp only [e]
      rw [hPreImageErase, Finset.insert_erase hv_in]
    have he2 : e.card = 2 := by
      have hcard_img : (e.image Fin.castSucc).card = 2 := by
        dsimp only [e]
        rw [hPreImageErase, Finset.card_erase_of_mem hv_in, hf_plus3]
      rwa [Finset.card_image_of_injective e hInjCS] at hcard_img
    obtain ⟨t₀, ht₀, hτ₀_emit⟩ := List.mem_flatMap.mp hτ₀_mem
    have ht₀_props : f₀ ⊆ zhTetFinset t₀ ∧ e ⊆ zhTetFinset t₀ := by
      dsimp only [emit] at hτ₀_emit
      by_cases hsub : f₀ ⊆ zhTetFinset t₀
      · simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ₀_emit
        rw [hf_eq_ins, Finset.insert_subset_iff] at hf_τ₀
        refine ⟨hsub, ?_⟩
        rcases hτ₀_emit with rfl | rfl | rfl
        · rw [hMapFinset, hImageCastSubSubst] at hf_τ₀; exact hf_τ₀.2.1
        · rw [hMapFinset, hImageCastSubSubst] at hf_τ₀; exact hf_τ₀.2.1
        · rw [hMapFinset, hImageCastSubSubst] at hf_τ₀; exact hf_τ₀.2.1
      · simp only [hsub, ↓reduceIte, List.mem_singleton] at hτ₀_emit
        subst hτ₀_emit
        rw [hMapFinset] at hf_τ₀
        exact absurd (hf_τ₀ hv_in) (hLastNotCast _)
    obtain ⟨hf₀_t₀, he_t₀⟩ := ht₀_props
    have hInsSubSubst : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (x : Fin K.n),
        x ∈ zhTetFinset t →
        (if decide (insert v_last (e.image Fin.castSucc) ⊆
          zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t)) = true then 1 else 0) =
        (if e ⊆ zhTetFinset t ∧ x ∉ e then 1 else 0) := by
      intro t x hx
      have hiff : (insert v_last (e.image Fin.castSucc) ⊆
          zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x) t)) ↔
          (e ⊆ zhTetFinset t ∧ x ∉ e) := by
        rw [Finset.insert_subset_iff, hMapFinset, hLastMemSubst, hImageCastSubSubst]
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      by_cases h : e ⊆ zhTetFinset t ∧ x ∉ e
      · simp [hiff.mpr h, h]
      · simp [mt hiff.mp h, h]
    by_cases he_sub_f0 : e ⊆ f₀
    · have hEqStar : (tets_plus.filter
          (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length =
          L_star.length := by
        rw [hf_eq_ins]
        refine hFlatMapFilterEq K.tets emit
          (fun t_plus => decide (insert v_last (e.image Fin.castSucc) ⊆ zhTetFinset t_plus))
          (fun t => decide (f₀ ⊆ zhTetFinset t)) ?_
        intro t ht
        dsimp only [emit]
        by_cases hsub : f₀ ⊆ zhTetFinset t
        · have he_t : e ⊆ zhTetFinset t := Finset.Subset.trans he_sub_f0 hsub
          have hdec_true : decide (f₀ ⊆ zhTetFinset t) = true := decide_eq_true hsub
          rw [hdec_true]
          simp only [hsub, ↓reduceIte]
          rw [hFilterLen3, hInsSubSubst t a (hsub ha_f₀), hInsSubSubst t b (hsub hb_f₀),
            hInsSubSubst t c (hsub hc_f₀)]
          simp only [he_t, true_and]
          have hNotAll : ¬ (a ∈ e ∧ b ∈ e ∧ c ∈ e) := by
            rintro ⟨ha, hb, hc⟩
            have hf0_e : f₀ ⊆ e := by
              intro w hw
              rcases (by simpa [f₀] using hw : w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
              · exact ha
              · exact hb
              · exact hc
            have hle := Finset.card_le_card hf0_e
            omega
          have hNoTwoOut : ∀ x₁ x₂ : Fin K.n, x₁ ∈ f₀ → x₂ ∈ f₀ → x₁ ≠ x₂ →
              ¬ (x₁ ∉ e ∧ x₂ ∉ e) := by
            rintro x₁ x₂ hx₁ hx₂ hx₁₂ ⟨hn₁, hn₂⟩
            have hsub4 : insert x₁ (insert x₂ e) ⊆ f₀ :=
              Finset.insert_subset_iff.mpr ⟨hx₁, Finset.insert_subset_iff.mpr ⟨hx₂, he_sub_f0⟩⟩
            have hn₁' : x₁ ∉ insert x₂ e := by simp [hx₁₂, hn₁]
            have hcard4 : (insert x₁ (insert x₂ e)).card = 4 := by
              rw [Finset.card_insert_of_notMem hn₁', Finset.card_insert_of_notMem hn₂, he2]
            have hle := Finset.card_le_card hsub4
            rw [hcard4, hf₀_card] at hle
            omega
          have hno_ab := hNoTwoOut a b ha_f₀ hb_f₀ hab
          have hno_ac := hNoTwoOut a c ha_f₀ hc_f₀ hac
          have hno_bc := hNoTwoOut b c hb_f₀ hc_f₀ hbc
          exact hExactlyOneOut (a ∈ e) (b ∈ e) (c ∈ e) hNotAll hno_ab hno_ac hno_bc
        · rw [decide_eq_false hsub]
          simp only [hsub, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]
          have hNotSub : ¬ (insert v_last (e.image Fin.castSucc) ⊆
              zhTetFinset (zhRefMapTet4 Fin.castSucc t)) := by
            rw [hMapFinset, Finset.insert_subset_iff]
            exact fun h => hLastNotCast _ h.1
          simp [hNotSub]
      exact hEqStar.trans hL_len2
    · obtain ⟨u₀, hu₀_e, hu₀_not_f0⟩ := Finset.not_subset.mp he_sub_f0
      let Q : Finset (Fin K.n) := insert u₀ f₀
      have hQ_card : Q.card = 4 := by
        dsimp only [Q]
        rw [Finset.card_insert_of_notMem hu₀_not_f0, hf₀_card]
      have hQ_eq_t0 : Q = zhTetFinset t₀ :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨he_t₀ hu₀_e, hf₀_t₀⟩)
          (by rw [hCard4K t₀ ht₀, hQ_card])
      have hcard_er : (e.erase u₀).card = 1 := by
        rw [Finset.card_erase_of_mem hu₀_e, he2]
      obtain ⟨y_star, hy_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hy_mem_er : y_star ∈ e.erase u₀ := by
        rw [hy_eq]; exact Finset.mem_singleton_self y_star
      have hy_ne_u0 : y_star ≠ u₀ := (Finset.mem_erase.mp hy_mem_er).1
      have hy_in_e : y_star ∈ e := (Finset.mem_erase.mp hy_mem_er).2
      have he_pair : e = insert u₀ {y_star} := by
        rw [← hy_eq, Finset.insert_erase hu₀_e]
      have hy_in_f0 : y_star ∈ f₀ := by
        have hy_Q : y_star ∈ Q := by rw [hQ_eq_t0]; exact he_t₀ hy_in_e
        rcases Finset.mem_insert.mp hy_Q with hEq | hf0
        · exact absurd hEq hy_ne_u0
        · exact hf0
      rw [hf_eq_ins]
      refine hFlatMapFilterTwo K.tets emit
        (fun t_plus => decide (insert v_last (e.image Fin.castSucc) ⊆ zhTetFinset t_plus))
        t₀ hNodupTets ht₀ ?_ ?_
      · dsimp only [emit]
        simp only [hf₀_t₀, ↓reduceIte]
        rw [hFilterLen3, hInsSubSubst t₀ a (hf₀_t₀ ha_f₀),
          hInsSubSubst t₀ b (hf₀_t₀ hb_f₀), hInsSubSubst t₀ c (hf₀_t₀ hc_f₀)]
        simp only [he_t₀, true_and]
        have hMemEIff : ∀ x : Fin K.n, x ∈ f₀ → (x ∈ e ↔ x = y_star) := by
          intro x hx
          have hxu0 : x ≠ u₀ := fun hEq => hu₀_not_f0 (hEq ▸ hx)
          rw [he_pair, Finset.mem_insert, Finset.mem_singleton]
          simp [hxu0]
        simp only [hMemEIff a ha_f₀, hMemEIff b hb_f₀, hMemEIff c hc_f₀]
        rcases (by simpa [f₀] using hy_in_f0 : y_star = a ∨ y_star = b ∨ y_star = c) with
          rfl | rfl | rfl
        · simp [hab.symm, hac.symm]
        · simp [hab, hbc.symm]
        · simp [hac, hbc]
      · intro t ht ht_ne_t0
        apply List.length_eq_zero_iff.mpr
        rw [List.filter_eq_nil_iff]
        intro t_plus ht_emit
        rw [decide_eq_true_eq]
        intro hSub_tp
        dsimp only [emit] at ht_emit
        by_cases hsub : f₀ ⊆ zhTetFinset t
        · simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht_emit
          rw [Finset.insert_subset_iff] at hSub_tp
          have he_sub_t : e ⊆ zhTetFinset t := by
            rcases ht_emit with rfl | rfl | rfl
            · rw [hMapFinset, hImageCastSubSubst] at hSub_tp; exact hSub_tp.2.1
            · rw [hMapFinset, hImageCastSubSubst] at hSub_tp; exact hSub_tp.2.1
            · rw [hMapFinset, hImageCastSubSubst] at hSub_tp; exact hSub_tp.2.1
          have hQ_eq_t : Q = zhTetFinset t :=
            Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨he_sub_t hu₀_e, hsub⟩)
              (by rw [hCard4K t ht, hQ_card])
          exact ht_ne_t0 (hFinsetInj t ht t₀ ht₀ (hQ_eq_t.symm.trans hQ_eq_t0))
        · simp only [hsub, ↓reduceIte, List.mem_singleton] at ht_emit
          subst ht_emit
          rw [hMapFinset, Finset.insert_subset_iff] at hSub_tp
          exact hLastNotCast _ hSub_tp.1

  have hS7 : ∀ f_plus : Finset (Fin (K.n + 1)), f_plus.card = 3 →
      (∃ t_plus ∈ tets_plus, f_plus ⊆ zhTetFinset t_plus) →
      (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 1 ∨
      (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 2 := by
    intro f_plus hf3 hEx_p
    by_cases hv : v_last ∈ f_plus
    · exact Or.inr (hBranchMem f_plus hf3 hv hEx_p)
    · obtain ⟨τ₀, hτ₀, hf_τ₀⟩ := hEx_p
      have hPos : 0 < (tets_plus.filter
          (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ₀, decide_eq_true hf_τ₀⟩)
      rcases hBranchNotMem f_plus hf3 hv with ⟨_, hZero⟩ | ⟨_, hpre3, _, hLenEq⟩
      · omega
      · rw [hLenEq] at hPos ⊢
        have hExK : ∃ t ∈ K.tets, preSet f_plus ⊆ zhTetFinset t :=
          hExOfFilterNeZero K.tets (fun t => preSet f_plus ⊆ zhTetFinset t) (by omega)
        exact hMultK (preSet f_plus) hpre3 hExK

  have hS9 : ∀ f_plus : Finset (Fin (K.n + 1)),
      (f_plus.card = 3 ∧
        (tets_plus.filter (fun t_plus => decide (f_plus ⊆ zhTetFinset t_plus))).length = 1) ↔
        ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc := by
    intro f_plus
    constructor
    · rintro ⟨hf3, hlen1⟩
      have hEx_p : ∃ t_plus ∈ tets_plus, f_plus ⊆ zhTetFinset t_plus :=
        hExOfFilterNeZero tets_plus (fun t_plus => f_plus ⊆ zhTetFinset t_plus) (by omega)
      by_cases hv : v_last ∈ f_plus
      · have hlen2 := hBranchMem f_plus hf3 hv hEx_p
        omega
      · rcases hBranchNotMem f_plus hf3 hv with ⟨_, hZero⟩ | ⟨_, hpre3, himg, hLenEq⟩
        · omega
        · rw [hlen1] at hLenEq
          exact ⟨preSet f_plus, ⟨hpre3, hLenEq.symm⟩, himg.symm⟩
    · rintro ⟨f, hf_bdry, rfl⟩
      obtain ⟨hf3, hlen1_K⟩ := hf_bdry
      have hf_plus3 : (f.image Fin.castSucc).card = 3 := by
        rw [Finset.card_image_of_injective f hInjCS, hf3]
      have hv_not : v_last ∉ f.image Fin.castSucc := hLastNotCast f
      have hf_ne_f0 : f ≠ f₀ := fun hEq => hNotBdryF0 (hEq ▸ ⟨hf3, hlen1_K⟩)
      rcases hBranchNotMem (f.image Fin.castSucc) hf_plus3 hv_not with
        ⟨hEq0, _⟩ | ⟨_, _, _, hLenEq⟩
      · rw [hPreSetImage f] at hEq0
        exact absurd hEq0 hf_ne_f0
      · rw [hPreSetImage f, hlen1_K] at hLenEq
        exact ⟨hf_plus3, hLenEq⟩

  
  have hEvenCycMap : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂),
      Function.Injective g →
      ∀ x y z p q r : Fin m₁,
        zhEvenCycle3 (g x) (g y) (g z) (g p) (g q) (g r) = zhEvenCycle3 x y z p q r := by
    intro m₁ m₂ g hg x y z p q r
    simp only [zhEvenCycle3, hg.eq_iff]
  have hMapOri : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂),
      Function.Injective g →
      ∀ (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (x y z : Fin m₁),
        zhTetHasOrientedFace (zhRefMapTet4 g t) (g x) (g y) (g z) =
          zhTetHasOrientedFace t x y z := by
    intro m₁ m₂ g hg t x y z
    simp only [zhTetHasOrientedFace, zhRefMapTet4, hEvenCycMap g hg]
  have hEvenCycSet : ∀ {m : ℕ} (x y z p q r : Fin m),
      zhEvenCycle3 x y z p q r = true →
      ({p, q, r} : Finset (Fin m)) = {x, y, z} := by
    intro m x y z p q r h
    rcases of_decide_eq_true h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
  have hOriSubCard : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (p q r : Fin m),
      (zhTetFinset τ).card = 4 →
      zhTetHasOrientedFace τ p q r = true →
      ({p, q, r} : Finset (Fin m)).card = 3 ∧
        ({p, q, r} : Finset (Fin m)) ⊆ zhTetFinset τ := by
    intro m τ p q r hCard4 hOri
    have hExW : ∃ w : Fin m, insert w ({p, q, r} : Finset (Fin m)) = zhTetFinset τ := by
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hOri
      rcases hOri with ((h1 | h2) | h3) | h4
      · exact ⟨τ.1, by rw [hEvenCycSet _ _ _ _ _ _ h1]; rfl⟩
      · refine ⟨τ.2.1, ?_⟩
        rw [hEvenCycSet _ _ _ _ _ _ h2]
        ext u
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
          by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      · refine ⟨τ.2.2.1, ?_⟩
        rw [hEvenCycSet _ _ _ _ _ _ h3]
        ext u
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
          by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      · refine ⟨τ.2.2.2, ?_⟩
        rw [hEvenCycSet _ _ _ _ _ _ h4]
        ext u
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
          by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    obtain ⟨w, hw_eq⟩ := hExW
    have hsub : ({p, q, r} : Finset (Fin m)) ⊆ zhTetFinset τ := by
      rw [← hw_eq]
      exact Finset.subset_insert _ _
    have hle4 : 4 ≤ ({p, q, r} : Finset (Fin m)).card + 1 := by
      rw [← hCard4, ← hw_eq]
      exact Finset.card_insert_le _ _
    have hle3 : ({p, q, r} : Finset (Fin m)).card ≤ 3 := by
      calc ({p, q, r} : Finset (Fin m)).card
          ≤ ({q, r} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({r} : Finset (Fin m)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact ⟨by omega, hsub⟩

  have hStdOrient : ∀ (k₁ k₂ : Fin 4) (p' q' r' : Fin 5),
      k₁ ≠ k₂ →
      ¬ (zhTetHasOrientedFace
          (zhRefMapTet4 (fc1spgSubstVert k₁) ((0 : Fin 4), 1, 2, 3)) p' q' r' = true ∧
         zhTetHasOrientedFace
          (zhRefMapTet4 (fc1spgSubstVert k₂) ((0 : Fin 4), 1, 2, 3)) p' q' r' = true) := by
    decide

  have hS8 : ∀ s₁ ∈ tets_plus, ∀ s₂ ∈ tets_plus, s₁ ≠ s₂ → ∀ p q r : Fin (K.n + 1),
      ¬ (zhTetHasOrientedFace s₁ p q r = true ∧ zhTetHasOrientedFace s₂ p q r = true) := by
    rintro s₁ hs₁_mem s₂ hs₂_mem hs_ne p q r ⟨hOri₁, hOri₂⟩
    obtain ⟨hpqr_card, hpqr_s₁⟩ := hOriSubCard s₁ p q r (hS5 s₁ hs₁_mem) hOri₁
    obtain ⟨_, hpqr_s₂⟩ := hOriSubCard s₂ p q r (hS5 s₂ hs₂_mem) hOri₂
    obtain ⟨t_a, hta, hs₁_emit⟩ := List.mem_flatMap.mp hs₁_mem
    obtain ⟨t_b, htb, hs₂_emit⟩ := List.mem_flatMap.mp hs₂_mem
    by_cases ht_eq : t_a = t_b
    · subst ht_eq
      dsimp only [emit] at hs₁_emit hs₂_emit
      by_cases hsub : f₀ ⊆ zhTetFinset t_a
      · simp only [hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs₁_emit hs₂_emit
        have hExTarget : ∀ s_m : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
            (s_m = zhRefMapTet4 (fc1spgSubstVert a) t_a ∨
             s_m = zhRefMapTet4 (fc1spgSubstVert b) t_a ∨
             s_m = zhRefMapTet4 (fc1spgSubstVert c) t_a) →
            ∃ x ∈ f₀, s_m = zhRefMapTet4 (fc1spgSubstVert x) t_a := by
          rintro s_m (rfl | rfl | rfl)
          · exact ⟨a, ha_f₀, rfl⟩
          · exact ⟨b, hb_f₀, rfl⟩
          · exact ⟨c, hc_f₀, rfl⟩
        obtain ⟨x₁, hx₁_f0, rfl⟩ := hExTarget s₁ hs₁_emit
        obtain ⟨x₂, hx₂_f0, rfl⟩ := hExTarget s₂ hs₂_emit
        have hx₁₂ : x₁ ≠ x₂ := fun hEq => hs_ne (hEq ▸ rfl)
        let idx : Fin 4 → Fin K.n := ![t_a.1, t_a.2.1, t_a.2.2.1, t_a.2.2.2]
        have hIdxImg : (Finset.univ : Finset (Fin 4)).image idx = zhTetFinset t_a := by
          have hUniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
          rw [hUniv4]
          simp only [Finset.image_insert, Finset.image_singleton]
          rfl
        have hInjIdx : Function.Injective idx := by
          have hInjOn : Set.InjOn idx ↑(Finset.univ : Finset (Fin 4)) :=
            Finset.injOn_of_card_image_eq (by rw [hIdxImg, hCard4K t_a hta]; simp)
          exact fun i j hij => hInjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
        have hx₁_img : x₁ ∈ (Finset.univ : Finset (Fin 4)).image idx := by
          rw [hIdxImg]; exact hsub hx₁_f0
        have hx₂_img : x₂ ∈ (Finset.univ : Finset (Fin 4)).image idx := by
          rw [hIdxImg]; exact hsub hx₂_f0
        obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hx₁_img
        obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hx₂_img
        have hk₁₂ : k₁ ≠ k₂ := fun hEq => hx₁₂ (hk₁.symm.trans (hEq ▸ hk₂))
        let idx5 : Fin 5 → Fin (K.n + 1) :=
          Fin.lastCases v_last (fun k : Fin 4 => Fin.castSucc (idx k))
        have hInjIdx5 : Function.Injective idx5 := by
          intro i j
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases ?_ ?_ j
            · intro _; rfl
            · intro l hl
              simp only [idx5, Fin.lastCases_last, Fin.lastCases_castSucc] at hl
              exact absurd hl.symm (Fin.castSucc_ne_last _)
          · intro k
            refine Fin.lastCases ?_ ?_ j
            · intro hl
              simp only [idx5, Fin.lastCases_last, Fin.lastCases_castSucc] at hl
              exact absurd hl (Fin.castSucc_ne_last _)
            · intro l hkl
              simp only [idx5, Fin.lastCases_castSucc] at hkl
              exact congrArg Fin.castSucc (hInjIdx (Fin.castSucc_inj.mp hkl))
        have hComm : ∀ k j : Fin 4,
            fc1spgSubstVert (idx k) (idx j) = idx5 (fc1spgSubstVert k j) := by
          intro k j
          dsimp only [fc1spgSubstVert, idx5]
          by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte, Fin.lastCases_last]
            rfl
          · have hne_idx : idx j ≠ idx k := fun hEq => hjk (hInjIdx hEq)
            simp [hjk, hne_idx]
        have hTetEq : ∀ k : Fin 4,
            zhRefMapTet4 (fc1spgSubstVert (idx k)) t_a =
              zhRefMapTet4 idx5 (zhRefMapTet4 (fc1spgSubstVert k) ((0 : Fin 4), 1, 2, 3)) := by
          intro k
          have ht_id : t_a = zhRefMapTet4 idx ((0 : Fin 4), 1, 2, 3) := rfl
          conv_lhs => rw [ht_id]
          simp only [zhRefMapTet4, hComm k]
        have hInRange5 : ∀ w' ∈ ({p, q, r} : Finset (Fin (K.n + 1))), ∃ u₅ : Fin 5, idx5 u₅ = w' := by
          intro w' hw'
          have hw_mem : w' ∈ zhTetFinset (zhRefMapTet4 (fc1spgSubstVert (idx k₁)) t_a) := by
            rw [hk₁]; exact hpqr_s₁ hw'
          rw [hTetEq k₁, hMapFinset] at hw_mem
          obtain ⟨u₅, _, hu₅⟩ := Finset.mem_image.mp hw_mem
          exact ⟨u₅, hu₅⟩
        obtain ⟨p₅, hp₅⟩ := hInRange5 p (by simp)
        obtain ⟨q₅, hq₅⟩ := hInRange5 q (by simp)
        obtain ⟨r₅, hr₅⟩ := hInRange5 r (by simp)
        rw [← hk₁, hTetEq k₁, ← hp₅, ← hq₅, ← hr₅, hMapOri idx5 hInjIdx5] at hOri₁
        rw [← hk₂, hTetEq k₂, ← hp₅, ← hq₅, ← hr₅, hMapOri idx5 hInjIdx5] at hOri₂
        exact hStdOrient k₁ k₂ p₅ q₅ r₅ hk₁₂ ⟨hOri₁, hOri₂⟩
      · simp only [hsub, ↓reduceIte, List.mem_singleton] at hs₁_emit hs₂_emit
        exact hs_ne (hs₁_emit.trans hs₂_emit.symm)
    · by_cases hv : v_last ∈ ({p, q, r} : Finset (Fin (K.n + 1)))
      · have hSplitOfMem : ∀ (t_r : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
            (s_r : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
            s_r ∈ emit t_r → v_last ∈ zhTetFinset s_r →
            f₀ ⊆ zhTetFinset t_r ∧
              ∃ x ∈ f₀, s_r = zhRefMapTet4 (fc1spgSubstVert x) t_r := by
          intro t_r s_r hsr hvr
          dsimp only [emit] at hsr
          by_cases hsub_r : f₀ ⊆ zhTetFinset t_r
          · simp only [hsub_r, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsr
            refine ⟨hsub_r, ?_⟩
            rcases hsr with rfl | rfl | rfl
            · exact ⟨a, ha_f₀, rfl⟩
            · exact ⟨b, hb_f₀, rfl⟩
            · exact ⟨c, hc_f₀, rfl⟩
          · simp only [hsub_r, ↓reduceIte, List.mem_singleton] at hsr
            subst hsr
            rw [hMapFinset] at hvr
            exact absurd hvr (hLastNotCast _)
        obtain ⟨hsub_a, x_a, hxa_f0, rfl⟩ := hSplitOfMem t_a s₁ hs₁_emit (hpqr_s₁ hv)
        obtain ⟨hsub_b, x_b, hxb_f0, rfl⟩ := hSplitOfMem t_b s₂ hs₂_emit (hpqr_s₂ hv)
        have hx_eq : x_a = x_b := by
          by_contra hx_ne
          let e := preSet ({p, q, r} : Finset (Fin (K.n + 1)))
          have he_img : e.image Fin.castSucc = ({p, q, r} : Finset (Fin (K.n + 1))).erase v_last :=
            hPreImageErase _
          have he2 : e.card = 2 := by
            rw [← Finset.card_image_of_injective e hInjCS, he_img,
              Finset.card_erase_of_mem hv, hpqr_card]
          have he_sub_a : e ⊆ zhTetFinset t_a ∧ x_a ∉ e := by
            rw [← hImageCastSubSubst, ← hMapFinset, he_img]
            exact Finset.Subset.trans (Finset.erase_subset _ _) hpqr_s₁
          have he_sub_b : e ⊆ zhTetFinset t_b ∧ x_b ∉ e := by
            rw [← hImageCastSubSubst, ← hMapFinset, he_img]
            exact Finset.Subset.trans (Finset.erase_subset _ _) hpqr_s₂
          let Q : Finset (Fin K.n) := insert x_a (insert x_b e)
          have hxa_not_ins : x_a ∉ insert x_b e := by simp [hx_ne, he_sub_a.2]
          have hQ_card : Q.card = 4 := by
            dsimp only [Q]
            rw [Finset.card_insert_of_notMem hxa_not_ins,
              Finset.card_insert_of_notMem he_sub_b.2, he2]
          have hQ_a : Q = zhTetFinset t_a :=
            Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hsub_a hxa_f0,
                Finset.insert_subset_iff.mpr ⟨hsub_a hxb_f0, he_sub_a.1⟩⟩)
              (by rw [hCard4K t_a hta, hQ_card])
          have hQ_b : Q = zhTetFinset t_b :=
            Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hsub_b hxa_f0,
                Finset.insert_subset_iff.mpr ⟨hsub_b hxb_f0, he_sub_b.1⟩⟩)
              (by rw [hCard4K t_b htb, hQ_card])
          exact ht_eq (hFinsetInj t_a hta t_b htb (hQ_a.symm.trans hQ_b))
        subst hx_eq
        let pre : Fin (K.n + 1) → Fin K.n := Fin.lastCases x_a id
        have hRightInv : ∀ w' ∈ zhTetFinset (zhRefMapTet4 (fc1spgSubstVert x_a) t_a),
            fc1spgSubstVert x_a (pre w') = w' := by
          intro w'
          refine Fin.lastCases ?_ ?_ w'
          · intro _
            simp [pre, fc1spgSubstVert]
          · intro u hu
            rw [hMapFinset] at hu
            have hu_ne : u ≠ x_a := ((hCastMemSubst _ x_a u).mp hu).2
            simp [pre, fc1spgSubstVert, hu_ne]
        have hp_eq := (hRightInv p (hpqr_s₁ (by simp))).symm
        have hq_eq := (hRightInv q (hpqr_s₁ (by simp))).symm
        have hr_eq := (hRightInv r (hpqr_s₁ (by simp))).symm
        rw [hp_eq, hq_eq, hr_eq, hMapOri (fc1spgSubstVert x_a) (hInjSubst x_a)] at hOri₁ hOri₂
        exact hOrientK t_a hta t_b htb ht_eq (pre p) (pre q) (pre r) ⟨hOri₁, hOri₂⟩
      · have hExCast : ∀ w' ∈ ({p, q, r} : Finset (Fin (K.n + 1))),
            ∃ u : Fin K.n, Fin.castSucc u = w' := by
          intro w'
          refine Fin.lastCases ?_ ?_ w'
          · intro hw'
            exact absurd hw' hv
          · intro u _
            exact ⟨u, rfl⟩
        obtain ⟨x₀, rfl⟩ := hExCast p (by simp)
        obtain ⟨y₀, rfl⟩ := hExCast q (by simp)
        obtain ⟨z₀, rfl⟩ := hExCast r (by simp)
        have hPullCast : ∀ (t_r : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
            (s_r : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
            s_r ∈ emit t_r →
            ({Fin.castSucc x₀, Fin.castSucc y₀, Fin.castSucc z₀} : Finset (Fin (K.n + 1))) ⊆
              zhTetFinset s_r →
            zhTetHasOrientedFace s_r (Fin.castSucc x₀) (Fin.castSucc y₀) (Fin.castSucc z₀) =
              zhTetHasOrientedFace t_r x₀ y₀ z₀ := by
          intro t_r s_r hsr hsub_sr
          have hSubstPull : ∀ target : Fin K.n,
              ({Fin.castSucc x₀, Fin.castSucc y₀, Fin.castSucc z₀} : Finset (Fin (K.n + 1))) ⊆
                zhTetFinset (zhRefMapTet4 (fc1spgSubstVert target) t_r) →
              zhTetHasOrientedFace (zhRefMapTet4 (fc1spgSubstVert target) t_r)
                (Fin.castSucc x₀) (Fin.castSucc y₀) (Fin.castSucc z₀) =
                zhTetHasOrientedFace t_r x₀ y₀ z₀ := by
            intro target hsub_t
            rw [hMapFinset] at hsub_t
            have hx0_ne : x₀ ≠ target :=
              ((hCastMemSubst _ target x₀).mp (hsub_t (by simp))).2
            have hy0_ne : y₀ ≠ target :=
              ((hCastMemSubst _ target y₀).mp (hsub_t (by simp))).2
            have hz0_ne : z₀ ≠ target :=
              ((hCastMemSubst _ target z₀).mp (hsub_t (by simp))).2
            have hx0_eq : Fin.castSucc x₀ = fc1spgSubstVert target x₀ := by
              simp [fc1spgSubstVert, hx0_ne]
            have hy0_eq : Fin.castSucc y₀ = fc1spgSubstVert target y₀ := by
              simp [fc1spgSubstVert, hy0_ne]
            have hz0_eq : Fin.castSucc z₀ = fc1spgSubstVert target z₀ := by
              simp [fc1spgSubstVert, hz0_ne]
            rw [hx0_eq, hy0_eq, hz0_eq, hMapOri (fc1spgSubstVert target) (hInjSubst target)]
          dsimp only [emit] at hsr
          by_cases hsub_r : f₀ ⊆ zhTetFinset t_r
          · simp only [hsub_r, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hsr
            rcases hsr with rfl | rfl | rfl
            · exact hSubstPull a hsub_sr
            · exact hSubstPull b hsub_sr
            · exact hSubstPull c hsub_sr
          · simp only [hsub_r, ↓reduceIte, List.mem_singleton] at hsr
            subst hsr
            exact hMapOri Fin.castSucc hInjCS t_r x₀ y₀ z₀
        rw [hPullCast t_a s₁ hs₁_emit hpqr_s₁] at hOri₁
        rw [hPullCast t_b s₂ hs₂_emit hpqr_s₂] at hOri₂
        exact hOrientK t_a hta t_b htb ht_eq x₀ y₀ z₀ ⟨hOri₁, hOri₂⟩

  exact ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10⟩


theorem fc1spg_surf2_perm_relabel_and_bipyramid : (∀ (N₁ N₂ : ℕ) (g : Fin N₁ → Fin N₂)
       (tris₁ : List (Finset (Fin N₁))) (tris₂ : List (Finset (Fin N₂))),
      Function.Injective g →
      List.Perm tris₂ (tris₁.map (fun f => f.image g)) →
      ((IsClosedCombSurf2 N₁ tris₁ ∧
        IsSimpleGraphConn (surf2Verts N₁ tris₁) tris₁ ∧
        ((surf2Verts N₁ tris₁).card : ℤ) - ((surf2Edges N₁ tris₁).card : ℤ) +
          (tris₁.length : ℤ) = 2) →
       (IsClosedCombSurf2 N₂ tris₂ ∧
        IsSimpleGraphConn (surf2Verts N₂ tris₂) tris₂ ∧
        ((surf2Verts N₂ tris₂).card : ℤ) - ((surf2Edges N₂ tris₂).card : ℤ) +
          (tris₂.length : ℤ) = 2)) ∧
      (IsCombDisk2 N₁ tris₁ →
       IsCombDisk2 N₂ tris₂ ∧
       surf2BdryEdges N₂ tris₂ = (surf2BdryEdges N₁ tris₁).image (fun e => e.image g))) ∧
    (∀ (N : ℕ) (x y z u₁ u₂ : Fin N) (tris : List (Finset (Fin N))),
      ([x, y, z, u₁, u₂] : List (Fin N)).Nodup →
      List.Perm tris [{u₁, y, z}, {u₁, x, z}, {u₁, x, y}, {u₂, y, z}, {u₂, x, z}, {u₂, x, y}] →
      IsClosedCombSurf2 N tris ∧
      IsSimpleGraphConn (surf2Verts N tris) tris ∧
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
        (tris.length : ℤ) = 2) :=
by
  have hPart1 : ∀ (N₁ N₂ : ℕ) (g : Fin N₁ → Fin N₂)
       (tris₁ : List (Finset (Fin N₁))) (tris₂ : List (Finset (Fin N₂))),
      Function.Injective g →
      List.Perm tris₂ (tris₁.map (fun f => f.image g)) →
      ((IsClosedCombSurf2 N₁ tris₁ ∧
        IsSimpleGraphConn (surf2Verts N₁ tris₁) tris₁ ∧
        ((surf2Verts N₁ tris₁).card : ℤ) - ((surf2Edges N₁ tris₁).card : ℤ) +
          (tris₁.length : ℤ) = 2) →
       (IsClosedCombSurf2 N₂ tris₂ ∧
        IsSimpleGraphConn (surf2Verts N₂ tris₂) tris₂ ∧
        ((surf2Verts N₂ tris₂).card : ℤ) - ((surf2Edges N₂ tris₂).card : ℤ) +
          (tris₂.length : ℤ) = 2)) ∧
      (IsCombDisk2 N₁ tris₁ →
       IsCombDisk2 N₂ tris₂ ∧
       surf2BdryEdges N₂ tris₂ = (surf2BdryEdges N₁ tris₁).image (fun e => e.image g)) := by
    intro N₁ N₂ g tris₁ tris₂ hg hPerm
    have hWalkPush : ∀ {P₁ : Finset (Fin N₁) → Prop} {P₂ : Finset (Fin N₂) → Prop},
        (∀ c₁, P₁ c₁ → P₂ (c₁.image g)) →
        ∀ {u₁ v₁ : Fin N₁},
          Relation.ReflTransGen (fun a b => ∃ c₁, P₁ c₁ ∧ a ∈ c₁ ∧ b ∈ c₁) u₁ v₁ →
          Relation.ReflTransGen (fun a b => ∃ c₂, P₂ c₂ ∧ a ∈ c₂ ∧ b ∈ c₂) (g u₁) (g v₁) := by
      intro P₁ P₂ hMap u₁ v₁ hW
      induction hW with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hStep ih =>
        rcases hStep with ⟨c₁, hP₁, hb, hc⟩
        exact ih.tail ⟨c₁.image g, hMap c₁ hP₁,
          Finset.mem_image_of_mem g hb, Finset.mem_image_of_mem g hc⟩
    let vertsOf : ∀ (N : ℕ), List (Finset (Fin N)) → Finset (Fin N) :=
      fun _ C => Finset.univ.filter (fun u => ∃ c ∈ C, u ∈ c)
    have hMemC : ∀ {C₁ : List (Finset (Fin N₁))} {C₂ : List (Finset (Fin N₂))},
        List.Perm C₂ (C₁.map (fun c => c.image g)) →
        ∀ c₂, c₂ ∈ C₂ ↔ ∃ c₁ ∈ C₁, c₁.image g = c₂ := by
      intro C₁ C₂ hPC c₂
      exact hPC.mem_iff.trans List.mem_map
    have hVertsC : ∀ {C₁ : List (Finset (Fin N₁))} {C₂ : List (Finset (Fin N₂))},
        List.Perm C₂ (C₁.map (fun c => c.image g)) →
        vertsOf N₂ C₂ = (vertsOf N₁ C₁).image g := by
      intro C₁ C₂ hPC
      ext u₂
      simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨c₂, hc₂, hu₂⟩
        obtain ⟨c₁, hc₁, rfl⟩ := (hMemC hPC c₂).mp hc₂
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
        exact ⟨u₁, ⟨c₁, hc₁, hu₁⟩, rfl⟩
      · rintro ⟨u₁, ⟨c₁, hc₁, hu₁⟩, rfl⟩
        exact ⟨c₁.image g, (hMemC hPC _).mpr ⟨c₁, hc₁, rfl⟩, Finset.mem_image_of_mem g hu₁⟩
    have hSubMultC : ∀ {C₁ : List (Finset (Fin N₁))} {C₂ : List (Finset (Fin N₂))},
        List.Perm C₂ (C₁.map (fun c => c.image g)) →
        ∀ s₁ : Finset (Fin N₁),
          (C₂.filter (fun c₂ => decide (s₁.image g ⊆ c₂))).length =
          (C₁.filter (fun c₁ => decide (s₁ ⊆ c₁))).length := by
      intro C₁ C₂ hPC s₁
      rw [(hPC.filter _).length_eq, List.filter_map, List.length_map]
      congr 2
      funext c₁
      simp [Finset.image_subset_image_iff hg]
    have hDegC : ∀ {C₁ : List (Finset (Fin N₁))} {C₂ : List (Finset (Fin N₂))},
        List.Perm C₂ (C₁.map (fun c => c.image g)) →
        ∀ u₁ : Fin N₁,
          (C₂.filter (fun c₂ => decide (g u₁ ∈ c₂))).length =
          (C₁.filter (fun c₁ => decide (u₁ ∈ c₁))).length := by
      intro C₁ C₂ hPC u₁
      rw [(hPC.filter _).length_eq, List.filter_map, List.length_map]
      congr 2
      funext c₁
      simp [hg.mem_finset_image]
    have hConnC : ∀ {C₁ : List (Finset (Fin N₁))} {C₂ : List (Finset (Fin N₂))},
        List.Perm C₂ (C₁.map (fun c => c.image g)) →
        IsSimpleGraphConn (vertsOf N₁ C₁) C₁ →
        IsSimpleGraphConn (vertsOf N₂ C₂) C₂ := by
      intro C₁ C₂ hPC ⟨hNe₁, hW₁⟩
      have hV := hVertsC hPC
      refine ⟨hV ▸ hNe₁.image g, ?_⟩
      intro u₂ hu₂ v₂ hv₂
      rw [hV] at hu₂ hv₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hv₂
      exact hWalkPush (fun c₁ hc₁ => (hMemC hPC _).mpr ⟨c₁, hc₁, rfl⟩) (hW₁ u₁ hu₁ v₁ hv₁)
    have hVertsEq : surf2Verts N₂ tris₂ = (surf2Verts N₁ tris₁).image g := hVertsC hPerm
    have hVertsCard : (surf2Verts N₂ tris₂).card = (surf2Verts N₁ tris₁).card := by
      rw [hVertsEq, Finset.card_image_of_injective _ hg]
    have hLenEq : tris₂.length = tris₁.length :=
      hPerm.length_eq.trans (List.length_map _)
    have hEdgesEq : surf2Edges N₂ tris₂ = (surf2Edges N₁ tris₁).image (fun e => e.image g) := by
      ext e₂
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hCard₂, f₂, hf₂, hSub₂⟩
        obtain ⟨f₁, hf₁, rfl⟩ := (hMemC hPerm f₂).mp hf₂
        let e₁ : Finset (Fin N₁) := f₁.filter (fun u => g u ∈ e₂)
        have he₁_img : e₁.image g = e₂ := by
          ext w
          simp only [e₁, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨u, ⟨_, hgu⟩, rfl⟩
            exact hgu
          · intro hw
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hSub₂ hw)
            exact ⟨u, ⟨hu, hw⟩, rfl⟩
        have he₁_card : e₁.card = 2 := by
          rw [← Finset.card_image_of_injective e₁ hg, he₁_img]
          exact hCard₂
        exact ⟨e₁, ⟨he₁_card, f₁, hf₁, Finset.filter_subset _ f₁⟩, he₁_img⟩
      · rintro ⟨e₁, ⟨hCard₁, f₁, hf₁, hSub₁⟩, rfl⟩
        exact ⟨(Finset.card_image_of_injective e₁ hg).trans hCard₁,
          f₁.image g, (hMemC hPerm _).mpr ⟨f₁, hf₁, rfl⟩,
          Finset.image_subset_image hSub₁⟩
    have hInjImg : Function.Injective (fun e : Finset (Fin N₁) => e.image g) :=
      Finset.image_injective hg
    have hEdgesCard : (surf2Edges N₂ tris₂).card = (surf2Edges N₁ tris₁).card := by
      rw [hEdgesEq, Finset.card_image_of_injective _ hInjImg]
    have hBdryEdgesEq :
        surf2BdryEdges N₂ tris₂ = (surf2BdryEdges N₁ tris₁).image (fun e => e.image g) := by
      simp only [surf2BdryEdges, hEdgesEq, Finset.filter_image]
      congr 1
      refine Finset.filter_congr ?_
      intro e₁ _
      rw [hSubMultC hPerm e₁]
    have hBdryVertIff : ∀ v₁ : Fin N₁,
        (∃ e₂ ∈ surf2BdryEdges N₂ tris₂, g v₁ ∈ e₂) ↔
        (∃ e₁ ∈ surf2BdryEdges N₁ tris₁, v₁ ∈ e₁) := by
      intro v₁
      rw [hBdryEdgesEq]
      constructor
      · rintro ⟨e₂, he₂, hgv₁⟩
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₂
        exact ⟨e₁, he₁, hg.mem_finset_image.mp hgv₁⟩
      · rintro ⟨e₁, he₁, hv₁⟩
        exact ⟨e₁.image g, Finset.mem_image_of_mem _ he₁, Finset.mem_image_of_mem g hv₁⟩
    have hLkPerm : ∀ v₁ : Fin N₁,
        List.Perm
          ((tris₂.filter (fun f => decide (g v₁ ∈ f))).map (fun f => f \ {g v₁}))
          (((tris₁.filter (fun f => decide (v₁ ∈ f))).map (fun f => f \ {v₁})).map
            (fun s => s.image g)) := by
      intro v₁
      have hP1 := (hPerm.filter (fun f => decide (g v₁ ∈ f))).map (fun f => f \ {g v₁})
      have hEqRhs :
          ((tris₁.map (fun f => f.image g)).filter (fun f => decide (g v₁ ∈ f))).map
            (fun f => f \ {g v₁}) =
          (((tris₁.filter (fun f => decide (v₁ ∈ f))).map (fun f => f \ {v₁})).map
            (fun s => s.image g)) := by
        rw [List.filter_map, List.map_map, List.map_map]
        have hFilt :
            ((fun f => decide (g v₁ ∈ f)) ∘ fun f : Finset (Fin N₁) => f.image g) =
            (fun f => decide (v₁ ∈ f)) := by
          funext f
          simp [hg.mem_finset_image]
        rw [hFilt]
        congr 1
        funext f
        dsimp only [Function.comp_apply]
        rw [Finset.image_sdiff _ _ hg, Finset.image_singleton]
      rwa [hEqRhs] at hP1
    have hNe2 : tris₁ ≠ [] → tris₂ ≠ [] := by
      intro hNe₁ hNil₂
      have h0 : tris₁.length = 0 := by rw [← hLenEq, hNil₂]; rfl
      exact hNe₁ (List.eq_nil_of_length_eq_zero h0)
    have hNd2 : tris₁.Nodup → tris₂.Nodup :=
      fun hNd₁ => hPerm.nodup_iff.mpr (hNd₁.map hInjImg)
    have hCard3_2 : (∀ f ∈ tris₁, f.card = 3) → (∀ f ∈ tris₂, f.card = 3) := by
      intro hC₁ f₂ hf₂
      obtain ⟨f₁, hf₁, rfl⟩ := (hMemC hPerm f₂).mp hf₂
      exact (Finset.card_image_of_injective f₁ hg).trans (hC₁ f₁ hf₁)
    constructor
    · rintro ⟨⟨hNe₁, hNd₁, hC₁, hMult₁, hLk₁⟩, hConn₁, hEuler₁⟩
      refine ⟨⟨hNe2 hNe₁, hNd2 hNd₁, hCard3_2 hC₁, ?_, ?_⟩, hConnC hPerm hConn₁, ?_⟩
      · intro e₂ he₂
        rw [hEdgesEq] at he₂
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₂
        rw [hSubMultC hPerm e₁]
        exact hMult₁ e₁ he₁
      · intro v₂ hv₂
        rw [hVertsEq] at hv₂
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hv₂
        obtain ⟨hLkConn₁, hLkDeg₁⟩ := hLk₁ v₁ hv₁
        have hLP := hLkPerm v₁
        refine ⟨hConnC hLP hLkConn₁, ?_⟩
        intro u₂ hu₂
        change u₂ ∈ vertsOf N₂ _ at hu₂
        rw [hVertsC hLP] at hu₂
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
        rw [hDegC hLP u₁]
        exact hLkDeg₁ u₁ hu₁
      · rw [hVertsCard, hEdgesCard, hLenEq]
        exact hEuler₁
    · rintro ⟨hNe₁, hNd₁, hC₁, hMult₁, hLk₁, hConn₁, hBdryNe₁, hBdryWalk₁, hEuler₁⟩
      refine ⟨⟨hNe2 hNe₁, hNd2 hNd₁, hCard3_2 hC₁, ?_, ?_, hConnC hPerm hConn₁,
        hBdryEdgesEq ▸ hBdryNe₁.image _, ?_, ?_⟩, hBdryEdgesEq⟩
      · intro e₂ he₂
        rw [hEdgesEq] at he₂
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₂
        rw [hSubMultC hPerm e₁]
        exact hMult₁ e₁ he₁
      · intro v₂ hv₂
        rw [hVertsEq] at hv₂
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hv₂
        obtain ⟨hLkConn₁, hLkBdry₁, hLkInt₁⟩ := hLk₁ v₁ hv₁
        have hLP := hLkPerm v₁
        refine ⟨hConnC hLP hLkConn₁, ?_, ?_⟩
        · intro hEx₂
          obtain ⟨hCardDeg1, hDeg12⟩ := hLkBdry₁ ((hBdryVertIff v₁).mp hEx₂)
          constructor
          · change ((vertsOf N₂ _).filter _).card = 2
            rw [hVertsC hLP, Finset.filter_image, Finset.card_image_of_injective _ hg]
            have hFC :
                (vertsOf N₁ ((tris₁.filter (fun f => decide (v₁ ∈ f))).map (fun f => f \ {v₁}))).filter
                  (fun u₁ => (((tris₂.filter (fun f => decide (g v₁ ∈ f))).map
                    (fun f => f \ {g v₁})).filter (fun s => decide (g u₁ ∈ s))).length = 1) =
                (vertsOf N₁ ((tris₁.filter (fun f => decide (v₁ ∈ f))).map (fun f => f \ {v₁}))).filter
                  (fun u₁ => (((tris₁.filter (fun f => decide (v₁ ∈ f))).map
                    (fun f => f \ {v₁})).filter (fun s => decide (u₁ ∈ s))).length = 1) := by
              refine Finset.filter_congr ?_
              intro u₁ _
              rw [hDegC hLP u₁]
            rw [hFC]
            exact hCardDeg1
          · intro u₂ hu₂
            change u₂ ∈ vertsOf N₂ _ at hu₂
            rw [hVertsC hLP] at hu₂
            obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
            rw [hDegC hLP u₁]
            exact hDeg12 u₁ hu₁
        · intro hNotEx₂ u₂ hu₂
          have hNotEx₁ : ¬ ∃ e₁ ∈ surf2BdryEdges N₁ tris₁, v₁ ∈ e₁ :=
            fun hEx₁ => hNotEx₂ ((hBdryVertIff v₁).mpr hEx₁)
          change u₂ ∈ vertsOf N₂ _ at hu₂
          rw [hVertsC hLP] at hu₂
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
          rw [hDegC hLP u₁]
          exact hLkInt₁ hNotEx₁ u₁ hu₁
      · intro u₂ ⟨e₂, he₂, hu₂⟩ v₂ ⟨e₂', he₂', hv₂⟩
        rw [hBdryEdgesEq] at he₂ he₂'
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₂
        obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp he₂'
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hv₂
        exact hWalkPush
          (fun c₁ hc₁ => hBdryEdgesEq ▸ Finset.mem_image_of_mem _ hc₁)
          (hBdryWalk₁ u₁ ⟨e₁, he₁, hu₁⟩ v₁ ⟨e₁', he₁', hv₁⟩)
      · rw [hVertsCard, hEdgesCard, hLenEq]
        exact hEuler₁
  have hHubConn : ∀ {n : ℕ} (V : Finset (Fin n)) (E : List (Finset (Fin n))) (h : Fin n),
      h ∈ V →
      (∀ v ∈ V, Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) h v) →
      IsSimpleGraphConn V E := by
    intro n V E h hh hFromHub
    refine ⟨⟨h, hh⟩, ?_⟩
    intro u hu v hv
    have hRev : ∀ {x : Fin n},
        Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) h x →
        Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) x h := by
      intro x hx
      induction hx with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hStep ih =>
        rcases hStep with ⟨c, hc, ha, hb⟩
        exact (Relation.ReflTransGen.single ⟨c, hc, hb, ha⟩).trans ih
    exact (hRev (hFromHub u hu)).trans (hFromHub v hv)
  let bip5 : List (Finset (Fin 5)) :=
    [{3, 1, 2}, {3, 0, 2}, {3, 0, 1}, {4, 1, 2}, {4, 0, 2}, {4, 0, 1}]
  have hBipDec :
      bip5 ≠ [] ∧
      bip5.Nodup ∧
      (∀ f ∈ bip5, f.card = 3) ∧
      (∀ e ∈ surf2Edges 5 bip5, (bip5.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      (∀ v ∈ surf2Verts 5 bip5,
        let lkEdges := (bip5.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((surf2Verts 5 bip5).card : ℤ) - ((surf2Edges 5 bip5).card : ℤ) +
        (bip5.length : ℤ) = 2 := by
    decide
  have hBipConn : IsSimpleGraphConn (surf2Verts 5 bip5) bip5 := by
    refine hHubConn _ _ 0 (by decide) ?_
    intro u _
    fin_cases u
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨{3, 0, 1}, by decide, by decide, by decide⟩
    · exact Relation.ReflTransGen.single ⟨{3, 0, 2}, by decide, by decide, by decide⟩
    · exact Relation.ReflTransGen.single ⟨{3, 0, 1}, by decide, by decide, by decide⟩
    · exact Relation.ReflTransGen.single ⟨{4, 0, 1}, by decide, by decide, by decide⟩
  have hBipLkConn : ∀ v ∈ surf2Verts 5 bip5,
      let lkEdges := (bip5.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro v _
    fin_cases v
    · refine hHubConn _ _ 3 (by decide) ?_
      intro u hu
      fin_cases u
      · exfalso; revert hu; decide
      · exact Relation.ReflTransGen.single ⟨{3, 1}, by decide, by decide, by decide⟩
      · exact Relation.ReflTransGen.single ⟨{3, 2}, by decide, by decide, by decide⟩
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single (b := (1 : Fin 5))
            ⟨{3, 1}, by decide, by decide, by decide⟩).tail
          ⟨{4, 1}, by decide, by decide, by decide⟩
    · refine hHubConn _ _ 3 (by decide) ?_
      intro u hu
      fin_cases u
      · exact Relation.ReflTransGen.single ⟨{3, 0}, by decide, by decide, by decide⟩
      · exfalso; revert hu; decide
      · exact Relation.ReflTransGen.single ⟨{3, 2}, by decide, by decide, by decide⟩
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single (b := (0 : Fin 5))
            ⟨{3, 0}, by decide, by decide, by decide⟩).tail
          ⟨{4, 0}, by decide, by decide, by decide⟩
    · refine hHubConn _ _ 3 (by decide) ?_
      intro u hu
      fin_cases u
      · exact Relation.ReflTransGen.single ⟨{3, 0}, by decide, by decide, by decide⟩
      · exact Relation.ReflTransGen.single ⟨{3, 1}, by decide, by decide, by decide⟩
      · exfalso; revert hu; decide
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single (b := (0 : Fin 5))
            ⟨{3, 0}, by decide, by decide, by decide⟩).tail
          ⟨{4, 0}, by decide, by decide, by decide⟩
    · refine hHubConn _ _ 0 (by decide) ?_
      intro u hu
      fin_cases u
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨{0, 1}, by decide, by decide, by decide⟩
      · exact Relation.ReflTransGen.single ⟨{0, 2}, by decide, by decide, by decide⟩
      · exfalso; revert hu; decide
      · exfalso; revert hu; decide
    · refine hHubConn _ _ 0 (by decide) ?_
      intro u hu
      fin_cases u
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨{0, 1}, by decide, by decide, by decide⟩
      · exact Relation.ReflTransGen.single ⟨{0, 2}, by decide, by decide, by decide⟩
      · exfalso; revert hu; decide
      · exfalso; revert hu; decide
  have hBipSphere :
      IsClosedCombSurf2 5 bip5 ∧
      IsSimpleGraphConn (surf2Verts 5 bip5) bip5 ∧
      ((surf2Verts 5 bip5).card : ℤ) - ((surf2Edges 5 bip5).card : ℤ) +
        (bip5.length : ℤ) = 2 :=
    ⟨⟨hBipDec.1, hBipDec.2.1, hBipDec.2.2.1, hBipDec.2.2.2.1,
      fun v hv => ⟨hBipLkConn v hv, hBipDec.2.2.2.2.1 v hv⟩⟩,
     hBipConn, hBipDec.2.2.2.2.2⟩
  refine ⟨hPart1, ?_⟩
  intro N x y z u₁ u₂ tris hNodup hPermTris
  let L5 : List (Fin N) := [x, y, z, u₁, u₂]
  have hLen5 : L5.length = 5 := rfl
  let emb5 : Fin 5 → Fin N := fun i => L5[i.val]'(i.isLt.trans_eq hLen5.symm)
  have hInjEmb : Function.Injective emb5 := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hij)
  have hMapBip :
      bip5.map (fun f => f.image emb5) =
      [{u₁, y, z}, {u₁, x, z}, {u₁, x, y}, {u₂, y, z}, {u₂, x, z}, {u₂, x, y}] := by
    simp only [bip5, List.map, Finset.image_insert, Finset.image_singleton]
    rfl
  rw [← hMapBip] at hPermTris
  exact (hPart1 5 N emb5 bip5 tris hInjEmb hPermTris).1 hBipSphere


theorem fc1spg_surf2_tri_and_edge_stellar : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (p : Fin N),
      IsClosedCombSurf2 N tris →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
        (tris.length : ℤ) = 2 →
      p ∉ surf2Verts N tris →
      ((∀ (x y z : Fin N) (tris' : List (Finset (Fin N))),
          x ≠ y → y ≠ z → z ≠ x →
          ({x, y, z} : Finset (Fin N)) ∈ tris →
          List.Perm tris'
            ((tris.erase ({x, y, z} : Finset (Fin N))) ++ [{p, x, y}, {p, y, z}, {p, z, x}]) →
          IsClosedCombSurf2 N tris' ∧
          IsSimpleGraphConn (surf2Verts N tris') tris' ∧
          ((surf2Verts N tris').card : ℤ) - ((surf2Edges N tris').card : ℤ) +
            (tris'.length : ℤ) = 2) ∧
       (∀ (y z : Fin N) (tris' : List (Finset (Fin N))),
          y ≠ z →
          ({y, z} : Finset (Fin N)) ∈ surf2Edges N tris →
          List.Perm tris'
            ((tris.filter (fun g => !decide (({y, z} : Finset (Fin N)) ⊆ g))) ++
             (tris.filter (fun g => decide (({y, z} : Finset (Fin N)) ⊆ g))).flatMap
               (fun g => [insert p (g \ {y}), insert p (g \ {z})])) →
          IsClosedCombSurf2 N tris' ∧
          IsSimpleGraphConn (surf2Verts N tris') tris' ∧
          ((surf2Verts N tris').card : ℤ) - ((surf2Edges N tris').card : ℤ) +
            (tris'.length : ℤ) = 2)) :=
by
  intro N tris p hClosed hConn hEuler hp
  rcases hClosed with ⟨_, hNodup, hCard3, hEdgeMult, hLinks⟩

  
  
  
  have hVertOfMem : ∀ {g : Finset (Fin N)} {v : Fin N},
      g ∈ tris → v ∈ g → v ∈ surf2Verts N tris := by
    intro g v hg hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, g, hg, hv⟩

  have hNotInTri : ∀ g ∈ tris, p ∉ g := by
    intro g hg hp_in
    exact hp (hVertOfMem hg hp_in)

  have hNotInEdge : ∀ e ∈ surf2Edges N tris, p ∉ e := by
    intro e he hp_in
    obtain ⟨_, _, g, hg, he_sub⟩ := Finset.mem_filter.mp he
    exact hNotInTri g hg (he_sub hp_in)

  have hCardTriple : ∀ {a b c : Fin N},
      a ≠ b → b ≠ c → c ≠ a → ({a, b, c} : Finset (Fin N)).card = 3 := by
    intro a b c hab hbc hca
    have ha_not : a ∉ ({b, c} : Finset (Fin N)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hca.symm⟩
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]

  have hPairPInj : ∀ {u v : Fin N},
      u ≠ p → v ≠ p → (({p, u} : Finset (Fin N)) = {p, v} ↔ u = v) := by
    intro u v hup hvp
    constructor
    · intro hEq
      have h1 : (({p, u} : Finset (Fin N)).erase p) = (({p, v} : Finset (Fin N)).erase p) :=
        congrArg (fun s => s.erase p) hEq
      have hp_nu : p ∉ ({u} : Finset (Fin N)) := Finset.notMem_singleton.mpr hup.symm
      have hp_nv : p ∉ ({v} : Finset (Fin N)) := Finset.notMem_singleton.mpr hvp.symm
      rw [Finset.erase_insert hp_nu, Finset.erase_insert hp_nv] at h1
      exact Finset.singleton_injective h1
    · intro hEq
      rw [hEq]

  have hSdiff1 : ∀ {a b c : Fin N},
      a ≠ b → a ≠ c → ({a, b, c} : Finset (Fin N)) \ {a} = {b, c} := by
    intro a b c hab hac
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hna⟩
      rcases hw with hw | hw | hw
      · exact False.elim (hna hw)
      · exact Or.inl hw
      · exact Or.inr hw
    · rintro (hw | hw)
      · exact ⟨Or.inr (Or.inl hw), by rw [hw]; exact hab.symm⟩
      · exact ⟨Or.inr (Or.inr hw), by rw [hw]; exact hac.symm⟩

  have hSdiff2 : ∀ {a b c : Fin N},
      b ≠ a → b ≠ c → ({a, b, c} : Finset (Fin N)) \ {b} = {a, c} := by
    intro a b c hba hbc
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hnb⟩
      rcases hw with hw | hw | hw
      · exact Or.inl hw
      · exact False.elim (hnb hw)
      · exact Or.inr hw
    · rintro (hw | hw)
      · exact ⟨Or.inl hw, by rw [hw]; exact hba.symm⟩
      · exact ⟨Or.inr (Or.inr hw), by rw [hw]; exact hbc.symm⟩

  have hSdiff3 : ∀ {a b c : Fin N},
      c ≠ a → c ≠ b → ({a, b, c} : Finset (Fin N)) \ {c} = {a, b} := by
    intro a b c hca hcb
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hnc⟩
      rcases hw with hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr hw
      · exact False.elim (hnc hw)
    · rintro (hw | hw)
      · exact ⟨Or.inl hw, by rw [hw]; exact hca.symm⟩
      · exact ⟨Or.inr (Or.inl hw), by rw [hw]; exact hcb.symm⟩

  have hSub2of3 : ∀ {e : Finset (Fin N)} {a b c : Fin N},
      a ≠ b → b ≠ c → c ≠ a → e.card = 2 → e ⊆ ({a, b, c} : Finset (Fin N)) →
      e = {a, b} ∨ e = {b, c} ∨ e = {c, a} := by
    intro e a b c hab hbc hca he2 he_sub
    let T : Finset (Fin N) := {a, b, c}
    have hT3 : T.card = 3 := hCardTriple hab hbc hca
    have hDisj : Disjoint (T \ e) e :=
      Finset.disjoint_left.mpr (fun u hu => (Finset.mem_sdiff.mp hu).2)
    have hCard1 : (T \ e).card = 1 := by
      have hU := Finset.card_union_of_disjoint hDisj
      rw [Finset.sdiff_union_of_subset he_sub, hT3, he2] at hU
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hCard1
    have hw_mem : w ∈ T \ e := by rw [hw_eq]; exact Finset.mem_singleton_self w
    obtain ⟨hw_T, hw_not_e⟩ := Finset.mem_sdiff.mp hw_mem
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw_T
    rcases hw_T with hwa | hwb | hwc
    · right; left
      rw [hwa] at hw_not_e
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Finset.card_pair hbc, he2])
      have huT := he_sub hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT ⊢
      rcases huT with hua | h1 | h2
      · exact False.elim (hw_not_e (hua ▸ hu))
      · exact Or.inl h1
      · exact Or.inr h2
    · right; right
      rw [hwb] at hw_not_e
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Finset.card_pair hca, he2])
      have huT := he_sub hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT ⊢
      rcases huT with h1 | hub | h2
      · exact Or.inr h1
      · exact False.elim (hw_not_e (hub ▸ hu))
      · exact Or.inl h2
    · left
      rw [hwc] at hw_not_e
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Finset.card_pair hab, he2])
      have huT := he_sub hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT ⊢
      rcases huT with h1 | h2 | huc
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hw_not_e (huc ▸ hu))

  have hMonoWalk : ∀ {R₁ R₂ : Fin N → Fin N → Prop},
      (∀ a b, R₁ a b → Relation.ReflTransGen R₂ a b) →
      ∀ {u v}, Relation.ReflTransGen R₁ u v → Relation.ReflTransGen R₂ u v := by
    intro R₁ R₂ hImp u v hW
    induction hW using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hStep _ ih => exact Relation.ReflTransGen.trans (hImp _ _ hStep) ih

  have hSymWalk : ∀ {R : Fin N → Fin N → Prop},
      (∀ a b, R a b → R b a) →
      ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
    intro R hSym u v hW
    induction hW using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hStep _ ih =>
        exact Relation.ReflTransGen.trans ih (Relation.ReflTransGen.single (hSym _ _ hStep))

  have hErasePermOfCons : ∀ {E L : List (Finset (Fin N))} {s₀ : Finset (Fin N)},
      List.Perm E (s₀ :: L) → List.Perm L (E.erase s₀) := by
    intro E L s₀ hP
    have hs₀ : s₀ ∈ E := hP.mem_iff.mpr List.mem_cons_self
    exact (hP.symm.trans (List.perm_cons_erase hs₀)).cons_inv

  have hPerm3Rot : ∀ {α : Type} (a b c : α), List.Perm [a, b, c] [b, c, a] := by
    intro α a b c
    exact (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))

  have hMapIdOn : ∀ {α : Type} (l : List α) (f : α → α),
      (∀ x ∈ l, f x = x) → l.map f = l := by
    intro α l f hf
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, hf a List.mem_cons_self,
          ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]

  have hFilterNil : ∀ {α : Type} (l : List α) (P : α → Prop) [DecidablePred P],
      (∀ x ∈ l, ¬ P x) → l.filter (fun x => decide (P x)) = [] := by
    intro α l P _ hNo
    exact List.filter_eq_nil_iff.mpr (fun x hx hdec => hNo x hx (of_decide_eq_true hdec))

  
  
  
  let lkV : List (Finset (Fin N)) → Finset (Fin N) :=
    fun E => Finset.univ.filter (fun u => ∃ s ∈ E, u ∈ s)
  let IsValid1D : List (Finset (Fin N)) → Prop :=
    fun E => IsSimpleGraphConn (lkV E) E ∧
      ∀ u ∈ lkV E, (E.filter (fun s => decide (u ∈ s))).length = 2
  let lkE : List (Finset (Fin N)) → Fin N → List (Finset (Fin N)) :=
    fun L v => (L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  have lkE_def : ∀ L v, lkE L v = (L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) :=
    fun _ _ => rfl

  have h1DPermRelabel : ∀ (g : Fin N → Fin N) (E₁ E₂ : List (Finset (Fin N))),
      Function.Injective g →
      List.Perm E₂ (E₁.map (fun s => s.image g)) →
      IsValid1D E₁ → IsValid1D E₂ := by
    intro g E₁ E₂ hg hP ⟨⟨hNe₁, hConn₁⟩, hDeg₁⟩
    have hV : lkV E₂ = (lkV E₁).image g := by
      ext w
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        hP.mem_iff, List.mem_map]
      constructor
      · rintro ⟨s₂, ⟨s₁, hs₁, rfl⟩, hw⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨u, ⟨s₁, hs₁, hu⟩, rfl⟩
      · rintro ⟨u, ⟨s₁, hs₁, hu⟩, rfl⟩
        exact ⟨s₁.image g, ⟨s₁, hs₁, rfl⟩, Finset.mem_image_of_mem g hu⟩
    refine ⟨⟨by rw [hV]; exact hNe₁.image g, ?_⟩, ?_⟩
    · have hPush : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun x y => ∃ s ∈ E₁, x ∈ s ∧ y ∈ s) a b →
          Relation.ReflTransGen (fun x y => ∃ s ∈ E₂, x ∈ s ∧ y ∈ s) (g a) (g b) := by
        intro a b hW
        induction hW using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hStep _ ih =>
            rcases hStep with ⟨s₁, hs₁, ha, hb⟩
            have hs₂ : s₁.image g ∈ E₂ :=
              hP.mem_iff.mpr (List.mem_map.mpr ⟨s₁, hs₁, rfl⟩)
            exact Relation.ReflTransGen.head
              ⟨s₁.image g, hs₂, Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
      intro w₁ hw₁ w₂ hw₂
      rw [hV] at hw₁ hw₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
      exact hPush (hConn₁ u₁ hu₁ u₂ hu₂)
    · intro w hw
      rw [hV] at hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      rw [(hP.filter _).length_eq, List.filter_map, List.length_map]
      have hPredEq : ((fun s : Finset (Fin N) => decide (g u ∈ s)) ∘ (fun s => s.image g)) =
          (fun s : Finset (Fin N) => decide (u ∈ s)) := by
        funext s
        simp only [Function.comp_apply, Finset.mem_image, hg.eq_iff, exists_eq_right]
      rw [hPredEq]
      exact hDeg₁ u hu

  have h1DPerm : ∀ {E₁ E₂ : List (Finset (Fin N))},
      List.Perm E₂ E₁ → IsValid1D E₁ → IsValid1D E₂ := by
    intro E₁ E₂ hP hV1
    have hMapId : E₁.map (fun s : Finset (Fin N) => s.image id) = E₁ :=
      hMapIdOn E₁ _ (fun s _ => Finset.image_id)
    exact h1DPermRelabel id E₁ E₂ Function.injective_id (hMapId.symm ▸ hP) hV1

  have hLkNodup : ∀ {L : List (Finset (Fin N))},
      L.Nodup → ∀ v : Fin N, (lkE L v).Nodup := by
    intro L hLN v
    refine List.Nodup.map_on ?_ (hLN.filter _)
    intro f₁ hf₁ f₂ hf₂ hEq
    have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv₁).symm
      _ = insert v (f₁ \ {v}) := by rw [← Finset.sdiff_singleton_eq_erase]
      _ = insert v (f₂ \ {v}) := by rw [hEq]
      _ = insert v (f₂.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = f₂ := Finset.insert_erase hv₂

  have hpNotLkV : ∀ v : Fin N, p ∉ lkV (lkE tris v) := by
    intro v hp_in
    obtain ⟨_, s, hs, hp_s⟩ := Finset.mem_filter.mp hp_in
    obtain ⟨f, hf_flt, rfl⟩ := List.mem_map.mp hs
    exact hNotInTri f (List.mem_filter.mp hf_flt).1 (Finset.mem_sdiff.mp hp_s).1

  have h1DBisect : ∀ (E E' : List (Finset (Fin N))) (a b : Fin N),
      a ≠ b → E.Nodup → ({a, b} : Finset (Fin N)) ∈ E → p ∉ lkV E →
      IsValid1D E →
      List.Perm E' ((E.erase ({a, b} : Finset (Fin N))) ++ [{p, a}, {p, b}]) →
      IsValid1D E' := by
    intro E E' a b hab _ hab_mem hp_not ⟨⟨_, hEConn⟩, hEDeg⟩ hP
    let e₀ : Finset (Fin N) := {a, b}
    have e₀_def : e₀ = {a, b} := rfl
    let E_mod : List (Finset (Fin N)) := (E.erase e₀) ++ [{p, a}, {p, b}]
    refine h1DPerm hP ?_
    have hNotInE : ∀ s ∈ E, p ∉ s := by
      intro s hs hps
      exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p, s, hs, hps⟩)
    have ha_V : a ∈ lkV E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, e₀, hab_mem, by simp [e₀]⟩
    have hb_V : b ∈ lkV E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, e₀, hab_mem, by simp [e₀]⟩
    have hpa : p ≠ a := fun h => hp_not (h ▸ ha_V)
    have hpb : p ≠ b := fun h => hp_not (h ▸ hb_V)
    have hV_mod : lkV E_mod = insert p (lkV E) := by
      ext u
      simp only [lkV, E_mod, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨s, hs_er | hs_pa | hs_pb, hu_s⟩
        · exact Or.inr ⟨s, List.mem_of_mem_erase hs_er, hu_s⟩
        · rw [hs_pa] at hu_s
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
          rcases hu_s with hup | hua
          · exact Or.inl hup
          · rw [hua]; exact Or.inr ⟨e₀, hab_mem, by simp [e₀]⟩
        · rw [hs_pb] at hu_s
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
          rcases hu_s with hup | hub
          · exact Or.inl hup
          · rw [hub]; exact Or.inr ⟨e₀, hab_mem, by simp [e₀]⟩
      · rintro (hup | ⟨s, hs, hu_s⟩)
        · rw [hup]
          exact ⟨{p, a}, Or.inr (Or.inl rfl), by simp⟩
        · by_cases hs_eq : s = e₀
          · rw [hs_eq, e₀_def] at hu_s
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
            rcases hu_s with hua | hub
            · rw [hua]; exact ⟨{p, a}, Or.inr (Or.inl rfl), by simp⟩
            · rw [hub]; exact ⟨{p, b}, Or.inr (Or.inr rfl), by simp⟩
          · exact ⟨s, Or.inl ((List.mem_erase_of_ne hs_eq).mpr hs), hu_s⟩
    refine ⟨⟨⟨p, by rw [hV_mod]; exact Finset.mem_insert_self p _⟩, ?_⟩, ?_⟩
    · let R_mod : Fin N → Fin N → Prop := fun x y => ∃ s ∈ E_mod, x ∈ s ∧ y ∈ s
      have hSymR : ∀ x y, R_mod x y → R_mod y x :=
        fun _ _ ⟨s, hs, hx, hy⟩ => ⟨s, hs, hy, hx⟩
      have hStepP : ∀ x ∈ e₀, Relation.ReflTransGen R_mod x p := by
        intro x hx
        rw [e₀_def] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]; exact Relation.ReflTransGen.single ⟨{p, a}, by simp [E_mod], by simp, by simp⟩
        · rw [hxb]; exact Relation.ReflTransGen.single ⟨{p, b}, by simp [E_mod], by simp, by simp⟩
      have hLiftStep : ∀ x y, (∃ s ∈ E, x ∈ s ∧ y ∈ s) → Relation.ReflTransGen R_mod x y := by
        rintro x y ⟨s, hs, hx, hy⟩
        by_cases hs_eq : s = e₀
        · rw [hs_eq] at hx hy
          exact Relation.ReflTransGen.trans (hStepP x hx) (hSymWalk hSymR (hStepP y hy))
        · exact Relation.ReflTransGen.single
            ⟨s, List.mem_append_left _ ((List.mem_erase_of_ne hs_eq).mpr hs), hx, hy⟩
      have hToA : ∀ u ∈ insert p (lkV E), Relation.ReflTransGen R_mod u a := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hup | hu_V
        · rw [hup]; exact Relation.ReflTransGen.single ⟨{p, a}, by simp [E_mod], by simp, by simp⟩
        · exact hMonoWalk hLiftStep (hEConn u hu_V a ha_V)
      intro u hu v hv
      rw [hV_mod] at hu hv
      exact Relation.ReflTransGen.trans (hToA u hu) (hSymWalk hSymR (hToA v hv))
    · intro u hu
      rw [hV_mod] at hu
      rw [List.filter_append, List.length_append]
      rcases Finset.mem_insert.mp hu with hup | hu_V
      · rw [hup]
        have hNil : (E.erase {a, b}).filter (fun s => decide (p ∈ s)) = [] :=
          hFilterNil (E.erase {a, b}) (fun s => p ∈ s)
            (fun s hs => hNotInE s (List.mem_of_mem_erase hs))
        have hp_pa : p ∈ ({p, a} : Finset (Fin N)) := by simp
        have hp_pb : p ∈ ({p, b} : Finset (Fin N)) := by simp
        rw [hNil]
        simp only [List.length_nil, zero_add, List.filter_cons, List.filter_nil,
          decide_eq_true hp_pa, decide_eq_true hp_pb, ↓reduceIte, List.length_cons]
      · have hup : u ≠ p := fun h => hp_not (h ▸ hu_V)
        have hSplitE : (E.filter (fun s => decide (u ∈ s))).length =
            (if decide (u ∈ ({a, b} : Finset (Fin N))) then 1 else 0) +
              ((E.erase {a, b}).filter (fun s => decide (u ∈ s))).length := by
          have hPE' : List.Perm E ({a, b} :: E.erase {a, b}) := List.perm_cons_erase hab_mem
          rw [(hPE'.filter (fun s => decide (u ∈ s))).length_eq, List.filter_cons]
          split_ifs <;> simp [Nat.add_comm]
        have hTotE : (E.filter (fun s => decide (u ∈ s))).length = 2 := hEDeg u hu_V
        by_cases hua : u = a
        · rw [hua] at hSplitE hTotE ⊢
          have ha_e0 : a ∈ ({a, b} : Finset (Fin N)) := by simp
          have ha_pa : a ∈ ({p, a} : Finset (Fin N)) := by simp
          have ha_pb : a ∉ ({p, b} : Finset (Fin N)) := by simp [hpa.symm, hab]
          simp only [decide_eq_true ha_e0, ↓reduceIte] at hSplitE
          simp only [List.filter_cons, List.filter_nil, decide_eq_true ha_pa,
            decide_eq_false ha_pb, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            List.length_nil]
          omega
        · by_cases hub : u = b
          · rw [hub] at hSplitE hTotE ⊢
            have hb_e0 : b ∈ ({a, b} : Finset (Fin N)) := by simp
            have hb_pa : b ∉ ({p, a} : Finset (Fin N)) := by simp [hpb.symm, hab.symm]
            have hb_pb : b ∈ ({p, b} : Finset (Fin N)) := by simp
            simp only [decide_eq_true hb_e0, ↓reduceIte] at hSplitE
            simp only [List.filter_cons, List.filter_nil, decide_eq_false hb_pa,
              decide_eq_true hb_pb, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.length_nil]
            omega
          · have hu_ne0 : u ∉ ({a, b} : Finset (Fin N)) := by simp [hua, hub]
            have hu_pa : u ∉ ({p, a} : Finset (Fin N)) := by simp [hup, hua]
            have hu_pb : u ∉ ({p, b} : Finset (Fin N)) := by simp [hup, hub]
            simp only [decide_eq_false hu_ne0, Bool.false_eq_true, ↓reduceIte, zero_add] at hSplitE
            simp only [List.filter_cons, List.filter_nil, decide_eq_false hu_pa,
              decide_eq_false hu_pb, Bool.false_eq_true, ↓reduceIte, List.length_nil]
            omega

  have h1DCycle3 : ∀ {x y z : Fin N},
      x ≠ y → y ≠ z → z ≠ x → IsValid1D [{x, y}, {y, z}, {z, x}] := by
    intro x y z hxy hyz hzx
    let E₃ : List (Finset (Fin N)) := [{x, y}, {y, z}, {z, x}]
    have hV₃ : lkV E₃ = {x, y, z} := by
      ext u
      simp only [lkV, E₃, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨⟨⟨x, by rw [hV₃]; simp⟩, ?_⟩, ?_⟩
    · let R₃ : Fin N → Fin N → Prop := fun a b => ∃ s ∈ E₃, a ∈ s ∧ b ∈ s
      have hSym₃ : ∀ a b, R₃ a b → R₃ b a := fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
      have hToX : ∀ u ∈ ({x, y, z} : Finset (Fin N)), Relation.ReflTransGen R₃ u x := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hux | huy | huz
        · rw [hux]
        · rw [huy]; exact Relation.ReflTransGen.single ⟨{x, y}, by simp [E₃], by simp, by simp⟩
        · rw [huz]; exact Relation.ReflTransGen.single ⟨{z, x}, by simp [E₃], by simp, by simp⟩
      intro u hu v hv
      rw [hV₃] at hu hv
      exact Relation.ReflTransGen.trans (hToX u hu) (hSymWalk hSym₃ (hToX v hv))
    · intro u hu
      rw [hV₃] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hux | huy | huz
      · rw [hux]
        have h1 : x ∈ ({x, y} : Finset (Fin N)) := by simp
        have h2 : x ∉ ({y, z} : Finset (Fin N)) := by simp [hxy, hzx.symm]
        have h3 : x ∈ ({z, x} : Finset (Fin N)) := by simp
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_false h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil]
      · rw [huy]
        have h1 : y ∈ ({x, y} : Finset (Fin N)) := by simp
        have h2 : y ∈ ({y, z} : Finset (Fin N)) := by simp
        have h3 : y ∉ ({z, x} : Finset (Fin N)) := by simp [hyz, hxy.symm]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_true h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil]
      · rw [huz]
        have h1 : z ∉ ({x, y} : Finset (Fin N)) := by simp [hzx, hyz.symm]
        have h2 : z ∈ ({y, z} : Finset (Fin N)) := by simp
        have h3 : z ∈ ({z, x} : Finset (Fin N)) := by simp
        simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
          decide_eq_true h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil]

  have h1DCycle4 : ∀ {y z w₁ w₂ : Fin N},
      y ≠ z → y ≠ w₁ → y ≠ w₂ → z ≠ w₁ → z ≠ w₂ → w₁ ≠ w₂ →
      IsValid1D [{w₁, z}, {w₁, y}, {w₂, z}, {w₂, y}] := by
    intro y z w₁ w₂ hyz hyw1 hyw2 hzw1 hzw2 hw12
    let E₄ : List (Finset (Fin N)) := [{w₁, z}, {w₁, y}, {w₂, z}, {w₂, y}]
    have hV₄ : lkV E₄ = {w₁, w₂, y, z} := by
      ext u
      simp only [lkV, E₄, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨⟨⟨w₁, by rw [hV₄]; simp⟩, ?_⟩, ?_⟩
    · let R₄ : Fin N → Fin N → Prop := fun a b => ∃ s ∈ E₄, a ∈ s ∧ b ∈ s
      have hSym₄ : ∀ a b, R₄ a b → R₄ b a := fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
      have hToW1 : ∀ u ∈ ({w₁, w₂, y, z} : Finset (Fin N)), Relation.ReflTransGen R₄ u w₁ := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hu1 | hu2 | huy | huz
        · rw [hu1]
        · rw [hu2]
          have hs1 : R₄ w₂ z := ⟨{w₂, z}, by simp [E₄], by simp, by simp⟩
          have hs2 : R₄ z w₁ := ⟨{w₁, z}, by simp [E₄], by simp, by simp⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single hs1) (Relation.ReflTransGen.single hs2)
        · rw [huy]; exact Relation.ReflTransGen.single ⟨{w₁, y}, by simp [E₄], by simp, by simp⟩
        · rw [huz]; exact Relation.ReflTransGen.single ⟨{w₁, z}, by simp [E₄], by simp, by simp⟩
      intro u hu v hv
      rw [hV₄] at hu hv
      exact Relation.ReflTransGen.trans (hToW1 u hu) (hSymWalk hSym₄ (hToW1 v hv))
    · intro u hu
      rw [hV₄] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2 | huy | huz
      · rw [hu1]
        have h1 : w₁ ∈ ({w₁, z} : Finset (Fin N)) := by simp
        have h2 : w₁ ∈ ({w₁, y} : Finset (Fin N)) := by simp
        have h3 : w₁ ∉ ({w₂, z} : Finset (Fin N)) := by simp [hw12, hzw1.symm]
        have h4 : w₁ ∉ ({w₂, y} : Finset (Fin N)) := by simp [hw12, hyw1.symm]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_true h2, decide_eq_false h3, decide_eq_false h4,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      · rw [hu2]
        have h1 : w₂ ∉ ({w₁, z} : Finset (Fin N)) := by simp [hw12.symm, hzw2.symm]
        have h2 : w₂ ∉ ({w₁, y} : Finset (Fin N)) := by simp [hw12.symm, hyw2.symm]
        have h3 : w₂ ∈ ({w₂, z} : Finset (Fin N)) := by simp
        have h4 : w₂ ∈ ({w₂, y} : Finset (Fin N)) := by simp
        simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
          decide_eq_false h2, decide_eq_true h3, decide_eq_true h4,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      · rw [huy]
        have h1 : y ∉ ({w₁, z} : Finset (Fin N)) := by simp [hyw1, hyz]
        have h2 : y ∈ ({w₁, y} : Finset (Fin N)) := by simp
        have h3 : y ∉ ({w₂, z} : Finset (Fin N)) := by simp [hyw2, hyz]
        have h4 : y ∈ ({w₂, y} : Finset (Fin N)) := by simp
        simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
          decide_eq_true h2, decide_eq_false h3, decide_eq_true h4,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      · rw [huz]
        have h1 : z ∈ ({w₁, z} : Finset (Fin N)) := by simp
        have h2 : z ∉ ({w₁, y} : Finset (Fin N)) := by simp [hzw1, hyz.symm]
        have h3 : z ∈ ({w₂, z} : Finset (Fin N)) := by simp
        have h4 : z ∉ ({w₂, y} : Finset (Fin N)) := by simp [hzw2, hyz.symm]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_false h2, decide_eq_true h3, decide_eq_false h4,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]

  have hFinishPerm : ∀ {tris' tris_mod : List (Finset (Fin N))},
      List.Perm tris' tris_mod →
      IsClosedCombSurf2 N tris_mod →
      IsSimpleGraphConn (surf2Verts N tris_mod) tris_mod →
      ((surf2Verts N tris_mod).card : ℤ) - ((surf2Edges N tris_mod).card : ℤ) +
        (tris_mod.length : ℤ) = 2 →
      IsClosedCombSurf2 N tris' ∧
      IsSimpleGraphConn (surf2Verts N tris') tris' ∧
      ((surf2Verts N tris').card : ℤ) - ((surf2Edges N tris').card : ℤ) +
        (tris'.length : ℤ) = 2 := by
    intro tris' tris_mod hP ⟨hNeM, hNodM, hCardM, hMultM, hLkM⟩ ⟨hVNeM, hConnM⟩ hEulerM
    have hVEq : surf2Verts N tris' = surf2Verts N tris_mod := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, hP.mem_iff]
    have hEEq : surf2Edges N tris' = surf2Edges N tris_mod := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hP.mem_iff]
    refine ⟨⟨?_, hP.nodup_iff.mpr hNodM, fun f hf => hCardM f (hP.mem_iff.mp hf), ?_, ?_⟩,
      ⟨hVEq ▸ hVNeM, ?_⟩, ?_⟩
    · intro hNil
      apply hNeM
      exact List.eq_nil_of_length_eq_zero (by rw [← hP.length_eq, hNil]; rfl)
    · intro e he
      rw [(hP.filter _).length_eq]
      exact hMultM e (hEEq ▸ he)
    · intro v hv
      have hvM : v ∈ surf2Verts N tris_mod := hVEq ▸ hv
      have hLkP : List.Perm (lkE tris' v) (lkE tris_mod v) := (hP.filter _).map _
      exact h1DPerm hLkP (hLkM v hvM)
    · intro u hu v hv
      rw [hVEq] at hu hv
      exact hMonoWalk
        (fun a b ⟨c, hc, ha, hb⟩ => Relation.ReflTransGen.single ⟨c, hP.mem_iff.mpr hc, ha, hb⟩)
        (hConnM u hu v hv)
    · rw [hVEq, hEEq, hP.length_eq]
      exact hEulerM

  
  
  
  constructor
  · intro x y z tris' hxy hyz hzx hf₀ hPerm
    let f₀ : Finset (Fin N) := {x, y, z}
    have f₀_def : f₀ = {x, y, z} := rfl
    let tris_tri : List (Finset (Fin N)) :=
      (tris.erase f₀) ++ [{p, x, y}, {p, y, z}, {p, z, x}]
    have tris_tri_def : tris_tri = (tris.erase f₀) ++ [{p, x, y}, {p, y, z}, {p, z, x}] := rfl
    have hx_v : x ∈ surf2Verts N tris := hVertOfMem hf₀ (by simp)
    have hy_v : y ∈ surf2Verts N tris := hVertOfMem hf₀ (by simp)
    have hz_v : z ∈ surf2Verts N tris := hVertOfMem hf₀ (by simp)
    have hpx : p ≠ x := fun h => hp (h ▸ hx_v)
    have hpy : p ≠ y := fun h => hp (h ▸ hy_v)
    have hpz : p ≠ z := fun h => hp (h ▸ hz_v)
    have hPf₀ : List.Perm tris (f₀ :: tris.erase f₀) := List.perm_cons_erase hf₀

    have hNe_tri : tris_tri ≠ [] := by simp [tris_tri]
    have hNodup_tri : tris_tri.Nodup := by
      refine List.Nodup.append (hNodup.erase f₀) ?_ ?_
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun hEq => ?_, fun hEq => ?_⟩
          · have hx_in : x ∈ ({p, x, y} : Finset (Fin N)) := by simp
            rw [hEq] at hx_in
            simp [hpx.symm, hxy, hzx.symm] at hx_in
          · have hy_in : y ∈ ({p, x, y} : Finset (Fin N)) := by simp
            rw [hEq] at hy_in
            simp [hpy.symm, hyz, hxy.symm] at hy_in
        · simp only [List.mem_singleton]
          intro hEq
          have hy_in : y ∈ ({p, y, z} : Finset (Fin N)) := by simp
          rw [hEq] at hy_in
          simp [hpy.symm, hyz, hxy.symm] at hy_in
      · intro g hg hg'
        have hp_not_g : p ∉ g := hNotInTri g (List.mem_of_mem_erase hg)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with h1 | h2 | h3
        · rw [h1] at hp_not_g; exact hp_not_g (by simp)
        · rw [h2] at hp_not_g; exact hp_not_g (by simp)
        · rw [h3] at hp_not_g; exact hp_not_g (by simp)

    have hCard3_tri : ∀ f ∈ tris_tri, f.card = 3 := by
      intro f hf
      rcases List.mem_append.mp hf with hf_er | hf_suf
      · exact hCard3 f (List.mem_of_mem_erase hf_er)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_suf
        rcases hf_suf with h1 | h2 | h3
        · rw [h1]; exact hCardTriple hpx hxy hpy.symm
        · rw [h2]; exact hCardTriple hpy hyz hpz.symm
        · rw [h3]; exact hCardTriple hpz hzx hpx.symm

    have hLen_tri : tris_tri.length = tris.length + 2 := by
      have hL0 := hPf₀.length_eq
      simp only [List.length_cons] at hL0
      rw [tris_tri_def, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega

    have hVerts_tri : surf2Verts N tris_tri = insert p (surf2Verts N tris) := by
      ext v
      simp only [surf2Verts, tris_tri, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨g, hg_er | hg1 | hg2 | hg3, hv_g⟩
        · exact Or.inr ⟨g, List.mem_of_mem_erase hg_er, hv_g⟩
        · rw [hg1] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvx | hvy
          · exact Or.inl hvp
          · rw [hvx]; exact Or.inr ⟨f₀, hf₀, by simp [f₀]⟩
          · rw [hvy]; exact Or.inr ⟨f₀, hf₀, by simp [f₀]⟩
        · rw [hg2] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvy | hvz
          · exact Or.inl hvp
          · rw [hvy]; exact Or.inr ⟨f₀, hf₀, by simp [f₀]⟩
          · rw [hvz]; exact Or.inr ⟨f₀, hf₀, by simp [f₀]⟩
        · rw [hg3] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvz | hvx
          · exact Or.inl hvp
          · rw [hvz]; exact Or.inr ⟨f₀, hf₀, by simp [f₀]⟩
          · rw [hvx]; exact Or.inr ⟨f₀, hf₀, by simp [f₀]⟩
      · rintro (hvp | ⟨g, hg, hv_g⟩)
        · rw [hvp]; exact ⟨{p, x, y}, Or.inr (Or.inl rfl), by simp⟩
        · by_cases hg_eq : g = f₀
          · rw [hg_eq, f₀_def] at hv_g
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
            rcases hv_g with hvx | hvy | hvz
            · rw [hvx]; exact ⟨{p, x, y}, Or.inr (Or.inl rfl), by simp⟩
            · rw [hvy]; exact ⟨{p, x, y}, Or.inr (Or.inl rfl), by simp⟩
            · rw [hvz]; exact ⟨{p, y, z}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
          · exact ⟨g, Or.inl ((List.mem_erase_of_ne hg_eq).mpr hg), hv_g⟩

    have hCardV_tri : (surf2Verts N tris_tri).card = (surf2Verts N tris).card + 1 := by
      rw [hVerts_tri, Finset.card_insert_of_notMem hp]

    have hConn_tri : IsSimpleGraphConn (surf2Verts N tris_tri) tris_tri := by
      refine ⟨⟨p, by rw [hVerts_tri]; exact Finset.mem_insert_self p _⟩, ?_⟩
      let R_tri : Fin N → Fin N → Prop := fun a b => ∃ c ∈ tris_tri, a ∈ c ∧ b ∈ c
      have hSym_tri : ∀ a b, R_tri a b → R_tri b a :=
        fun _ _ ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩
      have hStepP : ∀ a ∈ f₀, Relation.ReflTransGen R_tri a p := by
        intro a ha
        rw [f₀_def] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hax | hay | haz
        · rw [hax]; exact Relation.ReflTransGen.single ⟨{p, x, y}, by simp [tris_tri], by simp, by simp⟩
        · rw [hay]; exact Relation.ReflTransGen.single ⟨{p, x, y}, by simp [tris_tri], by simp, by simp⟩
        · rw [haz]; exact Relation.ReflTransGen.single ⟨{p, y, z}, by simp [tris_tri], by simp, by simp⟩
      have hLift : ∀ a b, (∃ g ∈ tris, a ∈ g ∧ b ∈ g) → Relation.ReflTransGen R_tri a b := by
        rintro a b ⟨g, hg, ha, hb⟩
        by_cases hg_eq : g = f₀
        · rw [hg_eq] at ha hb
          exact Relation.ReflTransGen.trans (hStepP a ha) (hSymWalk hSym_tri (hStepP b hb))
        · exact Relation.ReflTransGen.single
            ⟨g, List.mem_append_left _ ((List.mem_erase_of_ne hg_eq).mpr hg), ha, hb⟩
      have hToX : ∀ u ∈ insert p (surf2Verts N tris), Relation.ReflTransGen R_tri u x := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hup | hu_v
        · rw [hup]; exact Relation.ReflTransGen.single ⟨{p, x, y}, by simp [tris_tri], by simp, by simp⟩
        · exact hMonoWalk hLift (hConn.2 u hu_v x hx_v)
      intro u hu v hv
      rw [hVerts_tri] at hu hv
      exact Relation.ReflTransGen.trans (hToX u hu) (hSymWalk hSym_tri (hToX v hv))

    let S_A : Finset (Finset (Fin N)) := {{p, x}, {p, y}, {p, z}}
    have hCard_SA : S_A.card = 3 := by
      have h1 : ({p, x} : Finset (Fin N)) ∉ ({{p, y}, {p, z}} : Finset (Finset (Fin N))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxy ((hPairPInj hpx.symm hpy.symm).mp h),
               fun h => hzx.symm ((hPairPInj hpx.symm hpz.symm).mp h)⟩
      have h2 : ({p, y} : Finset (Fin N)) ≠ {p, z} :=
        fun h => hyz ((hPairPInj hpy.symm hpz.symm).mp h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

    have hDisj_SA : Disjoint (surf2Edges N tris) S_A := by
      refine Finset.disjoint_left.mpr (fun e he he_SA => ?_)
      have hp_not_e := hNotInEdge e he
      simp only [S_A, Finset.mem_insert, Finset.mem_singleton] at he_SA
      rcases he_SA with h1 | h2 | h3
      · rw [h1] at hp_not_e; exact hp_not_e (by simp)
      · rw [h2] at hp_not_e; exact hp_not_e (by simp)
      · rw [h3] at hp_not_e; exact hp_not_e (by simp)

    have hEdges_tri : surf2Edges N tris_tri = surf2Edges N tris ∪ S_A := by
      ext e
      simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he2, g', hg', he_sub⟩
        rcases List.mem_append.mp hg' with hg_er | hg_suf
        · exact Or.inl ⟨he2, g', List.mem_of_mem_erase hg_er, he_sub⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_suf
          rcases hg_suf with hg1 | hg2 | hg3
          · rw [hg1] at he_sub
            rcases hSub2of3 hpx hxy hpy.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_A])
            · rw [he3] at he2 ⊢; exact Or.inl ⟨he2, f₀, hf₀, fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [f₀, h]⟩
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_A])
          · rw [hg2] at he_sub
            rcases hSub2of3 hpy hyz hpz.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_A])
            · rw [he3] at he2 ⊢; exact Or.inl ⟨he2, f₀, hf₀, fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [f₀, h]⟩
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_A])
          · rw [hg3] at he_sub
            rcases hSub2of3 hpz hzx hpx.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_A])
            · rw [he3] at he2 ⊢; exact Or.inl ⟨he2, f₀, hf₀, fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [f₀, h]⟩
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_A])
      · rintro (⟨he2, g, hg, he_sub⟩ | he_SA)
        · refine ⟨he2, ?_⟩
          by_cases hg_eq : g = f₀
          · rw [hg_eq, f₀_def] at he_sub
            rcases hSub2of3 hxy hyz hzx he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact ⟨{p, x, y}, by simp [tris_tri], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩
            · rw [he3]; exact ⟨{p, y, z}, by simp [tris_tri], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩
            · rw [he4]; exact ⟨{p, z, x}, by simp [tris_tri], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩
          · exact ⟨g, List.mem_append_left _ ((List.mem_erase_of_ne hg_eq).mpr hg), he_sub⟩
        · simp only [S_A, Finset.mem_insert, Finset.mem_singleton] at he_SA
          rcases he_SA with he1 | he2 | he3
          · rw [he1]; exact ⟨Finset.card_pair hpx, {p, x, y}, by simp [tris_tri], fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h <;> simp [h]⟩
          · rw [he2]; exact ⟨Finset.card_pair hpy, {p, x, y}, by simp [tris_tri], fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h <;> simp [h]⟩
          · rw [he3]; exact ⟨Finset.card_pair hpz, {p, y, z}, by simp [tris_tri], fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h <;> simp [h]⟩

    have hCardE_tri : (surf2Edges N tris_tri).card = (surf2Edges N tris).card + 3 := by
      rw [hEdges_tri, Finset.card_union_of_disjoint hDisj_SA, hCard_SA]

    have hMult_tri : ∀ e' ∈ surf2Edges N tris_tri,
        (tris_tri.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      rw [hEdges_tri] at he'
      rw [tris_tri_def, List.filter_append, List.length_append]
      rcases Finset.mem_union.mp he' with he_old | he_SA
      · have hp_not_e' : p ∉ e' := hNotInEdge e' he_old
        have he'2 : e'.card = 2 := (Finset.mem_filter.mp he_old).2.1
        have hTotOld : (tris.filter (fun f => decide (e' ⊆ f))).length = 2 :=
          hEdgeMult e' he_old
        have hSplitOld : (tris.filter (fun f => decide (e' ⊆ f))).length =
            (if decide (e' ⊆ f₀) then 1 else 0) +
              ((tris.erase f₀).filter (fun f => decide (e' ⊆ f))).length := by
          rw [(hPf₀.filter (fun f => decide (e' ⊆ f))).length_eq, List.filter_cons]
          split_ifs <;> simp [Nat.add_comm]
        by_cases hsub : e' ⊆ f₀
        · simp only [decide_eq_true hsub, ↓reduceIte] at hSplitOld
          rw [f₀_def] at hsub
          rcases hSub2of3 hxy hyz hzx he'2 hsub with he1 | he2 | he3
          · rw [he1]
            have h1 : ({x, y} : Finset (Fin N)) ⊆ {p, x, y} := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h <;> simp [h]
            have h2 : ¬ (({x, y} : Finset (Fin N)) ⊆ {p, y, z}) := fun h => by
              have hx_in := h (by simp : x ∈ ({x, y} : Finset (Fin N)))
              simp [hpx.symm, hxy, hzx.symm] at hx_in
            have h3 : ¬ (({x, y} : Finset (Fin N)) ⊆ {p, z, x}) := fun h => by
              have hy_in := h (by simp : y ∈ ({x, y} : Finset (Fin N)))
              simp [hpy.symm, hyz, hxy.symm] at hy_in
            simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
              decide_eq_false h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
            rw [he1] at hSplitOld hTotOld
            omega
          · rw [he2]
            have h1 : ¬ (({y, z} : Finset (Fin N)) ⊆ {p, x, y}) := fun h => by
              have hz_in := h (by simp : z ∈ ({y, z} : Finset (Fin N)))
              simp [hpz.symm, hzx, hyz.symm] at hz_in
            have h2 : ({y, z} : Finset (Fin N)) ⊆ {p, y, z} := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h <;> simp [h]
            have h3 : ¬ (({y, z} : Finset (Fin N)) ⊆ {p, z, x}) := fun h => by
              have hy_in := h (by simp : y ∈ ({y, z} : Finset (Fin N)))
              simp [hpy.symm, hyz, hxy.symm] at hy_in
            simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
              decide_eq_true h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
            rw [he2] at hSplitOld hTotOld
            omega
          · rw [he3]
            have h1 : ¬ (({z, x} : Finset (Fin N)) ⊆ {p, x, y}) := fun h => by
              have hz_in := h (by simp : z ∈ ({z, x} : Finset (Fin N)))
              simp [hpz.symm, hzx, hyz.symm] at hz_in
            have h2 : ¬ (({z, x} : Finset (Fin N)) ⊆ {p, y, z}) := fun h => by
              have hx_in := h (by simp : x ∈ ({z, x} : Finset (Fin N)))
              simp [hpx.symm, hxy, hzx.symm] at hx_in
            have h3 : ({z, x} : Finset (Fin N)) ⊆ {p, z, x} := fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with h | h <;> simp [h]
            simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
              decide_eq_false h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil]
            rw [he3] at hSplitOld hTotOld
            omega
        · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte, zero_add] at hSplitOld
          have hNoSuf : ∀ a b : Fin N, a ∈ f₀ → b ∈ f₀ → ¬ (e' ⊆ ({p, a, b} : Finset (Fin N))) := by
            intro a b ha hb h_sub
            apply hsub
            intro u hu
            have hu_pab := h_sub hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_pab
            rcases hu_pab with hup | hua | hub
            · exact False.elim (hp_not_e' (hup ▸ hu))
            · exact hua ▸ ha
            · exact hub ▸ hb
          have h1 := hNoSuf x y (by simp [f₀]) (by simp [f₀])
          have h2 := hNoSuf y z (by simp [f₀]) (by simp [f₀])
          have h3 := hNoSuf z x (by simp [f₀]) (by simp [f₀])
          simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
            decide_eq_false h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
            List.length_nil]
          omega
      · simp only [S_A, Finset.mem_insert, Finset.mem_singleton] at he_SA
        have hp_in_e' : p ∈ e' := by
          rcases he_SA with he1 | he2 | he3
          · rw [he1]; simp
          · rw [he2]; simp
          · rw [he3]; simp
        have hErNil : (tris.erase f₀).filter (fun f' => decide (e' ⊆ f')) = [] :=
          hFilterNil (tris.erase f₀) (fun f' => e' ⊆ f') (fun g hg hsub =>
            hNotInTri g (List.mem_of_mem_erase hg) (hsub hp_in_e'))
        rw [hErNil, List.length_nil, zero_add]
        rcases he_SA with he1 | he2 | he3
        · rw [he1]
          have h1 : ({p, x} : Finset (Fin N)) ⊆ {p, x, y} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h2 : ¬ (({p, x} : Finset (Fin N)) ⊆ {p, y, z}) := fun h => by
            have hx_in := h (by simp : x ∈ ({p, x} : Finset (Fin N)))
            simp [hpx.symm, hxy, hzx.symm] at hx_in
          have h3 : ({p, x} : Finset (Fin N)) ⊆ {p, z, x} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
            decide_eq_false h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.length_nil]
        · rw [he2]
          have h1 : ({p, y} : Finset (Fin N)) ⊆ {p, x, y} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h2 : ({p, y} : Finset (Fin N)) ⊆ {p, y, z} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h3 : ¬ (({p, y} : Finset (Fin N)) ⊆ {p, z, x}) := fun h => by
            have hy_in := h (by simp : y ∈ ({p, y} : Finset (Fin N)))
            simp [hpy.symm, hyz, hxy.symm] at hy_in
          simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
            decide_eq_true h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.length_nil]
        · rw [he3]
          have h1 : ¬ (({p, z} : Finset (Fin N)) ⊆ {p, x, y}) := fun h => by
            have hz_in := h (by simp : z ∈ ({p, z} : Finset (Fin N)))
            simp [hpz.symm, hzx, hyz.symm] at hz_in
          have h2 : ({p, z} : Finset (Fin N)) ⊆ {p, y, z} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h3 : ({p, z} : Finset (Fin N)) ⊆ {p, z, x} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
            decide_eq_true h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.length_nil]

    have hLkTriA : ∀ (a b c : Fin N),
        a ≠ b → b ≠ c → c ≠ a → f₀ = {a, b, c} →
        @List.Perm (Finset (Fin N))
          [{p, x, y}, {p, y, z}, {p, z, x}] [{p, a, b}, {p, b, c}, {p, c, a}] →
        IsValid1D (lkE tris_tri a) := by
      intro a b c hab hbc hca hf_eq hSufP
      have ha_f0 : a ∈ f₀ := by rw [hf_eq]; simp
      have ha_v : a ∈ surf2Verts N tris := hVertOfMem hf₀ ha_f0
      have hpa : p ≠ a := fun h => hp (h ▸ ha_v)
      have hf0_diff : f₀ \ {a} = {b, c} := by
        rw [hf_eq]
        exact hSdiff1 hab hca.symm
      have hbc_mem : ({b, c} : Finset (Fin N)) ∈ lkE tris a := by
        rw [lkE_def]
        exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀, decide_eq_true ha_f0⟩, hf0_diff⟩
      have hLkCons : List.Perm (lkE tris a) ({b, c} :: lkE (tris.erase f₀) a) := by
        have h1 := (hPf₀.filter (fun f => decide (a ∈ f))).map (fun f => f \ {a})
        simpa only [lkE_def, List.filter_cons, decide_eq_true ha_f0, ↓reduceIte,
          List.map_cons, hf0_diff] using h1
      have hPErase : List.Perm (lkE (tris.erase f₀) a) ((lkE tris a).erase {b, c}) :=
        hErasePermOfCons hLkCons
      have hSufEval : lkE [{p, a, b}, {p, b, c}, {p, c, a}] a = [{p, b}, {p, c}] := by
        have h1 : a ∈ ({p, a, b} : Finset (Fin N)) := by simp
        have h2 : a ∉ ({p, b, c} : Finset (Fin N)) := by simp [hpa.symm, hab, hca.symm]
        have h3 : a ∈ ({p, c, a} : Finset (Fin N)) := by simp
        rw [lkE_def]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_false h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, hSdiff2 hpa.symm hab, hSdiff3 hpa.symm hca.symm]
      have hPSuf : List.Perm (lkE [{p, x, y}, {p, y, z}, {p, z, x}] a) [{p, b}, {p, c}] := by
        rw [← hSufEval]
        exact (hSufP.filter _).map _
      have hLkApp : lkE tris_tri a =
          lkE (tris.erase f₀) a ++ lkE [{p, x, y}, {p, y, z}, {p, z, x}] a := by
        rw [lkE_def, tris_tri_def, List.filter_append, List.map_append, ← lkE_def, ← lkE_def]
      refine h1DBisect (lkE tris a) (lkE tris_tri a) b c hbc
        (hLkNodup hNodup a) hbc_mem (hpNotLkV a) (hLinks a ha_v) ?_
      rw [hLkApp]
      exact hPErase.append hPSuf

    have hLinks_tri : ∀ v ∈ surf2Verts N tris_tri, IsValid1D (lkE tris_tri v) := by
      intro v hv
      rw [hVerts_tri] at hv
      rcases Finset.mem_insert.mp hv with hvp | hv_old
      · rw [hvp]
        have hLkApp : lkE tris_tri p =
            lkE (tris.erase f₀) p ++ lkE [{p, x, y}, {p, y, z}, {p, z, x}] p := by
          rw [lkE_def, tris_tri_def, List.filter_append, List.map_append, ← lkE_def, ← lkE_def]
        have hErNil : lkE (tris.erase f₀) p = [] := by
          rw [lkE_def, hFilterNil (tris.erase f₀) (fun f => p ∈ f)
            (fun g hg => hNotInTri g (List.mem_of_mem_erase hg)), List.map_nil]
        have h1 : p ∈ ({p, x, y} : Finset (Fin N)) := by simp
        have h2 : p ∈ ({p, y, z} : Finset (Fin N)) := by simp
        have h3 : p ∈ ({p, z, x} : Finset (Fin N)) := by simp
        have hSufP : lkE [{p, x, y}, {p, y, z}, {p, z, x}] p = [{x, y}, {y, z}, {z, x}] := by
          rw [lkE_def]
          simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
            decide_eq_true h2, decide_eq_true h3, ↓reduceIte, List.map_cons, List.map_nil,
            hSdiff1 hpx hpy, hSdiff1 hpy hpz, hSdiff1 hpz hpx]
        rw [hLkApp, hErNil, List.nil_append, hSufP]
        exact h1DCycle3 hxy hyz hzx
      · by_cases hvx : v = x
        · rw [hvx]
          exact hLkTriA x y z hxy hyz hzx rfl (List.Perm.refl _)
        · by_cases hvy : v = y
          · rw [hvy]
            have hf_yzx : f₀ = {y, z, x} := by ext u; simp [f₀]; tauto
            exact hLkTriA y z x hyz hzx hxy hf_yzx (hPerm3Rot _ _ _)
          · by_cases hvz : v = z
            · rw [hvz]
              have hf_zxy : f₀ = {z, x, y} := by ext u; simp [f₀]; tauto
              exact hLkTriA z x y hzx hxy hyz hf_zxy
                ((hPerm3Rot _ _ _).trans (hPerm3Rot _ _ _))
            · have hvp : v ≠ p := fun h => hp (h ▸ hv_old)
              have hv_nf0 : v ∉ f₀ := by simp [f₀, hvx, hvy, hvz]
              have hPEr : List.Perm (lkE (tris.erase f₀) v) (lkE tris v) := by
                have h1 := ((hPf₀.symm).filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
                simpa only [lkE_def, List.filter_cons, decide_eq_false hv_nf0,
                  Bool.false_eq_true, ↓reduceIte] using h1
              have h1 : v ∉ ({p, x, y} : Finset (Fin N)) := by simp [hvp, hvx, hvy]
              have h2 : v ∉ ({p, y, z} : Finset (Fin N)) := by simp [hvp, hvy, hvz]
              have h3 : v ∉ ({p, z, x} : Finset (Fin N)) := by simp [hvp, hvz, hvx]
              have hSufNil : lkE [{p, x, y}, {p, y, z}, {p, z, x}] v = [] := by
                rw [lkE_def]
                simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
                  decide_eq_false h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
                  List.map_nil]
              have hLkEq : lkE tris_tri v = lkE (tris.erase f₀) v := by
                rw [lkE_def, tris_tri_def, List.filter_append, List.map_append,
                  ← lkE_def, ← lkE_def, hSufNil, List.append_nil]
              rw [hLkEq]
              exact h1DPerm hPEr (hLinks v hv_old)

    have hEuler_tri : ((surf2Verts N tris_tri).card : ℤ) - ((surf2Edges N tris_tri).card : ℤ) +
        (tris_tri.length : ℤ) = 2 := by
      rw [hCardV_tri, hCardE_tri, hLen_tri]
      push_cast
      linarith [hEuler]

    exact hFinishPerm hPerm
      ⟨hNe_tri, hNodup_tri, hCard3_tri, hMult_tri, hLinks_tri⟩ hConn_tri hEuler_tri

  
  
  
  · intro y z tris' hyz he₀ hPerm
    let e₀ : Finset (Fin N) := {y, z}
    have e₀_def : e₀ = {y, z} := rfl
    let L_out : List (Finset (Fin N)) := tris.filter (fun g => !decide (e₀ ⊆ g))
    let L_in : List (Finset (Fin N)) := tris.filter (fun g => decide (e₀ ⊆ g))

    have hLin_len : L_in.length = 2 := hEdgeMult e₀ he₀
    obtain ⟨g₁, g₂, hLin_eq⟩ := List.length_eq_two.mp hLin_len
    have hLin_nodup : L_in.Nodup := hNodup.filter _
    rw [hLin_eq] at hLin_nodup
    have hg12_ne : g₁ ≠ g₂ := by
      have h1 := (List.nodup_cons.mp hLin_nodup).1
      simpa only [List.mem_singleton] using h1

    have hExtractW : ∀ g ∈ L_in, ∃ w : Fin N,
        g ∈ tris ∧ w ≠ y ∧ w ≠ z ∧ g = {w, y, z} := by
      intro g hg
      obtain ⟨hg_tris, hsub_dec⟩ := List.mem_filter.mp hg
      have hsub : e₀ ⊆ g := of_decide_eq_true hsub_dec
      have hDisj : Disjoint (g \ e₀) e₀ :=
        Finset.disjoint_left.mpr (fun a ha => (Finset.mem_sdiff.mp ha).2)
      have hCard1 : (g \ e₀).card = 1 := by
        have hU := Finset.card_union_of_disjoint hDisj
        rw [Finset.sdiff_union_of_subset hsub, hCard3 g hg_tris, Finset.card_pair hyz] at hU
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hCard1
      have hw_mem : w ∈ g \ e₀ := by rw [hw_eq]; exact Finset.mem_singleton_self w
      have hw_not_e0 : w ∉ e₀ := (Finset.mem_sdiff.mp hw_mem).2
      simp only [e₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not_e0
      have hg_eq : g = {w, y, z} := by
        rw [← Finset.sdiff_union_of_subset hsub, hw_eq]
        ext a
        simp only [e₀, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨w, hg_tris, hw_not_e0.1, hw_not_e0.2, hg_eq⟩

    obtain ⟨w₁, hg₁_tris, hw1y, hw1z, hg₁_eq⟩ :=
      hExtractW g₁ (by rw [hLin_eq]; exact List.mem_cons_self)
    obtain ⟨w₂, hg₂_tris, hw2y, hw2z, hg₂_eq⟩ :=
      hExtractW g₂ (by rw [hLin_eq]; exact List.mem_cons_of_mem _ (List.mem_singleton_self g₂))
    have hw12 : w₁ ≠ w₂ := fun h => hg12_ne (by rw [hg₁_eq, hg₂_eq, h])
    have hy_v : y ∈ surf2Verts N tris := hVertOfMem hg₁_tris (by rw [hg₁_eq]; simp)
    have hz_v : z ∈ surf2Verts N tris := hVertOfMem hg₁_tris (by rw [hg₁_eq]; simp)
    have hw1_v : w₁ ∈ surf2Verts N tris := hVertOfMem hg₁_tris (by rw [hg₁_eq]; simp)
    have hw2_v : w₂ ∈ surf2Verts N tris := hVertOfMem hg₂_tris (by rw [hg₂_eq]; simp)
    have hpy : p ≠ y := fun h => hp (h ▸ hy_v)
    have hpz : p ≠ z := fun h => hp (h ▸ hz_v)
    have hpw1 : p ≠ w₁ := fun h => hp (h ▸ hw1_v)
    have hpw2 : p ≠ w₂ := fun h => hp (h ▸ hw2_v)

    have hLin_wyz : L_in = [{w₁, y, z}, {w₂, y, z}] := by rw [hLin_eq, hg₁_eq, hg₂_eq]

    let tris_edge : List (Finset (Fin N)) :=
      L_out ++ [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}]
    have tris_edge_def : tris_edge =
      L_out ++ [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] := rfl

    have hFlatEq : L_in.flatMap (fun g => [insert p (g \ {y}), insert p (g \ {z})]) =
        [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] := by
      rw [hLin_wyz]
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        hSdiff2 hw1y.symm hyz, hSdiff3 hw1z.symm hyz.symm,
        hSdiff2 hw2y.symm hyz, hSdiff3 hw2z.symm hyz.symm]

    have hPerm' : List.Perm tris' tris_edge := by
      change List.Perm tris'
        (L_out ++ L_in.flatMap (fun g => [insert p (g \ {y}), insert p (g \ {z})])) at hPerm
      rwa [hFlatEq] at hPerm

    have hPermB : List.Perm tris (L_out ++ [{w₁, y, z}, {w₂, y, z}]) := by
      rw [← hLin_wyz]
      have hNodApp : (L_out ++ L_in).Nodup := by
        refine List.Nodup.append (hNodup.filter _) (hNodup.filter _) (fun g hg1 hg2 => ?_)
        have h1 := (List.mem_filter.mp hg1).2
        have h2 := (List.mem_filter.mp hg2).2
        rw [h2] at h1
        exact Bool.false_ne_true h1
      refine (List.perm_ext_iff_of_nodup hNodup hNodApp).mpr (fun g => ?_)
      simp only [L_out, L_in, List.mem_append, List.mem_filter]
      cases decide (e₀ ⊆ g) <;> simp

    have hNe_edge : tris_edge ≠ [] := by simp [tris_edge]
    have hNodup_edge : tris_edge.Nodup := by
      refine List.Nodup.append (hNodup.filter _) ?_ ?_
      · rw [List.nodup_cons]
        refine ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun hEq => ?_, fun hEq => ?_, fun hEq => ?_⟩
          · have hz_in : z ∈ ({p, w₁, z} : Finset (Fin N)) := by simp
            rw [hEq] at hz_in
            simp [hpz.symm, hw1z.symm, hyz.symm] at hz_in
          · have hw1_in : w₁ ∈ ({p, w₁, z} : Finset (Fin N)) := by simp
            rw [hEq] at hw1_in
            simp [hpw1.symm, hw12, hw1z] at hw1_in
          · have hw1_in : w₁ ∈ ({p, w₁, z} : Finset (Fin N)) := by simp
            rw [hEq] at hw1_in
            simp [hpw1.symm, hw12, hw1y] at hw1_in
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun hEq => ?_, fun hEq => ?_⟩
          · have hw1_in : w₁ ∈ ({p, w₁, y} : Finset (Fin N)) := by simp
            rw [hEq] at hw1_in
            simp [hpw1.symm, hw12, hw1z] at hw1_in
          · have hw1_in : w₁ ∈ ({p, w₁, y} : Finset (Fin N)) := by simp
            rw [hEq] at hw1_in
            simp [hpw1.symm, hw12, hw1y] at hw1_in
        · simp only [List.mem_singleton]
          intro hEq
          have hz_in : z ∈ ({p, w₂, z} : Finset (Fin N)) := by simp
          rw [hEq] at hz_in
          simp [hpz.symm, hw2z.symm, hyz.symm] at hz_in
      · intro g hg hg'
        have hp_not_g : p ∉ g := hNotInTri g (List.mem_filter.mp hg).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with h1 | h2 | h3 | h4
        · rw [h1] at hp_not_g; exact hp_not_g (by simp)
        · rw [h2] at hp_not_g; exact hp_not_g (by simp)
        · rw [h3] at hp_not_g; exact hp_not_g (by simp)
        · rw [h4] at hp_not_g; exact hp_not_g (by simp)

    have hCard3_edge : ∀ f ∈ tris_edge, f.card = 3 := by
      intro f hf
      rcases List.mem_append.mp hf with hf_out | hf_suf
      · exact hCard3 f (List.mem_filter.mp hf_out).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_suf
        rcases hf_suf with h1 | h2 | h3 | h4
        · rw [h1]; exact hCardTriple hpw1 hw1z hpz.symm
        · rw [h2]; exact hCardTriple hpw1 hw1y hpy.symm
        · rw [h3]; exact hCardTriple hpw2 hw2z hpz.symm
        · rw [h4]; exact hCardTriple hpw2 hw2y hpy.symm

    have hLen_edge : tris_edge.length = tris.length + 2 := by
      have hL0 := hPermB.length_eq
      rw [List.length_append] at hL0
      simp only [List.length_cons, List.length_nil] at hL0
      rw [tris_edge_def, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega

    have hVerts_edge : surf2Verts N tris_edge = insert p (surf2Verts N tris) := by
      ext v
      simp only [surf2Verts, tris_edge, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨g, hg_out | hg1 | hg2 | hg3 | hg4, hv_g⟩
        · exact Or.inr ⟨g, (List.mem_filter.mp hg_out).1, hv_g⟩
        · rw [hg1] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvw1 | hvz
          · exact Or.inl hvp
          · rw [hvw1]; exact Or.inr ⟨g₁, hg₁_tris, by rw [hg₁_eq]; simp⟩
          · rw [hvz]; exact Or.inr ⟨g₁, hg₁_tris, by rw [hg₁_eq]; simp⟩
        · rw [hg2] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvw1 | hvy
          · exact Or.inl hvp
          · rw [hvw1]; exact Or.inr ⟨g₁, hg₁_tris, by rw [hg₁_eq]; simp⟩
          · rw [hvy]; exact Or.inr ⟨g₁, hg₁_tris, by rw [hg₁_eq]; simp⟩
        · rw [hg3] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvw2 | hvz
          · exact Or.inl hvp
          · rw [hvw2]; exact Or.inr ⟨g₂, hg₂_tris, by rw [hg₂_eq]; simp⟩
          · rw [hvz]; exact Or.inr ⟨g₂, hg₂_tris, by rw [hg₂_eq]; simp⟩
        · rw [hg4] at hv_g
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
          rcases hv_g with hvp | hvw2 | hvy
          · exact Or.inl hvp
          · rw [hvw2]; exact Or.inr ⟨g₂, hg₂_tris, by rw [hg₂_eq]; simp⟩
          · rw [hvy]; exact Or.inr ⟨g₂, hg₂_tris, by rw [hg₂_eq]; simp⟩
      · rintro (hvp | ⟨g, hg, hv_g⟩)
        · rw [hvp]; exact ⟨{p, w₁, z}, Or.inr (Or.inl rfl), by simp⟩
        · rcases List.mem_append.mp (hPermB.mem_iff.mp hg) with hg_out | hg_in
          · exact ⟨g, Or.inl hg_out, hv_g⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
            rcases hg_in with hg1 | hg2
            · rw [hg1] at hv_g
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
              rcases hv_g with hvw1 | hvy | hvz
              · rw [hvw1]; exact ⟨{p, w₁, z}, Or.inr (Or.inl rfl), by simp⟩
              · rw [hvy]; exact ⟨{p, w₁, y}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
              · rw [hvz]; exact ⟨{p, w₁, z}, Or.inr (Or.inl rfl), by simp⟩
            · rw [hg2] at hv_g
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_g
              rcases hv_g with hvw2 | hvy | hvz
              · rw [hvw2]; exact ⟨{p, w₂, z}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
              · rw [hvy]; exact ⟨{p, w₂, y}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩
              · rw [hvz]; exact ⟨{p, w₂, z}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩

    have hCardV_edge : (surf2Verts N tris_edge).card = (surf2Verts N tris).card + 1 := by
      rw [hVerts_edge, Finset.card_insert_of_notMem hp]

    have hConn_edge : IsSimpleGraphConn (surf2Verts N tris_edge) tris_edge := by
      refine ⟨⟨p, by rw [hVerts_edge]; exact Finset.mem_insert_self p _⟩, ?_⟩
      let R_edge : Fin N → Fin N → Prop := fun a b => ∃ c ∈ tris_edge, a ∈ c ∧ b ∈ c
      have hSym_edge : ∀ a b, R_edge a b → R_edge b a :=
        fun _ _ ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩
      have hStepW1 : ∀ a ∈ ({w₁, y, z} : Finset (Fin N)), Relation.ReflTransGen R_edge a p := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with haw1 | hay | haz
        · rw [haw1]; exact Relation.ReflTransGen.single ⟨{p, w₁, z}, by simp [tris_edge], by simp, by simp⟩
        · rw [hay]; exact Relation.ReflTransGen.single ⟨{p, w₁, y}, by simp [tris_edge], by simp, by simp⟩
        · rw [haz]; exact Relation.ReflTransGen.single ⟨{p, w₁, z}, by simp [tris_edge], by simp, by simp⟩
      have hStepW2 : ∀ a ∈ ({w₂, y, z} : Finset (Fin N)), Relation.ReflTransGen R_edge a p := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with haw2 | hay | haz
        · rw [haw2]; exact Relation.ReflTransGen.single ⟨{p, w₂, z}, by simp [tris_edge], by simp, by simp⟩
        · rw [hay]; exact Relation.ReflTransGen.single ⟨{p, w₂, y}, by simp [tris_edge], by simp, by simp⟩
        · rw [haz]; exact Relation.ReflTransGen.single ⟨{p, w₂, z}, by simp [tris_edge], by simp, by simp⟩
      have hLift : ∀ a b, (∃ g ∈ tris, a ∈ g ∧ b ∈ g) → Relation.ReflTransGen R_edge a b := by
        rintro a b ⟨g, hg, ha, hb⟩
        rcases List.mem_append.mp (hPermB.mem_iff.mp hg) with hg_out | hg_in
        · exact Relation.ReflTransGen.single ⟨g, List.mem_append_left _ hg_out, ha, hb⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
          rcases hg_in with hg1 | hg2
          · rw [hg1] at ha hb
            exact Relation.ReflTransGen.trans (hStepW1 a ha) (hSymWalk hSym_edge (hStepW1 b hb))
          · rw [hg2] at ha hb
            exact Relation.ReflTransGen.trans (hStepW2 a ha) (hSymWalk hSym_edge (hStepW2 b hb))
      have hToY : ∀ u ∈ insert p (surf2Verts N tris), Relation.ReflTransGen R_edge u y := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hup | hu_v
        · rw [hup]; exact Relation.ReflTransGen.single ⟨{p, w₁, y}, by simp [tris_edge], by simp, by simp⟩
        · exact hMonoWalk hLift (hConn.2 u hu_v y hy_v)
      intro u hu v hv
      rw [hVerts_edge] at hu hv
      exact Relation.ReflTransGen.trans (hToY u hu) (hSymWalk hSym_edge (hToY v hv))

    let E_old : Finset (Finset (Fin N)) := (surf2Edges N tris).erase e₀
    let S_B : Finset (Finset (Fin N)) := {{p, y}, {p, z}, {p, w₁}, {p, w₂}}

    have hCard_SB : S_B.card = 4 := by
      have h1 : ({p, y} : Finset (Fin N)) ∉
          ({{p, z}, {p, w₁}, {p, w₂}} : Finset (Finset (Fin N))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hyz ((hPairPInj hpy.symm hpz.symm).mp h),
               fun h => hw1y.symm ((hPairPInj hpy.symm hpw1.symm).mp h),
               fun h => hw2y.symm ((hPairPInj hpy.symm hpw2.symm).mp h)⟩
      have h2 : ({p, z} : Finset (Fin N)) ∉
          ({{p, w₁}, {p, w₂}} : Finset (Finset (Fin N))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hw1z.symm ((hPairPInj hpz.symm hpw1.symm).mp h),
               fun h => hw2z.symm ((hPairPInj hpz.symm hpw2.symm).mp h)⟩
      have h3 : ({p, w₁} : Finset (Fin N)) ≠ {p, w₂} :=
        fun h => hw12 ((hPairPInj hpw1.symm hpw2.symm).mp h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]

    have hDisj_SB : Disjoint E_old S_B := by
      refine Finset.disjoint_left.mpr (fun e he he_SB => ?_)
      have hp_not_e := hNotInEdge e (Finset.mem_of_mem_erase he)
      simp only [S_B, Finset.mem_insert, Finset.mem_singleton] at he_SB
      rcases he_SB with h1 | h2 | h3 | h4
      · rw [h1] at hp_not_e; exact hp_not_e (by simp)
      · rw [h2] at hp_not_e; exact hp_not_e (by simp)
      · rw [h3] at hp_not_e; exact hp_not_e (by simp)
      · rw [h4] at hp_not_e; exact hp_not_e (by simp)

    have he₀_not_edge : e₀ ∉ surf2Edges N tris_edge := by
      rintro he_mem
      obtain ⟨_, _, g', hg', hsub⟩ := Finset.mem_filter.mp he_mem
      rcases List.mem_append.mp hg' with hg_out | hg_suf
      · have hnd := (List.mem_filter.mp hg_out).2
        rw [decide_eq_true hsub] at hnd
        exact Bool.false_ne_true hnd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_suf
        rcases hg_suf with hg1 | hg2 | hg3 | hg4
        · rw [hg1] at hsub
          have hy_in := hsub (by simp [e₀] : y ∈ e₀)
          simp [hpy.symm, hw1y.symm, hyz] at hy_in
        · rw [hg2] at hsub
          have hz_in := hsub (by simp [e₀] : z ∈ e₀)
          simp [hpz.symm, hw1z.symm, hyz.symm] at hz_in
        · rw [hg3] at hsub
          have hy_in := hsub (by simp [e₀] : y ∈ e₀)
          simp [hpy.symm, hw2y.symm, hyz] at hy_in
        · rw [hg4] at hsub
          have hz_in := hsub (by simp [e₀] : z ∈ e₀)
          simp [hpz.symm, hw2z.symm, hyz.symm] at hz_in

    have hEdges_edge : surf2Edges N tris_edge = E_old ∪ S_B := by
      ext e
      simp only [Finset.mem_union]
      constructor
      · intro he_mem
        have he_ne_e0 : e ≠ e₀ := fun h => he₀_not_edge (h ▸ he_mem)
        obtain ⟨_, he2, g', hg', he_sub⟩ := Finset.mem_filter.mp he_mem
        rcases List.mem_append.mp hg' with hg_out | hg_suf
        · exact Or.inl (Finset.mem_erase.mpr ⟨he_ne_e0,
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, g',
              (List.mem_filter.mp hg_out).1, he_sub⟩⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_suf
          rcases hg_suf with hg1 | hg2 | hg3 | hg4
          · rw [hg1] at he_sub
            rcases hSub2of3 hpw1 hw1z hpz.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_B])
            · exact Or.inl (Finset.mem_erase.mpr ⟨he_ne_e0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, g₁, hg₁_tris, fun u hu => by
                  rw [hg₁_eq]; rw [he3] at hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩⟩)
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_B])
          · rw [hg2] at he_sub
            rcases hSub2of3 hpw1 hw1y hpy.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_B])
            · exact Or.inl (Finset.mem_erase.mpr ⟨he_ne_e0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, g₁, hg₁_tris, fun u hu => by
                  rw [hg₁_eq]; rw [he3] at hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩⟩)
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_B])
          · rw [hg3] at he_sub
            rcases hSub2of3 hpw2 hw2z hpz.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_B])
            · exact Or.inl (Finset.mem_erase.mpr ⟨he_ne_e0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, g₂, hg₂_tris, fun u hu => by
                  rw [hg₂_eq]; rw [he3] at hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩⟩)
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_B])
          · rw [hg4] at he_sub
            rcases hSub2of3 hpw2 hw2y hpy.symm he2 he_sub with he1 | he3 | he4
            · rw [he1]; exact Or.inr (by simp [S_B])
            · exact Or.inl (Finset.mem_erase.mpr ⟨he_ne_e0,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, g₂, hg₂_tris, fun u hu => by
                  rw [hg₂_eq]; rw [he3] at hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩⟩)
            · rw [he4, Finset.pair_comm]
              exact Or.inr (by simp [S_B])
      · rintro (he_old | he_SB)
        · obtain ⟨he_ne_e0, he_surf⟩ := Finset.mem_erase.mp he_old
          obtain ⟨_, he2, g, hg, he_sub⟩ := Finset.mem_filter.mp he_surf
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2, ?_⟩
          rcases List.mem_append.mp (hPermB.mem_iff.mp hg) with hg_out | hg_in
          · exact ⟨g, List.mem_append_left _ hg_out, he_sub⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_in
            rcases hg_in with hg1 | hg2
            · rw [hg1] at he_sub
              rcases hSub2of3 hw1y hyz hw1z.symm he2 he_sub with he1 | he3 | he4
              · rw [he1]; exact ⟨{p, w₁, y}, by simp [tris_edge], fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩
              · exact False.elim (he_ne_e0 he3)
              · rw [he4]; exact ⟨{p, w₁, z}, by simp [tris_edge], fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩
            · rw [hg2] at he_sub
              rcases hSub2of3 hw2y hyz hw2z.symm he2 he_sub with he1 | he3 | he4
              · rw [he1]; exact ⟨{p, w₂, y}, by simp [tris_edge], fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩
              · exact False.elim (he_ne_e0 he3)
              · rw [he4]; exact ⟨{p, w₂, z}, by simp [tris_edge], fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h <;> simp [h]⟩
        · simp only [S_B, Finset.mem_insert, Finset.mem_singleton] at he_SB
          rcases he_SB with he1 | he2 | he3 | he4
          · rw [he1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hpy,
              {p, w₁, y}, by simp [tris_edge], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩
          · rw [he2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hpz,
              {p, w₁, z}, by simp [tris_edge], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩
          · rw [he3]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hpw1,
              {p, w₁, z}, by simp [tris_edge], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩
          · rw [he4]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hpw2,
              {p, w₂, z}, by simp [tris_edge], fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]⟩

    have hCardE_edge : (surf2Edges N tris_edge).card = (surf2Edges N tris).card + 3 := by
      have hEr := Finset.card_erase_add_one he₀
      change E_old.card + 1 = (surf2Edges N tris).card at hEr
      rw [hEdges_edge, Finset.card_union_of_disjoint hDisj_SB, hCard_SB]
      omega

    have hMult_edge : ∀ e' ∈ surf2Edges N tris_edge,
        (tris_edge.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      rw [hEdges_edge] at he'
      rw [tris_edge_def, List.filter_append, List.length_append]
      rcases Finset.mem_union.mp he' with he_old | he_SB
      · obtain ⟨he_ne_e0, he_surf⟩ := Finset.mem_erase.mp he_old
        have hp_not_e' : p ∉ e' := hNotInEdge e' he_surf
        have he'2 : e'.card = 2 := (Finset.mem_filter.mp he_surf).2.1
        have hPairMultB : ∀ (w : Fin N), w ≠ y → w ≠ z → p ≠ w →
            (([{p, w, z}, {p, w, y}] : List (Finset (Fin N))).filter
              (fun f' => decide (e' ⊆ f'))).length =
            (([{w, y, z}] : List (Finset (Fin N))).filter
              (fun f => decide (e' ⊆ f))).length := by
          intro w hwy hwz hpw
          by_cases hsub : e' ⊆ ({w, y, z} : Finset (Fin N))
          · rcases hSub2of3 hwy hyz hwz.symm he'2 hsub with he1 | he2 | he3
            · rw [he1] at hsub ⊢
              have h1 : ¬ (({w, y} : Finset (Fin N)) ⊆ {p, w, z}) := fun h => by
                have hy_in := h (by simp : y ∈ ({w, y} : Finset (Fin N)))
                simp [hpy.symm, hwy.symm, hyz] at hy_in
              have h2 : ({w, y} : Finset (Fin N)) ⊆ {p, w, y} := fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]
              simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
                decide_eq_true h2, decide_eq_true hsub, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, List.length_nil]
            · exact False.elim (he_ne_e0 he2)
            · rw [he3] at hsub ⊢
              have h1 : ({z, w} : Finset (Fin N)) ⊆ {p, w, z} := fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h <;> simp [h]
              have h2 : ¬ (({z, w} : Finset (Fin N)) ⊆ {p, w, y}) := fun h => by
                have hz_in := h (by simp : z ∈ ({z, w} : Finset (Fin N)))
                simp [hpz.symm, hwz.symm, hyz.symm] at hz_in
              simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
                decide_eq_false h2, decide_eq_true hsub, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, List.length_nil]
          · have h1 : ¬ (e' ⊆ ({p, w, z} : Finset (Fin N))) := fun h => hsub (fun u hu => by
              have hu_in := h hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
              rcases hu_in with hup | huw | huz
              · exact False.elim (hp_not_e' (hup ▸ hu))
              · simp [huw]
              · simp [huz])
            have h2 : ¬ (e' ⊆ ({p, w, y} : Finset (Fin N))) := fun h => hsub (fun u hu => by
              have hu_in := h hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
              rcases hu_in with hup | huw | huy
              · exact False.elim (hp_not_e' (hup ▸ hu))
              · simp [huw]
              · simp [huy])
            simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
              decide_eq_false h2, decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte,
              List.length_nil]
        have hSufSplit : (([{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] :
              List (Finset (Fin N))).filter (fun f' => decide (e' ⊆ f'))).length =
            (([{p, w₁, z}, {p, w₁, y}] : List (Finset (Fin N))).filter
              (fun f' => decide (e' ⊆ f'))).length +
            (([{p, w₂, z}, {p, w₂, y}] : List (Finset (Fin N))).filter
              (fun f' => decide (e' ⊆ f'))).length := by
          change ((([{p, w₁, z}, {p, w₁, y}] ++ [{p, w₂, z}, {p, w₂, y}]) :
            List (Finset (Fin N))).filter (fun f' => decide (e' ⊆ f'))).length = _
          rw [List.filter_append, List.length_append]
        have hOldSplit : (tris.filter (fun f => decide (e' ⊆ f))).length =
            (L_out.filter (fun f => decide (e' ⊆ f))).length +
            (([{w₁, y, z}] : List (Finset (Fin N))).filter (fun f => decide (e' ⊆ f))).length +
            (([{w₂, y, z}] : List (Finset (Fin N))).filter (fun f => decide (e' ⊆ f))).length := by
          rw [(hPermB.filter (fun f => decide (e' ⊆ f))).length_eq,
            List.filter_append, List.length_append]
          change _ + ((([{w₁, y, z}] ++ [{w₂, y, z}]) : List (Finset (Fin N))).filter _).length = _
          rw [List.filter_append, List.length_append, Nat.add_assoc]
        rw [hSufSplit, hPairMultB w₁ hw1y hw1z hpw1, hPairMultB w₂ hw2y hw2z hpw2]
        have hTot := hEdgeMult e' he_surf
        omega
      · simp only [S_B, Finset.mem_insert, Finset.mem_singleton] at he_SB
        have hp_in_e' : p ∈ e' := by
          rcases he_SB with he1 | he2 | he3 | he4
          · rw [he1]; simp
          · rw [he2]; simp
          · rw [he3]; simp
          · rw [he4]; simp
        have hOutNil : L_out.filter (fun f' => decide (e' ⊆ f')) = [] :=
          hFilterNil L_out (fun f' => e' ⊆ f') (fun g hg hsub =>
            hNotInTri g (List.mem_filter.mp hg).1 (hsub hp_in_e'))
        rw [hOutNil, List.length_nil, zero_add]
        rcases he_SB with he1 | he2 | he3 | he4
        · rw [he1]
          have h1 : ¬ (({p, y} : Finset (Fin N)) ⊆ {p, w₁, z}) := fun h => by
            have hy_in := h (by simp : y ∈ ({p, y} : Finset (Fin N)))
            simp [hpy.symm, hw1y.symm, hyz] at hy_in
          have h2 : ({p, y} : Finset (Fin N)) ⊆ {p, w₁, y} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h3 : ¬ (({p, y} : Finset (Fin N)) ⊆ {p, w₂, z}) := fun h => by
            have hy_in := h (by simp : y ∈ ({p, y} : Finset (Fin N)))
            simp [hpy.symm, hw2y.symm, hyz] at hy_in
          have h4 : ({p, y} : Finset (Fin N)) ⊆ {p, w₂, y} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
            decide_eq_true h2, decide_eq_false h3, decide_eq_true h4,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        · rw [he2]
          have h1 : ({p, z} : Finset (Fin N)) ⊆ {p, w₁, z} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h2 : ¬ (({p, z} : Finset (Fin N)) ⊆ {p, w₁, y}) := fun h => by
            have hz_in := h (by simp : z ∈ ({p, z} : Finset (Fin N)))
            simp [hpz.symm, hw1z.symm, hyz.symm] at hz_in
          have h3 : ({p, z} : Finset (Fin N)) ⊆ {p, w₂, z} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h4 : ¬ (({p, z} : Finset (Fin N)) ⊆ {p, w₂, y}) := fun h => by
            have hz_in := h (by simp : z ∈ ({p, z} : Finset (Fin N)))
            simp [hpz.symm, hw2z.symm, hyz.symm] at hz_in
          simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
            decide_eq_false h2, decide_eq_true h3, decide_eq_false h4,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        · rw [he3]
          have h1 : ({p, w₁} : Finset (Fin N)) ⊆ {p, w₁, z} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h2 : ({p, w₁} : Finset (Fin N)) ⊆ {p, w₁, y} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h3 : ¬ (({p, w₁} : Finset (Fin N)) ⊆ {p, w₂, z}) := fun h => by
            have hw_in := h (by simp : w₁ ∈ ({p, w₁} : Finset (Fin N)))
            simp [hpw1.symm, hw12, hw1z] at hw_in
          have h4 : ¬ (({p, w₁} : Finset (Fin N)) ⊆ {p, w₂, y}) := fun h => by
            have hw_in := h (by simp : w₁ ∈ ({p, w₁} : Finset (Fin N)))
            simp [hpw1.symm, hw12, hw1y] at hw_in
          simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
            decide_eq_true h2, decide_eq_false h3, decide_eq_false h4,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        · rw [he4]
          have h1 : ¬ (({p, w₂} : Finset (Fin N)) ⊆ {p, w₁, z}) := fun h => by
            have hw_in := h (by simp : w₂ ∈ ({p, w₂} : Finset (Fin N)))
            simp [hpw2.symm, hw12.symm, hw2z] at hw_in
          have h2 : ¬ (({p, w₂} : Finset (Fin N)) ⊆ {p, w₁, y}) := fun h => by
            have hw_in := h (by simp : w₂ ∈ ({p, w₂} : Finset (Fin N)))
            simp [hpw2.symm, hw12.symm, hw2y] at hw_in
          have h3 : ({p, w₂} : Finset (Fin N)) ⊆ {p, w₂, z} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          have h4 : ({p, w₂} : Finset (Fin N)) ⊆ {p, w₂, y} := fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h | h <;> simp [h]
          simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
            decide_eq_false h2, decide_eq_true h3, decide_eq_true h4,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]

    have hLkSplitB : ∀ v : Fin N,
        List.Perm (lkE tris v) (lkE L_out v ++ lkE [{w₁, y, z}, {w₂, y, z}] v) := by
      intro v
      have h1 := (hPermB.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      simpa only [lkE_def, List.filter_append, List.map_append] using h1

    have hLkApexB : ∀ (w_a w_b : Fin N),
        w_a ≠ w_b → w_a ≠ y → w_a ≠ z → p ≠ w_a → p ≠ w_b →
        w_a ∈ surf2Verts N tris →
        @List.Perm (Finset (Fin N)) [{w₁, y, z}, {w₂, y, z}] [{w_a, y, z}, {w_b, y, z}] →
        @List.Perm (Finset (Fin N)) [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}]
          [{p, w_a, z}, {p, w_a, y}, {p, w_b, z}, {p, w_b, y}] →
        IsValid1D (lkE tris_edge w_a) := by
      intro w_a w_b hw_ab hwa_y hwa_z hp_wa _ hwa_v hInP hSufP
      have hInEval : lkE [{w_a, y, z}, {w_b, y, z}] w_a = [e₀] := by
        have h1 : w_a ∈ ({w_a, y, z} : Finset (Fin N)) := by simp
        have h2 : w_a ∉ ({w_b, y, z} : Finset (Fin N)) := by simp [hw_ab, hwa_y, hwa_z]
        rw [lkE_def, e₀_def]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          hSdiff1 hwa_y hwa_z]
      have hLkAppOld : List.Perm (lkE tris w_a) (lkE L_out w_a ++ [e₀]) := by
        refine (hLkSplitB w_a).trans (List.Perm.append (List.Perm.refl _) ?_)
        rw [← hInEval]
        exact (hInP.filter _).map _
      have he0_mem_lk : e₀ ∈ lkE tris w_a :=
        hLkAppOld.mem_iff.mpr (by simp)
      have hLkCons : List.Perm (lkE tris w_a) (e₀ :: lkE L_out w_a) :=
        hLkAppOld.trans (List.perm_append_singleton e₀ (lkE L_out w_a))
      have hPErase : List.Perm (lkE L_out w_a) ((lkE tris w_a).erase e₀) :=
        hErasePermOfCons hLkCons
      have hSufEval : lkE [{p, w_a, z}, {p, w_a, y}, {p, w_b, z}, {p, w_b, y}] w_a =
          [{p, z}, {p, y}] := by
        have h1 : w_a ∈ ({p, w_a, z} : Finset (Fin N)) := by simp
        have h2 : w_a ∈ ({p, w_a, y} : Finset (Fin N)) := by simp
        have h3 : w_a ∉ ({p, w_b, z} : Finset (Fin N)) := by simp [hp_wa.symm, hw_ab, hwa_z]
        have h4 : w_a ∉ ({p, w_b, y} : Finset (Fin N)) := by simp [hp_wa.symm, hw_ab, hwa_y]
        rw [lkE_def]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_true h2, decide_eq_false h3, decide_eq_false h4,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          hSdiff2 hp_wa.symm hwa_z, hSdiff2 hp_wa.symm hwa_y]
      have hPSuf : List.Perm
          (lkE [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] w_a) [{p, y}, {p, z}] := by
        refine (((hSufP.filter _).map _).trans ?_)
        rw [← lkE_def, hSufEval]
        exact List.Perm.swap _ _ []
      have hLkEdgeApp : lkE tris_edge w_a =
          lkE L_out w_a ++ lkE [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] w_a := by
        rw [lkE_def, tris_edge_def, List.filter_append, List.map_append, ← lkE_def, ← lkE_def]
      refine h1DBisect (lkE tris w_a) (lkE tris_edge w_a) y z hyz
        (hLkNodup hNodup w_a) he0_mem_lk (hpNotLkV w_a) (hLinks w_a hwa_v) ?_
      rw [hLkEdgeApp, ← e₀_def]
      exact hPErase.append hPSuf

    have hLkEndB : ∀ (y_a z_b : Fin N),
        y_a ≠ z_b → p ≠ y_a → p ≠ z_b →
        w₁ ≠ y_a → w₁ ≠ z_b → w₂ ≠ y_a → w₂ ≠ z_b →
        y_a ∈ surf2Verts N tris →
        ({y_a, z_b} : Finset (Fin N)) = e₀ →
        (∀ w : Fin N, ({w, y, z} : Finset (Fin N)) = {w, y_a, z_b}) →
        @List.Perm (Finset (Fin N)) [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}]
          [{p, w₁, z_b}, {p, w₁, y_a}, {p, w₂, z_b}, {p, w₂, y_a}] →
        IsValid1D (lkE tris_edge y_a) := by
      intro y_a z_b hya_zb hp_ya _ hw1_ya hw1_zb hw2_ya hw2_zb hya_v he0_ab hInEq hSufP
      let σ : Equiv.Perm (Fin N) := Equiv.swap z_b p
      have hOutFix : (lkE L_out y_a).map (fun s => s.image σ) = lkE L_out y_a := by
        refine hMapIdOn (lkE L_out y_a) (fun s => s.image σ) (fun s hs => ?_)
        obtain ⟨g, hg_flt, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hg_out, hya_dec⟩ := List.mem_filter.mp hg_flt
        have hya_g : y_a ∈ g := of_decide_eq_true hya_dec
        obtain ⟨hg_tris, hnot_e0_dec⟩ := List.mem_filter.mp hg_out
        have hzb_not_g : z_b ∉ g := by
          intro hzb_g
          have hsub : e₀ ⊆ g := by
            rw [← he0_ab]
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with huya | huzb
            · exact huya ▸ hya_g
            · exact huzb ▸ hzb_g
          rw [decide_eq_true hsub] at hnot_e0_dec
          exact Bool.false_ne_true hnot_e0_dec
        have hp_not_g : p ∉ g := hNotInTri g hg_tris
        ext u
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw_g : w ∈ g := (Finset.mem_sdiff.mp hw).1
          have hw_zb : w ≠ z_b := fun h => hzb_not_g (h ▸ hw_g)
          have hw_p : w ≠ p := fun h => hp_not_g (h ▸ hw_g)
          rwa [Equiv.swap_apply_of_ne_of_ne hw_zb hw_p]
        · intro hu
          have hu_g : u ∈ g := (Finset.mem_sdiff.mp hu).1
          have hu_zb : u ≠ z_b := fun h => hzb_not_g (h ▸ hu_g)
          have hu_p : u ≠ p := fun h => hp_not_g (h ▸ hu_g)
          exact ⟨u, hu, Equiv.swap_apply_of_ne_of_ne hu_zb hu_p⟩
      have hInImg : (lkE [{w₁, y, z}, {w₂, y, z}] y_a).map (fun s => s.image σ) =
          [{p, w₁}, {p, w₂}] := by
        rw [hInEq w₁, hInEq w₂]
        have h1 : y_a ∈ ({w₁, y_a, z_b} : Finset (Fin N)) := by simp
        have h2 : y_a ∈ ({w₂, y_a, z_b} : Finset (Fin N)) := by simp
        rw [lkE_def]
        simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
          decide_eq_true h2, ↓reduceIte, List.map_cons, List.map_nil,
          hSdiff2 hw1_ya.symm hya_zb, hSdiff2 hw2_ya.symm hya_zb,
          Finset.image_insert, Finset.image_singleton]
        have hσw1 : σ w₁ = w₁ := Equiv.swap_apply_of_ne_of_ne hw1_zb hpw1.symm
        have hσw2 : σ w₂ = w₂ := Equiv.swap_apply_of_ne_of_ne hw2_zb hpw2.symm
        have hσzb : σ z_b = p := Equiv.swap_apply_left z_b p
        rw [hσw1, hσw2, hσzb, Finset.pair_comm w₁ p, Finset.pair_comm w₂ p]
      have hSufEval : lkE [{p, w₁, z_b}, {p, w₁, y_a}, {p, w₂, z_b}, {p, w₂, y_a}] y_a =
          [{p, w₁}, {p, w₂}] := by
        have h1 : y_a ∉ ({p, w₁, z_b} : Finset (Fin N)) := by simp [hp_ya.symm, hw1_ya.symm, hya_zb]
        have h2 : y_a ∈ ({p, w₁, y_a} : Finset (Fin N)) := by simp
        have h3 : y_a ∉ ({p, w₂, z_b} : Finset (Fin N)) := by simp [hp_ya.symm, hw2_ya.symm, hya_zb]
        have h4 : y_a ∈ ({p, w₂, y_a} : Finset (Fin N)) := by simp
        rw [lkE_def]
        simp only [List.filter_cons, List.filter_nil, decide_eq_false h1,
          decide_eq_true h2, decide_eq_false h3, decide_eq_true h4,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          hSdiff3 hp_ya.symm hw1_ya.symm, hSdiff3 hp_ya.symm hw2_ya.symm]
      have hLkEdgeApp : lkE tris_edge y_a =
          lkE L_out y_a ++ lkE [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] y_a := by
        rw [lkE_def, tris_edge_def, List.filter_append, List.map_append, ← lkE_def, ← lkE_def]
      have hPermImg : List.Perm ((lkE tris y_a).map (fun s => s.image σ))
          (lkE L_out y_a ++ [{p, w₁}, {p, w₂}]) := by
        have h1 := (hLkSplitB y_a).map (fun s => s.image σ)
        rwa [List.map_append, hOutFix, hInImg] at h1
      have hPermEdge : List.Perm (lkE tris_edge y_a)
          (lkE L_out y_a ++ [{p, w₁}, {p, w₂}]) := by
        rw [hLkEdgeApp, ← hSufEval]
        exact List.Perm.append (List.Perm.refl _) ((hSufP.filter _).map _)
      exact h1DPermRelabel σ (lkE tris y_a) (lkE tris_edge y_a) σ.injective
        (hPermEdge.trans hPermImg.symm) (hLinks y_a hya_v)

    have hLinks_edge : ∀ v ∈ surf2Verts N tris_edge, IsValid1D (lkE tris_edge v) := by
      intro v hv
      rw [hVerts_edge] at hv
      rcases Finset.mem_insert.mp hv with hvp | hv_old
      · rw [hvp]
        have hLkApp : lkE tris_edge p =
            lkE L_out p ++ lkE [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] p := by
          rw [lkE_def, tris_edge_def, List.filter_append, List.map_append, ← lkE_def, ← lkE_def]
        have hOutNil : lkE L_out p = [] := by
          rw [lkE_def, hFilterNil L_out (fun f => p ∈ f)
            (fun g hg => hNotInTri g (List.mem_filter.mp hg).1), List.map_nil]
        have h1 : p ∈ ({p, w₁, z} : Finset (Fin N)) := by simp
        have h2 : p ∈ ({p, w₁, y} : Finset (Fin N)) := by simp
        have h3 : p ∈ ({p, w₂, z} : Finset (Fin N)) := by simp
        have h4 : p ∈ ({p, w₂, y} : Finset (Fin N)) := by simp
        have hSufP : lkE [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] p =
            [{w₁, z}, {w₁, y}, {w₂, z}, {w₂, y}] := by
          rw [lkE_def]
          simp only [List.filter_cons, List.filter_nil, decide_eq_true h1,
            decide_eq_true h2, decide_eq_true h3, decide_eq_true h4, ↓reduceIte,
            List.map_cons, List.map_nil,
            hSdiff1 hpw1 hpz, hSdiff1 hpw1 hpy, hSdiff1 hpw2 hpz, hSdiff1 hpw2 hpy]
        rw [hLkApp, hOutNil, List.nil_append, hSufP]
        exact h1DCycle4 hyz hw1y.symm hw2y.symm hw1z.symm hw2z.symm hw12
      · by_cases hvw1 : v = w₁
        · rw [hvw1]
          exact hLkApexB w₁ w₂ hw12 hw1y hw1z hpw1 hpw2 hw1_v
            (List.Perm.refl _) (List.Perm.refl _)
        · by_cases hvw2 : v = w₂
          · rw [hvw2]
            have hSwap4 : @List.Perm (Finset (Fin N))
                [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}]
                [{p, w₂, z}, {p, w₂, y}, {p, w₁, z}, {p, w₁, y}] :=
              @List.perm_append_comm (Finset (Fin N))
                [{p, w₁, z}, {p, w₁, y}] [{p, w₂, z}, {p, w₂, y}]
            exact hLkApexB w₂ w₁ hw12.symm hw2y hw2z hpw2 hpw1 hw2_v
              (List.Perm.swap _ _ []) hSwap4
          · by_cases hvy : v = y
            · rw [hvy]
              exact hLkEndB y z hyz hpy hpz hw1y hw1z hw2y hw2z hy_v
                rfl (fun _ => rfl) (List.Perm.refl _)
            · by_cases hvz : v = z
              · rw [hvz]
                have hPairZY : ({z, y} : Finset (Fin N)) = e₀ := Finset.pair_comm z y
                have hTriZY : ∀ w : Fin N, ({w, y, z} : Finset (Fin N)) = {w, z, y} := by
                  intro w; ext u; simp; tauto
                have hSwapPairs : @List.Perm (Finset (Fin N))
                    [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}]
                    [{p, w₁, y}, {p, w₁, z}, {p, w₂, y}, {p, w₂, z}] := by
                  change List.Perm ([{p, w₁, z}, {p, w₁, y}] ++ [{p, w₂, z}, {p, w₂, y}])
                    ([{p, w₁, y}, {p, w₁, z}] ++ [{p, w₂, y}, {p, w₂, z}])
                  exact List.Perm.append (List.Perm.swap _ _ []) (List.Perm.swap _ _ [])
                exact hLkEndB z y hyz.symm hpz hpy hw1z hw1y hw2z hw2y hz_v
                  hPairZY hTriZY hSwapPairs
              · have hvp : v ≠ p := fun h => hp (h ▸ hv_old)
                have hi1 : v ∉ ({w₁, y, z} : Finset (Fin N)) := by simp [hvw1, hvy, hvz]
                have hi2 : v ∉ ({w₂, y, z} : Finset (Fin N)) := by simp [hvw2, hvy, hvz]
                have hs1 : v ∉ ({p, w₁, z} : Finset (Fin N)) := by simp [hvp, hvw1, hvz]
                have hs2 : v ∉ ({p, w₁, y} : Finset (Fin N)) := by simp [hvp, hvw1, hvy]
                have hs3 : v ∉ ({p, w₂, z} : Finset (Fin N)) := by simp [hvp, hvw2, hvz]
                have hs4 : v ∉ ({p, w₂, y} : Finset (Fin N)) := by simp [hvp, hvw2, hvy]
                have hInNil : lkE [{w₁, y, z}, {w₂, y, z}] v = [] := by
                  rw [lkE_def]
                  simp only [List.filter_cons, List.filter_nil, decide_eq_false hi1,
                    decide_eq_false hi2, Bool.false_eq_true, ↓reduceIte, List.map_nil]
                have hSufNil : lkE [{p, w₁, z}, {p, w₁, y}, {p, w₂, z}, {p, w₂, y}] v = [] := by
                  rw [lkE_def]
                  simp only [List.filter_cons, List.filter_nil, decide_eq_false hs1,
                    decide_eq_false hs2, decide_eq_false hs3, decide_eq_false hs4,
                    Bool.false_eq_true, ↓reduceIte, List.map_nil]
                have hLkEq : lkE tris_edge v = lkE L_out v := by
                  rw [lkE_def, tris_edge_def, List.filter_append, List.map_append,
                    ← lkE_def, ← lkE_def, hSufNil, List.append_nil]
                have hPOut : List.Perm (lkE L_out v) (lkE tris v) := by
                  have h1 := (hLkSplitB v).symm
                  rwa [hInNil, List.append_nil] at h1
                rw [hLkEq]
                exact h1DPerm hPOut (hLinks v hv_old)

    have hEuler_edge : ((surf2Verts N tris_edge).card : ℤ) - ((surf2Edges N tris_edge).card : ℤ) +
        (tris_edge.length : ℤ) = 2 := by
      rw [hCardV_edge, hCardE_edge, hLen_edge]
      push_cast
      linarith [hEuler]

    exact hFinishPerm hPerm'
      ⟨hNe_edge, hNodup_edge, hCard3_edge, hMult_edge, hLinks_edge⟩ hConn_edge hEuler_edge

