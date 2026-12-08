import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part080

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1s1_ori_surf_cohom_dim_and_even_chi : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      let chi : ℤ := (nV : ℤ) - ((combUndirEdges nV tris).card : ℤ) + (tris.length : ℤ)
      chi ≤ 2 ∧
      Even chi ∧
      (Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) : ℤ) -
        (Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) : ℤ) = 2 - chi :=
by
  intro nV tris hOri
  dsimp only
  let chi : ℤ := (nV : ℤ) - ((combUndirEdges nV tris).card : ℤ) + (tris.length : ℤ)
  change chi ≤ 2 ∧ Even chi ∧
    (Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) : ℤ) -
      (Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) : ℤ) = 2 - chi
  rcases hOri with ⟨hnV, hTrisNe, _hTrisNodup, hTriDist, hDirNodup, hDirSymm, hLink, hConn⟩
  let E_set : Finset (Fin nV × Fin nV) := combUndirEdges nV tris
  let d₀ := combD0 nV tris
  let d₁ := combD1 nV tris
  let p₁ := combPartial1 nV tris
  let T : ℕ := tris.length
  have hT_pos : 0 < T := List.length_pos_of_ne_nil hTrisNe

  have hDirNe : ∀ p ∈ combDirEdges tris, p.1 ≠ p.2 := by
    intro p hp
    unfold combDirEdges at hp
    rcases List.mem_flatMap.mp hp with ⟨t, ht, hp_t⟩
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_t
    rcases hp_t with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31

  have hTriEdgesInDir : ∀ i : Fin T,
      let t := tris[i.val]'i.isLt
      (t.1, t.2.1) ∈ combDirEdges tris ∧
      (t.2.1, t.2.2) ∈ combDirEdges tris ∧
      (t.2.2, t.1) ∈ combDirEdges tris := by
    intro i
    dsimp only
    have ht : tris[i.val]'i.isLt ∈ tris := List.getElem_mem i.isLt
    unfold combDirEdges
    exact ⟨List.mem_flatMap.mpr ⟨_, ht, by simp⟩,
           List.mem_flatMap.mpr ⟨_, ht, by simp⟩,
           List.mem_flatMap.mpr ⟨_, ht, by simp⟩⟩

  have hSkew_neg : ∀ (α : ↥E_set → ℚ) (x y : Fin nV),
      combEvalSkew α y x = - combEvalSkew α x y := by
    intro α x y
    unfold combEvalSkew
    by_cases hxy : (x, y) ∈ combUndirEdges nV tris
    · have hlt : x < y := (Finset.mem_filter.mp hxy).2
      have hyx : (y, x) ∉ combUndirEdges nV tris := by
        intro h; exact lt_asymm hlt (Finset.mem_filter.mp h).2
      simp [hxy, hyx]
    · by_cases hyx : (y, x) ∈ combUndirEdges nV tris
      · simp [hxy, hyx]
      · simp [hxy, hyx]

  have hSkew_mem : ∀ (α : ↥E_set → ℚ) (e : ↥E_set),
      combEvalSkew α e.val.1 e.val.2 = α e := by
    intro α ⟨⟨x, y⟩, hxy⟩
    unfold combEvalSkew
    exact dif_pos hxy

  have hSkew_add : ∀ (α β : ↥E_set → ℚ) (x y : Fin nV),
      combEvalSkew (α + β) x y = combEvalSkew α x y + combEvalSkew β x y := by
    intro α β x y
    unfold combEvalSkew
    split_ifs <;> simp [Pi.add_apply]
    ring

  have hSkew_smul : ∀ (c : ℚ) (α : ↥E_set → ℚ) (x y : Fin nV),
      combEvalSkew (c • α) x y = c * combEvalSkew α x y := by
    intro c α x y
    unfold combEvalSkew
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

  have hSkew_of_anti : ∀ (K : Fin nV → Fin nV → ℚ),
      (∀ x y : Fin nV, K y x = - K x y) →
      ∀ {x y : Fin nV}, (x, y) ∈ combDirEdges tris →
        combEvalSkew (fun e : ↥E_set => K e.val.1 e.val.2) x y = K x y := by
    intro K hAnti x y hxy_dir
    have hne : x ≠ y := hDirNe (x, y) hxy_dir
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (x, y) ∈ combUndirEdges nV tris :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxy_dir, hlt⟩
      unfold combEvalSkew
      rw [dif_pos hmem]
    · have hyx_dir : (y, x) ∈ combDirEdges tris := hDirSymm (x, y) hxy_dir
      have hmem_yx : (y, x) ∈ combUndirEdges nV tris :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyx_dir, hgt⟩
      have hnot_xy : (x, y) ∉ combUndirEdges nV tris := by
        intro h; exact lt_asymm hgt (Finset.mem_filter.mp h).2
      unfold combEvalSkew
      rw [dif_neg hnot_xy, dif_pos hmem_yx]
      dsimp only
      linarith [hAnti x y]

  have hSkew_d0 : ∀ (f : Fin nV → ℚ) {x y : Fin nV},
      (x, y) ∈ combDirEdges tris → combEvalSkew (d₀ f) x y = f y - f x := by
    intro f x y hxy
    exact hSkew_of_anti (fun a b => f b - f a) (fun a b => by ring) hxy

  have hFlatSum : ∀ (L : List (CombTri nV)) (Φ : Fin nV × Fin nV → ℚ),
      ((combDirEdges L).map Φ).sum =
        (L.map (fun t => Φ (t.1, t.2.1) + Φ (t.2.1, t.2.2) + Φ (t.2.2, t.1))).sum := by
    intro L Φ
    induction L with
    | nil => rfl
    | cons t tl ih =>
      rw [show combDirEdges (t :: tl) =
          [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ combDirEdges tl from rfl,
        List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring

  have hSumTriToUndir : ∀ (Φ : Fin nV × Fin nV → ℚ),
      (∑ i : Fin T,
        let t := tris[i.val]'i.isLt
        Φ (t.1, t.2.1) + Φ (t.2.1, t.2.2) + Φ (t.2.2, t.1)) =
      ∑ e : ↥E_set, (Φ e.val + Φ (e.val.2, e.val.1)) := by
    intro Φ
    let g : CombTri nV → ℚ := fun t => Φ (t.1, t.2.1) + Φ (t.2.1, t.2.2) + Φ (t.2.2, t.1)
    have h1 : (∑ i : Fin T, g (tris[i.val]'i.isLt)) = (tris.map g).sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := tris)]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    change (∑ i : Fin T, g (tris[i.val]'i.isLt)) = _
    rw [h1, ← hFlatSum tris Φ, ← List.sum_toFinset Φ hDirNodup]
    let D := (combDirEdges tris).toFinset
    let E_gt := D.filter (fun p => p.2 < p.1)
    have hDisj : Disjoint E_set E_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hUnion : E_set ∪ E_gt = D := by
      ext p
      simp only [E_set, combUndirEdges, E_gt, D, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hp
        have hne : p.1 ≠ p.2 := hDirNe p (List.mem_toFinset.mp hp)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    have hImg : E_gt = E_set.image Prod.swap := by
      ext ⟨x, y⟩
      simp only [E_gt, E_set, combUndirEdges, D, Finset.mem_filter, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, List.mem_toFinset]
      constructor
      · rintro ⟨hxy, hyx_lt⟩
        exact ⟨y, x, ⟨hDirSymm (x, y) hxy, hyx_lt⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨hab, hab_lt⟩, rfl, rfl⟩
        exact ⟨hDirSymm (a, b) hab, hab_lt⟩
    change ∑ p ∈ D, Φ p = _
    rw [← hUnion, Finset.sum_union hDisj, hImg,
      Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h),
      ← Finset.sum_add_distrib, ← Finset.sum_coe_sort E_set]
    rfl

  have hBZ : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    obtain ⟨h1, h2, h3⟩ := hTriEdgesInDir i
    change combEvalSkew (d₀ f) _ _ + combEvalSkew (d₀ f) _ _ + combEvalSkew (d₀ f) _ _ = 0
    rw [hSkew_d0 f h1, hSkew_d0 f h2, hSkew_d0 f h3]
    ring

  have hRkD0 : Module.finrank ℚ ↥(LinearMap.range d₀) + 1 = nV := by
    let v₀ : Fin nV := ⟨0, hnV⟩
    let oneFn : Fin nV → ℚ := fun _ => 1
    have hOneNe : oneFn ≠ 0 := by
      intro h0
      have : (1 : ℚ) = 0 := congrFun h0 v₀
      exact one_ne_zero this
    have hKerD0 : LinearMap.ker d₀ = Submodule.span ℚ {oneFn} := by
      apply le_antisymm
      · intro f hf
        rw [LinearMap.mem_ker] at hf
        have hStepEq : ∀ x y : Fin nV,
            ((x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris) → f x = f y := by
          intro x y hxy_or
          have hxy : (x, y) ∈ combDirEdges tris := by
            rcases hxy_or with h | h
            · exact h
            · exact hDirSymm (y, x) h
          have h0 : combEvalSkew (d₀ f) x y = 0 := by
            rw [hf]; unfold combEvalSkew; split_ifs <;> simp
          have hdiff : f y - f x = 0 := by rw [← hSkew_d0 f hxy, h0]
          linarith
        have hConst : ∀ w : Fin nV, f v₀ = f w := by
          intro w
          exact Relation.ReflTransGen.head_induction_on (hConn v₀ w) rfl
            (fun {a b} hab _ ih => (hStepEq a b hab).trans ih)
        rw [Submodule.mem_span_singleton]
        refine ⟨f v₀, ?_⟩
        ext w
        simp [oneFn, hConst w]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        ext e
        simp [d₀, combD0, oneFn]
    have hFinKer : Module.finrank ℚ ↥(LinearMap.ker d₀) = 1 := by
      rw [hKerD0, finrank_span_singleton hOneNe]
    have hRN := LinearMap.finrank_range_add_finrank_ker d₀
    rw [hFinKer, Module.finrank_fin_fun ℚ] at hRN
    exact hRN

  have hAdj : ∀ (f : Fin nV → ℚ) (z : ↥E_set → ℚ),
      (∑ e : ↥E_set, d₀ f e * z e) = ∑ v : Fin nV, f v * p₁ z v := by
    intro f z
    have hSum2 : (∑ v : Fin nV, f v * ∑ e : ↥E_set, if e.val.2 = v then z e else 0) =
        ∑ e : ↥E_set, f e.val.2 * z e := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    have hSum1 : (∑ v : Fin nV, f v * ∑ e : ↥E_set, if e.val.1 = v then z e else 0) =
        ∑ e : ↥E_set, f e.val.1 * z e := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp
    calc (∑ e : ↥E_set, d₀ f e * z e)
        = ∑ e : ↥E_set, (f e.val.2 * z e - f e.val.1 * z e) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            change (f e.val.2 - f e.val.1) * z e = _
            ring
      _ = (∑ e : ↥E_set, f e.val.2 * z e) - (∑ e : ↥E_set, f e.val.1 * z e) :=
            Finset.sum_sub_distrib _ _
      _ = (∑ v : Fin nV, f v * ∑ e : ↥E_set, if e.val.2 = v then z e else 0) -
          (∑ v : Fin nV, f v * ∑ e : ↥E_set, if e.val.1 = v then z e else 0) := by
            rw [hSum2, hSum1]
      _ = ∑ v : Fin nV, f v * p₁ z v := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            change _ = f v * (_ - _)
            ring

  have hOrth : ∀ α : ↥E_set → ℚ,
      (∀ z ∈ LinearMap.ker p₁, ∑ e : ↥E_set, α e * z e = 0) → α ∈ LinearMap.range d₀ := by
    intro α hOrth_α
    by_contra hNot
    obtain ⟨g, hg_sub, hg_α⟩ :=
      LinearMap.exists_extend_of_notMem (0 : ↥(LinearMap.range d₀) →ₗ[ℚ] ℚ) hNot (1 : ℚ)
    let z : ↥E_set → ℚ := fun e => g (Pi.single e 1)
    have hg_eq : ∀ γ : ↥E_set → ℚ, g γ = ∑ e : ↥E_set, γ e * z e := by
      intro γ
      have hγ : γ = ∑ e : ↥E_set, γ e • (Pi.single e (1 : ℚ) : ↥E_set → ℚ) := by
        ext e'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hγ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul]
    have hz_ker : z ∈ LinearMap.ker p₁ := by
      rw [LinearMap.mem_ker]
      ext v
      have hv_adj := hAdj (Pi.single v 1) z
      have hv_rhs : (∑ u : Fin nV, (Pi.single v (1 : ℚ) : Fin nV → ℚ) u * p₁ z u) = p₁ z v := by
        simp [Pi.single_apply]
      rw [hv_rhs, ← hg_eq (d₀ (Pi.single v 1))] at hv_adj
      have hmem : d₀ (Pi.single v 1) ∈ LinearMap.range d₀ := ⟨Pi.single v 1, rfl⟩
      have hcomp : g (d₀ (Pi.single v 1)) = 0 := by
        simpa using LinearMap.congr_fun hg_sub ⟨d₀ (Pi.single v 1), hmem⟩
      exact hv_adj.symm.trans hcomp
    have h0 : ∑ e : ↥E_set, α e * z e = 0 := hOrth_α z hz_ker
    rw [← hg_eq α, hg_α] at h0
    exact one_ne_zero h0

  let triSides : CombTri nV → List (Fin nV × Fin nV) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hUniqueSideAux : ∀ (L : List (CombTri nV)),
      (L.flatMap triSides).Nodup →
      ∀ (i j : Fin L.length) (p : Fin nV × Fin nV),
        p ∈ triSides (L[i.val]'i.isLt) →
        p ∈ triSides (L[j.val]'j.isLt) → i = j := by
    intro L hnd
    induction L with
    | nil => intro i; exact Fin.elim0 i
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rcases hnd with ⟨_, hnd_tl, hdisj⟩
      intro ⟨iv, hi⟩ ⟨jv, hj⟩ p hpi hpj
      cases iv with
      | zero =>
        cases jv with
        | zero => rfl
        | succ j' =>
          exfalso
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          have hp_tl : p ∈ tl.flatMap triSides :=
            List.mem_flatMap.mpr ⟨tl[j']'hj', List.getElem_mem hj', hpj⟩
          exact hdisj p hpi p hp_tl rfl
      | succ i' =>
        have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
        cases jv with
        | zero =>
          exfalso
          have hp_tl : p ∈ tl.flatMap triSides :=
            List.mem_flatMap.mpr ⟨tl[i']'hi', List.getElem_mem hi', hpi⟩
          exact hdisj p hpj p hp_tl rfl
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          have heq := ih hnd_tl ⟨i', hi'⟩ ⟨j', hj'⟩ p hpi hpj
          exact Fin.ext (congrArg Nat.succ (Fin.mk.inj heq))

  have hUniqueSide : ∀ (i j : Fin T) (p : Fin nV × Fin nV),
      p ∈ triSides (tris[i.val]'i.isLt) →
      p ∈ triSides (tris[j.val]'j.isLt) → i = j :=
    hUniqueSideAux tris hDirNodup

  have hSkew_single : ∀ (e : ↥E_set) (p q : Fin nV),
      combEvalSkew (Pi.single e (1 : ℚ)) p q =
        (if (p, q) = e.val then 1 else 0) - (if (p, q) = (e.val.2, e.val.1) then 1 else 0) := by
    intro ⟨⟨x, y⟩, hxy⟩ p q
    dsimp only
    have hlt : x < y := (Finset.mem_filter.mp hxy).2
    have hne_xy : (x, y) ≠ (y, x) := fun h => ne_of_lt hlt (Prod.mk.inj h).1
    by_cases hpq1 : (p, q) = (x, y)
    · rcases Prod.mk.inj hpq1 with ⟨hp, hq⟩
      subst hp; subst hq
      rw [if_pos rfl, if_neg hne_xy, sub_zero]
      unfold combEvalSkew
      rw [dif_pos hxy, Pi.single_eq_same]
    · by_cases hqp1 : (p, q) = (y, x)
      · rcases Prod.mk.inj hqp1 with ⟨hp, hq⟩
        subst hp; subst hq
        rw [if_neg hne_xy.symm, if_pos rfl, zero_sub, hSkew_neg]
        unfold combEvalSkew
        rw [dif_pos hxy, Pi.single_eq_same]
      · rw [if_neg hpq1, if_neg hqp1, sub_self]
        unfold combEvalSkew
        split_ifs with h1 h2
        · apply Pi.single_eq_of_ne
          intro heq
          exact hpq1 (congrArg Subtype.val heq)
        · rw [neg_eq_zero]
          apply Pi.single_eq_of_ne
          intro heq
          have hqp_eq : (q, p) = (x, y) := congrArg Subtype.val heq
          exact hqp1 (Prod.ext (Prod.mk.inj hqp_eq).2 (Prod.mk.inj hqp_eq).1)
        · rfl

  let sideInd : Fin nV × Fin nV → Fin T → ℚ := fun p m =>
    let t := tris[m.val]'m.isLt
    (if (t.1, t.2.1) = p then 1 else 0) +
    (if (t.2.1, t.2.2) = p then 1 else 0) +
    (if (t.2.2, t.1) = p then 1 else 0)

  have hSideInd_eq : ∀ (i : Fin T) (p : Fin nV × Fin nV),
      p ∈ triSides (tris[i.val]'i.isLt) → sideInd p = Pi.single i (1 : ℚ) := by
    intro i p hpi
    ext m
    by_cases hmi : m = i
    · subst hmi
      rw [Pi.single_eq_same]
      dsimp only [sideInd]
      let t := tris[m.val]'m.isLt
      obtain ⟨h12, h23, h31⟩ := hTriDist t (List.getElem_mem m.isLt)
      simp only [triSides, List.mem_cons, List.not_mem_nil, or_false] at hpi
      rcases hpi with rfl | rfl | rfl
      · have hn2 : (t.2.1, t.2.2) ≠ (t.1, t.2.1) := fun h => h12 (Prod.mk.inj h).1.symm
        have hn3 : (t.2.2, t.1) ≠ (t.1, t.2.1) := fun h => h31 (Prod.mk.inj h).1
        rw [if_pos rfl, if_neg hn2, if_neg hn3]; ring
      · have hn1 : (t.1, t.2.1) ≠ (t.2.1, t.2.2) := fun h => h12 (Prod.mk.inj h).1
        have hn3 : (t.2.2, t.1) ≠ (t.2.1, t.2.2) := fun h => h23 (Prod.mk.inj h).1.symm
        rw [if_neg hn1, if_pos rfl, if_neg hn3]; ring
      · have hn1 : (t.1, t.2.1) ≠ (t.2.2, t.1) := fun h => h31 (Prod.mk.inj h).1.symm
        have hn2 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := fun h => h23 (Prod.mk.inj h).1
        rw [if_neg hn1, if_neg hn2, if_pos rfl]; ring
    · rw [Pi.single_eq_of_ne hmi]
      have hnot : p ∉ triSides (tris[m.val]'m.isLt) := fun hpm =>
        hmi (hUniqueSide m i p hpm hpi)
      simp only [triSides, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      rcases hnot with ⟨hn1, hn2, hn3⟩
      dsimp only [sideInd]
      rw [if_neg (Ne.symm hn1), if_neg (Ne.symm hn2), if_neg (Ne.symm hn3)]
      ring

  let inSub : Fin T → Fin T → Prop :=
    fun i j => (Pi.single i (1 : ℚ) : Fin T → ℚ) - Pi.single j 1 ∈ LinearMap.range d₁

  have hInSub_refl : ∀ i : Fin T, inSub i i := by
    intro i; dsimp only [inSub]; rw [sub_self]; exact Submodule.zero_mem _

  have hInSub_symm : ∀ {i j : Fin T}, inSub i j → inSub j i := by
    intro i j hij
    have hneg := Submodule.neg_mem _ hij
    simpa only [inSub, neg_sub] using hneg

  have hInSub_trans : ∀ {i j m : Fin T}, inSub i j → inSub j m → inSub i m := by
    intro i j m hij hjm
    have hadd := Submodule.add_mem _ hij hjm
    have heq : ((Pi.single i (1 : ℚ) : Fin T → ℚ) - Pi.single j 1) +
        (Pi.single j 1 - Pi.single m 1) = Pi.single i 1 - Pi.single m 1 := by abel
    rwa [heq] at hadd

  have hEdge_inSub : ∀ (i j : Fin T) (x y : Fin nV),
      (x, y) ∈ triSides (tris[i.val]'i.isLt) →
      (y, x) ∈ triSides (tris[j.val]'j.isLt) →
      inSub i j := by
    intro i j x y hxy_i hyx_j
    have hxy_dir : (x, y) ∈ combDirEdges tris :=
      List.mem_flatMap.mpr ⟨tris[i.val]'i.isLt, List.getElem_mem i.isLt, hxy_i⟩
    have hne : x ≠ y := hDirNe (x, y) hxy_dir
    have hd1_single : ∀ (e : ↥E_set),
        d₁ (Pi.single e 1) = sideInd e.val - sideInd (e.val.2, e.val.1) := by
      intro e
      ext m
      let tm := tris[m.val]'m.isLt
      change combEvalSkew (Pi.single e 1) tm.1 tm.2.1 +
          combEvalSkew (Pi.single e 1) tm.2.1 tm.2.2 +
          combEvalSkew (Pi.single e 1) tm.2.2 tm.1 =
        sideInd e.val m - sideInd (e.val.2, e.val.1) m
      dsimp only [sideInd, tm]
      rw [hSkew_single, hSkew_single, hSkew_single]
      ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let e : ↥E_set := ⟨(x, y), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxy_dir, hlt⟩⟩
      refine ⟨Pi.single e 1, ?_⟩
      rw [hd1_single e, hSideInd_eq i (x, y) hxy_i, hSideInd_eq j (y, x) hyx_j]
    · have hyx_dir : (y, x) ∈ combDirEdges tris :=
        List.mem_flatMap.mpr ⟨tris[j.val]'j.isLt, List.getElem_mem j.isLt, hyx_j⟩
      let e : ↥E_set := ⟨(y, x), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyx_dir, hgt⟩⟩
      refine ⟨- Pi.single e 1, ?_⟩
      rw [map_neg, hd1_single e, hSideInd_eq j (y, x) hyx_j, hSideInd_eq i (x, y) hxy_i, neg_sub]

  let arrowOpt : Fin nV → CombTri nV → Option (Fin nV × Fin nV) := fun v t =>
    if v = t.1 then some (t.2.1, t.2.2)
    else if v = t.2.1 then some (t.2.2, t.1)
    else if v = t.2.2 then some (t.1, t.2.1)
    else none

  have hArrowSides : ∀ (v : Fin nV) (t : CombTri nV) (p q : Fin nV),
      arrowOpt v t = some (p, q) →
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ (v, p) ∈ triSides t ∧ (q, v) ∈ triSides t := by
    intro v t p q hOpt
    dsimp only [arrowOpt] at hOpt
    split_ifs at hOpt with h1 h2 h3
    · cases hOpt; subst h1; exact ⟨Or.inl rfl, by simp [triSides], by simp [triSides]⟩
    · cases hOpt; subst h2; exact ⟨Or.inr (Or.inl rfl), by simp [triSides], by simp [triSides]⟩
    · cases hOpt; subst h3; exact ⟨Or.inr (Or.inr rfl), by simp [triSides], by simp [triSides]⟩

  have hVertArrow : ∀ (v : Fin nV) (t : CombTri nV),
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → ∃ p q : Fin nV, arrowOpt v t = some (p, q) := by
    intro v t hv
    dsimp only [arrowOpt]
    by_cases h1 : v = t.1
    · exact ⟨t.2.1, t.2.2, by rw [if_pos h1]⟩
    · by_cases h2 : v = t.2.1
      · exact ⟨t.2.2, t.1, by rw [if_neg h1, if_pos h2]⟩
      · rcases hv with ha | hb | hc
        · exact absurd ha h1
        · exact absurd hb h2
        · exact ⟨t.1, t.2.1, by rw [if_neg h1, if_neg h2, if_pos hc]⟩

  have hStar_inSub : ∀ (v : Fin nV),
      (∃ i_v : Fin T,
        v = (tris[i_v.val]'i_v.isLt).1 ∨
        v = (tris[i_v.val]'i_v.isLt).2.1 ∨
        v = (tris[i_v.val]'i_v.isLt).2.2) ∧
      (∀ i j : Fin T,
        (v = (tris[i.val]'i.isLt).1 ∨ v = (tris[i.val]'i.isLt).2.1 ∨ v = (tris[i.val]'i.isLt).2.2) →
        (v = (tris[j.val]'j.isLt).1 ∨ v = (tris[j.val]'j.isLt).2.1 ∨ v = (tris[j.val]'j.isLt).2.2) →
        inSub i j) := by
    intro v
    rcases hLink v with ⟨us, _hus_nd, _hv_not, hus_len, hPerm⟩
    let k := us.length
    have hk_pos : 0 < k := by omega
    have hMemArrow : ∀ r : ℕ, ∀ hr : r < k,
        ∃ i : Fin T, arrowOpt v (tris[i.val]'i.isLt) =
          some (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) := by
      intro r hr
      have hmem_rhs : (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) ∈
          (List.finRange k).map (fun i =>
            (us[i.val]'i.isLt, us[(i.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
        List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩
      have hmem_lhs := hPerm.mem_iff.mpr hmem_rhs
      unfold combLinkArrows at hmem_lhs
      rcases List.mem_filterMap.mp hmem_lhs with ⟨t, ht, hOpt⟩
      rcases List.mem_iff_getElem.mp ht with ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm⟩, hOpt⟩
    let idxFan : ∀ r : ℕ, r < k → Fin T := fun r hr => Classical.choose (hMemArrow r hr)
    have hIdxSpec : ∀ (r : ℕ) (hr : r < k),
        arrowOpt v (tris[(idxFan r hr).val]'(idxFan r hr).isLt) =
          some (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) :=
      fun r hr => Classical.choose_spec (hMemArrow r hr)
    have hFanConn : ∀ (r : ℕ) (hr : r < k), inSub (idxFan 0 hk_pos) (idxFan r hr) := by
      intro r
      induction r with
      | zero => intro _; exact hInSub_refl _
      | succ r ih =>
        intro hr1
        have hr : r < k := Nat.lt_of_succ_lt hr1
        have hmod : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt hr1
        have h1 := (hArrowSides v _ _ _ (hIdxSpec r hr)).2.2
        have h2 := (hArrowSides v _ _ _ (hIdxSpec (r + 1) hr1)).2.1
        have h1' : (us[r + 1]'hr1, v) ∈ triSides (tris[(idxFan r hr).val]'(idxFan r hr).isLt) := by
          simpa [hmod] using h1
        exact hInSub_trans (ih hr) (hEdge_inSub _ _ (us[r + 1]'hr1) v h1' h2)
    have hAnyEqFan : ∀ (i : Fin T),
        (v = (tris[i.val]'i.isLt).1 ∨ v = (tris[i.val]'i.isLt).2.1 ∨ v = (tris[i.val]'i.isLt).2.2) →
        inSub (idxFan 0 hk_pos) i := by
      intro i hvi
      obtain ⟨p, q, hOpt⟩ := hVertArrow v (tris[i.val]'i.isLt) hvi
      have hmem_lhs : (p, q) ∈ combLinkArrows tris v :=
        List.mem_filterMap.mpr ⟨tris[i.val]'i.isLt, List.getElem_mem i.isLt, hOpt⟩
      have hmem_rhs := hPerm.mem_iff.mp hmem_lhs
      rcases List.mem_map.mp hmem_rhs with ⟨⟨r, hr⟩, _, hpq_eq⟩
      have hp_eq : us[r]'hr = p := (Prod.mk.inj hpq_eq).1
      have hvp_i : (v, us[r]'hr) ∈ triSides (tris[i.val]'i.isLt) := by
        rw [hp_eq]; exact (hArrowSides v _ p q hOpt).2.1
      have hvp_r : (v, us[r]'hr) ∈ triSides (tris[(idxFan r hr).val]'(idxFan r hr).isLt) :=
        (hArrowSides v _ _ _ (hIdxSpec r hr)).2.1
      have hi_eq : i = idxFan r hr := hUniqueSide i (idxFan r hr) (v, us[r]'hr) hvp_i hvp_r
      rw [hi_eq]
      exact hFanConn r hr
    refine ⟨⟨idxFan 0 hk_pos, (hArrowSides v _ _ _ (hIdxSpec 0 hk_pos)).1⟩, ?_⟩
    intro i j hvi hvj
    exact hInSub_trans (hInSub_symm (hAnyEqFan i hvi)) (hAnyEqFan j hvj)

  have hKerD1 : Module.finrank ℚ ↥(LinearMap.ker d₁) + T = E_set.card + 1 := by
    let i₀ : Fin T := ⟨0, hT_pos⟩
    let repTri : Fin nV → Fin T := fun u => Classical.choose (hStar_inSub u).1
    have hRepSpec : ∀ u : Fin nV,
        u = (tris[(repTri u).val]'(repTri u).isLt).1 ∨
        u = (tris[(repTri u).val]'(repTri u).isLt).2.1 ∨
        u = (tris[(repTri u).val]'(repTri u).isLt).2.2 :=
      fun u => Classical.choose_spec (hStar_inSub u).1
    have hStepRep : ∀ x y : Fin nV,
        ((x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris) →
        inSub (repTri x) (repTri y) := by
      intro x y hxy_or
      have hxy : (x, y) ∈ combDirEdges tris := by
        rcases hxy_or with h | h
        · exact h
        · exact hDirSymm (y, x) h
      unfold combDirEdges at hxy
      rcases List.mem_flatMap.mp hxy with ⟨t, ht, hxy_t⟩
      rcases List.mem_iff_getElem.mp ht with ⟨m, hm, rfl⟩
      let im : Fin T := ⟨m, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy_t
      have hxm : x = (tris[im.val]'im.isLt).1 ∨ x = (tris[im.val]'im.isLt).2.1 ∨
          x = (tris[im.val]'im.isLt).2.2 := by
        dsimp only [im]
        rcases hxy_t with h | h | h
        · exact Or.inl (Prod.mk.inj h).1
        · exact Or.inr (Or.inl (Prod.mk.inj h).1)
        · exact Or.inr (Or.inr (Prod.mk.inj h).1)
      have hym : y = (tris[im.val]'im.isLt).1 ∨ y = (tris[im.val]'im.isLt).2.1 ∨
          y = (tris[im.val]'im.isLt).2.2 := by
        dsimp only [im]
        rcases hxy_t with h | h | h
        · exact Or.inr (Or.inl (Prod.mk.inj h).2)
        · exact Or.inr (Or.inr (Prod.mk.inj h).2)
        · exact Or.inl (Prod.mk.inj h).2
      exact hInSub_trans
        ((hStar_inSub x).2 (repTri x) im (hRepSpec x) hxm)
        ((hStar_inSub y).2 im (repTri y) hym (hRepSpec y))
    have hAllRep : ∀ u w : Fin nV, inSub (repTri u) (repTri w) := by
      intro u w
      exact Relation.ReflTransGen.head_induction_on (hConn u w) (hInSub_refl _)
        (fun {a b} hab _ ih => hInSub_trans (hStepRep a b hab) ih)
    have hAllInSub : ∀ i : Fin T, inSub i i₀ := by
      intro i
      let vi := (tris[i.val]'i.isLt).1
      let v0 := (tris[i₀.val]'i₀.isLt).1
      exact hInSub_trans
        ((hStar_inSub vi).2 i (repTri vi) (Or.inl rfl) (hRepSpec vi))
        (hInSub_trans (hAllRep vi v0)
          ((hStar_inSub v0).2 (repTri v0) i₀ (hRepSpec v0) (Or.inl rfl)))

    let S_F : (Fin T → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun g => ∑ i : Fin T, g i
        map_add' := fun g₁ g₂ => Finset.sum_add_distrib
        map_smul' := fun c g => by simp [Finset.mul_sum] }
    have hRangeEq : LinearMap.range d₁ = LinearMap.ker S_F := by
      apply le_antisymm
      · rintro _ ⟨α, rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ i : Fin T,
          let t := tris[i.val]'i.isLt
          combEvalSkew α t.1 t.2.1 + combEvalSkew α t.2.1 t.2.2 + combEvalSkew α t.2.2 t.1) = 0
        rw [hSumTriToUndir (fun p => combEvalSkew α p.1 p.2)]
        refine Finset.sum_eq_zero fun e _ => ?_
        dsimp only
        rw [hSkew_neg α e.val.1 e.val.2, add_neg_cancel]
      · intro g hg
        rw [LinearMap.mem_ker] at hg
        have hg_sum : ∑ i : Fin T, g i = 0 := hg
        have hg_eq : g = ∑ i : Fin T, g i • ((Pi.single i (1 : ℚ) : Fin T → ℚ) - Pi.single i₀ 1) := by
          ext m
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hg_sum, zero_mul, sub_zero]
          simp [Pi.single_apply]
        rw [hg_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (g i) (hAllInSub i)

    have hRangeSF : LinearMap.range S_F = ⊤ := by
      rw [eq_top_iff]
      intro q _
      refine ⟨q • (Pi.single i₀ (1 : ℚ) : Fin T → ℚ), ?_⟩
      change ∑ i : Fin T, (q • (Pi.single i₀ (1 : ℚ) : Fin T → ℚ)) i = q
      simp [Pi.single_apply]
    have hFinSF := LinearMap.finrank_range_add_finrank_ker S_F
    rw [hRangeSF, finrank_top, Module.finrank_self ℚ, Module.finrank_fin_fun ℚ, ← hRangeEq] at hFinSF
    have hFinD1 := LinearMap.finrank_range_add_finrank_ker d₁
    rw [Module.finrank_fintype_fun_eq_card ℚ, Fintype.card_coe] at hFinD1
    dsimp only [E_set, T] at hFinSF hFinD1 ⊢
    omega

  let cupRaw : (↥E_set → ℚ) → (↥E_set → ℚ) → ℚ := fun α β =>
    ∑ i : Fin T,
      let t := tris[i.val]'i.isLt
      combEvalSkew α t.1 t.2.1 * combEvalSkew β t.2.1 t.2.2 -
        combEvalSkew β t.1 t.2.1 * combEvalSkew α t.2.1 t.2.2

  have hCup_skew : ∀ α β : ↥E_set → ℚ, cupRaw β α = - cupRaw α β := by
    intro α β
    dsimp only [cupRaw]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

  have hCup_add_right : ∀ α β₁ β₂ : ↥E_set → ℚ,
      cupRaw α (β₁ + β₂) = cupRaw α β₁ + cupRaw α β₂ := by
    intro α β₁ β₂
    dsimp only [cupRaw]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSkew_add, hSkew_add]; ring

  have hCup_smul_right : ∀ (c : ℚ) (α β : ↥E_set → ℚ),
      cupRaw α (c • β) = c * cupRaw α β := by
    intro c α β
    dsimp only [cupRaw]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSkew_smul, hSkew_smul]; ring

  have hCup_sum_right : ∀ {ι : Type} (s : Finset ι) (α : ↥E_set → ℚ) (g : ι → (↥E_set → ℚ)),
      cupRaw α (∑ j ∈ s, g j) = ∑ j ∈ s, cupRaw α (g j) := by
    intro ι s α g
    induction s using Finset.cons_induction with
    | empty =>
      dsimp only [cupRaw]
      simp [combEvalSkew]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hCup_add_right, ih]

  have hCobVanish : ∀ (f : Fin nV → ℚ) (β : ↥E_set → ℚ),
      β ∈ LinearMap.ker d₁ → cupRaw (d₀ f) β = 0 := by
    intro f β hβ
    rw [LinearMap.mem_ker] at hβ
    let Φ : Fin nV × Fin nV → ℚ := fun p => (f p.1 + f p.2) * combEvalSkew β p.1 p.2
    have hEqSum : cupRaw (d₀ f) β =
        ∑ i : Fin T,
          let t := tris[i.val]'i.isLt
          Φ (t.1, t.2.1) + Φ (t.2.1, t.2.2) + Φ (t.2.2, t.1) := by
      dsimp only [cupRaw, Φ]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨h1, h2, _⟩ := hTriEdgesInDir i
      let t := tris[i.val]'i.isLt
      rw [hSkew_d0 f h1, hSkew_d0 f h2]
      have hβi : combEvalSkew β t.1 t.2.1 + combEvalSkew β t.2.1 t.2.2 +
          combEvalSkew β t.2.2 t.1 = 0 := congrFun hβ i
      have hy3 : combEvalSkew β t.2.2 t.1 =
          - combEvalSkew β t.1 t.2.1 - combEvalSkew β t.2.1 t.2.2 := by linarith
      change (f t.2.1 - f t.1) * combEvalSkew β t.2.1 t.2.2 -
          combEvalSkew β t.1 t.2.1 * (f t.2.2 - f t.2.1) =
        (f t.1 + f t.2.1) * combEvalSkew β t.1 t.2.1 +
        (f t.2.1 + f t.2.2) * combEvalSkew β t.2.1 t.2.2 +
        (f t.2.2 + f t.1) * combEvalSkew β t.2.2 t.1
      rw [hy3]
      ring
    rw [hEqSum, hSumTriToUndir Φ]
    refine Finset.sum_eq_zero fun e _ => ?_
    dsimp only [Φ]
    rw [hSkew_neg β e.val.1 e.val.2]
    ring

  let posOf : List (Fin nV) → Fin nV → ℕ :=
    fun L u => L.foldr (fun x acc => if u = x then 0 else acc + 1) 0

  have hPosOf_getElem : ∀ (L : List (Fin nV)), L.Nodup →
      ∀ (r : ℕ) (hr : r < L.length), posOf L (L[r]'hr) = r := by
    intro L hnd
    induction L with
    | nil => intro r hr; exact absurd hr (Nat.not_lt_zero r)
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hhd_not, htl_nd⟩
      intro r hr
      cases r with
      | zero =>
        change (if hd = hd then 0 else posOf tl hd + 1) = 0
        rw [if_pos rfl]
      | succ r' =>
        have hr' : r' < tl.length := Nat.lt_of_succ_lt_succ hr
        have hne : tl[r']'hr' ≠ hd := fun heq => hhd_not (heq ▸ List.getElem_mem hr')
        change (if tl[r']'hr' = hd then 0 else posOf tl (tl[r']'hr') + 1) = r' + 1
        rw [if_neg hne, ih htl_nd r' hr']

  have hGetD_eq : ∀ (L : List (Fin nV)) (v : Fin nV) (r : ℕ) (hr : r < L.length),
      L.getD r v = L[r]'hr := by
    intro L v
    induction L with
    | nil => intro r hr; exact absurd hr (Nat.not_lt_zero r)
    | cons hd tl ih =>
      intro r hr
      cases r with
      | zero => rfl
      | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)

  have hListMapSumRange : ∀ (L : List (Fin nV)) (v : Fin nV) (g : Fin nV → ℚ),
      (L.map g).sum = ∑ s ∈ Finset.range L.length, g (L.getD s v) := by
    intro L v g
    induction L with
    | nil => simp
    | cons hd tl ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.map_cons, List.sum_cons, ih]
      change g hd + (∑ k ∈ Finset.range tl.length, g (tl.getD k v)) =
        (∑ k ∈ Finset.range tl.length, g (tl.getD k v)) + g hd
      ring

  have hTriMemArrows : ∀ t ∈ tris,
      (t.2.1, t.2.2) ∈ combLinkArrows tris t.1 ∧
      (t.2.2, t.1) ∈ combLinkArrows tris t.2.1 ∧
      (t.1, t.2.1) ∈ combLinkArrows tris t.2.2 := by
    intro t ht
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    unfold combLinkArrows
    exact ⟨List.mem_filterMap.mpr ⟨t, ht, by rw [if_pos rfl]⟩,
           List.mem_filterMap.mpr ⟨t, ht, by rw [if_neg h12.symm, if_pos rfl]⟩,
           List.mem_filterMap.mpr ⟨t, ht, by rw [if_neg h31, if_neg h23.symm, if_pos rfl]⟩⟩

  have hLinkPot : ∀ z ∈ LinearMap.ker p₁,
      ∃ β ∈ LinearMap.ker d₁, ∀ α ∈ LinearMap.ker d₁,
        cupRaw α β = 4 * ∑ e : ↥E_set, α e * z e := by
    intro z hz
    rw [LinearMap.mem_ker] at hz
    let us : Fin nV → List (Fin nV) := fun v => Classical.choose (hLink v)
    have hus_spec : ∀ v : Fin nV,
        (us v).Nodup ∧ v ∉ us v ∧ 3 ≤ (us v).length ∧
        (combLinkArrows tris v).Perm ((List.finRange (us v).length).map fun i =>
          ((us v)[i.val]'i.isLt,
           (us v)[(i.val + 1) % (us v).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      fun v => Classical.choose_spec (hLink v)

    have hSkew_partial : ∀ v : Fin nV,
        - (∑ u : Fin nV, combEvalSkew z v u) = p₁ z v := by
      intro v
      have hTerm : ∀ u : Fin nV,
          - combEvalSkew z v u =
            (∑ e : ↥E_set, if e.val = (u, v) then z e else 0) -
            (∑ e : ↥E_set, if e.val = (v, u) then z e else 0) := by
        intro u
        unfold combEvalSkew
        by_cases hvu : (v, u) ∈ combUndirEdges nV tris
        · have hlt : v < u := (Finset.mem_filter.mp hvu).2
          have huv_not : (u, v) ∉ combUndirEdges nV tris := by
            intro h; exact lt_asymm hlt (Finset.mem_filter.mp h).2
          rw [dif_pos hvu]
          have hs1 : (∑ e : ↥E_set, if e.val = (u, v) then z e else 0) = 0 :=
            Finset.sum_eq_zero fun e _ =>
              if_neg fun (heq : e.val = (u, v)) => huv_not (heq ▸ e.property)
          have hs2 : (∑ e : ↥E_set, if e.val = (v, u) then z e else 0) = z ⟨(v, u), hvu⟩ := by
            have : (∑ e : ↥E_set, if e.val = (v, u) then z e else 0) =
                ∑ e : ↥E_set, if e = ⟨(v, u), hvu⟩ then z e else 0 :=
              Finset.sum_congr rfl fun e _ => by simp [Subtype.ext_iff]
            rw [this, Finset.sum_ite_eq']; simp
          rw [hs1, hs2, zero_sub]
        · by_cases huv : (u, v) ∈ combUndirEdges nV tris
          · rw [dif_neg hvu, dif_pos huv, neg_neg]
            have hs1 : (∑ e : ↥E_set, if e.val = (u, v) then z e else 0) = z ⟨(u, v), huv⟩ := by
              have : (∑ e : ↥E_set, if e.val = (u, v) then z e else 0) =
                  ∑ e : ↥E_set, if e = ⟨(u, v), huv⟩ then z e else 0 :=
                Finset.sum_congr rfl fun e _ => by simp [Subtype.ext_iff]
              rw [this, Finset.sum_ite_eq']; simp
            have hs2 : (∑ e : ↥E_set, if e.val = (v, u) then z e else 0) = 0 :=
              Finset.sum_eq_zero fun e _ =>
                if_neg fun (heq : e.val = (v, u)) => hvu (heq ▸ e.property)
            rw [hs1, hs2, sub_zero]
          · rw [dif_neg hvu, dif_neg huv, neg_zero]
            have hs1 : (∑ e : ↥E_set, if e.val = (u, v) then z e else 0) = 0 :=
              Finset.sum_eq_zero fun e _ =>
                if_neg fun (heq : e.val = (u, v)) => huv (heq ▸ e.property)
            have hs2 : (∑ e : ↥E_set, if e.val = (v, u) then z e else 0) = 0 :=
              Finset.sum_eq_zero fun e _ =>
                if_neg fun (heq : e.val = (v, u)) => hvu (heq ▸ e.property)
            rw [hs1, hs2, sub_self]
      rw [← Finset.sum_neg_distrib]
      simp_rw [hTerm]
      rw [Finset.sum_sub_distrib, Finset.sum_comm,
        Finset.sum_comm (f := fun u (e : ↥E_set) => if e.val = (v, u) then z e else 0)]
      have hc1 : ∀ e : ↥E_set,
          (∑ u : Fin nV, if e.val = (u, v) then z e else 0) =
            if e.val.2 = v then z e else 0 := by
        intro e
        by_cases h2 : e.val.2 = v
        · have : (∑ u : Fin nV, if e.val = (u, v) then z e else 0) =
              ∑ u : Fin nV, if e.val.1 = u then z e else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [Prod.ext_iff, h2]
          rw [this, Finset.sum_ite_eq, if_pos h2]; simp
        · rw [if_neg h2]
          exact Finset.sum_eq_zero fun u _ => if_neg fun heq => h2 (Prod.mk.inj heq).2
      have hc2 : ∀ e : ↥E_set,
          (∑ u : Fin nV, if e.val = (v, u) then z e else 0) =
            if e.val.1 = v then z e else 0 := by
        intro e
        by_cases h1 : e.val.1 = v
        · have : (∑ u : Fin nV, if e.val = (v, u) then z e else 0) =
              ∑ u : Fin nV, if e.val.2 = u then z e else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [Prod.ext_iff, h1]
          rw [this, Finset.sum_ite_eq, if_pos h1]; simp
        · rw [if_neg h1]
          exact Finset.sum_eq_zero fun u _ => if_neg fun heq => h1 (Prod.mk.inj heq).1
      simp_rw [hc1, hc2]
      rfl

    have hFanDivZero : ∀ v : Fin nV,
        ∑ s ∈ Finset.range (us v).length, combEvalSkew z v ((us v).getD s v) = 0 := by
      intro v
      have hOutZero : ∀ u : Fin nV, u ∉ (us v).toFinset → combEvalSkew z v u = 0 := by
        intro u hu_not
        rw [List.mem_toFinset] at hu_not
        have hDirInUs : ∀ a b : Fin nV, (a, b) ∈ combDirEdges tris → a = v → b ∈ us v := by
          intro a b hab rfl
          unfold combDirEdges at hab
          rcases List.mem_flatMap.mp hab with ⟨t, ht, hab_t⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hab_t
          obtain ⟨ha1, ha2, ha3⟩ := hTriMemArrows t ht
          have hArrowEx : ∃ q : Fin nV, (b, q) ∈ combLinkArrows tris a := by
            rcases hab_t with h | h | h
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨t.2.2, ha1⟩
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨t.1, ha2⟩
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨t.2.1, ha3⟩
          rcases hArrowEx with ⟨q, hbq⟩
          have hmem_rhs := (hus_spec a).2.2.2.mem_iff.mp hbq
          rcases List.mem_map.mp hmem_rhs with ⟨r, _, hr_eq⟩
          rw [← (Prod.mk.inj hr_eq).1]
          exact List.getElem_mem r.isLt
        unfold combEvalSkew
        split_ifs with h1 h2
        · exfalso
          exact hu_not (hDirInUs v u (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1) rfl)
        · exfalso
          have hvu : (v, u) ∈ combDirEdges tris :=
            hDirSymm (u, v) (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1)
          exact hu_not (hDirInUs v u hvu rfl)
        · rfl
      rw [← hListMapSumRange (us v) v (combEvalSkew z v),
        ← List.sum_toFinset _ (hus_spec v).1,
        Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hOutZero u hu)]
      have hzv : p₁ z v = 0 := congrFun hz v
      have hp := hSkew_partial v
      linarith

    let H_z : Fin nV → Fin nV → ℚ := fun v u =>
      if u ∈ us v then
        combEvalSkew z v u +
          2 * ∑ s ∈ Finset.range (posOf (us v) u), combEvalSkew z v ((us v).getD s v)
      else 0

    have hHz_arrow : ∀ (v p q : Fin nV),
        (p, q) ∈ combLinkArrows tris v →
        H_z v q - H_z v p = combEvalSkew z v p + combEvalSkew z v q := by
      intro v p q hpq
      obtain ⟨hus_nd, _, hus_len, hPerm⟩ := hus_spec v
      let k := (us v).length
      have hk_pos : 0 < k := by omega
      have hmem_rhs := hPerm.mem_iff.mp hpq
      rcases List.mem_map.mp hmem_rhs with ⟨⟨r, hr⟩, _, hr_eq⟩
      rcases Prod.mk.inj hr_eq with ⟨hp_eq, hq_eq⟩
      dsimp only at hp_eq hq_eq
      have hp_mem : p ∈ us v := hp_eq ▸ List.getElem_mem hr
      have hq_mem : q ∈ us v := hq_eq ▸ List.getElem_mem (Nat.mod_lt (r + 1) hk_pos)
      have hpos_p : posOf (us v) p = r := by
        rw [← hp_eq]; exact hPosOf_getElem (us v) hus_nd r hr
      have hpos_q : posOf (us v) q = (r + 1) % k := by
        rw [← hq_eq]; exact hPosOf_getElem (us v) hus_nd ((r + 1) % k) (Nat.mod_lt _ hk_pos)
      have hget_p : (us v).getD r v = p := (hGetD_eq (us v) v r hr).trans hp_eq
      dsimp only [H_z]
      rw [if_pos hq_mem, if_pos hp_mem, hpos_p, hpos_q]
      by_cases hlt : r + 1 < k
      · have hmod : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt hlt
        rw [hmod, Finset.sum_range_succ, hget_p]
        ring
      · have hrk : r + 1 = k := by omega
        have hmod : (r + 1) % k = 0 := by rw [hrk, Nat.mod_self]
        rw [hmod, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        have hdiv := hFanDivZero v
        change (∑ s ∈ Finset.range k, combEvalSkew z v ((us v).getD s v)) = 0 at hdiv
        rw [← hrk, Finset.sum_range_succ, hget_p] at hdiv
        linarith

    let β_z : ↥E_set → ℚ := fun e => H_z e.val.1 e.val.2 - H_z e.val.2 e.val.1
    have hSkew_βz : ∀ {x y : Fin nV}, (x, y) ∈ combDirEdges tris →
        combEvalSkew β_z x y = H_z x y - H_z y x :=
      fun hxy => hSkew_of_anti (fun a b => H_z a b - H_z b a) (fun a b => by ring) hxy

    have hβz_ker : β_z ∈ LinearMap.ker d₁ := by
      rw [LinearMap.mem_ker]
      ext i
      obtain ⟨he1, he2, he3⟩ := hTriEdgesInDir i
      obtain ⟨ha1, ha2, ha3⟩ := hTriMemArrows (tris[i.val]'i.isLt) (List.getElem_mem i.isLt)
      let t := tris[i.val]'i.isLt
      change combEvalSkew β_z t.1 t.2.1 + combEvalSkew β_z t.2.1 t.2.2 +
        combEvalSkew β_z t.2.2 t.1 = 0
      rw [hSkew_βz he1, hSkew_βz he2, hSkew_βz he3]
      have h1 := hHz_arrow t.1 t.2.1 t.2.2 ha1
      have h2 := hHz_arrow t.2.1 t.2.2 t.1 ha2
      have h3 := hHz_arrow t.2.2 t.1 t.2.1 ha3
      have hs1 := hSkew_neg z t.2.2 t.1
      have hs2 := hSkew_neg z t.1 t.2.1
      have hs3 := hSkew_neg z t.2.1 t.2.2
      linarith

    refine ⟨β_z, hβz_ker, fun α hα => ?_⟩
    rw [LinearMap.mem_ker] at hα
    let Ψ₁ : Fin nV × Fin nV → ℚ :=
      fun p => combEvalSkew α p.1 p.2 * (H_z p.1 p.2 + H_z p.2 p.1)
    let Ψ₂ : Fin nV × Fin nV → ℚ :=
      fun p => combEvalSkew α p.1 p.2 * combEvalSkew z p.1 p.2
    have hDecomp : cupRaw α β_z =
        (∑ i : Fin T,
          let t := tris[i.val]'i.isLt
          Ψ₁ (t.1, t.2.1) + Ψ₁ (t.2.1, t.2.2) + Ψ₁ (t.2.2, t.1)) +
        2 * (∑ i : Fin T,
          let t := tris[i.val]'i.isLt
          Ψ₂ (t.1, t.2.1) + Ψ₂ (t.2.1, t.2.2) + Ψ₂ (t.2.2, t.1)) := by
      dsimp only [cupRaw, Ψ₁, Ψ₂]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨he1, he2, _⟩ := hTriEdgesInDir i
      obtain ⟨ha1, ha2, ha3⟩ := hTriMemArrows (tris[i.val]'i.isLt) (List.getElem_mem i.isLt)
      let t := tris[i.val]'i.isLt
      rw [hSkew_βz he1, hSkew_βz he2]
      have hαi : combEvalSkew α t.1 t.2.1 + combEvalSkew α t.2.1 t.2.2 +
          combEvalSkew α t.2.2 t.1 = 0 := congrFun hα i
      have hx3 : combEvalSkew α t.2.2 t.1 =
          - combEvalSkew α t.1 t.2.1 - combEvalSkew α t.2.1 t.2.2 := by linarith
      have hac : H_z t.1 t.2.2 =
          H_z t.1 t.2.1 + combEvalSkew z t.1 t.2.1 - combEvalSkew z t.2.2 t.1 := by
        linarith [hHz_arrow t.1 t.2.1 t.2.2 ha1, hSkew_neg z t.2.2 t.1]
      have hba : H_z t.2.1 t.1 =
          H_z t.2.1 t.2.2 + combEvalSkew z t.2.1 t.2.2 - combEvalSkew z t.1 t.2.1 := by
        linarith [hHz_arrow t.2.1 t.2.2 t.1 ha2, hSkew_neg z t.1 t.2.1]
      have hcb : H_z t.2.2 t.2.1 =
          H_z t.2.2 t.1 + combEvalSkew z t.2.2 t.1 - combEvalSkew z t.2.1 t.2.2 := by
        linarith [hHz_arrow t.2.2 t.1 t.2.1 ha3, hSkew_neg z t.2.1 t.2.2]
      change combEvalSkew α t.1 t.2.1 * (H_z t.2.1 t.2.2 - H_z t.2.2 t.2.1) -
          (H_z t.1 t.2.1 - H_z t.2.1 t.1) * combEvalSkew α t.2.1 t.2.2 =
        combEvalSkew α t.1 t.2.1 * (H_z t.1 t.2.1 + H_z t.2.1 t.1) +
        combEvalSkew α t.2.1 t.2.2 * (H_z t.2.1 t.2.2 + H_z t.2.2 t.2.1) +
        combEvalSkew α t.2.2 t.1 * (H_z t.2.2 t.1 + H_z t.1 t.2.2) +
        2 * (combEvalSkew α t.1 t.2.1 * combEvalSkew z t.1 t.2.1 +
             combEvalSkew α t.2.1 t.2.2 * combEvalSkew z t.2.1 t.2.2 +
             combEvalSkew α t.2.2 t.1 * combEvalSkew z t.2.2 t.1)
      rw [hx3, hac, hba, hcb]
      ring
    rw [hDecomp, hSumTriToUndir Ψ₁, hSumTriToUndir Ψ₂]
    have hSum1 : (∑ e : ↥E_set, (Ψ₁ e.val + Ψ₁ (e.val.2, e.val.1))) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      dsimp only [Ψ₁]
      rw [hSkew_neg α e.val.1 e.val.2]
      ring
    have hSum2 : (∑ e : ↥E_set, (Ψ₂ e.val + Ψ₂ (e.val.2, e.val.1))) =
        2 * ∑ e : ↥E_set, α e * z e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [Ψ₂]
      rw [hSkew_neg α e.val.1 e.val.2, hSkew_neg z e.val.1 e.val.2,
        hSkew_mem α e, hSkew_mem z e]
      ring
    rw [hSum1, hSum2]
    ring

  let Z : Submodule ℚ (↥E_set → ℚ) := LinearMap.ker d₁
  let B : Submodule ℚ (↥E_set → ℚ) := LinearMap.range d₀
  let B_sub : Submodule ℚ ↥Z := B.comap Z.subtype
  let eB : ↥B ≃ₗ[ℚ] ↥B_sub :=
    { toFun := fun x => ⟨⟨x.1, hBZ x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hFinBsub : Module.finrank ℚ ↥B_sub = Module.finrank ℚ ↥B := eB.symm.finrank_eq
  let Q := ↥Z ⧸ B_sub
  let d : ℕ := Module.finrank ℚ Q
  have hFinQuot : d + Module.finrank ℚ ↥B = Module.finrank ℚ ↥Z := by
    rw [← hFinBsub]
    exact Submodule.finrank_quotient_add_finrank B_sub

  let b : Module.Basis (Fin d) ℚ Q := Module.finBasis ℚ Q
  let rep : Fin d → ↥Z := fun i =>
    Classical.choose (Submodule.Quotient.mk_surjective B_sub (b i))
  have hRep : ∀ i : Fin d, (Submodule.Quotient.mk (rep i) : Q) = b i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective B_sub (b i))

  let M : Matrix (Fin d) (Fin d) ℚ := fun i j => cupRaw (rep i).1 (rep j).1
  have hM_skew : M.transpose = -M := by
    ext i j
    change cupRaw (rep j).1 (rep i).1 = - cupRaw (rep i).1 (rep j).1
    exact hCup_skew (rep i).1 (rep j).1

  have hM_det_ne : M.det ≠ 0 := by
    intro hDet0
    obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
    let x : ↥Z := ∑ j : Fin d, v j • rep j
    have hx_not_B : x.1 ∉ B := by
      intro hxB
      have hxBsub : x ∈ B_sub := hxB
      have hmk0 : (Submodule.Quotient.mk x : Q) = 0 :=
        (Submodule.Quotient.mk_eq_zero B_sub).mpr hxBsub
      have hmk_sum : (Submodule.Quotient.mk x : Q) = ∑ j : Fin d, v j • b j := by
        change B_sub.mkQ (∑ j : Fin d, v j • rep j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        exact congrArg (v j • ·) (hRep j)
      rw [hmk_sum] at hmk0
      have hv0 : ∀ j : Fin d, v j = 0 :=
        (Fintype.linearIndependent_iff.mp b.linearIndependent) v hmk0
      exact hv_ne (funext hv0)
    have hx_rad_rep : ∀ i : Fin d, cupRaw x.1 (rep i).1 = 0 := by
      intro i
      rw [hCup_skew (rep i).1 x.1, neg_eq_zero]
      have hx_val : x.1 = ∑ j : Fin d, v j • (rep j).1 := by
        change (Z.subtype (∑ j : Fin d, v j • rep j)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
      rw [hx_val, hCup_sum_right]
      have hMvi : ∑ j : Fin d, cupRaw (rep i).1 (rep j).1 * v j = 0 := congrFun hMv i
      rw [← hMvi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hCup_smul_right]
      ring
    have hx_rad_all : ∀ y : ↥Z, cupRaw x.1 y.1 = 0 := by
      intro y
      let q_y : Q := Submodule.Quotient.mk y
      let y_lin : ↥Z := ∑ i : Fin d, (b.repr q_y i) • rep i
      have hmk_eq : (Submodule.Quotient.mk y : Q) = Submodule.Quotient.mk y_lin := by
        change q_y = B_sub.mkQ (∑ i : Fin d, (b.repr q_y i) • rep i)
        rw [map_sum]
        have hsum_repr := b.sum_repr q_y
        conv_lhs => rw [← hsum_repr]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        exact congrArg (b.repr q_y i • ·) (hRep i).symm
      have hdiff_Bsub : y - y_lin ∈ B_sub := (Submodule.Quotient.eq B_sub).mp hmk_eq
      rcases ( hdiff_Bsub : (y - y_lin).1 ∈ LinearMap.range d₀ ) with ⟨f, hf⟩
      have hy_decomp : y.1 = d₀ f + ∑ i : Fin d, (b.repr q_y i) • (rep i).1 := by
        have hyl_val : y_lin.1 = ∑ i : Fin d, (b.repr q_y i) • (rep i).1 := by
          change Z.subtype (∑ i : Fin d, (b.repr q_y i) • rep i) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
        have hsub : y.1 - y_lin.1 = d₀ f := hf.symm
        rw [← hyl_val, ← hsub]; abel
      rw [hy_decomp, hCup_add_right, hCup_skew (d₀ f) x.1, hCobVanish f x.1 x.2, neg_zero, zero_add,
        hCup_sum_right]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hCup_smul_right, hx_rad_rep i, mul_zero]
    have hx_in_B : x.1 ∈ B := by
      apply hOrth x.1
      intro z hz
      obtain ⟨β, hβ, hPair⟩ := hLinkPot z hz
      have h0 : cupRaw x.1 β = 0 := hx_rad_all ⟨β, hβ⟩
      rw [hPair x.1 x.2] at h0
      linarith
    exact hx_not_B hx_in_B

  have hDetSign : M.det = (-1 : ℚ) ^ d * M.det := by
    calc M.det = M.transpose.det := (Matrix.det_transpose M).symm
      _ = (-M).det := by rw [hM_skew]
      _ = (-1 : ℚ) ^ d * M.det := by rw [Matrix.det_neg, Fintype.card_fin]

  obtain ⟨g, hg_even | hg_odd⟩ := Nat.even_or_odd' d
  · have hDimEq : (Module.finrank ℚ ↥Z : ℤ) - (Module.finrank ℚ ↥B : ℤ) = 2 - chi := by
      dsimp only [chi, Z, B, d₀, d₁, E_set, T] at hRkD0 hKerD1 ⊢
      omega
    have hd_eq : (d : ℤ) = 2 - chi := by
      omega
    have hg_eq : 2 - chi = 2 * (g : ℤ) := by
      omega
    refine ⟨by omega, ⟨1 - (g : ℤ), by omega⟩, hDimEq⟩
  · exfalso
    have hpow : (-1 : ℚ) ^ d = -1 := by
      rw [hg_odd, pow_add, pow_mul]
      norm_num
    rw [hpow, neg_one_mul] at hDetSign
    have : M.det = 0 := by linarith
    exact hM_det_ne this


theorem fc1s1_incomp_surf_h1_le_three : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n))
        (C₁ : Finset (Fin K.n))
        (tris_ori : List (CombTri C₁.card)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        IsFC1S1PreSelectedSurf W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
        (Module.finrank ℚ ↥(LinearMap.ker (combD1 C₁.card tris_ori)) : ℤ) -
          (Module.finrank ℚ ↥(LinearMap.range (combD0 C₁.card tris_ori)) : ℤ) ≤ 3 :=
by
  classical
  intro W₁₁ t₀ Φ₁₁ Φ₁₁_inv hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 _hRight_Φ11
    K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori hState hPre
  by_contra hNotLe3
  have hGe4 :
      4 ≤ (Module.finrank ℚ ↥(LinearMap.ker (combD1 C₁.card tris_ori)) : ℤ) -
        (Module.finrank ℚ ↥(LinearMap.range (combD0 C₁.card tris_ori)) : ℤ) := by
    omega

  
  
  
  have hGlueSub : ∀ {X : Type} (x_def : X) (fs : List (ℝ → X)) (hM : 0 < fs.length),
      (∀ (k : ℕ) (hk1 : k + 1 < fs.length),
        (fs[k]'(Nat.lt_of_succ_lt hk1)) 1 = (fs[k + 1]'hk1) 0) →
      ∀ (k : ℕ) (hk : k < fs.length) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
        fc1s1h1GlueChain x_def fs (((k : ℝ) + τ) / (fs.length : ℝ)) = (fs[k]'hk) τ := by
    intro X x_def fs hM hMatch k hk τ ⟨hτ0, hτ1⟩
    have hM_ne : fs.length ≠ 0 := Nat.ne_of_gt hM
    have hM_rpos : (0 : ℝ) < (fs.length : ℝ) := Nat.cast_pos.mpr hM
    have hM_rne : (fs.length : ℝ) ≠ 0 := ne_of_gt hM_rpos
    have hk_le : (k : ℝ) + 1 ≤ (fs.length : ℝ) := by exact_mod_cast hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (fs.length : ℝ) * (((k : ℝ) + τ) / (fs.length : ℝ)) = (k : ℝ) + τ :=
      mul_div_cancel₀ _ hM_rne
    have hs_eq : max (0 : ℝ) (min (fs.length : ℝ)
        ((fs.length : ℝ) * (((k : ℝ) + τ) / (fs.length : ℝ)))) = (k : ℝ) + τ := by
      rw [hmul, min_eq_right (by linarith), max_eq_right (by linarith)]
    have hGetEq : ∀ (i j : ℕ) (hi : i < fs.length) (hj : j < fs.length) (a b : ℝ),
        i = j → a = b → (fs[i]'hi) a = (fs[j]'hj) b := by
      rintro i _ hi _ a _ rfl rfl; rfl
    unfold fc1s1h1GlueChain
    simp only [hM_ne, ↓reduceDIte]
    rcases lt_or_eq_of_le hτ1 with hτ_lt | rfl
    · have hfl : Int.floor ((k : ℝ) + τ) = (k : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have htoNat : (Int.floor ((k : ℝ) + τ)).toNat = k := by rw [hfl]; exact Int.toNat_natCast k
      have hmin : min (fs.length - 1) k = k := Nat.min_eq_right (by omega)
      refine hGetEq _ _ _ hk _ _ ?_ ?_
      · rw [hs_eq, htoNat, hmin]
      · rw [hs_eq, htoNat, hmin]; ring
    · have hfl : Int.floor ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have htoNat : (Int.floor ((k : ℝ) + 1)).toNat = k + 1 := by
        rw [hfl]; exact Int.toNat_natCast (k + 1)
      by_cases hk1 : k + 1 < fs.length
      · rw [hMatch k hk1]
        have hmin : min (fs.length - 1) (k + 1) = k + 1 := Nat.min_eq_right (by omega)
        refine hGetEq _ _ _ hk1 _ _ ?_ ?_
        · rw [hs_eq, htoNat, hmin]
        · rw [hs_eq, htoNat, hmin]; push_cast; ring
      · have hmin : min (fs.length - 1) (k + 1) = k := by omega
        refine hGetEq _ _ _ hk _ _ ?_ ?_
        · rw [hs_eq, htoNat, hmin]
        · rw [hs_eq, htoNat, hmin]; ring

  have hIccCover : ∀ (M : ℕ), 0 < M → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ (k : ℕ), k < M ∧
        t ∈ Set.Icc ((k : ℝ) / (M : ℝ)) (((k : ℝ) + 1) / (M : ℝ)) := by
    intro M hM t ⟨ht0, ht1⟩
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMt0 : 0 ≤ (M : ℝ) * t := mul_nonneg (le_of_lt hM_rpos) ht0
    have hMtM : (M : ℝ) * t ≤ (M : ℝ) := by nlinarith
    set m : ℤ := Int.floor ((M : ℝ) * t)
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hMt0
    have hm_le : (m : ℝ) ≤ (M : ℝ) * t := Int.floor_le _
    have hm_gt : (M : ℝ) * t < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmM_r : (m : ℝ) ≤ (M : ℝ) := le_trans hm_le hMtM
    have hmM : m ≤ (M : ℤ) := by exact_mod_cast hmM_r
    rcases lt_or_eq_of_le hmM with hm_lt | hm_eq
    · refine ⟨m.toNat, ?_, ?_, ?_⟩
      · omega
      · rw [div_le_iff₀ hM_rpos, mul_comm]
        have hk_eq : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hm0
        linarith
      · rw [le_div_iff₀ hM_rpos, mul_comm]
        have hk_eq : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hm0
        linarith
    · have ht_eq1 : t = 1 := by
        have hm_eq_r : (m : ℝ) = (M : ℝ) := by exact_mod_cast hm_eq
        nlinarith
      refine ⟨M - 1, by omega, ?_, ?_⟩
      · rw [ht_eq1, div_le_one hM_rpos]
        have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        exact this
      · rw [ht_eq1, one_le_div hM_rpos]
        have hsub : (M - 1) + 1 = M := by omega
        have : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hsub
        linarith

  have hGlueCont : ∀ {X : Type} [TopologicalSpace X] (x_def : X) (fs : List (ℝ → X))
      (hM : 0 < fs.length),
      (∀ (k : ℕ) (hk1 : k + 1 < fs.length),
        (fs[k]'(Nat.lt_of_succ_lt hk1)) 1 = (fs[k + 1]'hk1) 0) →
      (∀ (k : ℕ) (hk : k < fs.length), ContinuousOn (fs[k]'hk) (Set.Icc (0 : ℝ) 1)) →
      ContinuousOn (fc1s1h1GlueChain x_def fs) (Set.Icc (0 : ℝ) 1) ∧
      fc1s1h1GlueChain x_def fs 0 = (fs[0]'hM) 0 ∧
      fc1s1h1GlueChain x_def fs 1 = (fs[fs.length - 1]'(Nat.sub_lt hM Nat.zero_lt_one)) 1 := by
    intro X _ x_def fs hM hMatch hContFs
    let M := fs.length
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM_rne : (M : ℝ) ≠ 0 := ne_of_gt hM_rpos
    let I_sub : ℕ → Set ℝ := fun k => Set.Icc ((k : ℝ) / (M : ℝ)) (((k : ℝ) + 1) / (M : ℝ))
    have hPieceCont : ∀ (k : ℕ) (hk : k < M),
        ContinuousOn (fc1s1h1GlueChain x_def fs) (I_sub k) := by
      intro k hk
      have hAffCont : ContinuousOn (fun t : ℝ => (fs[k]'hk) ((M : ℝ) * t - (k : ℝ))) (I_sub k) := by
        refine (hContFs k hk).comp
          (((continuous_const.mul continuous_id).sub continuous_const).continuousOn) ?_
        intro t ⟨ht_lo, ht_hi⟩
        have h1 : (k : ℝ) ≤ (M : ℝ) * t := by
          have := (div_le_iff₀ hM_rpos).mp ht_lo; linarith
        have h2 : (M : ℝ) * t ≤ (k : ℝ) + 1 := by
          have := (le_div_iff₀ hM_rpos).mp ht_hi; linarith
        exact ⟨by linarith, by linarith⟩
      refine hAffCont.congr ?_
      intro t ⟨ht_lo, ht_hi⟩
      have h1 : (k : ℝ) ≤ (M : ℝ) * t := by
        have := (div_le_iff₀ hM_rpos).mp ht_lo; linarith
      have h2 : (M : ℝ) * t ≤ (k : ℝ) + 1 := by
        have := (le_div_iff₀ hM_rpos).mp ht_hi; linarith
      set τ : ℝ := (M : ℝ) * t - (k : ℝ)
      have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
      have ht_eq : ((k : ℝ) + τ) / (M : ℝ) = t := by
        dsimp [τ]; field_simp [hM_rne]; ring
      conv_lhs => rw [← ht_eq]
      exact hGlueSub x_def fs hM hMatch k hk τ hτ
    have hUnionInd : ∀ r : ℕ, r ≤ M →
        IsClosed (⋃ k ∈ Finset.range r, I_sub k) ∧
        ContinuousOn (fc1s1h1GlueChain x_def fs) (⋃ k ∈ Finset.range r, I_sub k) := by
      intro r; induction r with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | succ r ih =>
        intro hr
        obtain ⟨hCl_prev, hCont_prev⟩ := ih (Nat.le_of_succ_le hr)
        have hU_step : (⋃ k ∈ Finset.range (r + 1), I_sub k) =
            I_sub r ∪ (⋃ k ∈ Finset.range r, I_sub k) := by
          ext t; simp [Finset.range_add_one]
        rw [hU_step]
        have hCl_cur : IsClosed (I_sub r) := isClosed_Icc
        exact ⟨hCl_cur.union hCl_prev,
          (hPieceCont r hr).union_of_isClosed hCont_prev hCl_cur hCl_prev⟩
    have hUnionEq : (⋃ k ∈ Finset.range M, I_sub k) = Set.Icc (0 : ℝ) 1 := by
      apply Set.Subset.antisymm
      · intro t ht
        simp only [Set.mem_iUnion, Finset.mem_range] at ht
        rcases ht with ⟨k, hk, ht_lo, ht_hi⟩
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
          div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_rpos)
        have hk_le1 : ((k : ℝ) + 1) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_rpos]
          exact_mod_cast hk
        exact ⟨le_trans hk_nn ht_lo, le_trans ht_hi hk_le1⟩
      · intro t ht
        obtain ⟨k, hk, htk⟩ := hIccCover M hM t ht
        exact Set.mem_biUnion (Finset.mem_range.mpr hk) htk
    refine ⟨by rw [← hUnionEq]; exact (hUnionInd M le_rfl).2, ?_, ?_⟩
    · have h0_eq : (((0 : ℕ) : ℝ) + 0) / (M : ℝ) = 0 := by simp
      conv_lhs => rw [← h0_eq]
      exact hGlueSub x_def fs hM hMatch 0 hM 0 ⟨le_rfl, zero_le_one⟩
    · have h1_eq : (((M - 1 : ℕ) : ℝ) + 1) / (M : ℝ) = 1 := by
        have hsub : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hM
        rw [hsub, div_self hM_rne]
      conv_lhs => rw [← h1_eq]
      exact hGlueSub x_def fs hM hMatch (M - 1) (Nat.sub_lt hM Nat.zero_lt_one) 1
        ⟨zero_le_one, le_rfl⟩

  
  
  
  let nV : ℕ := C₁.card
  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let S₁ : Set (Fin K.n → ℝ) := surf2Carrier K.n F₁
  let S_std : Set (Fin nV → ℝ) := surf2Carrier nV (tris_ori.map dTriFinset)
  let vOf : Fin nV → Fin K.n := fun i => (C₁.equivFin.symm i).1
  have hvOf_inj : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hvOf_mem : ∀ i : Fin nV, vOf i ∈ C₁ := fun i => (C₁.equivFin.symm i).2
  let e_sub : (Fin nV → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1tEmbedSub C₁
  let π_sub : (Fin K.n → ℝ) →ₗ[ℝ] (Fin nV → ℝ) :=
    { toFun := fun u i => u (vOf i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

  have hOri : IsClosedOriSurf2 nV tris_ori := hPre.2.2.2.2.2.1
  have hBij : ∀ f : Finset (Fin K.n),
      f ∈ F₁ ↔ ∃ τ ∈ tris_ori, f = {vOf τ.1, vOf τ.2.1, vOf τ.2.2} :=
    hPre.2.2.2.2.2.2.2.1
  have hIncomp₁ : ∀ γ_K : ℝ → (Fin K.n → ℝ),
      ContinuousOn γ_K (Set.Icc (0 : ℝ) 1) →
      γ_K 0 = γ_K 1 →
      Set.MapsTo γ_K (Set.Icc (0 : ℝ) 1) S₁ →
      IsZHNullhomotopicLoopIn W₁₁.carrier (ι_K ∘ γ_K) →
      IsZHNullhomotopicLoopIn S₁ γ_K :=
    hPre.2.2.2.2.2.2.2.2.2.2.2.2.2

  have he_apply : ∀ (x : Fin nV → ℝ) (k : Fin K.n),
      e_sub x k = ∑ j : Fin nV, x j * (Pi.single (vOf j) (1 : ℝ) : Fin K.n → ℝ) k := by
    intro x k
    change (∑ j : Fin C₁.card, x j • (Pi.single (vOf j) (1 : ℝ) : Fin K.n → ℝ)) k = _
    rw [Finset.sum_apply]
    rfl

  have hπ_e : ∀ x : Fin nV → ℝ, π_sub (e_sub x) = x := by
    intro x; ext i
    change e_sub x (vOf i) = x i
    rw [he_apply]
    have hterm : ∀ j : Fin nV,
        x j * (Pi.single (vOf j) (1 : ℝ) : Fin K.n → ℝ) (vOf i) =
          if j = i then x i else 0 := by
      intro j
      rw [Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : vOf i ≠ vOf j := fun h => hji (hvOf_inj h.symm)
        simp [hne, hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

  have hMaps_e : Set.MapsTo e_sub S_std S₁ := by
    rintro x ⟨f_std, hf_std, hx⟩
    rcases List.mem_map.mp hf_std with ⟨τ, hτ, rfl⟩
    let f : Finset (Fin K.n) := {vOf τ.1, vOf τ.2.1, vOf τ.2.2}
    have hf_mem : f ∈ F₁ := (hBij f).mpr ⟨τ, hτ, rfl⟩
    refine ⟨f, hf_mem, ?_, ?_, ?_⟩
    · intro k
      rw [he_apply]
      refine Finset.sum_nonneg fun j _ => mul_nonneg (hx.1 j) ?_
      rw [Pi.single_apply]; split_ifs <;> norm_num
    · simp only [he_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin nV,
          (∑ k : Fin K.n, x j * (Pi.single (vOf j) (1 : ℝ) : Fin K.n → ℝ) k) = x j := by
        intro j
        rw [← Finset.mul_sum]
        have hsum_single :
            (∑ k : Fin K.n, (Pi.single (vOf j) (1 : ℝ) : Fin K.n → ℝ) k) = 1 := by
          simp [Pi.single_apply]
        rw [hsum_single, mul_one]
      simp only [h1]
      exact hx.2.1
    · intro k hk
      rw [he_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ dTriFinset τ
      · have hvj : vOf j ∈ f := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> simp [f]
        have hkne : k ≠ vOf j := fun heq => hk (heq ▸ hvj)
        rw [Pi.single_apply, if_neg hkne, mul_zero]
      · rw [hx.2.2 j hj, zero_mul]

  have hMaps_π : Set.MapsTo π_sub S₁ S_std := by
    rintro u ⟨f, hf, hu⟩
    obtain ⟨τ, hτ, rfl⟩ := (hBij f).mp hf
    have hf_sub : ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) ⊆ C₁ := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> exact hvOf_mem _
    refine ⟨dTriFinset τ, List.mem_map_of_mem hτ, ?_, ?_, ?_⟩
    · intro i; exact hu.1 (vOf i)
    · change (∑ i : Fin C₁.card, u ((C₁.equivFin.symm i).1)) = 1
      rw [Equiv.sum_comp C₁.equivFin.symm (fun x : ↥C₁ => u x.1), Finset.sum_coe_sort C₁ u]
      rw [Finset.sum_subset (Finset.subset_univ C₁)]
      · exact hu.2.1
      · intro k _ hkC
        exact hu.2.2 k (fun hkf => hkC (hf_sub hkf))
    · intro i hi
      change u (vOf i) = 0
      refine hu.2.2 (vOf i) (fun hmem => hi ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · rw [hvOf_inj h1]; simp [dTriFinset]
      · rw [hvOf_inj h2]; simp [dTriFinset]
      · rw [hvOf_inj h3]; simp [dTriFinset]

  have hS1_sub_K : S₁ ⊆ K.carrier := by
    rintro u ⟨f, hf, hu⟩
    have hf_surf : f ∈ fc1SurfTris K X₀ := (List.mem_filter.mp hf).1
    have hExTet : ∃ t ∈ K.tets, f ⊆ zhTetFinset t :=
      of_decide_eq_true (List.mem_filter.mp hf_surf).2
    obtain ⟨t, ht, hf_tet⟩ := hExTet
    exact ⟨t, ht, hu.1, hu.2.1, fun k hk => hu.2.2 k (fun hkf => hk (hf_tet hkf))⟩

  have hMaps_W11 : Set.MapsTo (fun x : Fin nV → ℝ => ι_K (e_sub x)) S_std W₁₁.carrier := by
    intro x hx
    have huK : e_sub x ∈ K.carrier := hS1_sub_K (hMaps_e hx)
    have himg : ι_K (e_sub x) ∈ ι_K '' K.carrier := Set.mem_image_of_mem ι_K huK
    rw [hState.2.2.2.1] at himg
    exact himg.1

  let Ψ : (Fin nV → ℝ) → Torus3 := fun x => Φ₁₁ (ι_K (e_sub x))
  have hCont_e : Continuous e_sub := e_sub.continuous_of_finiteDimensional
  have hCont_π : Continuous π_sub := π_sub.continuous_of_finiteDimensional
  have hCont_ιK : Continuous ι_K := ι_K.continuous_of_finiteDimensional
  have hCont_Ψ : ContinuousOn Ψ S_std :=
    hCont_Φ11.comp (hCont_ιK.comp hCont_e).continuousOn hMaps_W11

  have hIncomp_Ψ : ∀ γ : ℝ → (Fin nV → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S_std →
      IsZHNullhomotopicLoopIn Set.univ (Ψ ∘ γ) →
      IsZHNullhomotopicLoopIn S_std γ := by
    intro γ hCont_γ hClosed_γ hMaps_γ ⟨H_tor, q₀, _, hCont_Htor, _, hPer_Htor, hEnds_Htor⟩
    let γ_K : ℝ → (Fin K.n → ℝ) := e_sub ∘ γ
    have hNull_W11 : IsZHNullhomotopicLoopIn W₁₁.carrier (ι_K ∘ γ_K) := by
      refine ⟨Φ₁₁_inv ∘ H_tor, Φ₁₁_inv q₀, hMaps_Φ11inv trivial,
        hCont_Φ11inv.comp_continuousOn hCont_Htor,
        fun s _ t _ => hMaps_Φ11inv trivial,
        fun s hs => congrArg Φ₁₁_inv (hPer_Htor s hs), ?_⟩
      intro t ht
      obtain ⟨h0, h1⟩ := hEnds_Htor t ht
      refine ⟨?_, congrArg Φ₁₁_inv h1⟩
      change Φ₁₁_inv (H_tor (0, t)) = ι_K (e_sub (γ t))
      rw [h0]
      exact hLeft_Φ11 _ (hMaps_W11 (hMaps_γ ht))
    obtain ⟨H_K, u₀, hu₀, hCont_HK, hMem_HK, hPer_HK, hEnds_HK⟩ :=
      hIncomp₁ γ_K (hCont_e.comp_continuousOn hCont_γ) (congrArg e_sub hClosed_γ)
        (hMaps_e.comp hMaps_γ) hNull_W11
    refine ⟨π_sub ∘ H_K, π_sub u₀, hMaps_π hu₀,
      hCont_π.comp_continuousOn hCont_HK,
      fun s hs t ht => hMaps_π (hMem_HK s hs t ht),
      fun s hs => congrArg π_sub (hPer_HK s hs), ?_⟩
    intro t ht
    obtain ⟨h0, h1⟩ := hEnds_HK t ht
    refine ⟨?_, congrArg π_sub h1⟩
    change π_sub (H_K (0, t)) = γ t
    rw [h0]
    exact hπ_e (γ t)

  
  
  
  let v₀ : Fin nV := ⟨0, hOri.1⟩
  have hDirEdgeProps : ∀ e ∈ combDirEdges tris_ori,
      e.1 ≠ e.2 ∧ ∃ τ ∈ tris_ori, e.1 ∈ dTriFinset τ ∧ e.2 ∈ dTriFinset τ := by
    intro e he
    simp only [combDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨τ, hτ, rfl | rfl | rfl⟩
    · obtain ⟨h12, _, _⟩ := hOri.2.2.2.1 τ hτ
      exact ⟨h12, τ, hτ, by simp [dTriFinset], by simp [dTriFinset]⟩
    · obtain ⟨_, h23, _⟩ := hOri.2.2.2.1 τ hτ
      exact ⟨h23, τ, hτ, by simp [dTriFinset], by simp [dTriFinset]⟩
    · obtain ⟨_, _, h31⟩ := hOri.2.2.2.1 τ hτ
      exact ⟨h31, τ, hτ, by simp [dTriFinset], by simp [dTriFinset]⟩

  let seg : Fin nV → Fin nV → ℝ → (Fin nV → ℝ) :=
    fun u v t => (1 - t) • Pi.single u (1 : ℝ) + t • Pi.single v (1 : ℝ)

  have hCont_seg : ∀ u v : Fin nV, Continuous (seg u v) := by
    intro u v
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)

  have hSeg_mem : ∀ e ∈ combDirEdges tris_ori, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      seg e.1 e.2 t ∈ S_std := by
    intro e he t ⟨ht0, ht1⟩
    obtain ⟨_, τ, hτ, he1, he2⟩ := hDirEdgeProps e he
    refine ⟨dTriFinset τ, List.mem_map_of_mem hτ, ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ (1 - t) * (Pi.single e.1 (1 : ℝ) : Fin nV → ℝ) i +
        t * (Pi.single e.2 (1 : ℝ) : Fin nV → ℝ) i
      have hp1 : 0 ≤ (Pi.single e.1 (1 : ℝ) : Fin nV → ℝ) i := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have hp2 : 0 ≤ (Pi.single e.2 (1 : ℝ) : Fin nV → ℝ) i := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      nlinarith
    · change (∑ i : Fin nV, ((1 - t) * (Pi.single e.1 (1 : ℝ) : Fin nV → ℝ) i +
        t * (Pi.single e.2 (1 : ℝ) : Fin nV → ℝ) i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 : (∑ i : Fin nV, (Pi.single e.1 (1 : ℝ) : Fin nV → ℝ) i) = 1 := by
        simp [Pi.single_apply]
      have hs2 : (∑ i : Fin nV, (Pi.single e.2 (1 : ℝ) : Fin nV → ℝ) i) = 1 := by
        simp [Pi.single_apply]
      rw [hs1, hs2]; ring
    · intro i hi
      have hi1 : i ≠ e.1 := fun h => hi (h ▸ he1)
      have hi2 : i ≠ e.2 := fun h => hi (h ▸ he2)
      change (1 - t) * (Pi.single e.1 (1 : ℝ) : Fin nV → ℝ) i +
        t * (Pi.single e.2 (1 : ℝ) : Fin nV → ℝ) i = 0
      rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hi1),
        Pi.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hi2)]
      ring

  have hWalk_append : ∀ {u v w : Fin nV} {L₁ L₂ : List (Fin nV × Fin nV)},
      fc1s1h1IsWalkFromTo tris_ori u v L₁ →
      fc1s1h1IsWalkFromTo tris_ori v w L₂ →
      fc1s1h1IsWalkFromTo tris_ori u w (L₁ ++ L₂) := by
    intro u v w L₁ L₂ h1 h2
    induction L₁ generalizing u with
    | nil => rw [List.nil_append]; exact h1.symm ▸ h2
    | cons e es ih =>
      rcases h1 with ⟨rfl, he, hes⟩
      exact ⟨rfl, he, ih hes⟩

  have hWalk_rev : ∀ {u v : Fin nV} {L : List (Fin nV × Fin nV)},
      fc1s1h1IsWalkFromTo tris_ori u v L →
      fc1s1h1IsWalkFromTo tris_ori v u (fc1s1h1RevWalk L) := by
    intro u v L hL
    induction L generalizing u with
    | nil => exact hL.symm
    | cons e es ih =>
      rcases hL with ⟨rfl, he, hes⟩
      unfold fc1s1h1RevWalk at *
      rw [List.map_cons, List.reverse_cons]
      exact hWalk_append (ih hes) ⟨rfl, hOri.2.2.2.2.2.1 e he, rfl⟩

  have hWalk_idx : ∀ {u v : Fin nV} {L : List (Fin nV × Fin nV)},
      fc1s1h1IsWalkFromTo tris_ori u v L →
      ∀ hM : 0 < L.length,
        (L[0]'hM).1 = u ∧
        (L[L.length - 1]'(Nat.sub_lt hM Nat.zero_lt_one)).2 = v ∧
        (∀ (k : ℕ) (hk : k < L.length), L[k]'hk ∈ combDirEdges tris_ori) ∧
        (∀ (k : ℕ) (hk1 : k + 1 < L.length), (L[k]'(Nat.lt_of_succ_lt hk1)).2 = (L[k + 1]'hk1).1) := by
    intro u v L hL hM
    induction L generalizing u with
    | nil => cases hM
    | cons e es ih =>
      rcases hL with ⟨he1, he_mem, hes⟩
      cases es with
      | nil =>
        refine ⟨he1, hes, ?_, ?_⟩
        · intro k hk
          simp only [List.length_singleton] at hk
          have hk0 : k = 0 := by omega
          subst hk0; exact he_mem
        · intro k hk1; exfalso; simp at hk1
      | cons e' es' =>
        have hes_pos : 0 < (e' :: es').length := by simp
        obtain ⟨h0', hlast', hall', hadj'⟩ := ih hes hes_pos
        refine ⟨he1, ?_, ?_, ?_⟩
        · simpa using hlast'
        · intro k hk
          cases k with
          | zero => exact he_mem
          | succ k' => exact hall' k' (Nat.lt_of_succ_lt_succ hk)
        · intro k hk1
          cases k with
          | zero => exact h0'.symm
          | succ k' => exact hadj' k' (Nat.lt_of_succ_lt_succ hk1)

  have hExistsWalk : ∀ v : Fin nV, ∃ P : List (Fin nV × Fin nV),
      fc1s1h1IsWalkFromTo tris_ori v₀ v P := by
    intro v
    have hRTG := hOri.2.2.2.2.2.2.2 v₀ v
    induction hRTG with
    | refl => exact ⟨[], rfl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨P, hP⟩ := ih
      have hdir : (b, c) ∈ combDirEdges tris_ori := by
        rcases hstep with h1 | h2
        · exact h1
        · exact hOri.2.2.2.2.2.1 _ h2
      exact ⟨P ++ [(b, c)], hWalk_append hP ⟨rfl, hdir, rfl⟩⟩

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hq1_int : ∀ z : ℤ, q1 (z : ℝ) = 0 := fun z =>
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z, by simp⟩
  let projTorus : Fin 3 → Torus3 → AddCircle (1 : ℝ) := fun j p =>
    if j.val = 0 then p.1 else if j.val = 1 then p.2.1 else p.2.2
  have hCont_projTorus : ∀ j : Fin 3, Continuous (projTorus j) := by
    intro j; fin_cases j <;> dsimp [projTorus]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hTorus3_ext : ∀ p₁ p₂ : Torus3,
      (∀ j : Fin 3, projTorus j p₁ = projTorus j p₂) → p₁ = p₂ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

  have hExVertLift : ∀ v : Fin nV, ∃ x : R3,
      ∀ j : Fin 3, q1 (x j) = projTorus j (Ψ (Pi.single v 1)) := by
    intro v
    obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (projTorus 0 (Ψ (Pi.single v 1)))
    obtain ⟨a₁, ha₁⟩ := QuotientAddGroup.mk_surjective (projTorus 1 (Ψ (Pi.single v 1)))
    obtain ⟨a₂, ha₂⟩ := QuotientAddGroup.mk_surjective (projTorus 2 (Ψ (Pi.single v 1)))
    refine ⟨BraidClosure.mkR3 a₀ a₁ a₂, fun j => ?_⟩
    fin_cases j <;> [exact ha₀; exact ha₁; exact ha₂]
  choose x_lift hx_lift using hExVertLift

  let edgePathTorus (e : Fin nV × Fin nV) (he : e ∈ combDirEdges tris_ori) (j : Fin 3) :
      C(↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t => projTorus j (Ψ (seg e.1 e.2 t.1)),
     (hCont_projTorus j).comp
       (hCont_Ψ.comp_continuous ((hCont_seg e.1 e.2).comp continuous_subtype_val)
         (fun t => hSeg_mem e he t.1 t.2))⟩

  have hEdgePath0 : ∀ (e : Fin nV × Fin nV) (he : e ∈ combDirEdges tris_ori) (j : Fin 3),
      edgePathTorus e he j 0 = q1 (x_lift e.1 j) := by
    intro e he j
    change projTorus j (Ψ (seg e.1 e.2 0)) = q1 (x_lift e.1 j)
    have hseg0 : seg e.1 e.2 0 = Pi.single e.1 1 := by simp [seg]
    rw [hseg0, hx_lift e.1 j]

  let p_edge (e : Fin nV × Fin nV) (he : e ∈ combDirEdges tris_ori) (j : Fin 3) :
      C(↑unitInterval, ℝ) :=
    hc1.liftPath (edgePathTorus e he j) (x_lift e.1 j) (hEdgePath0 e he j)

  let δ_wind (e : Fin nV × Fin nV) : Fin 3 → ℤ :=
    if he : e ∈ combDirEdges tris_ori then
      fun j => Int.floor (p_edge e he j 1 - x_lift e.2 j)
    else 0

  have hp_edge_end : ∀ (e : Fin nV × Fin nV) (he : e ∈ combDirEdges tris_ori) (j : Fin 3),
      p_edge e he j 1 = x_lift e.2 j + (δ_wind e j : ℝ) := by
    intro e he j
    have hq_lifts : q1 (p_edge e he j 1) = edgePathTorus e he j 1 :=
      congrFun (hc1.liftPath_lifts (edgePathTorus e he j) (x_lift e.1 j) (hEdgePath0 e he j)) 1
    have hseg1 : seg e.1 e.2 1 = Pi.single e.2 1 := by simp [seg]
    have hq_end : edgePathTorus e he j 1 = q1 (x_lift e.2 j) := by
      change projTorus j (Ψ (seg e.1 e.2 1)) = q1 (x_lift e.2 j)
      rw [hseg1, hx_lift e.2 j]
    have hq_diff : q1 (p_edge e he j 1 - x_lift e.2 j) = 0 := by
      change QuotientAddGroup.mk (p_edge e he j 1 - x_lift e.2 j) = 0
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hq_lifts.trans hq_end
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hq_diff
    have hm' : (m : ℝ) = p_edge e he j 1 - x_lift e.2 j := by simpa using hm
    have hδ : δ_wind e j = m := by
      dsimp only [δ_wind]
      rw [dif_pos he, ← hm', Int.floor_intCast]
    rw [hδ, hm']; ring

  have hδ_wind_swap : ∀ (e : Fin nV × Fin nV), e ∈ combDirEdges tris_ori →
      δ_wind e.swap = - δ_wind e := by
    intro e he
    have he' : e.swap ∈ combDirEdges tris_ori := hOri.2.2.2.2.2.1 e he
    ext j
    let g₁ : ↑unitInterval → ℝ := fun t => p_edge e.swap he' j t
    let g₂ : ↑unitInterval → ℝ := fun t => p_edge e he j (unitInterval.symm t) - (δ_wind e j : ℝ)
    have hCg₁ : Continuous g₁ := (p_edge e.swap he' j).continuous
    have hCg₂ : Continuous g₂ :=
      ((p_edge e he j).continuous.comp unitInterval.continuous_symm).sub continuous_const
    have hComp : q1 ∘ g₁ = q1 ∘ g₂ := by
      funext t
      dsimp only [Function.comp_apply, g₁, g₂]
      have hl₁ : q1 (p_edge e.swap he' j t) = projTorus j (Ψ (seg e.2 e.1 t.1)) :=
        congrFun (hc1.liftPath_lifts _ _ _) t
      have hl₂ : q1 (p_edge e he j (unitInterval.symm t)) =
          projTorus j (Ψ (seg e.1 e.2 (unitInterval.symm t).1)) :=
        congrFun (hc1.liftPath_lifts _ _ _) (unitInterval.symm t)
      have hsub_mk : q1 (p_edge e he j (unitInterval.symm t) - (δ_wind e j : ℝ)) =
          q1 (p_edge e he j (unitInterval.symm t)) := by
        change QuotientAddGroup.mk _ = _
        rw [QuotientAddGroup.mk_sub, show QuotientAddGroup.mk (δ_wind e j : ℝ) = q1 (δ_wind e j : ℝ) from rfl,
          hq1_int, sub_zero]
      rw [hl₁, hsub_mk, hl₂, unitInterval.coe_symm_eq]
      have hseg_symm : seg e.2 e.1 t.1 = seg e.1 e.2 (1 - t.1) := by
        dsimp only [seg]; rw [sub_sub_cancel, add_comm]
      rw [hseg_symm]
    have h0_eq : g₁ 0 = g₂ 0 := by
      dsimp only [g₁, g₂]
      rw [hc1.liftPath_zero, unitInterval.symm_zero, hp_edge_end e he j]
      change x_lift e.2 j = x_lift e.2 j + (δ_wind e j : ℝ) - (δ_wind e j : ℝ)
      ring
    have hEq1 : g₁ 1 = g₂ 1 := congrFun (hc1.eq_of_comp_eq hCg₁ hCg₂ hComp 0 h0_eq) 1
    dsimp only [g₁, g₂] at hEq1
    rw [hp_edge_end e.swap he' j, unitInterval.symm_one, hc1.liftPath_zero] at hEq1
    change x_lift e.1 j + (δ_wind e.swap j : ℝ) = x_lift e.1 j - (δ_wind e j : ℝ) at hEq1
    have hCast : (δ_wind e.swap j : ℝ) = ((- δ_wind e j : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective hCast

  let wind : List (Fin nV × Fin nV) → (Fin 3 → ℤ) := fun L => (L.map δ_wind).sum
  have hWind_nil : wind [] = 0 := rfl
  have hWind_append : ∀ L₁ L₂ : List (Fin nV × Fin nV), wind (L₁ ++ L₂) = wind L₁ + wind L₂ := by
    intro L₁ L₂; simp [wind, List.map_append, List.sum_append]
  have hWind_rev : ∀ {u v : Fin nV} {L : List (Fin nV × Fin nV)},
      fc1s1h1IsWalkFromTo tris_ori u v L → wind (fc1s1h1RevWalk L) = - wind L := by
    intro u v L hL
    induction L generalizing u with
    | nil => simp [wind, fc1s1h1RevWalk]
    | cons e es ih =>
      rcases hL with ⟨_, he, hes⟩
      have hrev_cons : fc1s1h1RevWalk (e :: es) = fc1s1h1RevWalk es ++ [e.swap] := by
        simp [fc1s1h1RevWalk]
      rw [hrev_cons, hWind_append, ih hes]
      have h1 : wind [e.swap] = δ_wind e.swap := by simp [wind]
      have h2 : wind (e :: es) = δ_wind e + wind es := by simp [wind]
      rw [h1, h2, hδ_wind_swap e he]
      abel

  
  
  
  let E_set : Finset (Fin nV × Fin nV) := combUndirEdges nV tris_ori
  let d₀ := combD0 nV tris_ori
  let d₁ := combD1 nV tris_ori

  have hSkew_swap : ∀ (α : ↥E_set → ℚ) (x y : Fin nV),
      combEvalSkew α y x = - combEvalSkew α x y := by
    intro α x y
    unfold combEvalSkew
    by_cases hxy : (x, y) ∈ combUndirEdges nV tris_ori
    · have hlt : x < y := (Finset.mem_filter.mp hxy).2
      have hyx : (y, x) ∉ combUndirEdges nV tris_ori := fun h =>
        lt_asymm hlt (Finset.mem_filter.mp h).2
      simp [hxy, hyx]
    · by_cases hyx : (y, x) ∈ combUndirEdges nV tris_ori
      · simp [hxy, hyx]
      · simp [hxy, hyx]

  have hSkew_d0 : ∀ (g : Fin nV → ℚ) (e : Fin nV × Fin nV),
      e ∈ combDirEdges tris_ori → combEvalSkew (d₀ g) e.1 e.2 = g e.2 - g e.1 := by
    intro g ⟨x, y⟩ hxy_dir
    obtain ⟨hne, _⟩ := hDirEdgeProps (x, y) hxy_dir
    have hyx_dir : (y, x) ∈ combDirEdges tris_ori := hOri.2.2.2.2.2.1 (x, y) hxy_dir
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hmem : (x, y) ∈ combUndirEdges nV tris_ori :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxy_dir, hlt⟩
      unfold combEvalSkew; rw [dif_pos hmem]; rfl
    · exact absurd rfl hne
    · have hnot : (x, y) ∉ combUndirEdges nV tris_ori := fun h =>
        lt_asymm hgt (Finset.mem_filter.mp h).2
      have hmem : (y, x) ∈ combUndirEdges nV tris_ori :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyx_dir, hgt⟩
      unfold combEvalSkew; rw [dif_neg hnot, dif_pos hmem]
      change - (g x - g y) = g y - g x; ring

  have hRange_le_ker : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    let τ := tris_ori[i.val]'i.isLt
    have hτ : τ ∈ tris_ori := List.getElem_mem i.isLt
    have hd1 : (τ.1, τ.2.1) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    have hd2 : (τ.2.1, τ.2.2) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    have hd3 : (τ.2.2, τ.1) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    change combEvalSkew (d₀ g) τ.1 τ.2.1 + combEvalSkew (d₀ g) τ.2.1 τ.2.2 +
      combEvalSkew (d₀ g) τ.2.2 τ.1 = 0
    rw [hSkew_d0 g _ hd1, hSkew_d0 g _ hd2, hSkew_d0 g _ hd3]
    ring

  choose P_of hP_of using hExistsWalk
  let W_of (e : ↥E_set) : List (Fin nV × Fin nV) :=
    P_of e.1.1 ++ [e.1] ++ fc1s1h1RevWalk (P_of e.1.2)
  have hE_dir : ∀ e : ↥E_set, e.1 ∈ combDirEdges tris_ori := fun e =>
    List.mem_toFinset.mp (Finset.mem_filter.mp e.2).1
  have hW_of : ∀ e : ↥E_set, fc1s1h1IsWalkFromTo tris_ori v₀ v₀ (W_of e) := fun e =>
    hWalk_append (hWalk_append (hP_of e.1.1) ⟨rfl, hE_dir e, rfl⟩) (hWalk_rev (hP_of e.1.2))

  let walkHolQ (α : ↥E_set → ℚ) (L : List (Fin nV × Fin nV)) : ℚ :=
    (L.map (fun d => combEvalSkew α d.1 d.2)).sum

  have hHol_append : ∀ α L₁ L₂, walkHolQ α (L₁ ++ L₂) = walkHolQ α L₁ + walkHolQ α L₂ := by
    intro α L₁ L₂; simp [walkHolQ, List.map_append, List.sum_append]

  have hHol_rev : ∀ α L, walkHolQ α (fc1s1h1RevWalk L) = - walkHolQ α L := by
    intro α L
    induction L with
    | nil => simp [walkHolQ, fc1s1h1RevWalk]
    | cons d ds ih =>
      have hrev_cons : fc1s1h1RevWalk (d :: ds) = fc1s1h1RevWalk ds ++ [d.swap] := by
        simp [fc1s1h1RevWalk]
      rw [hrev_cons, hHol_append, ih]
      simp only [walkHolQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Prod.fst_swap, Prod.snd_swap, add_zero]
      rw [hSkew_swap α d.1 d.2]
      ring

  have hHol_d0 : ∀ (g : Fin nV → ℚ) {u v : Fin nV} {L : List (Fin nV × Fin nV)},
      fc1s1h1IsWalkFromTo tris_ori u v L → walkHolQ (d₀ g) L = g v - g u := by
    intro g u v L hL
    induction L generalizing u with
    | nil => subst hL; simp [walkHolQ]
    | cons d ds ih =>
      rcases hL with ⟨rfl, hd_dir, hds⟩
      simp only [walkHolQ, List.map_cons, List.sum_cons]
      rw [hSkew_d0 g d hd_dir]
      have hrest := ih hds
      dsimp only [walkHolQ] at hrest
      rw [hrest]; ring

  have hSkew_add : ∀ (α β : ↥E_set → ℚ) (x y : Fin nV),
      combEvalSkew (α + β) x y = combEvalSkew α x y + combEvalSkew β x y := by
    intro α β x y; unfold combEvalSkew; split_ifs <;> simp [Pi.add_apply]; ring

  have hSkew_smul : ∀ (c : ℚ) (α : ↥E_set → ℚ) (x y : Fin nV),
      combEvalSkew (c • α) x y = c * combEvalSkew α x y := by
    intro c α x y; unfold combEvalSkew; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

  have hHol_map_add : ∀ (α β : ↥E_set → ℚ) (L : List (Fin nV × Fin nV)),
      walkHolQ (α + β) L = walkHolQ α L + walkHolQ β L := by
    intro α β L
    induction L with
    | nil => simp [walkHolQ]
    | cons d ds ih =>
      simp only [walkHolQ, List.map_cons, List.sum_cons] at ih ⊢
      rw [hSkew_add, ih]; ring

  have hHol_map_smul : ∀ (c : ℚ) (α : ↥E_set → ℚ) (L : List (Fin nV × Fin nV)),
      walkHolQ (c • α) L = c * walkHolQ α L := by
    intro c α L
    induction L with
    | nil => simp [walkHolQ]
    | cons d ds ih =>
      simp only [walkHolQ, List.map_cons, List.sum_cons] at ih ⊢
      rw [hSkew_smul, ih]; ring

  let Ψ_hol : ↥(LinearMap.ker d₁) →ₗ[ℚ] (↥E_set → ℚ) :=
    { toFun := fun α e => walkHolQ α.1 (W_of e)
      map_add' := fun α β => by ext e; exact hHol_map_add α.1 β.1 (W_of e)
      map_smul' := fun c α => by ext e; exact hHol_map_smul c α.1 (W_of e) }

  have hKer_Ψhol : LinearMap.ker Ψ_hol =
      (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype := by
    ext ⟨α, hα⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · intro h0
      let f_α : Fin nV → ℚ := fun v => walkHolQ α (P_of v)
      refine ⟨f_α, ?_⟩
      ext ⟨⟨x, y⟩, hxy⟩
      have heq0 : walkHolQ α (W_of ⟨(x, y), hxy⟩) = 0 := congrFun h0 ⟨(x, y), hxy⟩
      dsimp only [W_of] at heq0
      rw [hHol_append, hHol_append, hHol_rev] at heq0
      have hsingle : walkHolQ α [(x, y)] = α ⟨(x, y), hxy⟩ := by
        simp only [walkHolQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        unfold combEvalSkew; rw [dif_pos hxy]
      rw [hsingle] at heq0
      change f_α y - f_α x = α ⟨(x, y), hxy⟩
      dsimp only [f_α]
      linarith
    · rintro ⟨g, rfl⟩
      ext e
      change walkHolQ (d₀ g) (W_of e) = 0
      rw [hHol_d0 g (hW_of e), sub_self]

  have hMap_ker_eq : Submodule.map (LinearMap.ker d₁).subtype (LinearMap.ker Ψ_hol) =
      LinearMap.range d₀ := by
    rw [hKer_Ψhol]
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hRange_le_ker hx⟩, hx, rfl⟩

  have hFinrank_ker_Ψhol :
      Module.finrank ℚ ↥(LinearMap.ker Ψ_hol) = Module.finrank ℚ ↥(LinearMap.range d₀) := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker d₁) (LinearMap.ker Ψ_hol), hMap_ker_eq]

  have hRankNull_Ψhol := LinearMap.finrank_range_add_finrank_ker Ψ_hol
  rw [hFinrank_ker_Ψhol] at hRankNull_Ψhol
  have hGe4' : 4 ≤ (Module.finrank ℚ ↥(LinearMap.ker d₁) : ℤ) -
      (Module.finrank ℚ ↥(LinearMap.range d₀) : ℤ) := hGe4
  have hDim_range_ge4 : 4 ≤ Module.finrank ℚ ↥(LinearMap.range Ψ_hol) := by
    omega

  let W_lin : (↥E_set → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun c j => ∑ e : ↥E_set, c e * (wind (W_of e) j : ℚ)
      map_add' := fun c₁ c₂ => by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }

  let U_sub := LinearMap.range Ψ_hol
  let K_orth := LinearMap.ker W_lin
  have hRankNull_W := LinearMap.finrank_range_add_finrank_ker W_lin
  have hDim_E : Module.finrank ℚ (↥E_set → ℚ) = Fintype.card ↥E_set :=
    Module.finrank_fintype_fun_eq_card ℚ
  rw [hDim_E] at hRankNull_W
  have hDim_range_W_le3 : Module.finrank ℚ ↥(LinearMap.range W_lin) ≤ 3 := by
    have hle := Submodule.finrank_le (LinearMap.range W_lin)
    rw [Module.finrank_fin_fun] at hle
    exact hle

  have hNotOrth : ∃ (α₀_sub : ↥(LinearMap.ker d₁)) (c₀ : ↥E_set → ℚ),
      W_lin c₀ = 0 ∧ (∑ e : ↥E_set, Ψ_hol α₀_sub e * c₀ e) ≠ 0 := by
    by_contra hAllZero
    push_neg at hAllZero
    have hInfBot : U_sub ⊓ K_orth = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hzU, hzK⟩
      rcases LinearMap.mem_range.mp hzU with ⟨α_z, rfl⟩
      have hsq0 : (∑ e : ↥E_set, Ψ_hol α_z e * Ψ_hol α_z e) = 0 :=
        hAllZero α_z (Ψ_hol α_z) hzK
      have hall0 : ∀ e ∈ (Finset.univ : Finset ↥E_set),
          Ψ_hol α_z e * Ψ_hol α_z e = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_self_nonneg _)).mp hsq0
      ext e
      exact mul_self_eq_zero.mp (hall0 e (Finset.mem_univ e))
    have hDimInf : Module.finrank ℚ ↥(U_sub ⊓ K_orth) = 0 := by
      rw [hInfBot, finrank_bot]
    have hSupInf := Submodule.finrank_sup_add_finrank_inf_eq U_sub K_orth
    rw [hDimInf, add_zero] at hSupInf
    have hSupLe := Submodule.finrank_le (U_sub ⊔ K_orth)
    rw [hDim_E, hSupInf] at hSupLe
    dsimp only [U_sub, K_orth] at hSupLe
    omega

  obtain ⟨⟨α₀, hα₀_ker⟩, c₀, hc₀_ker, hDot_ne0⟩ := hNotOrth

  let D_c : ℕ := ∏ e : ↥E_set, (c₀ e).den
  let D_α : ℕ := ∏ e : ↥E_set, (α₀ e).den
  have hDc_pos : 0 < D_c := Finset.prod_pos (fun e _ => Rat.den_pos (c₀ e))
  have hDα_pos : 0 < D_α := Finset.prod_pos (fun e _ => Rat.den_pos (α₀ e))
  have hDc_qne : (D_c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDc_pos)
  have hDα_qne : (D_α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDα_pos)

  let k_int : ↥E_set → ℤ := fun e => (c₀ e).num * ((D_c / (c₀ e).den : ℕ) : ℤ)
  let α_Z : ↥E_set → ℤ := fun e => (α₀ e).num * ((D_α / (α₀ e).den : ℕ) : ℤ)

  have hk_cast : ∀ e : ↥E_set, (k_int e : ℚ) = (D_c : ℚ) * c₀ e := by
    intro e
    have hdvd : (c₀ e).den ∣ D_c := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
    have hmul_nat : (D_c / (c₀ e).den) * (c₀ e).den = D_c := Nat.div_mul_cancel hdvd
    have hmul_q : ((D_c / (c₀ e).den : ℕ) : ℚ) * ((c₀ e).den : ℚ) = (D_c : ℚ) := by
      exact_mod_cast hmul_nat
    dsimp only [k_int]
    push_cast
    rw [← Rat.mul_den_eq_num (c₀ e)]
    calc c₀ e * ((c₀ e).den : ℚ) * ((D_c / (c₀ e).den : ℕ) : ℚ)
        = (((D_c / (c₀ e).den : ℕ) : ℚ) * ((c₀ e).den : ℚ)) * c₀ e := by ring
      _ = (D_c : ℚ) * c₀ e := by rw [hmul_q]

  have hαZ_cast : ∀ e : ↥E_set, (α_Z e : ℚ) = (D_α : ℚ) * α₀ e := by
    intro e
    have hdvd : (α₀ e).den ∣ D_α := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
    have hmul_nat : (D_α / (α₀ e).den) * (α₀ e).den = D_α := Nat.div_mul_cancel hdvd
    have hmul_q : ((D_α / (α₀ e).den : ℕ) : ℚ) * ((α₀ e).den : ℚ) = (D_α : ℚ) := by
      exact_mod_cast hmul_nat
    dsimp only [α_Z]
    push_cast
    rw [← Rat.mul_den_eq_num (α₀ e)]
    calc α₀ e * ((α₀ e).den : ℚ) * ((D_α / (α₀ e).den : ℕ) : ℚ)
        = (((D_α / (α₀ e).den : ℕ) : ℚ) * ((α₀ e).den : ℚ)) * α₀ e := by ring
      _ = (D_α : ℚ) * α₀ e := by rw [hmul_q]

  have hEvalZ_cast : ∀ x y : Fin nV,
      (fc1s1h1EvalSkewInt α_Z x y : ℚ) = (D_α : ℚ) * combEvalSkew α₀ x y := by
    intro x y
    unfold fc1s1h1EvalSkewInt combEvalSkew
    split_ifs with hxy hyx
    · exact hαZ_cast ⟨(x, y), hxy⟩
    · push_cast; rw [hαZ_cast ⟨(y, x), hyx⟩]; ring
    · simp

  have hCoc_Z : ∀ τ ∈ tris_ori,
      fc1s1h1EvalSkewInt α_Z τ.1 τ.2.1 + fc1s1h1EvalSkewInt α_Z τ.2.1 τ.2.2 +
        fc1s1h1EvalSkewInt α_Z τ.2.2 τ.1 = 0 := by
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    have hd1_zero : d₁ α₀ ⟨i, hi⟩ = 0 := congrFun hα₀_ker ⟨i, hi⟩
    apply Int.cast_eq_zero (α := ℚ) |>.mp
    push_cast
    rw [hEvalZ_cast, hEvalZ_cast, hEvalZ_cast]
    calc (D_α : ℚ) * combEvalSkew α₀ (tris_ori[i]'hi).1 (tris_ori[i]'hi).2.1 +
          (D_α : ℚ) * combEvalSkew α₀ (tris_ori[i]'hi).2.1 (tris_ori[i]'hi).2.2 +
          (D_α : ℚ) * combEvalSkew α₀ (tris_ori[i]'hi).2.2 (tris_ori[i]'hi).1
        = (D_α : ℚ) * d₁ α₀ ⟨i, hi⟩ := by dsimp [d₁, combD1]; ring
      _ = 0 := by rw [hd1_zero, mul_zero]

  have hEvalZ_swap : ∀ x y : Fin nV,
      fc1s1h1EvalSkewInt α_Z y x = - fc1s1h1EvalSkewInt α_Z x y := by
    intro x y
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hEvalZ_cast, hEvalZ_cast, hSkew_swap]; ring

  let walkHolZ (L : List (Fin nV × Fin nV)) : ℤ :=
    (L.map (fun d => fc1s1h1EvalSkewInt α_Z d.1 d.2)).sum

  have hHolZ_cast : ∀ L : List (Fin nV × Fin nV),
      (walkHolZ L : ℚ) = (D_α : ℚ) * walkHolQ α₀ L := by
    intro L
    induction L with
    | nil => simp [walkHolZ, walkHolQ]
    | cons d ds ih =>
      simp only [walkHolZ, walkHolQ, List.map_cons, List.sum_cons] at ih ⊢
      rw [Int.cast_add, hEvalZ_cast, ih]; ring

  have hHolZ_append : ∀ L₁ L₂, walkHolZ (L₁ ++ L₂) = walkHolZ L₁ + walkHolZ L₂ := by
    intro L₁ L₂; simp [walkHolZ, List.map_append, List.sum_append]

  have hHolZ_rev : ∀ L, walkHolZ (fc1s1h1RevWalk L) = - walkHolZ L := by
    intro L
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hHolZ_cast, hHolZ_cast, hHol_rev]; ring

  have hRepProps : ∀ (r : ℕ) (L : List (Fin nV × Fin nV)),
      fc1s1h1IsWalkFromTo tris_ori v₀ v₀ L →
      fc1s1h1IsWalkFromTo tris_ori v₀ v₀ ((List.replicate r L).flatten) ∧
      (∀ j : Fin 3, wind ((List.replicate r L).flatten) j = (r : ℤ) * wind L j) ∧
      walkHolZ ((List.replicate r L).flatten) = (r : ℤ) * walkHolZ L := by
    intro r L hL
    induction r with
    | zero =>
      simp only [List.replicate_zero, List.flatten_nil, Nat.cast_zero, zero_mul]
      exact ⟨rfl, fun _ => rfl, rfl⟩
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons]
      refine ⟨hWalk_append hL ih.1, fun j => ?_, ?_⟩
      · rw [hWind_append]; change wind L j + wind _ j = _
        rw [ih.2.1 j]; push_cast; ring
      · rw [hHolZ_append, ih.2.2]; push_cast; ring

  let signedWalk (e : ↥E_set) : List (Fin nV × Fin nV) :=
    if 0 ≤ k_int e then
      (List.replicate (k_int e).toNat (W_of e)).flatten
    else
      (List.replicate (-k_int e).toNat (fc1s1h1RevWalk (W_of e))).flatten

  have hSignedProps : ∀ e : ↥E_set,
      fc1s1h1IsWalkFromTo tris_ori v₀ v₀ (signedWalk e) ∧
      (∀ j : Fin 3, wind (signedWalk e) j = k_int e * wind (W_of e) j) ∧
      walkHolZ (signedWalk e) = k_int e * walkHolZ (W_of e) := by
    intro e
    dsimp only [signedWalk]
    split_ifs with hk_nn
    · obtain ⟨hw, hwi, hho⟩ := hRepProps (k_int e).toNat (W_of e) (hW_of e)
      have hcast : (((k_int e).toNat : ℕ) : ℤ) = k_int e := Int.toNat_of_nonneg hk_nn
      refine ⟨hw, fun j => by rw [hwi j, hcast], by rw [hho, hcast]⟩
    · have hk_neg : 0 ≤ - k_int e := by omega
      obtain ⟨hw, hwi, hho⟩ :=
        hRepProps (-k_int e).toNat (fc1s1h1RevWalk (W_of e)) (hWalk_rev (hW_of e))
      have hcast : (((-k_int e).toNat : ℕ) : ℤ) = - k_int e := Int.toNat_of_nonneg hk_neg
      refine ⟨hw, fun j => ?_, ?_⟩
      · rw [hwi j, hcast, hWind_rev (hW_of e)]; change (- k_int e) * (- wind (W_of e) j) = _; ring
      · rw [hho, hcast, hHolZ_rev]; ring

  let eList : List ↥E_set := (Finset.univ : Finset ↥E_set).toList
  let L_star : List (Fin nV × Fin nV) := (eList.map signedWalk).flatten

  have hFlatListProps : ∀ es : List ↥E_set,
      fc1s1h1IsWalkFromTo tris_ori v₀ v₀ ((es.map signedWalk).flatten) ∧
      (∀ j : Fin 3,
        wind ((es.map signedWalk).flatten) j =
          (es.map (fun e => k_int e * wind (W_of e) j)).sum) ∧
      walkHolZ ((es.map signedWalk).flatten) =
        (es.map (fun e => k_int e * walkHolZ (W_of e))).sum := by
    intro es
    induction es with
    | nil => exact ⟨rfl, fun _ => rfl, rfl⟩
    | cons e es ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_cons]
      obtain ⟨hw, hwi, hho⟩ := hSignedProps e
      refine ⟨hWalk_append hw ih.1, fun j => ?_, ?_⟩
      · rw [hWind_append]; change wind (signedWalk e) j + wind _ j = _
        rw [hwi j, ih.2.1 j]
      · rw [hHolZ_append, hho, ih.2.2]

  obtain ⟨hWalk_star, hWind_star_sum, hHol_star_sum⟩ := hFlatListProps eList

  have hWind_star0 : wind L_star = 0 := by
    ext j
    change wind ((eList.map signedWalk).flatten) j = 0
    rw [hWind_star_sum j, Finset.sum_map_toList]
    apply Int.cast_eq_zero (α := ℚ) |>.mp
    push_cast
    have hsum_q : (∑ e : ↥E_set, (k_int e : ℚ) * (wind (W_of e) j : ℚ)) =
        (D_c : ℚ) * W_lin c₀ j := by
      simp only [hk_cast, mul_assoc, ← Finset.mul_sum]; rfl
    rw [hsum_q, congrFun hc₀_ker j]; simp

  have hHol_star_ne0 : walkHolZ L_star ≠ 0 := by
    change walkHolZ ((eList.map signedWalk).flatten) ≠ 0
    rw [hHol_star_sum, Finset.sum_map_toList]
    intro hZero
    have hZero_q : ((∑ e : ↥E_set, k_int e * walkHolZ (W_of e) : ℤ) : ℚ) = 0 := by
      exact_mod_cast hZero
    push_cast at hZero_q
    have hEqProd : (∑ e : ↥E_set, (k_int e : ℚ) * (walkHolZ (W_of e) : ℚ)) =
        (D_c : ℚ) * (D_α : ℚ) * (∑ e : ↥E_set, Ψ_hol ⟨α₀, hα₀_ker⟩ e * c₀ e) := by
      simp only [hk_cast, hHolZ_cast]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [Ψ_hol, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [hEqProd] at hZero_q
    exact mul_ne_zero (mul_ne_zero hDc_qne hDα_qne) hDot_ne0 hZero_q

  have hM_star_pos : 0 < L_star.length := by
    cases hL : L_star with
    | nil => exfalso; apply hHol_star_ne0; simp [walkHolZ, hL]
    | cons _ _ => simp

  have hWalk_star' : fc1s1h1IsWalkFromTo tris_ori v₀ v₀ L_star := hWalk_star
  obtain ⟨hStar_first, hStar_last, hStar_edges, hStar_adj⟩ :=
    hWalk_idx hWalk_star' hM_star_pos

  
  
  
  let fs_surf : List (ℝ → (Fin nV → ℝ)) := L_star.map (fun e => seg e.1 e.2)
  have hLen_surf : fs_surf.length = L_star.length := List.length_map _
  have hM_surf_pos : 0 < fs_surf.length := hLen_surf.symm ▸ hM_star_pos
  have hMatch_surf : ∀ (k : ℕ) (hk1 : k + 1 < fs_surf.length),
      (fs_surf[k]'(Nat.lt_of_succ_lt hk1)) 1 = (fs_surf[k + 1]'hk1) 0 := by
    intro k hk1
    have hk1' : k + 1 < L_star.length := hLen_surf ▸ hk1
    simp only [fs_surf, List.getElem_map]
    dsimp only [seg]
    rw [hStar_adj k hk1']
    simp

  let γ_star : ℝ → (Fin nV → ℝ) := fc1s1h1GlueChain (Pi.single v₀ (1 : ℝ)) fs_surf
  obtain ⟨hCont_γstar, hγstar_0, hγstar_1⟩ :=
    hGlueCont (Pi.single v₀ (1 : ℝ)) fs_surf hM_surf_pos hMatch_surf
      (fun k hk => by
        dsimp only [fs_surf]
        rw [List.getElem_map]
        exact (hCont_seg _ _).continuousOn)

  have hγstar_0_eq : γ_star 0 = Pi.single v₀ (1 : ℝ) := by
    dsimp only [γ_star]
    rw [hγstar_0]
    simp only [fs_surf, List.getElem_map, seg, hStar_first]
    simp
  have hγstar_1_eq : γ_star 1 = Pi.single v₀ (1 : ℝ) := by
    dsimp only [γ_star]
    rw [hγstar_1]
    simp only [fs_surf, List.getElem_map, hLen_surf, seg, hStar_last]
    simp
  have hγstar_closed : γ_star 0 = γ_star 1 := hγstar_0_eq.trans hγstar_1_eq.symm

  have hMaps_γstar : Set.MapsTo γ_star (Set.Icc (0 : ℝ) 1) S_std := by
    intro t ht
    obtain ⟨k, hk, ht_lo, ht_hi⟩ := hIccCover L_star.length hM_star_pos t ht
    have hM_rpos : (0 : ℝ) < (L_star.length : ℝ) := Nat.cast_pos.mpr hM_star_pos
    have hM_rne : (L_star.length : ℝ) ≠ 0 := ne_of_gt hM_rpos
    set τ : ℝ := (L_star.length : ℝ) * t - (k : ℝ)
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := (div_le_iff₀ hM_rpos).mp ht_lo
      have h2 := (le_div_iff₀ hM_rpos).mp ht_hi
      exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    have ht_eq : ((k : ℝ) + τ) / (fs_surf.length : ℝ) = t := by
      rw [hLen_surf]; dsimp [τ]; field_simp [hM_rne]; ring
    change fc1s1h1GlueChain (Pi.single v₀ 1) fs_surf t ∈ S_std
    rw [← ht_eq, hGlueSub _ fs_surf hM_surf_pos hMatch_surf k (hLen_surf.symm ▸ hk) τ hτ]
    simp only [fs_surf, List.getElem_map]
    exact hSeg_mem _ (hStar_edges k hk) τ hτ

  
  let clamp01 (t : ℝ) : ↑unitInterval :=
    ⟨max 0 (min 1 t), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩
  have hCont_clamp01 : Continuous clamp01 :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hClamp01_Icc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (clamp01 τ : ℝ) = τ := by
    intro τ ⟨h0, h1⟩; dsimp [clamp01]; rw [min_eq_right h1, max_eq_right h0]
  have hClamp01_0 : clamp01 0 = 0 := Subtype.ext (hClamp01_Icc 0 ⟨le_rfl, zero_le_one⟩)
  have hClamp01_1 : clamp01 1 = 1 := Subtype.ext (hClamp01_Icc 1 ⟨zero_le_one, le_rfl⟩)

  let f_lift (k : ℕ) (t : ℝ) : R3 :=
    if hk : k < L_star.length then
      let sh : Fin 3 → ℤ := ((L_star.take k).map δ_wind).sum
      let e := L_star[k]'hk
      let he := hStar_edges k hk
      BraidClosure.mkR3 ((sh 0 : ℝ) + p_edge e he 0 (clamp01 t))
                        ((sh 1 : ℝ) + p_edge e he 1 (clamp01 t))
                        ((sh 2 : ℝ) + p_edge e he 2 (clamp01 t))
    else 0

  let fs_lift : List (ℝ → R3) := (List.range L_star.length).map f_lift
  have hLen_lift : fs_lift.length = L_star.length := by simp [fs_lift]
  have hM_lift_pos : 0 < fs_lift.length := hLen_lift.symm ▸ hM_star_pos

  have hMatch_lift : ∀ (k : ℕ) (hk1 : k + 1 < fs_lift.length),
      (fs_lift[k]'(Nat.lt_of_succ_lt hk1)) 1 = (fs_lift[k + 1]'hk1) 0 := by
    intro k hk1
    have hk1' : k + 1 < L_star.length := hLen_lift ▸ hk1
    have hk' : k < L_star.length := Nat.lt_of_succ_lt hk1'
    simp only [fs_lift, List.getElem_map, List.getElem_range]
    dsimp only [f_lift]
    rw [dif_pos hk', dif_pos hk1', hClamp01_1, hClamp01_0,
      hp_edge_end _ (hStar_edges k hk') 0,
      hp_edge_end _ (hStar_edges k hk') 1,
      hp_edge_end _ (hStar_edges k hk') 2,
      hc1.liftPath_zero, hc1.liftPath_zero, hc1.liftPath_zero,
      List.take_succ_eq_append_getElem hk']
    have hsum_take : ∀ j : Fin 3,
        (((L_star.take k ++ [L_star[k]'hk']).map δ_wind).sum j : ℝ) =
          (((L_star.take k).map δ_wind).sum j : ℝ) + (δ_wind (L_star[k]'hk') j : ℝ) := by
      intro j
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, Int.cast_add]
    ext j
    fin_cases j <;> dsimp [BraidClosure.mkR3] <;> rw [hsum_take _, hStar_adj k hk1'] <;> ring

  let P_star : ℝ → R3 := fc1s1h1GlueChain (x_lift v₀) fs_lift
  obtain ⟨hCont_Pstar, hPstar_0, hPstar_1⟩ :=
    hGlueCont (x_lift v₀) fs_lift hM_lift_pos hMatch_lift
      (fun k hk => by
        have hk' : k < L_star.length := hLen_lift ▸ hk
        dsimp only [fs_lift]
        rw [List.getElem_map, List.getElem_range]
        have hEq : f_lift k = fun t =>
            let sh : Fin 3 → ℤ := ((L_star.take k).map δ_wind).sum
            let e := L_star[k]'hk'
            let he := hStar_edges k hk'
            BraidClosure.mkR3 ((sh 0 : ℝ) + p_edge e he 0 (clamp01 t))
                              ((sh 1 : ℝ) + p_edge e he 1 (clamp01 t))
                              ((sh 2 : ℝ) + p_edge e he 2 (clamp01 t)) := by
          funext t; dsimp only [f_lift]; rw [dif_pos hk']
        rw [hEq]
        refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)).continuousOn
        fin_cases j
        · dsimp [BraidClosure.mkR3]
          exact continuous_const.add ((p_edge (L_star[k]'hk') (hStar_edges k hk') 0).continuous.comp hCont_clamp01)
        · dsimp [BraidClosure.mkR3]
          exact continuous_const.add ((p_edge (L_star[k]'hk') (hStar_edges k hk') 1).continuous.comp hCont_clamp01)
        · dsimp [BraidClosure.mkR3]
          exact continuous_const.add ((p_edge (L_star[k]'hk') (hStar_edges k hk') 2).continuous.comp hCont_clamp01))

  have hPstar_0_eq : P_star 0 = x_lift v₀ := by
    dsimp only [P_star]
    rw [hPstar_0]
    simp only [fs_lift, List.getElem_map, List.getElem_range]
    dsimp only [f_lift]
    rw [dif_pos hM_star_pos]
    simp only [List.take_zero, List.map_nil, List.sum_nil, Pi.zero_apply, Int.cast_zero,
      zero_add, hClamp01_0]
    have hp0 : ∀ j : Fin 3,
        p_edge (L_star[0]'hM_star_pos) (hStar_edges 0 hM_star_pos) j 0 = x_lift v₀ j :=
      fun j => (hc1.liftPath_zero _ _ _).trans (by rw [hStar_first])
    rw [hp0 0, hp0 1, hp0 2]
    ext j; fin_cases j <;> rfl

  have hPstar_1_eq : P_star 1 = x_lift v₀ := by
    dsimp only [P_star]
    rw [hPstar_1]
    have hlast_lt : L_star.length - 1 < L_star.length := Nat.sub_lt hM_star_pos Nat.zero_lt_one
    simp only [fs_lift, List.getElem_map, List.getElem_range, hLen_lift]
    dsimp only [f_lift]
    rw [dif_pos hlast_lt, hClamp01_1,
      hp_edge_end _ (hStar_edges _ hlast_lt) 0,
      hp_edge_end _ (hStar_edges _ hlast_lt) 1,
      hp_edge_end _ (hStar_edges _ hlast_lt) 2]
    have hfull_sum : ∀ j : Fin 3,
        (((L_star.take (L_star.length - 1)).map δ_wind).sum j : ℝ) +
          (δ_wind (L_star[L_star.length - 1]'hlast_lt) j : ℝ) = 0 := by
      intro j
      have htake_all : L_star.take (L_star.length - 1) ++ [L_star[L_star.length - 1]'hlast_lt] =
          L_star := by
        have h1 := List.take_succ_eq_append_getElem hlast_lt
        rw [Nat.sub_add_cancel hM_star_pos, List.take_length] at h1
        exact h1.symm
      have hw0 : wind L_star j = 0 := congrFun hWind_star0 j
      dsimp only [wind] at hw0
      rw [← htake_all, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Pi.add_apply] at hw0
      have hw0_r : (((L_star.take (L_star.length - 1)).map δ_wind).sum j +
          δ_wind (L_star[L_star.length - 1]'hlast_lt) j : ℝ) = 0 := by
        exact_mod_cast hw0
      linarith
    ext j
    fin_cases j <;> dsimp [BraidClosure.mkR3] <;> rw [hStar_last] <;>
      linarith [hfull_sum 0, hfull_sum 1, hfull_sum 2]

  have hPstar_lifts : ∀ t ∈ Set.Icc (0 : ℝ) 1, torus3Proj (P_star t) = Ψ (γ_star t) := by
    intro t ht
    obtain ⟨k, hk, ht_lo, ht_hi⟩ := hIccCover L_star.length hM_star_pos t ht
    have hM_rpos : (0 : ℝ) < (L_star.length : ℝ) := Nat.cast_pos.mpr hM_star_pos
    have hM_rne : (L_star.length : ℝ) ≠ 0 := ne_of_gt hM_rpos
    set τ : ℝ := (L_star.length : ℝ) * t - (k : ℝ)
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := (div_le_iff₀ hM_rpos).mp ht_lo
      have h2 := (le_div_iff₀ hM_rpos).mp ht_hi
      exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    have ht_lift : ((k : ℝ) + τ) / (fs_lift.length : ℝ) = t := by
      rw [hLen_lift]; dsimp [τ]; field_simp [hM_rne]; ring
    have ht_surf : ((k : ℝ) + τ) / (fs_surf.length : ℝ) = t := by
      rw [hLen_surf]; dsimp [τ]; field_simp [hM_rne]; ring
    have hP_val : P_star t = f_lift k τ := by
      change fc1s1h1GlueChain (x_lift v₀) fs_lift t = _
      rw [← ht_lift, hGlueSub _ fs_lift hM_lift_pos hMatch_lift k (hLen_lift.symm ▸ hk) τ hτ]
      simp [fs_lift]
    have hγ_val : γ_star t = seg (L_star[k]'hk).1 (L_star[k]'hk).2 τ := by
      change fc1s1h1GlueChain (Pi.single v₀ 1) fs_surf t = _
      rw [← ht_surf, hGlueSub _ fs_surf hM_surf_pos hMatch_surf k (hLen_surf.symm ▸ hk) τ hτ]
      simp [fs_surf]
    rw [hP_val, hγ_val]
    dsimp only [f_lift]
    rw [dif_pos hk]
    apply hTorus3_ext
    have hl : ∀ j : Fin 3,
        q1 (p_edge (L_star[k]'hk) (hStar_edges k hk) j (clamp01 τ)) =
          projTorus j (Ψ (seg (L_star[k]'hk).1 (L_star[k]'hk).2 τ)) := by
      intro j
      have hlj : q1 (p_edge (L_star[k]'hk) (hStar_edges k hk) j (clamp01 τ)) =
          projTorus j (Ψ (seg (L_star[k]'hk).1 (L_star[k]'hk).2 (clamp01 τ).1)) :=
        congrFun (hc1.liftPath_lifts _ _ _) (clamp01 τ)
      rwa [hClamp01_Icc τ hτ] at hlj
    intro j
    fin_cases j
    · change q1 (((L_star.take k).map δ_wind).sum 0 : ℝ) +
          q1 (p_edge (L_star[k]'hk) (hStar_edges k hk) 0 (clamp01 τ)) =
        projTorus 0 (Ψ (seg (L_star[k]'hk).1 (L_star[k]'hk).2 τ))
      rw [hq1_int, zero_add, hl 0]
    · change q1 (((L_star.take k).map δ_wind).sum 1 : ℝ) +
          q1 (p_edge (L_star[k]'hk) (hStar_edges k hk) 1 (clamp01 τ)) =
        projTorus 1 (Ψ (seg (L_star[k]'hk).1 (L_star[k]'hk).2 τ))
      rw [hq1_int, zero_add, hl 1]
    · change q1 (((L_star.take k).map δ_wind).sum 2 : ℝ) +
          q1 (p_edge (L_star[k]'hk) (hStar_edges k hk) 2 (clamp01 τ)) =
        projTorus 2 (Ψ (seg (L_star[k]'hk).1 (L_star[k]'hk).2 τ))
      rw [hq1_int, zero_add, hl 2]

  have hCont_torus3Proj : Continuous torus3Proj := by
    have hCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    exact (hCont_q1.comp (hCoord 0)).prodMk
      ((hCont_q1.comp (hCoord 1)).prodMk (hCont_q1.comp (hCoord 2)))

  have hNull_tor : IsZHNullhomotopicLoopIn Set.univ (Ψ ∘ γ_star) := by
    refine ⟨fun st => torus3Proj ((1 - st.1) • P_star st.2 + st.1 • x_lift v₀),
      torus3Proj (x_lift v₀), trivial, ?_, fun _ _ _ _ => trivial, ?_, ?_⟩
    · refine hCont_torus3Proj.comp_continuousOn ?_
      exact (((continuous_const.sub continuous_fst).continuousOn.smul
        (hCont_Pstar.comp continuous_snd.continuousOn (fun st hst => hst.2))).add
        (continuous_fst.continuousOn.smul continuousOn_const))
    · intro s _
      dsimp only
      rw [hPstar_0_eq, hPstar_1_eq]
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [Function.comp_apply]
        rw [sub_zero, one_smul, zero_smul, add_zero]
        exact hPstar_lifts t ht
      · dsimp only
        rw [sub_self, zero_smul, one_smul, zero_add]

  obtain ⟨H_S, p_S, hp_S, hCont_HS, hMem_HS, hPer_HS, hEnds_HS⟩ :=
    hIncomp_Ψ γ_star hCont_γstar hγstar_closed hMaps_γstar hNull_tor

  
  have hEvalZ_diag : ∀ x : Fin nV, fc1s1h1EvalSkewInt α_Z x x = 0 := by
    intro x
    have hnot : (x, x) ∉ combUndirEdges nV tris_ori := fun h =>
      lt_irrefl x (Finset.mem_filter.mp h).2
    unfold fc1s1h1EvalSkewInt; simp [hnot]

  have hTriDiff : ∀ τ ∈ tris_ori, ∀ x ∈ dTriFinset τ, ∀ y ∈ dTriFinset τ, ∀ z ∈ dTriFinset τ,
      fc1s1h1EvalSkewInt α_Z x z - fc1s1h1EvalSkewInt α_Z y z = fc1s1h1EvalSkewInt α_Z x y := by
    rintro ⟨a, b, c⟩ hτ x hx y hy z hz
    have hcoc := hCoc_Z (a, b, c) hτ
    dsimp only at hcoc
    have hca : fc1s1h1EvalSkewInt α_Z a c = fc1s1h1EvalSkewInt α_Z a b + fc1s1h1EvalSkewInt α_Z b c := by
      have := hEvalZ_swap a c; omega
    have hba : fc1s1h1EvalSkewInt α_Z b a = - fc1s1h1EvalSkewInt α_Z a b := hEvalZ_swap a b
    have hcb : fc1s1h1EvalSkewInt α_Z c b = - fc1s1h1EvalSkewInt α_Z b c := hEvalZ_swap b c
    have hac_neg : fc1s1h1EvalSkewInt α_Z c a = - fc1s1h1EvalSkewInt α_Z a c := hEvalZ_swap a c
    have haa : fc1s1h1EvalSkewInt α_Z a a = 0 := hEvalZ_diag a
    have hbb : fc1s1h1EvalSkewInt α_Z b b = 0 := hEvalZ_diag b
    have hcc : fc1s1h1EvalSkewInt α_Z c c = 0 := hEvalZ_diag c
    let g_loc : Fin nV → ℤ := fun u => fc1s1h1EvalSkewInt α_Z a u
    have hg_pair : ∀ u ∈ dTriFinset (a, b, c), ∀ v ∈ dTriFinset (a, b, c),
        fc1s1h1EvalSkewInt α_Z u v = g_loc v - g_loc u := by
      intro u hu v hv
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
      dsimp only [g_loc]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        omega
    rw [hg_pair x hx z hz, hg_pair y hy z hz, hg_pair x hx y hy]
    omega

  let φ_vert (u₀ : Fin nV) (w : Fin nV → ℝ) : AddCircle (1 : ℝ) :=
    q1 (∑ u : Fin nV, w u * (fc1s1h1EvalSkewInt α_Z u₀ u : ℝ))

  have hCont_φvert : ∀ u₀ : Fin nV, Continuous (φ_vert u₀) := fun u₀ =>
    hCont_q1.comp (continuous_finset_sum _ fun u _ => (continuous_apply u).mul continuous_const)

  have hBaseIndep : ∀ τ ∈ tris_ori, ∀ u₀ ∈ dTriFinset τ, ∀ u₁ ∈ dTriFinset τ,
      ∀ w ∈ simplexCarrier nV (dTriFinset τ), φ_vert u₀ w = φ_vert u₁ w := by
    intro τ hτ u₀ hu₀ u₁ hu₁ w hw
    have hdiff_sum :
        (∑ u : Fin nV, w u * (fc1s1h1EvalSkewInt α_Z u₀ u : ℝ)) -
          (∑ u : Fin nV, w u * (fc1s1h1EvalSkewInt α_Z u₁ u : ℝ)) =
        (fc1s1h1EvalSkewInt α_Z u₀ u₁ : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ u : Fin nV,
          w u * (fc1s1h1EvalSkewInt α_Z u₀ u : ℝ) - w u * (fc1s1h1EvalSkewInt α_Z u₁ u : ℝ) =
            w u * (fc1s1h1EvalSkewInt α_Z u₀ u₁ : ℝ) := by
        intro u
        by_cases hu : u ∈ dTriFinset τ
        · rw [← mul_sub]
          have htd := hTriDiff τ hτ u₀ hu₀ u₁ hu₁ u hu
          have htd_r : (fc1s1h1EvalSkewInt α_Z u₀ u : ℝ) - (fc1s1h1EvalSkewInt α_Z u₁ u : ℝ) =
              (fc1s1h1EvalSkewInt α_Z u₀ u₁ : ℝ) := by exact_mod_cast htd
          rw [htd_r]
        · rw [hw.2.2 u hu]; ring
      simp only [hterm, ← Finset.sum_mul, hw.2.1, one_mul]
    apply sub_eq_zero.mp
    change QuotientAddGroup.mk _ - QuotientAddGroup.mk _ = 0
    rw [← QuotientAddGroup.mk_sub, hdiff_sum]
    exact hq1_int _

  let ψ_coc (w : Fin nV → ℝ) : AddCircle (1 : ℝ) :=
    if h : ∃ τ ∈ tris_ori, w ∈ simplexCarrier nV (dTriFinset τ) then
      φ_vert (Classical.choose h).1 w
    else 0

  have hEqOn_ψ : ∀ τ ∈ tris_ori,
      Set.EqOn ψ_coc (φ_vert τ.1) (simplexCarrier nV (dTriFinset τ)) := by
    intro τ hτ w hw
    have hex : ∃ τ' ∈ tris_ori, w ∈ simplexCarrier nV (dTriFinset τ') := ⟨τ, hτ, hw⟩
    dsimp only [ψ_coc]
    rw [dif_pos hex]
    set τ' := Classical.choose hex
    obtain ⟨hτ', hw'⟩ := Classical.choose_spec hex
    have hExNonzero : ∃ u_star : Fin nV, w u_star ≠ 0 := by
      by_contra hAll0
      push_neg at hAll0
      have hsum0 : (∑ u : Fin nV, w u) = 0 := Finset.sum_eq_zero (fun u _ => hAll0 u)
      linarith [hw.2.1]
    obtain ⟨u_star, hu_nz⟩ := hExNonzero
    have hu_in1 : u_star ∈ dTriFinset τ' := by
      by_contra hnin; exact hu_nz (hw'.2.2 u_star hnin)
    have hu_in2 : u_star ∈ dTriFinset τ := by
      by_contra hnin; exact hu_nz (hw.2.2 u_star hnin)
    have h1 := hBaseIndep τ' hτ' τ'.1 (by simp [dTriFinset]) u_star hu_in1 w hw'
    have h2 := hBaseIndep τ hτ u_star hu_in2 τ.1 (by simp [dTriFinset]) w hw
    exact h1.trans h2

  have hClosedSimp : ∀ s : Finset (Fin nV), IsClosed (simplexCarrier nV s) := by
    intro s
    have hEq : simplexCarrier nV s =
        (⋂ i : Fin nV, {w : Fin nV → ℝ | 0 ≤ w i}) ∩
        {w : Fin nV → ℝ | (∑ i : Fin nV, w i) = 1} ∩
        (⋂ i : Fin nV, {w : Fin nV → ℝ | i ∉ s → w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      tauto
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases his : i ∈ s
    · have hSet : {w : Fin nV → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [his]
      rw [hSet]; exact isClosed_univ
    · have hSet : {w : Fin nV → ℝ | i ∉ s → w i = 0} = {w : Fin nV → ℝ | w i = 0} := by
        ext w; simp [his]
      rw [hSet]; exact isClosed_eq (continuous_apply i) continuous_const

  have hCont_ψ : ContinuousOn ψ_coc S_std := by
    have hInd : ∀ ts : List (CombTri nV), (∀ τ ∈ ts, τ ∈ tris_ori) →
        IsClosed (surf2Carrier nV (ts.map dTriFinset)) ∧
        ContinuousOn ψ_coc (surf2Carrier nV (ts.map dTriFinset)) := by
      intro ts; induction ts with
      | nil =>
        intro _
        have hEmpty : surf2Carrier nV ([] : List (Finset (Fin nV))) = ∅ := by
          ext w; simp [surf2Carrier]
        simp only [List.map_nil, hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons τ rest ih =>
        intro hSub
        obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun σ hσ => hSub σ (List.mem_cons_of_mem τ hσ))
        have hUnion : surf2Carrier nV ((τ :: rest).map dTriFinset) =
            simplexCarrier nV (dTriFinset τ) ∪ surf2Carrier nV (rest.map dTriFinset) := by
          ext w; simp [surf2Carrier, List.mem_cons, or_and_right, exists_or]
        rw [hUnion]
        have hCl_τ : IsClosed (simplexCarrier nV (dTriFinset τ)) := hClosedSimp _
        have hCont_τ : ContinuousOn ψ_coc (simplexCarrier nV (dTriFinset τ)) :=
          (hCont_φvert τ.1).continuousOn.congr (hEqOn_ψ τ (hSub τ List.mem_cons_self))
        exact ⟨hCl_τ.union hCl_rest, hCont_τ.union_of_isClosed hCont_rest hCl_τ hCl_rest⟩
    exact (hInd tris_ori (fun _ h => h)).2

  
  let f_coc (k : ℕ) (t : ℝ) : ℝ :=
    if hk : k < L_star.length then
      let sh_α : ℤ := ((L_star.take k).map (fun d => fc1s1h1EvalSkewInt α_Z d.1 d.2)).sum
      let e := L_star[k]'hk
      (sh_α : ℝ) + t * (fc1s1h1EvalSkewInt α_Z e.1 e.2 : ℝ)
    else 0

  let fs_coc : List (ℝ → ℝ) := (List.range L_star.length).map f_coc
  have hLen_coc : fs_coc.length = L_star.length := by simp [fs_coc]
  have hM_coc_pos : 0 < fs_coc.length := hLen_coc.symm ▸ hM_star_pos

  have hMatch_coc : ∀ (k : ℕ) (hk1 : k + 1 < fs_coc.length),
      (fs_coc[k]'(Nat.lt_of_succ_lt hk1)) 1 = (fs_coc[k + 1]'hk1) 0 := by
    intro k hk1
    have hk1' : k + 1 < L_star.length := hLen_coc ▸ hk1
    have hk' : k < L_star.length := Nat.lt_of_succ_lt hk1'
    simp only [fs_coc, List.getElem_map, List.getElem_range]
    dsimp only [f_coc]
    rw [dif_pos hk', dif_pos hk1', List.take_succ_eq_append_getElem hk']
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Int.cast_add]
    ring

  let Θ_til : ℝ → ℝ := fc1s1h1GlueChain 0 fs_coc
  obtain ⟨hCont_Θ, hΘ_0, hΘ_1⟩ :=
    hGlueCont 0 fs_coc hM_coc_pos hMatch_coc
      (fun k hk => by
        have hk' : k < L_star.length := hLen_coc ▸ hk
        dsimp only [fs_coc]
        rw [List.getElem_map, List.getElem_range]
        have hEq : f_coc k = fun t =>
            let sh_α : ℤ := ((L_star.take k).map (fun d => fc1s1h1EvalSkewInt α_Z d.1 d.2)).sum
            let e := L_star[k]'hk'
            (sh_α : ℝ) + t * (fc1s1h1EvalSkewInt α_Z e.1 e.2 : ℝ) := by
          funext t; dsimp only [f_coc]; rw [dif_pos hk']
        rw [hEq]
        exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)

  have hΘ_0_eq : Θ_til 0 = 0 := by
    dsimp only [Θ_til]
    rw [hΘ_0]
    simp only [fs_coc, List.getElem_map, List.getElem_range]
    dsimp only [f_coc]
    rw [dif_pos hM_star_pos]
    simp

  have hΘ_1_eq : Θ_til 1 = (walkHolZ L_star : ℝ) := by
    dsimp only [Θ_til]
    rw [hΘ_1]
    have hlast_lt : L_star.length - 1 < L_star.length := Nat.sub_lt hM_star_pos Nat.zero_lt_one
    simp only [fs_coc, List.getElem_map, List.getElem_range, hLen_coc]
    dsimp only [f_coc]
    rw [dif_pos hlast_lt]
    have htake_all : L_star.take (L_star.length - 1) ++ [L_star[L_star.length - 1]'hlast_lt] =
        L_star := by
      have h1 := List.take_succ_eq_append_getElem hlast_lt
      rw [Nat.sub_add_cancel hM_star_pos, List.take_length] at h1
      exact h1.symm
    dsimp only [walkHolZ]
    conv_rhs => rw [← htake_all]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Int.cast_add, one_mul]

  have hΘ_lifts : ∀ t ∈ Set.Icc (0 : ℝ) 1, q1 (Θ_til t) = ψ_coc (γ_star t) := by
    intro t ht
    obtain ⟨k, hk, ht_lo, ht_hi⟩ := hIccCover L_star.length hM_star_pos t ht
    have hM_rpos : (0 : ℝ) < (L_star.length : ℝ) := Nat.cast_pos.mpr hM_star_pos
    have hM_rne : (L_star.length : ℝ) ≠ 0 := ne_of_gt hM_rpos
    set τ : ℝ := (L_star.length : ℝ) * t - (k : ℝ)
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 := (div_le_iff₀ hM_rpos).mp ht_lo
      have h2 := (le_div_iff₀ hM_rpos).mp ht_hi
      exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    have ht_coc : ((k : ℝ) + τ) / (fs_coc.length : ℝ) = t := by
      rw [hLen_coc]; dsimp [τ]; field_simp [hM_rne]; ring
    have ht_surf : ((k : ℝ) + τ) / (fs_surf.length : ℝ) = t := by
      rw [hLen_surf]; dsimp [τ]; field_simp [hM_rne]; ring
    have hΘ_val : Θ_til t = f_coc k τ := by
      change fc1s1h1GlueChain 0 fs_coc t = _
      rw [← ht_coc, hGlueSub _ fs_coc hM_coc_pos hMatch_coc k (hLen_coc.symm ▸ hk) τ hτ]
      simp [fs_coc]
    have hγ_val : γ_star t = seg (L_star[k]'hk).1 (L_star[k]'hk).2 τ := by
      change fc1s1h1GlueChain (Pi.single v₀ 1) fs_surf t = _
      rw [← ht_surf, hGlueSub _ fs_surf hM_surf_pos hMatch_surf k (hLen_surf.symm ▸ hk) τ hτ]
      simp [fs_surf]
    rw [hΘ_val, hγ_val]
    dsimp only [f_coc]
    rw [dif_pos hk]
    let ek := L_star[k]'hk
    obtain ⟨hne_ek, τ_k, hτ_k, hek1, hek2⟩ := hDirEdgeProps ek (hStar_edges k hk)
    have hseg_in : seg ek.1 ek.2 τ ∈ simplexCarrier nV (dTriFinset τ_k) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        change 0 ≤ (1 - τ) * (Pi.single ek.1 (1 : ℝ) : Fin nV → ℝ) i +
          τ * (Pi.single ek.2 (1 : ℝ) : Fin nV → ℝ) i
        have hp1 : 0 ≤ (Pi.single ek.1 (1 : ℝ) : Fin nV → ℝ) i := by
          rw [Pi.single_apply]; split_ifs <;> norm_num
        have hp2 : 0 ≤ (Pi.single ek.2 (1 : ℝ) : Fin nV → ℝ) i := by
          rw [Pi.single_apply]; split_ifs <;> norm_num
        nlinarith [hτ.1, hτ.2]
      · change (∑ i : Fin nV, ((1 - τ) * (Pi.single ek.1 (1 : ℝ) : Fin nV → ℝ) i +
          τ * (Pi.single ek.2 (1 : ℝ) : Fin nV → ℝ) i)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : (∑ i : Fin nV, (Pi.single ek.1 (1 : ℝ) : Fin nV → ℝ) i) = 1 := by
          simp [Pi.single_apply]
        have hs2 : (∑ i : Fin nV, (Pi.single ek.2 (1 : ℝ) : Fin nV → ℝ) i) = 1 := by
          simp [Pi.single_apply]
        rw [hs1, hs2]; ring
      · intro i hi
        have hi1 : i ≠ ek.1 := fun h => hi (h ▸ hek1)
        have hi2 : i ≠ ek.2 := fun h => hi (h ▸ hek2)
        change (1 - τ) * (Pi.single ek.1 (1 : ℝ) : Fin nV → ℝ) i +
          τ * (Pi.single ek.2 (1 : ℝ) : Fin nV → ℝ) i = 0
        rw [Pi.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hi1),
          Pi.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hi2)]
        ring
    rw [hEqOn_ψ τ_k hτ_k hseg_in,
      hBaseIndep τ_k hτ_k τ_k.1 (by simp [dTriFinset]) ek.1 hek1 _ hseg_in]
    dsimp only [φ_vert]
    have hsum_eval :
        (∑ u : Fin nV, seg ek.1 ek.2 τ u * (fc1s1h1EvalSkewInt α_Z ek.1 u : ℝ)) =
          τ * (fc1s1h1EvalSkewInt α_Z ek.1 ek.2 : ℝ) := by
      have hterm : ∀ u : Fin nV,
          seg ek.1 ek.2 τ u * (fc1s1h1EvalSkewInt α_Z ek.1 u : ℝ) =
            if u = ek.2 then τ * (fc1s1h1EvalSkewInt α_Z ek.1 ek.2 : ℝ) else 0 := by
        intro u
        change ((1 - τ) * (Pi.single ek.1 (1 : ℝ) : Fin nV → ℝ) u +
            τ * (Pi.single ek.2 (1 : ℝ) : Fin nV → ℝ) u) *
          (fc1s1h1EvalSkewInt α_Z ek.1 u : ℝ) = _
        by_cases hu2 : u = ek.2
        · subst hu2
          simp only [Pi.single_apply, hne_ek.symm, ↓reduceIte]
          ring
        · by_cases hu1 : u = ek.1
          · subst hu1
            simp only [Pi.single_apply, hu2, ↓reduceIte, hEvalZ_diag, Int.cast_zero, mul_zero]
          · simp only [Pi.single_apply, hu2, hu1, ↓reduceIte]
            ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eval]
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.mk_add]
    change q1 (((L_star.take k).map (fun d => fc1s1h1EvalSkewInt α_Z d.1 d.2)).sum : ℝ) +
        q1 (τ * (fc1s1h1EvalSkewInt α_Z ek.1 ek.2 : ℝ)) =
      q1 (τ * (fc1s1h1EvalSkewInt α_Z ek.1 ek.2 : ℝ))
    rw [hq1_int, zero_add]

  
  let G_hom : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun st => ψ_coc (H_S (st.1.1, st.2.1)),
     hCont_ψ.comp_continuous
       (hCont_HS.comp_continuous
         ((continuous_subtype_val.comp continuous_fst).prodMk
           (continuous_subtype_val.comp continuous_snd))
         (fun st => ⟨st.1.2, st.2.2⟩))
       (fun st => hMem_HS st.1.1 st.1.2 st.2.1 st.2.2)⟩

  let f0_hom : C(↑unitInterval, ℝ) :=
    ⟨fun t => Θ_til t.1, hCont_Θ.comp_continuous continuous_subtype_val (fun t => t.2)⟩

  have hG0 : ∀ t : ↑unitInterval, G_hom (0, t) = q1 (f0_hom t) := by
    intro t
    change ψ_coc (H_S (0, t.1)) = q1 (Θ_til t.1)
    rw [(hEnds_HS t.1 t.2).1, hΘ_lifts t.1 t.2]

  let H_lift : C(↑unitInterval × ↑unitInterval, ℝ) := hc1.liftHomotopy G_hom f0_hom hG0
  have hHlift_lifts : ∀ st : ↑unitInterval × ↑unitInterval, q1 (H_lift st) = G_hom st :=
    fun st => congrFun (hc1.liftHomotopy_lifts G_hom f0_hom hG0) st

  
  let γ_s1 : ↑unitInterval → ℝ := fun s => H_lift (s, 1)
  let γ_s2 : ↑unitInterval → ℝ := fun s => H_lift (s, 0) + (walkHolZ L_star : ℝ)
  have hCont_γs1 : Continuous γ_s1 := H_lift.continuous.comp (continuous_id.prodMk continuous_const)
  have hCont_γs2 : Continuous γ_s2 :=
    (H_lift.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const
  have hComp_s : q1 ∘ γ_s1 = q1 ∘ γ_s2 := by
    funext s
    dsimp only [Function.comp_apply, γ_s1, γ_s2]
    have hadd_int : q1 (H_lift (s, 0) + (walkHolZ L_star : ℝ)) = q1 (H_lift (s, 0)) := by
      change QuotientAddGroup.mk _ = _
      rw [QuotientAddGroup.mk_add,
        show QuotientAddGroup.mk (walkHolZ L_star : ℝ) = q1 (walkHolZ L_star : ℝ) from rfl,
        hq1_int, add_zero]
    rw [hadd_int, hHlift_lifts (s, 1), hHlift_lifts (s, 0)]
    change ψ_coc (H_S (s.1, 1)) = ψ_coc (H_S (s.1, 0))
    rw [hPer_HS s.1 s.2]
  have h0_s : γ_s1 0 = γ_s2 0 := by
    dsimp only [γ_s1, γ_s2]
    rw [hc1.liftHomotopy_zero G_hom f0_hom hG0 1,
        hc1.liftHomotopy_zero G_hom f0_hom hG0 0]
    change Θ_til 1 = Θ_til 0 + (walkHolZ L_star : ℝ)
    rw [hΘ_1_eq, hΘ_0_eq, zero_add]
  have h1_s : H_lift (1, 1) = H_lift (1, 0) + (walkHolZ L_star : ℝ) :=
    congrFun (hc1.eq_of_comp_eq hCont_γs1 hCont_γs2 hComp_s 0 h0_s) 1

  
  let η_t1 : ↑unitInterval → ℝ := fun t => H_lift (1, t)
  let η_t2 : ↑unitInterval → ℝ := fun _ => H_lift (1, 0)
  have hCont_η1 : Continuous η_t1 := H_lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hComp_t : q1 ∘ η_t1 = q1 ∘ η_t2 := by
    funext t
    dsimp only [Function.comp_apply, η_t1, η_t2]
    rw [hHlift_lifts (1, t), hHlift_lifts (1, 0)]
    change ψ_coc (H_S (1, t.1)) = ψ_coc (H_S (1, 0))
    rw [(hEnds_HS t.1 t.2).2, (hEnds_HS 0 ⟨le_rfl, zero_le_one⟩).2]
  have h1_t : H_lift (1, 1) = H_lift (1, 0) :=
    congrFun (hc1.eq_of_comp_eq hCont_η1 continuous_const hComp_t 0 rfl) 1

  have hHol_r0 : (walkHolZ L_star : ℝ) = 0 := by linarith
  exact hHol_star_ne0 (Int.cast_eq_zero.mp hHol_r0)


theorem fc1s1_ori_sphere_pbtc_and_r3_lift : ∀ (nV : ℕ) (tris_ori : List (CombTri nV)),
      IsClosedOriSurf2 nV tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      (nV : ℤ) - ((combUndirEdges nV tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 2 →
      let S : PBTCCombSurf2 := { n := nV, tris := tris_ori }
      ∀ (F_surf : (Fin nV → ℝ) → Torus3),
        ContinuousOn F_surf S.carrier →
        ∃ (ψ_lift : (Fin nV → ℝ) → R3),
          ContinuousOn ψ_lift S.carrier ∧
          ∀ u ∈ S.carrier, torus3Proj (ψ_lift u) = F_surf u :=
by
  classical
  intro nV tris_ori hOri hNodupFin hChi2 S F_surf hCont_F
  rcases hOri with ⟨hnV, hNe, hNodup, hDist, hDirNodup, hDirSym, hLink, hConn⟩

  have hConvSimp : ∀ s : Finset (Fin nV), Convex ℝ (zhSimplexCarrier nV s) := by
    intro s x hx y hy a b ha hb hab
    rcases hx with ⟨hx_nn, hx_sum, hx_supp⟩
    rcases hy with ⟨hy_nn, hy_sum, hy_supp⟩
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · change 0 ≤ a * x i + b * y i
      exact add_nonneg (mul_nonneg ha (hx_nn i)) (mul_nonneg hb (hy_nn i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx_sum, hy_sum, mul_one, mul_one, hab]
    · change a * x i + b * y i = 0
      rw [hx_supp i hi, hy_supp i hi]
      ring

  have hSingleSimp : ∀ {s : Finset (Fin nV)} {u : Fin nV},
      u ∈ s → (Pi.single u (1 : ℝ) : Fin nV → ℝ) ∈ zhSimplexCarrier nV s := by
    intro s u hu
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = u <;> simp [h]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro j _ hju; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hju (1 : ℝ)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ u))
    · have hne : i ≠ u := fun h => hi (h ▸ hu)
      exact Pi.single_eq_of_ne (M := fun _ => ℝ) hne (1 : ℝ)

  have hTriCard3 : ∀ f ∈ S.tris, (pbtcTriFinset f).card = 3 := by
    intro f hf
    rcases hDist f hf with ⟨h12, h23, h31⟩
    exact Finset.card_eq_three.mpr ⟨f.1, f.2.1, f.2.2, h12, h31.symm, h23, rfl⟩

  have hVertInTri : ∀ v : Fin nV, ∃ f ∈ tris_ori, v ∈ pbtcTriFinset f := by
    intro v
    obtain ⟨us, _, _, hus_len, hPerm⟩ := hLink v
    have hLen_eq : (combLinkArrows tris_ori v).length = us.length := by
      simpa using hPerm.length_eq
    have hPos_len : 0 < (combLinkArrows tris_ori v).length := by omega
    have hMem0 : (combLinkArrows tris_ori v)[0]'hPos_len ∈ combLinkArrows tris_ori v :=
      List.getElem_mem hPos_len
    obtain ⟨f, hf_mem, hf_opt⟩ := List.mem_filterMap.mp hMem0
    refine ⟨f, hf_mem, ?_⟩
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hf_opt with h1 h2 h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

  let triDirs : CombTri nV → List (Fin nV × Fin nV) :=
    fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
  have hHasDir_iff : ∀ (f : CombTri nV) (a b : Fin nV),
      pbtcTriHasDirEdge f a b = true ↔ (a, b) ∈ triDirs f := by
    intro f a b
    simp [pbtcTriHasDirEdge, triDirs, Prod.ext_iff]

  have hDirUniqueAux : ∀ (L : List (CombTri nV)),
      L.Nodup → (L.flatMap triDirs).Nodup →
      ∀ f₁ ∈ L, ∀ f₂ ∈ L, f₁ ≠ f₂ → ∀ a b : Fin nV,
        (a, b) ∈ triDirs f₁ → (a, b) ∈ triDirs f₂ → False := by
    intro L
    induction L with
    | nil =>
      intro _ _ f₁ hf₁; cases hf₁
    | cons g gs ih =>
      intro hLNodup hFlatNodup f₁ hf₁ f₂ hf₂ hne a b hab₁ hab₂
      rcases List.nodup_cons.mp hLNodup with ⟨_, hgs_nodup⟩
      change (triDirs g ++ gs.flatMap triDirs).Nodup at hFlatNodup
      rcases List.nodup_append.mp hFlatNodup with ⟨_, hgs_flat_nodup, hDisj⟩
      rcases List.mem_cons.mp hf₁ with rfl | hf₁_gs <;>
        rcases List.mem_cons.mp hf₂ with rfl | hf₂_gs
      · exact hne rfl
      · exact hDisj _ hab₁ _ (List.mem_flatMap.mpr ⟨f₂, hf₂_gs, hab₂⟩) rfl
      · exact hDisj _ hab₂ _ (List.mem_flatMap.mpr ⟨f₁, hf₁_gs, hab₁⟩) rfl
      · exact ih hgs_nodup hgs_flat_nodup f₁ hf₁_gs f₂ hf₂_gs hne a b hab₁ hab₂

  have hDirUnique : ∀ f₁ ∈ tris_ori, ∀ f₂ ∈ tris_ori, f₁ ≠ f₂ → ∀ a b : Fin nV,
      ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true) := by
    intro f₁ hf₁ f₂ hf₂ hne a b ⟨h1, h2⟩
    exact hDirUniqueAux tris_ori hNodup hDirNodup f₁ hf₁ f₂ hf₂ hne a b
      ((hHasDir_iff f₁ a b).mp h1) ((hHasDir_iff f₂ a b).mp h2)

  have hSubIffDir : ∀ f ∈ tris_ori, ∀ x y : Fin nV, x ≠ y →
      (({x, y} : Finset (Fin nV)) ⊆ pbtcTriFinset f ↔
        (pbtcTriHasDirEdge f x y = true ∨ pbtcTriHasDirEdge f y x = true)) := by
    intro f _ x y hxy
    constructor
    · intro hsub
      have hx : x ∈ pbtcTriFinset f := hsub (by simp)
      have hy : y ∈ pbtcTriFinset f := hsub (by simp)
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; simp [pbtcTriHasDirEdge]
      · right; simp [pbtcTriHasDirEdge]
      · right; simp [pbtcTriHasDirEdge]
      · exact absurd rfl hxy
      · left; simp [pbtcTriHasDirEdge]
      · left; simp [pbtcTriHasDirEdge]
      · right; simp [pbtcTriHasDirEdge]
      · exact absurd rfl hxy
    · intro hdir z hz
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hdir with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        rcases hz with rfl | rfl <;> simp

  have hNotBothDir : ∀ f ∈ tris_ori, ∀ x y : Fin nV,
      ¬ (pbtcTriHasDirEdge f x y = true ∧ pbtcTriHasDirEdge f y x = true) := by
    intro f hf x y ⟨h1, h2⟩
    rcases hDist f hf with ⟨h12, h23, h31⟩
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact h12 hA.symm
    · exact h31 hB.symm
    · exact h23 hA
    · exact h31 hA
    · exact h23 hA.symm
    · exact h12 hB.symm
    · exact h23 hB.symm
    · exact h12 hA
    · exact h31 hA.symm

  have hMemCombDir_iff : ∀ a b : Fin nV,
      (a, b) ∈ combDirEdges tris_ori ↔ ∃ f ∈ tris_ori, pbtcTriHasDirEdge f a b = true := by
    intro a b
    unfold combDirEdges
    rw [List.mem_flatMap]
    exact exists_congr (fun f => and_congr_right (fun _ => (hHasDir_iff f a b).symm))

  have hMultDir : ∀ (a b : Fin nV), a ≠ b → ∀ f₀ ∈ tris_ori,
      pbtcTriHasDirEdge f₀ a b = true →
      (tris_ori.filter (fun f => decide (({a, b} : Finset (Fin nV)) ⊆ pbtcTriFinset f))).length = 2 := by
    intro a b hab f₀ hf₀ hf₀_dir
    have hab_mem : (a, b) ∈ combDirEdges tris_ori := (hMemCombDir_iff a b).mpr ⟨f₀, hf₀, hf₀_dir⟩
    have hba_mem : (b, a) ∈ combDirEdges tris_ori := hDirSym (a, b) hab_mem
    obtain ⟨f₁, hf₁, hf₁_dir⟩ := (hMemCombDir_iff b a).mp hba_mem
    have hf₀₁_ne : f₀ ≠ f₁ := by
      intro hEq
      subst hEq
      exact hNotBothDir f₀ hf₀ a b ⟨hf₀_dir, hf₁_dir⟩
    let L_ab := tris_ori.filter (fun f => decide (({a, b} : Finset (Fin nV)) ⊆ pbtcTriFinset f))
    have hLab_nodup : L_ab.Nodup := hNodup.filter _
    have hLab_toFinset : L_ab.toFinset = ({f₀, f₁} : Finset (CombTri nV)) := by
      ext f
      simp only [L_ab, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hsub⟩
        rcases (hSubIffDir f hf a b hab).mp hsub with h_ab | h_ba
        · by_contra hne
          rw [not_or] at hne
          exact hDirUnique f hf f₀ hf₀ hne.1 a b ⟨h_ab, hf₀_dir⟩
        · by_contra hne
          rw [not_or] at hne
          exact hDirUnique f hf f₁ hf₁ hne.2 b a ⟨h_ba, hf₁_dir⟩
      · rintro (hf_eq | hf_eq)
        · rw [hf_eq]
          exact ⟨hf₀, (hSubIffDir f₀ hf₀ a b hab).mpr (Or.inl hf₀_dir)⟩
        · rw [hf_eq]
          exact ⟨hf₁, (hSubIffDir f₁ hf₁ a b hab).mpr (Or.inr hf₁_dir)⟩
    calc L_ab.length = L_ab.toFinset.card := (List.toFinset_card_of_nodup hLab_nodup).symm
      _ = ({f₀, f₁} : Finset (CombTri nV)).card := by rw [hLab_toFinset]
      _ = 2 := Finset.card_pair hf₀₁_ne

  have hEdgeMult2 : ∀ e ∈ S.edgeSet,
      (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length = 2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he_pow, he_pos⟩
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp he_card
    let f₀ := (S.tris.filter (fun f => decide (({u, w} : Finset (Fin nV)) ⊆ pbtcTriFinset f)))[0]'he_pos
    have hf₀_filt : f₀ ∈ S.tris.filter (fun f => decide (({u, w} : Finset (Fin nV)) ⊆ pbtcTriFinset f)) :=
      List.getElem_mem he_pos
    rcases List.mem_filter.mp hf₀_filt with ⟨hf₀, hf₀_sub_dec⟩
    have hf₀_sub : ({u, w} : Finset (Fin nV)) ⊆ pbtcTriFinset f₀ := of_decide_eq_true hf₀_sub_dec
    rcases (hSubIffDir f₀ hf₀ u w huw).mp hf₀_sub with h_uw | h_wu
    · exact hMultDir u w huw f₀ hf₀ h_uw
    · rw [Finset.pair_comm u w]
      exact hMultDir w u huw.symm f₀ hf₀ h_wu

  have hEdgeCardEq : (combUndirEdges nV tris_ori).card = S.edgeSet.card := by
    refine Finset.card_bij (fun (p : Fin nV × Fin nV) _ => ({p.1, p.2} : Finset (Fin nV)))
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hEq => ?_) (fun e he => ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hp_dir, hp_lt⟩
      have hp_mem : (p.1, p.2) ∈ combDirEdges tris_ori := List.mem_toFinset.mp hp_dir
      have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
      obtain ⟨f, hf, hf_dir⟩ := (hMemCombDir_iff p.1 p.2).mp hp_mem
      have hf_sub : ({p.1, p.2} : Finset (Fin nV)) ⊆ pbtcTriFinset f :=
        (hSubIffDir f hf p.1 p.2 hp_ne).mpr (Or.inl hf_dir)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp_ne⟩, ?_⟩
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub⟩)
    · have hp₁_lt : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hp₂_lt : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin nV)) := hEq ▸ (by simp)
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin nV)) := hEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exfalso; rw [h1a, h2a] at hp₁_lt; exact lt_irrefl _ hp₁_lt
      · exact Prod.ext h1a h2b
      · exfalso; rw [h1b, h2a] at hp₁_lt; exact lt_asymm hp₁_lt hp₂_lt
      · exfalso; rw [h1b, h2b] at hp₁_lt; exact lt_irrefl _ hp₁_lt
    · rcases Finset.mem_filter.mp he with ⟨he_pow, he_pos⟩
      have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp he_card
      let f₀ := (S.tris.filter (fun f => decide (({u, w} : Finset (Fin nV)) ⊆ pbtcTriFinset f)))[0]'he_pos
      have hf₀_filt : f₀ ∈ S.tris.filter (fun f => decide (({u, w} : Finset (Fin nV)) ⊆ pbtcTriFinset f)) :=
        List.getElem_mem he_pos
      rcases List.mem_filter.mp hf₀_filt with ⟨hf₀, hf₀_sub_dec⟩
      have hf₀_sub : ({u, w} : Finset (Fin nV)) ⊆ pbtcTriFinset f₀ := of_decide_eq_true hf₀_sub_dec
      have hBothDir : (u, w) ∈ combDirEdges tris_ori ∧ (w, u) ∈ combDirEdges tris_ori := by
        rcases (hSubIffDir f₀ hf₀ u w huw).mp hf₀_sub with h_uw | h_wu
        · have h1 := (hMemCombDir_iff u w).mpr ⟨f₀, hf₀, h_uw⟩
          exact ⟨h1, hDirSym (u, w) h1⟩
        · have h2 := (hMemCombDir_iff w u).mpr ⟨f₀, hf₀, h_wu⟩
          exact ⟨hDirSym (w, u) h2, h2⟩
      rcases lt_trichotomy u w with hlt | rfl | hgt
      · exact ⟨(u, w), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hBothDir.1, hlt⟩, rfl⟩
      · exact absurd rfl huw
      · exact ⟨(w, u), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hBothDir.2, hgt⟩,
          Finset.pair_comm w u⟩

  have hLinkPre : ∀ v : Fin nV,
      IsPreconnected {w : Fin nV → ℝ |
        ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier nV (pbtcTriFinset f \ {v})} := by
    intro v
    obtain ⟨us, _, _, hus_len, hPerm⟩ := hLink v
    let m : ℕ := us.length
    have hm_pos : 0 < m := by omega
    let stepOpt : CombTri nV → Option (Fin nV × Fin nV) := fun t =>
      if v = t.1 then some (t.2.1, t.2.2)
      else if v = t.2.1 then some (t.2.2, t.1)
      else if v = t.2.2 then some (t.1, t.2.1)
      else none
    have hTriLink_iff : ∀ f ∈ tris_ori, ∀ s : Finset (Fin nV),
        (v ∈ pbtcTriFinset f ∧ s = pbtcTriFinset f \ {v}) ↔
          ∃ p : Fin nV × Fin nV, stepOpt f = some p ∧ s = {p.1, p.2} := by
      intro f hf s
      rcases hDist f hf with ⟨h12, h23, h31⟩
      constructor
      · rintro ⟨hv_mem, rfl⟩
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        dsimp only [stepOpt]
        by_cases hv1 : v = f.1
        · refine ⟨(f.2.1, f.2.2), by simp [hv1], ?_⟩
          subst hv1
          ext x
          simp only [pbtcTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), h31⟩
        · by_cases hv2 : v = f.2.1
          · refine ⟨(f.2.2, f.1), by simp only [hv2, h12.symm, ↓reduceIte], ?_⟩
            subst hv2
            ext x
            simp only [pbtcTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inr rfl
              · exact absurd rfl hne
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
              · exact ⟨Or.inl rfl, h12⟩
          · have hv3 : v = f.2.2 := by
              rcases hv_mem with h | h | h
              · exact absurd h hv1
              · exact absurd h hv2
              · exact h
            refine ⟨(f.1, f.2.1), by simp only [hv3, h31, h23.symm, ↓reduceIte], ?_⟩
            subst hv3
            ext x
            simp only [pbtcTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hne
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h31.symm⟩
              · exact ⟨Or.inr (Or.inl rfl), h23⟩
      · rintro ⟨p, hstep, rfl⟩
        dsimp only [stepOpt] at hstep
        split_ifs at hstep with hv1 hv2 hv3
        · injection hstep with hp; rw [← hp]; subst hv1
          refine ⟨by simp [pbtcTriFinset], ?_⟩
          ext x
          simp only [pbtcTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), h31⟩
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
        · injection hstep with hp; rw [← hp]; subst hv2
          refine ⟨by simp [pbtcTriFinset], ?_⟩
          ext x
          simp only [pbtcTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
            · exact ⟨Or.inl rfl, h12⟩
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inr rfl
            · exact absurd rfl hne
            · exact Or.inl rfl
        · injection hstep with hp; rw [← hp]; subst hv3
          refine ⟨by simp [pbtcTriFinset], ?_⟩
          ext x
          simp only [pbtcTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h31.symm⟩
            · exact ⟨Or.inr (Or.inl rfl), h23⟩
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hne
    let seg : ℕ → Set (Fin nV → ℝ) := fun k =>
      zhSimplexCarrier nV
        {us[k % m]'(Nat.mod_lt _ hm_pos), us[(k + 1) % m]'(Nat.mod_lt _ hm_pos)}
    let C_chain : ℕ → Set (Fin nV → ℝ) := fun d => {w | ∃ k ≤ d, w ∈ seg k}
    have hChainPre : ∀ d : ℕ, IsPreconnected (C_chain d) := by
      intro d
      induction d with
      | zero =>
        have hEq0 : C_chain 0 = seg 0 := by ext w; simp [C_chain]
        rw [hEq0]
        exact (hConvSimp _).isPreconnected
      | succ d ih =>
        have hEqSucc : C_chain (d + 1) = C_chain d ∪ seg (d + 1) := by
          ext w
          simp only [C_chain, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨k, hk, hw⟩
            rcases Nat.of_le_succ hk with hle | rfl
            · exact Or.inl ⟨k, hle, hw⟩
            · exact Or.inr hw
          · rintro (⟨k, hk, hw⟩ | hw)
            · exact ⟨k, Nat.le_succ_of_le hk, hw⟩
            · exact ⟨d + 1, le_rfl, hw⟩
        rw [hEqSucc]
        let u_mid : Fin nV := us[(d + 1) % m]'(Nat.mod_lt _ hm_pos)
        refine ih.union (Pi.single u_mid 1) ?_ ?_ (hConvSimp _).isPreconnected
        · exact ⟨d, le_rfl, hSingleSimp (by simp [u_mid])⟩
        · exact hSingleSimp (by simp [u_mid])
    have hLk_eq : {w : Fin nV → ℝ |
        ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier nV (pbtcTriFinset f \ {v})} =
        C_chain (m - 1) := by
      ext w
      simp only [Set.mem_ofPred_eq, C_chain]
      constructor
      · rintro ⟨f, hf, hv_f, hw⟩
        obtain ⟨p, hstep, hs_eq⟩ := (hTriLink_iff f hf (pbtcTriFinset f \ {v})).mp ⟨hv_f, rfl⟩
        have hp_mem : p ∈ combLinkArrows tris_ori v := List.mem_filterMap.mpr ⟨f, hf, hstep⟩
        have hp_cyc := hPerm.mem_iff.mp hp_mem
        rcases List.mem_map.mp hp_cyc with ⟨i, _, hp_eq⟩
        have hi_le : i.val ≤ m - 1 := by have := i.isLt; omega
        refine ⟨i.val, hi_le, ?_⟩
        dsimp only [seg]
        have hmod : i.val % m = i.val := Nat.mod_eq_of_lt i.isLt
        have hpair : ({us[i.val % m]'(Nat.mod_lt _ hm_pos),
            us[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos)} : Finset (Fin nV)) = {p.1, p.2} := by
          rcases Prod.mk.inj hp_eq with ⟨h1, h2⟩
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have h1' : us[i.val % m]'(Nat.mod_lt _ hm_pos) = p.1 := by simp [hmod, h1]
          rw [h1', h2]
        rwa [hpair, ← hs_eq]
      · rintro ⟨k, hk_le, hw⟩
        have hk_lt : k < m := by omega
        let i : Fin m := ⟨k, hk_lt⟩
        let p : Fin nV × Fin nV := (us[i.val]'i.isLt, us[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos))
        have hp_cyc : p ∈ (List.finRange m).map (fun j =>
            (us[j.val]'j.isLt, us[(j.val + 1) % m]'(Nat.mod_lt _ hm_pos))) :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        have hp_mem : p ∈ combLinkArrows tris_ori v := hPerm.mem_iff.mpr hp_cyc
        obtain ⟨f, hf, hstep⟩ := List.mem_filterMap.mp hp_mem
        have hiff := (hTriLink_iff f hf {p.1, p.2}).mpr ⟨p, hstep, rfl⟩
        refine ⟨f, hf, hiff.1, ?_⟩
        rw [← hiff.2]
        dsimp only [seg] at hw
        have hmod : k % m = k := Nat.mod_eq_of_lt hk_lt
        have hpair : ({us[k % m]'(Nat.mod_lt _ hm_pos),
            us[(k + 1) % m]'(Nat.mod_lt _ hm_pos)} : Finset (Fin nV)) = {p.1, p.2} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have h1' : us[k % m]'(Nat.mod_lt _ hm_pos) = p.1 := by simp [hmod, p, i]
          rw [h1']
        rwa [← hpair]
    rw [hLk_eq]
    exact hChainPre (m - 1)

  have hCarrPre : IsPreconnected S.carrier := by
    let v₀ : Fin nV := ⟨0, hnV⟩
    obtain ⟨f_base, hf_base, hv₀_base⟩ := hVertInTri v₀
    have hv₀_carr : (Pi.single v₀ (1 : ℝ) : Fin nV → ℝ) ∈ S.carrier :=
      ⟨f_base, hf_base, hSingleSimp hv₀_base⟩
    have hEdgeInTri : ∀ a b : Fin nV,
        ((a, b) ∈ combDirEdges tris_ori ∨ (b, a) ∈ combDirEdges tris_ori) →
        ∃ g ∈ tris_ori, a ∈ pbtcTriFinset g ∧ b ∈ pbtcTriFinset g := by
      rintro a b (hab | hba)
      · obtain ⟨g, hg, hg_dir⟩ := (hMemCombDir_iff a b).mp hab
        simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hg_dir
        refine ⟨g, hg, ?_⟩
        rcases hg_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pbtcTriFinset]
      · obtain ⟨g, hg, hg_dir⟩ := (hMemCombDir_iff b a).mp hba
        simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hg_dir
        refine ⟨g, hg, ?_⟩
        rcases hg_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pbtcTriFinset]
    have hVertConn : ∀ u : Fin nV, ∃ P : Set (Fin nV → ℝ),
        IsPreconnected P ∧ P ⊆ S.carrier ∧
        Pi.single v₀ 1 ∈ P ∧ Pi.single u 1 ∈ P := by
      intro u
      have hRel := hConn v₀ u
      induction hRel with
      | refl =>
        exact ⟨{Pi.single v₀ 1}, isPreconnected_singleton,
          Set.singleton_subset_iff.mpr hv₀_carr, rfl, rfl⟩
      | @tail a b _ hstep ih =>
        obtain ⟨P_a, hPa_pre, hPa_sub, hv₀_Pa, ha_Pa⟩ := ih
        obtain ⟨g, hg, ha_g, hb_g⟩ := hEdgeInTri a b hstep
        let Δ_g := zhSimplexCarrier nV (pbtcTriFinset g)
        have hΔg_sub : Δ_g ⊆ S.carrier := fun w hw => ⟨g, hg, hw⟩
        refine ⟨P_a ∪ Δ_g,
          hPa_pre.union (Pi.single a 1) ha_Pa (hSingleSimp ha_g) (hConvSimp _).isPreconnected,
          Set.union_subset hPa_sub hΔg_sub, Or.inl hv₀_Pa, Or.inr (hSingleSimp hb_g)⟩
    have hPtConn : ∀ x ∈ S.carrier, ∃ Q : Set (Fin nV → ℝ),
        IsPreconnected Q ∧ Q ⊆ S.carrier ∧ Pi.single v₀ 1 ∈ Q ∧ x ∈ Q := by
      rintro x ⟨f, hf, hx_f⟩
      obtain ⟨P_f, hPf_pre, hPf_sub, hv₀_Pf, hf1_Pf⟩ := hVertConn f.1
      let Δ_f := zhSimplexCarrier nV (pbtcTriFinset f)
      have hΔf_sub : Δ_f ⊆ S.carrier := fun w hw => ⟨f, hf, hw⟩
      have hf1_mem : f.1 ∈ pbtcTriFinset f := by simp [pbtcTriFinset]
      exact ⟨P_f ∪ Δ_f,
        hPf_pre.union (Pi.single f.1 1) hf1_Pf (hSingleSimp hf1_mem) (hConvSimp _).isPreconnected,
        Set.union_subset hPf_sub hΔf_sub, Or.inl hv₀_Pf, Or.inr hx_f⟩
    intro U V hU hV hSub ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
    obtain ⟨Q_x, hQx_pre, hQx_sub, hv₀_Qx, hx_Qx⟩ := hPtConn x hxS
    obtain ⟨Q_y, hQy_pre, hQy_sub, hv₀_Qy, hy_Qy⟩ := hPtConn y hyS
    have hQ_pre : IsPreconnected (Q_x ∪ Q_y) :=
      hQx_pre.union (Pi.single v₀ 1) hv₀_Qx hv₀_Qy hQy_pre
    have hQ_sub : Q_x ∪ Q_y ⊆ S.carrier := Set.union_subset hQx_sub hQy_sub
    obtain ⟨z, hzQ, hzUV⟩ := hQ_pre U V hU hV (Set.Subset.trans hQ_sub hSub)
      ⟨x, Or.inl hx_Qx, hxU⟩ ⟨y, Or.inr hy_Qy, hyV⟩
    exact ⟨z, hQ_sub hzQ, hzUV⟩

  have hSphere : IsPBTCComb2Sphere S := by
    refine ⟨⟨hNe, hNodupFin, hTriCard3, hVertInTri, hEdgeMult2, hDirUnique, hLinkPre⟩,
      hCarrPre, ?_⟩
    change (nV : ℤ) - (S.edgeSet.card : ℤ) + (tris_ori.length : ℤ) = 2
    rw [← hEdgeCardEq]
    exact hChi2

  obtain ⟨f₀, _hf₀, hDisk_rem, hCyc_rem, _hCard3, _hOther, hCarr_eq, hInter_bdry, hBdry_edges⟩ :=
    pbtc_comb_2sphere_puncture_is_disk2 S hSphere
  let tris_rem : List (Finset (Fin nV)) := (S.tris.erase f₀).map pbtcTriFinset
  let cyc : List (Fin nV) := [f₀.1, f₀.2.1, f₀.2.2]
  obtain ⟨_sqTris, Φ, _θ, _hSq, hCont_Φ, hInj_Φ, hImg_Φ, _⟩ :=
    comb_disk2_square_pl_param nV tris_rem cyc hDisk_rem hCyc_rem

  let a : Fin nV := f₀.1
  let b : Fin nV := f₀.2.1
  let c : Fin nV := f₀.2.2
  let D_rem : Set (Fin nV → ℝ) := surf2Carrier nV tris_rem
  let Δ₀ : Set (Fin nV → ℝ) := zhSimplexCarrier nV {a, b, c}
  have hCarr_union : S.carrier = D_rem ∪ Δ₀ := hCarr_eq
  have hInter_eq : D_rem ∩ Δ₀ =
      zhSimplexCarrier nV {a, b} ∪ zhSimplexCarrier nV {b, c} ∪ zhSimplexCarrier nV {c, a} :=
    hInter_bdry.trans hBdry_edges
  have hCont_F_union : ContinuousOn F_surf (D_rem ∪ Δ₀) := hCarr_union ▸ hCont_F

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  let projTorus : Fin 3 → Torus3 → AddCircle (1 : ℝ) :=
    fun j p => if j.val = 0 then p.1 else if j.val = 1 then p.2.1 else p.2.2
  have hCont_projTorus : ∀ j : Fin 3, Continuous (projTorus j) := by
    intro j
    fin_cases j <;> dsimp [projTorus]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hProj_add : ∀ x y : R3, torus3Proj (x + y) = torus3Proj x + torus3Proj y := by
    intro x y
    change (q1 ((x + y) 0), q1 ((x + y) 1), q1 ((x + y) 2)) =
      (q1 (x 0) + q1 (y 0), q1 (x 1) + q1 (y 1), q1 (x 2) + q1 (y 2))
    simp only [PiLp.add_apply, q1, QuotientAddGroup.mk_add]
  have hProj_sub : ∀ x y : R3, torus3Proj (x - y) = torus3Proj x - torus3Proj y := by
    intro x y
    change (q1 ((x - y) 0), q1 ((x - y) 1), q1 ((x - y) 2)) =
      (q1 (x 0) - q1 (y 0), q1 (x 1) - q1 (y 1), q1 (x 2) - q1 (y 2))
    simp only [PiLp.sub_apply, q1, QuotientAddGroup.mk_sub]
  have hTorus_ext : ∀ p₁ p₂ : Torus3,
      (∀ j : Fin 3, projTorus j p₁ = projTorus j p₂) → p₁ = p₂ := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

  have hLiftStar : ∀ {A : Type} [TopologicalSpace A] (a₀ : A) (G : A → Torus3)
      (H_A : ↑unitInterval × A → A),
      Continuous G →
      Continuous H_A →
      (∀ z : A, H_A (0, z) = a₀) →
      (∀ z : A, H_A (1, z) = z) →
      ∃ L : A → R3, Continuous L ∧ ∀ z : A, torus3Proj (L z) = G z := by
    intro A _ a₀ G H_A hCont_G hCont_HA hHA0 hHA1
    have hCoord : ∀ j : Fin 3, ∃ g : A → ℝ,
        Continuous g ∧ ∀ z : A, q1 (g z) = projTorus j (G z) := by
      intro j
      obtain ⟨r_j, hr_j⟩ := QuotientAddGroup.mk_surjective (projTorus j (G a₀))
      let H_j : C(↑unitInterval × A, AddCircle (1 : ℝ)) :=
        ⟨fun tz => projTorus j (G (H_A tz)), (hCont_projTorus j).comp (hCont_G.comp hCont_HA)⟩
      let f_const : C(A, ℝ) := ContinuousMap.const A r_j
      have hH0 : ∀ z : A, H_j (0, z) = q1 (f_const z) := by
        intro z
        change projTorus j (G (H_A (0, z))) = q1 r_j
        rw [hHA0 z]
        exact hr_j.symm
      let H_lift := hc1.liftHomotopy H_j f_const hH0
      have hLifts := hc1.liftHomotopy_lifts H_j f_const hH0
      refine ⟨fun z => H_lift (1, z),
        H_lift.continuous.comp (continuous_const.prodMk continuous_id), fun z => ?_⟩
      have hz := congrFun hLifts (1, z)
      dsimp only [Function.comp_apply, H_lift] at hz
      rw [hz]
      change projTorus j (G (H_A (1, z))) = projTorus j (G z)
      rw [hHA1 z]
    obtain ⟨g₀, hCg₀, hg₀⟩ := hCoord 0
    obtain ⟨g₁, hCg₁, hg₁⟩ := hCoord 1
    obtain ⟨g₂, hCg₂, hg₂⟩ := hCoord 2
    let L : A → R3 := fun z => BraidClosure.mkR3 (g₀ z) (g₁ z) (g₂ z)
    have hCont_L : Continuous L := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hCg₀
      · exact hCg₁
      · exact hCg₂
    refine ⟨L, hCont_L, fun z => hTorus_ext _ _ (fun j => ?_)⟩
    fin_cases j
    · exact hg₀ z
    · exact hg₁ z
    · exact hg₂ z

  have hImg_D : Φ '' (closedSquare2 1) = D_rem := hImg_Φ
  have hSq_eq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hComp_sq : IsCompact (closedSquare2 1) := by
    rw [hSq_eq]
    exact isCompact_Icc.prod isCompact_Icc
  have hComp_D : IsCompact D_rem := by
    rw [← hImg_D]
    exact hComp_sq.image_of_continuousOn hCont_Φ
  have hClosed_D : IsClosed D_rem := hComp_D.isClosed
  have hClosed_Δ : IsClosed Δ₀ := by
    have hEq : Δ₀ = (⋂ i : Fin nV, {w : Fin nV → ℝ | 0 ≤ w i}) ∩
        ({w : Fin nV → ℝ | (∑ i : Fin nV, w i) = 1} ∩
          ⋂ i : Fin nV, {w : Fin nV → ℝ | i ∉ ({a, b, c} : Finset (Fin nV)) → w i = 0}) := by
      ext w
      simp [Δ₀, zhSimplexCarrier]
    rw [hEq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
        continuous_const).inter (isClosed_iInter fun i => ?_))
    by_cases hi : i ∈ ({a, b, c} : Finset (Fin nV))
    · have hSet : {w : Fin nV → ℝ | i ∉ ({a, b, c} : Finset (Fin nV)) → w i = 0} = Set.univ := by
        ext w; simp [hi]
      rw [hSet]
      exact isClosed_univ
    · have hSet : {w : Fin nV → ℝ | i ∉ ({a, b, c} : Finset (Fin nV)) → w i = 0} =
          {w : Fin nV → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hSet]
      exact isClosed_eq (continuous_apply i) continuous_const

  let p_zero : ↥(closedSquare2 1) := ⟨(0, 0), by simp [closedSquare2]⟩
  have hSmul_sq : ∀ (t : ↑unitInterval) (p : ↥(closedSquare2 1)),
      ((t : ℝ) * p.1.1, (t : ℝ) * p.1.2) ∈ closedSquare2 1 := by
    intro t p
    have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
    have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [p.2.1, abs_nonneg p.1.1]
    · dsimp only
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [p.2.2, abs_nonneg p.1.2]
  let H_sq : ↑unitInterval × ↥(closedSquare2 1) → ↥(closedSquare2 1) :=
    fun tp => ⟨((tp.1 : ℝ) * tp.2.1.1, (tp.1 : ℝ) * tp.2.1.2), hSmul_sq tp.1 tp.2⟩
  have hCont_Hsq : Continuous H_sq := by
    refine Continuous.subtype_mk ?_ _
    have h_t : Continuous (fun tp : ↑unitInterval × ↥(closedSquare2 1) => (tp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h_p : Continuous (fun tp : ↑unitInterval × ↥(closedSquare2 1) => tp.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (h_t.mul (continuous_fst.comp h_p)).prodMk (h_t.mul (continuous_snd.comp h_p))
  have hCont_FΦ : Continuous (fun p : ↥(closedSquare2 1) => F_surf (Φ p.1)) := by
    have hOn : ContinuousOn (fun q : ℝ × ℝ => F_surf (Φ q)) (closedSquare2 1) :=
      hCont_F_union.comp hCont_Φ (fun q hq => Or.inl (by rw [← hImg_D]; exact ⟨q, hq, rfl⟩))
    exact continuousOn_iff_continuous_domRestrict.mp hOn
  obtain ⟨L_sq, hCont_Lsq, hProj_Lsq⟩ := hLiftStar p_zero
    (fun p : ↥(closedSquare2 1) => F_surf (Φ p.1)) H_sq hCont_FΦ hCont_Hsq
    (fun p => Subtype.ext (by dsimp only [H_sq, p_zero]; simp))
    (fun p => Subtype.ext (by dsimp only [H_sq]; simp))

  have : CompactSpace ↥(closedSquare2 1) := isCompact_iff_compactSpace.mp hComp_sq
  let e_sq : ↥(closedSquare2 1) ≃ ↥D_rem :=
    Equiv.ofBijective
      (fun p => ⟨Φ p.1, by rw [← hImg_D]; exact ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p₁ p₂ h => Subtype.ext (hInj_Φ p₁.2 p₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨u, hu⟩ => by
         rw [← hImg_D] at hu
         rcases hu with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  have hCont_esq : Continuous ⇑e_sq :=
    (continuousOn_iff_continuous_domRestrict.mp hCont_Φ).subtype_mk _
  have hCont_esq_symm : Continuous ⇑e_sq.symm :=
    hCont_esq.continuous_symm_of_equiv_compact_to_t2
  let L_rem : (Fin nV → ℝ) → R3 :=
    fun u => if hu : u ∈ D_rem then L_sq (e_sq.symm ⟨u, hu⟩) else 0
  have hContOn_Lrem : ContinuousOn L_rem D_rem := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : D_rem.domRestrict L_rem = fun q : ↥D_rem => L_sq (e_sq.symm q) := by
      funext ⟨u, hu⟩
      change (if hu' : u ∈ D_rem then L_sq (e_sq.symm ⟨u, hu'⟩) else 0) = L_sq (e_sq.symm ⟨u, hu⟩)
      simp only [hu, ↓reduceDIte]
    rw [hEqDom]
    exact hCont_Lsq.comp hCont_esq_symm
  have hProj_Lrem : ∀ u ∈ D_rem, torus3Proj (L_rem u) = F_surf u := by
    intro u hu
    dsimp only [L_rem]
    simp only [hu, ↓reduceDIte, hProj_Lsq]
    have h_inv : (e_sq (e_sq.symm ⟨u, hu⟩)).1 = u :=
      congrArg Subtype.val (e_sq.apply_symm_apply ⟨u, hu⟩)
    exact congrArg F_surf h_inv

  let v_a : Fin nV → ℝ := Pi.single a (1 : ℝ)
  let v_b : Fin nV → ℝ := Pi.single b (1 : ℝ)
  let v_c : Fin nV → ℝ := Pi.single c (1 : ℝ)
  have hva_inter : v_a ∈ D_rem ∩ Δ₀ := by
    rw [hInter_eq]
    exact Or.inl (Or.inl (hSingleSimp (by simp)))
  have hva_D : v_a ∈ D_rem := hva_inter.1
  have hva_Δ : v_a ∈ Δ₀ := hva_inter.2

  let u_base : ↥Δ₀ := ⟨v_a, hva_Δ⟩
  have hConv_Δ : ∀ (t : ↑unitInterval) (u : ↥Δ₀),
      (1 - (t : ℝ)) • v_a + (t : ℝ) • u.1 ∈ Δ₀ :=
    fun t u => hConvSimp {a, b, c} hva_Δ u.2
      (unitInterval.one_sub_nonneg t) (unitInterval.nonneg t) (sub_add_cancel 1 (t : ℝ))
  let H_Δ : ↑unitInterval × ↥Δ₀ → ↥Δ₀ :=
    fun tu => ⟨(1 - (tu.1 : ℝ)) • v_a + (tu.1 : ℝ) • tu.2.1, hConv_Δ tu.1 tu.2⟩
  have hCont_HΔ : Continuous H_Δ := by
    refine Continuous.subtype_mk ?_ _
    have h_t : Continuous (fun tu : ↑unitInterval × ↥Δ₀ => (tu.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h_u : Continuous (fun tu : ↑unitInterval × ↥Δ₀ => tu.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h_t).smul continuous_const).add (h_t.smul h_u)
  have hCont_FΔ : Continuous (fun u : ↥Δ₀ => F_surf u.1) :=
    continuousOn_iff_continuous_domRestrict.mp (hCont_F_union.mono Set.subset_union_right)
  obtain ⟨L_Δ_sub, hCont_LΔsub, hProj_LΔsub⟩ := hLiftStar u_base
    (fun u : ↥Δ₀ => F_surf u.1) H_Δ hCont_FΔ hCont_HΔ
    (fun u => Subtype.ext (by dsimp only [H_Δ, u_base]; simp))
    (fun u => Subtype.ext (by dsimp only [H_Δ]; simp))

  let δ_sh : R3 := L_rem v_a - L_Δ_sub ⟨v_a, hva_Δ⟩
  have hProj_δ : torus3Proj δ_sh = 0 := by
    dsimp only [δ_sh]
    rw [hProj_sub, hProj_Lrem v_a hva_D, hProj_LΔsub ⟨v_a, hva_Δ⟩, sub_self]
  let L_Δ : (Fin nV → ℝ) → R3 :=
    fun u => if hu : u ∈ Δ₀ then L_Δ_sub ⟨u, hu⟩ + δ_sh else 0
  have hContOn_LΔ : ContinuousOn L_Δ Δ₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : Δ₀.domRestrict L_Δ = fun u : ↥Δ₀ => L_Δ_sub u + δ_sh := by
      funext ⟨u, hu⟩
      change (if hu' : u ∈ Δ₀ then L_Δ_sub ⟨u, hu'⟩ + δ_sh else 0) = L_Δ_sub ⟨u, hu⟩ + δ_sh
      simp only [hu, ↓reduceDIte]
    rw [hEqDom]
    exact hCont_LΔsub.add continuous_const
  have hLΔ_va : L_Δ v_a = L_rem v_a := by
    dsimp only [L_Δ, δ_sh]
    simp only [hva_Δ, ↓reduceDIte, add_sub_cancel]
  have hProj_LΔ : ∀ u ∈ Δ₀, torus3Proj (L_Δ u) = F_surf u := by
    intro u hu
    dsimp only [L_Δ]
    simp only [hu, ↓reduceDIte, hProj_add, hProj_LΔsub ⟨u, hu⟩, hProj_δ, add_zero]

  have hPre_inter : IsPreconnected (D_rem ∩ Δ₀) := by
    let E_ab := zhSimplexCarrier nV {a, b}
    let E_bc := zhSimplexCarrier nV {b, c}
    let E_ca := zhSimplexCarrier nV {c, a}
    have hPre_ab_bc : IsPreconnected (E_ab ∪ E_bc) :=
      (hConvSimp {a, b}).isPreconnected.union v_b
        (hSingleSimp (by simp)) (hSingleSimp (by simp)) (hConvSimp {b, c}).isPreconnected
    have hPre_all : IsPreconnected (E_ab ∪ E_bc ∪ E_ca) :=
      hPre_ab_bc.union v_c
        (Or.inr (hSingleSimp (by simp))) (hSingleSimp (by simp)) (hConvSimp {c, a}).isPreconnected
    rwa [hInter_eq]

  have : PreconnectedSpace ↥(D_rem ∩ Δ₀) := Subtype.preconnectedSpace hPre_inter
  have hAgree_inter : ∀ u ∈ D_rem ∩ Δ₀, L_rem u = L_Δ u := by
    have hCoordEq : ∀ j : Fin 3,
        (fun x : ↥(D_rem ∩ Δ₀) => L_rem x.1 j) = (fun x : ↥(D_rem ∩ Δ₀) => L_Δ x.1 j) := by
      intro j
      have hCont_coord : Continuous (fun v : R3 => v j) :=
        PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
      have hC1 : Continuous (fun x : ↥(D_rem ∩ Δ₀) => L_rem x.1 j) :=
        hCont_coord.comp (continuousOn_iff_continuous_domRestrict.mp
          (hContOn_Lrem.mono Set.inter_subset_left))
      have hC2 : Continuous (fun x : ↥(D_rem ∩ Δ₀) => L_Δ x.1 j) :=
        hCont_coord.comp (continuousOn_iff_continuous_domRestrict.mp
          (hContOn_LΔ.mono Set.inter_subset_right))
      have hComp : q1 ∘ (fun x : ↥(D_rem ∩ Δ₀) => L_rem x.1 j) =
          q1 ∘ (fun x : ↥(D_rem ∩ Δ₀) => L_Δ x.1 j) := by
        funext x
        have h1 : q1 (L_rem x.1 j) = projTorus j (torus3Proj (L_rem x.1)) := by
          fin_cases j <;> rfl
        have h2 : q1 (L_Δ x.1 j) = projTorus j (torus3Proj (L_Δ x.1)) := by
          fin_cases j <;> rfl
        dsimp only [Function.comp_apply]
        rw [h1, h2, hProj_Lrem x.1 x.2.1, hProj_LΔ x.1 x.2.2]
      exact hc1.eq_of_comp_eq hC1 hC2 hComp ⟨v_a, hva_inter⟩ (by rw [hLΔ_va])
    intro u hu
    ext j
    exact congrFun (hCoordEq j) ⟨u, hu⟩

  let ψ_lift : (Fin nV → ℝ) → R3 := fun u => if u ∈ D_rem then L_rem u else L_Δ u
  have hEqOn_D : Set.EqOn ψ_lift L_rem D_rem := fun u hu => by simp only [ψ_lift, hu, ↓reduceIte]
  have hEqOn_Δ : Set.EqOn ψ_lift L_Δ Δ₀ := by
    intro u huΔ
    by_cases huD : u ∈ D_rem
    · simp only [ψ_lift, huD, ↓reduceIte]
      exact hAgree_inter u ⟨huD, huΔ⟩
    · simp only [ψ_lift, huD, ↓reduceIte]
  have hCont_ψ_union : ContinuousOn ψ_lift (D_rem ∪ Δ₀) :=
    (hContOn_Lrem.congr hEqOn_D).union_of_isClosed (hContOn_LΔ.congr hEqOn_Δ) hClosed_D hClosed_Δ
  refine ⟨ψ_lift, hCarr_union.symm ▸ hCont_ψ_union, ?_⟩
  intro u hu
  rw [hCarr_union] at hu
  rcases hu with huD | huΔ
  · rw [hEqOn_D huD, hProj_Lrem u huD]
  · rw [hEqOn_Δ huΔ, hProj_LΔ u huΔ]


theorem fc1s1_collar_star_lift_and_open_image : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      t₀ ∈ W₁₁.tets →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n))
        (C₁ : Finset (Fin K.n))
        (tris_ori : List (CombTri C₁.card)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        IsFC1S1PreSelectedSurf W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
        let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
        let S_C1 := surf2Carrier K.n F₁
        let μ : (Fin K.n → ℝ) → ℝ := fun w => ∑ v ∈ C₁, w v
        let τ_side : (Fin K.n → ℝ) → ℝ := fun w => ∑ z ∈ Finset.univ \ C₁, (σ_side z : ℝ) * w z
        let U_half : Set (Fin K.n → ℝ) := {w ∈ K.carrier | 1 / 2 < μ w}
        let K_bar : Set (Fin K.n → ℝ) := {w ∈ K.carrier | 1 / 2 ≤ μ w}
        ∀ (ψ₀ : (Fin K.n → ℝ) → R3),
          ContinuousOn ψ₀ S_C1 →
          (∀ w ∈ S_C1, torus3Proj (ψ₀ w) = Φ₁₁ (ι_K w)) →
          ∃ (Φ_O : (Fin K.n → ℝ) → R3) (τ_til : R3 → ℝ),
            let K_til : Set R3 := Φ_O '' K_bar
            let U_til : Set R3 := Φ_O '' U_half
            let S_til : Set R3 := Φ_O '' S_C1
            IsCompact K_til ∧
            IsCompact S_til ∧
            IsOpen U_til ∧
            IsPreconnected U_til ∧
            U_til.Nonempty ∧
            S_til ⊆ U_til ∧
            U_til ⊆ K_til ∧
            Set.InjOn (Φ₁₁ ∘ ι_K) K.carrier ∧
            S_C1 ⊆ K_bar ∧
            (∀ w ∈ K_bar, torus3Proj (Φ_O w) = Φ₁₁ (ι_K w)) ∧
            (∀ h : ℤ × ℤ × ℤ, h ≠ (0, 0, 0) →
              Disjoint ((fun y : R3 => y + BraidClosure.mkR3 (h.1 : ℝ) (h.2.1 : ℝ) (h.2.2 : ℝ)) '' S_til) U_til) ∧
            ContinuousOn τ_til K_til ∧
            (∀ x ∈ K_til, |τ_til x| ≤ 1 / 2) ∧
            (∀ x ∈ K_til, τ_til x = 0 ↔ x ∈ S_til) ∧
            (∀ x ∈ K_til \ U_til, τ_til x = 1 / 2 ∨ τ_til x = -(1 / 2)) ∧
            (∀ w ∈ K_bar, τ_til (Φ_O w) = τ_side w) :=
by
  classical
  intro W₁₁ t₀ Φ₁₁ Φ₁₁_inv ht₀ hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori hState hPre
    F₁ S_C1 μ τ_side U_half K_bar ψ₀ hCont_ψ₀ hProj_ψ₀
  rcases hState with ⟨hFC1_K, _, hInj_ιK, hImg_K, _, _, _, _, _, _, _,
    hNoTetX0, _, hStarSafe, _, hSigPM, hNoMix, _⟩
  have hTetCard4 : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hFC1_K.2.2.1
  rcases hPre with ⟨_, hC1_sub_X0, hClosedF1, hVertsF1, hConnF1, _, _, _, _,
    hStarIso, hEdgeFull, hTriFull, _⟩

  
  have hConvSimp : ∀ (m : ℕ) (s : Finset (Fin m)), Convex ℝ (zhSimplexCarrier m s) := by
    intro m s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1, mul_one, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hCompSimp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    have hClosed : IsClosed (zhSimplexCarrier m s) := by
      have hEq : zhSimplexCarrier m s =
          (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩
          ({w : Fin m → ℝ | (∑ i : Fin m, w i) = 1} ∩
           ⋂ i ∈ (Finset.univ \ s), {w : Fin m → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
          (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const))
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin m => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      hClosed ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hCompListSimp : ∀ (m : ℕ) (L : List (Finset (Fin m))),
      IsCompact {w : Fin m → ℝ | ∃ s ∈ L, w ∈ zhSimplexCarrier m s} := by
    intro m L
    induction L with
    | nil =>
      have hEmpty : {w : Fin m → ℝ | ∃ s ∈ ([] : List (Finset (Fin m))), w ∈ zhSimplexCarrier m s} = ∅ := by
        ext w; simp
      rw [hEmpty]
      exact isCompact_empty
    | cons s rest ih =>
      have hUnion : {w : Fin m → ℝ | ∃ s' ∈ s :: rest, w ∈ zhSimplexCarrier m s'} =
          zhSimplexCarrier m s ∪ {w : Fin m → ℝ | ∃ s' ∈ rest, w ∈ zhSimplexCarrier m s'} := by
        ext w; simp [List.mem_cons, or_and_right, exists_or]
      rw [hUnion]
      exact (hCompSimp m s).union ih

  have hComp_K : IsCompact K.carrier := by
    have hEq : K.carrier = {w : Fin K.n → ℝ | ∃ s ∈ K.tets.map zhTetFinset, w ∈ zhSimplexCarrier K.n s} := by
      ext w
      simp [ZHCombMan3.carrier, List.mem_map]
    rw [hEq]
    exact hCompListSimp K.n (K.tets.map zhTetFinset)

  have hComp_SC1 : IsCompact S_C1 := hCompListSimp K.n F₁

  have hCont_μ : Continuous μ :=
    continuous_finsetSum C₁ (fun v _ => continuous_apply v)
  have hCont_τside : Continuous τ_side :=
    continuous_finsetSum (Finset.univ \ C₁) (fun z _ => continuous_const.mul (continuous_apply z))
  have hComp_Kbar : IsCompact K_bar :=
    hComp_K.inter_right (isClosed_le continuous_const hCont_μ)

  
  have hF1_props : ∀ f ∈ F₁, f ⊆ C₁ ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
    intro f hf
    obtain ⟨hf_surf, hf_dec⟩ := List.mem_filter.mp hf
    have hf_C1 : f ⊆ C₁ := of_decide_eq_true hf_dec
    obtain ⟨_, ht_dec⟩ := List.mem_filter.mp hf_surf
    exact ⟨hf_C1, of_decide_eq_true ht_dec⟩

  have hSC1_iff : ∀ w : Fin K.n → ℝ, w ∈ S_C1 ↔ (w ∈ K.carrier ∧ μ w = 1) := by
    intro w
    constructor
    · rintro ⟨f, hf_F1, hw_f⟩
      obtain ⟨hf_C1, ⟨t, ht_K, hf_sub_t⟩⟩ := hF1_props f hf_F1
      refine ⟨⟨t, ht_K, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub_t hif))⟩, ?_⟩
      dsimp only [μ]
      have hEqSum : (∑ v ∈ C₁, w v) = ∑ v : Fin K.n, w v :=
        Finset.sum_subset (Finset.subset_univ C₁)
          (fun v _ hv_not_C1 => hw_f.2.2 v (fun hvf => hv_not_C1 (hf_C1 hvf)))
      rw [hEqSum, hw_f.2.1]
    · rintro ⟨⟨t, ht_K, hw_nn, hw_sum, hw_out_t⟩, hμ1⟩
      have hSdiff : (∑ i ∈ Finset.univ \ C₁, w i) + μ w = ∑ i : Fin K.n, w i :=
        Finset.sum_sdiff (Finset.subset_univ C₁)
      have hOutSum0 : ∑ i ∈ Finset.univ \ C₁, w i = 0 := by linarith [hw_sum, hμ1, hSdiff]
      have hOut0 : ∀ i ∈ Finset.univ \ C₁, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw_nn i)).mp hOutSum0
      let s : Finset (Fin K.n) := zhTetFinset t ∩ C₁
      have hw_s : w ∈ simplexCarrier K.n s := by
        refine ⟨hw_nn, hw_sum, ?_⟩
        intro i hi_not_s
        by_cases hit : i ∈ zhTetFinset t
        · have hi_not_C1 : i ∉ C₁ := fun hiC => hi_not_s (Finset.mem_inter.mpr ⟨hit, hiC⟩)
          exact hOut0 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not_C1⟩)
        · exact hw_out_t i hit
      have hs_ne : s.Nonempty := by
        by_contra hs_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hs_emp
        have hw_all0 : ∀ i : Fin K.n, w i = 0 := fun i =>
          hw_s.2.2 i (by simp [hs_emp])
        have h0eq1 : (0 : ℝ) = 1 := by
          calc (0 : ℝ) = ∑ i : Fin K.n, (0 : ℝ) := by simp
            _ = ∑ i : Fin K.n, w i := Finset.sum_congr rfl (fun i _ => (hw_all0 i).symm)
            _ = 1 := hw_sum
        norm_num at h0eq1
      have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
      have hs_le4 : s.card ≤ 4 := by
        calc s.card ≤ (zhTetFinset t).card := Finset.card_le_card Finset.inter_subset_left
          _ = 4 := hTetCard4 t ht_K
      have hs_ne4 : s.card ≠ 4 := by
        intro hs4
        have hEq_t : s = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hTetCard4 t ht_K, hs4])
        have ht_sub_X0 : zhTetFinset t ⊆ X₀ := by
          rw [← hEq_t]
          exact Finset.inter_subset_right.trans hC1_sub_X0
        exact hNoTetX0 t ht_K ht_sub_X0
      have hCardCases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      rcases hCardCases with h1 | h2 | h3
      · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
        have hv_s : v ∈ s := by rw [hv_eq]; exact Finset.mem_singleton_self v
        have hv_C1 : v ∈ C₁ := (Finset.mem_inter.mp hv_s).2
        rw [← hVertsF1] at hv_C1
        obtain ⟨_, ⟨f, hf_F1, hv_f⟩⟩ := Finset.mem_filter.mp hv_C1
        refine ⟨f, hf_F1, hw_nn, hw_sum, fun i hi_not_f => hw_s.2.2 i (fun his => ?_)⟩
        rw [hv_eq, Finset.mem_singleton] at his
        exact hi_not_f (his ▸ hv_f)
      · have hs_edge : s ∈ surf2Edges K.n F₁ :=
          hEdgeFull s h2 Finset.inter_subset_right ⟨t, ht_K, Finset.inter_subset_left⟩
        obtain ⟨_, _, f, hf_F1, hs_sub_f⟩ := Finset.mem_filter.mp hs_edge
        exact ⟨f, hf_F1, hw_nn, hw_sum, fun i hi_not_f => hw_s.2.2 i (fun his => hi_not_f (hs_sub_f his))⟩
      · have hs_tri : s ∈ F₁ :=
          hTriFull s h3 Finset.inter_subset_right ⟨t, ht_K, Finset.inter_subset_left⟩
        exact ⟨s, hs_tri, hw_s⟩

  have hSub_SU : S_C1 ⊆ U_half := by
    intro w hw
    obtain ⟨hw_K, hμ1⟩ := (hSC1_iff w).mp hw
    exact ⟨hw_K, by linarith⟩
  have hSub_UK : U_half ⊆ K_bar := fun w hw => ⟨hw.1, le_of_lt hw.2⟩
  have hSub_SK : S_C1 ⊆ K_bar := hSub_SU.trans hSub_UK

  
  let r_C1 : (Fin K.n → ℝ) → (Fin K.n → ℝ) :=
    fun w i => if i ∈ C₁ then w i / μ w else 0

  have hCont_r : ContinuousOn r_C1 K_bar := by
    refine continuousOn_pi.mpr (fun i => ?_)
    by_cases hi : i ∈ C₁
    · have hEq : (fun w : Fin K.n → ℝ => r_C1 w i) = fun w => w i / μ w := by
        funext w; simp only [r_C1, hi, ↓reduceIte]
      rw [hEq]
      exact (continuous_apply i).continuousOn.div hCont_μ.continuousOn
        (fun w hw => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw.2))
    · have hEq : (fun w : Fin K.n → ℝ => r_C1 w i) = fun _ => 0 := by
        funext w; simp only [r_C1, hi, ↓reduceIte]
      rw [hEq]
      exact continuousOn_const

  have hr_props : ∀ w ∈ K.carrier, 0 < μ w →
      r_C1 w ∈ S_C1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • r_C1 w + s • w ∈ K.carrier ∧
        μ ((1 - s) • r_C1 w + s • w) = (1 - s) + s * μ w) := by
    rintro w ⟨t, ht_K, hw_nn, hw_sum, hw_out⟩ hμ_pos
    have hμ_ne : μ w ≠ 0 := ne_of_gt hμ_pos
    have hμ_r : μ (r_C1 w) = 1 := by
      dsimp only [μ, r_C1]
      have h1 : (∑ v ∈ C₁, (if v ∈ C₁ then w v / μ w else 0)) = ∑ v ∈ C₁, w v / μ w :=
        Finset.sum_congr rfl (fun v hv => by simp only [hv, ↓reduceIte])
      rw [h1, ← Finset.sum_div]
      exact div_self hμ_ne
    have hr_simp : r_C1 w ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [r_C1]
        split_ifs
        · exact div_nonneg (hw_nn i) (le_of_lt hμ_pos)
        · exact le_rfl
      · have hsub : (∑ v ∈ C₁, r_C1 w v) = ∑ i : Fin K.n, r_C1 w i :=
          Finset.sum_subset (Finset.subset_univ C₁)
            (fun i _ hi => by simp only [r_C1, hi, ↓reduceIte])
        rw [← hsub]
        exact hμ_r
      · intro i hi_not_t
        dsimp only [r_C1]
        rw [hw_out i hi_not_t, zero_div, ite_self]
    have hr_SC1 : r_C1 w ∈ S_C1 := (hSC1_iff (r_C1 w)).mpr ⟨⟨t, ht_K, hr_simp⟩, hμ_r⟩
    refine ⟨hr_SC1, ?_⟩
    intro s hs
    have hSeg_simp : (1 - s) • r_C1 w + s • w ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
      hConvSimp K.n (zhTetFinset t) hr_simp ⟨hw_nn, hw_sum, hw_out⟩
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    refine ⟨⟨t, ht_K, hSeg_simp⟩, ?_⟩
    dsimp only [μ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1 - s) * μ (r_C1 w) + s * μ w = (1 - s) + s * μ w
    rw [hμ_r, mul_one]

  have hr_Kbar : ∀ w ∈ K_bar,
      r_C1 w ∈ S_C1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • r_C1 w + s • w ∈ K_bar := by
    intro w hw
    have hμ_pos : 0 < μ w := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw.2
    obtain ⟨hr_S, hSeg⟩ := hr_props w hw.1 hμ_pos
    refine ⟨hr_S, fun s hs => ?_⟩
    obtain ⟨hK_seg, hμ_seg⟩ := hSeg s hs
    refine ⟨hK_seg, ?_⟩
    rw [hμ_seg]
    nlinarith [hw.2, hs.1, hs.2]

  have hSingleSimp : ∀ (m : ℕ) (s : Finset (Fin m)) (v : Fin m),
      v ∈ s → (Pi.single v (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
    intro m s v hvs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiv : i = v
      · subst hiv; rw [Pi.single_eq_same (M := fun _ => ℝ)]; norm_num
      · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) hiv]
    · rw [Finset.sum_eq_single v]
      · exact Pi.single_eq_same (M := fun _ => ℝ) v (1 : ℝ)
      · intro b _ hbv; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hbv (1 : ℝ)
      · intro hv_univ; exact False.elim (hv_univ (Finset.mem_univ v))
    · intro i hi_not_s
      refine Pi.single_eq_of_ne (M := fun _ => ℝ) (fun hEq => hi_not_s ?_) (1 : ℝ)
      rwa [hEq]

  obtain ⟨⟨v₀, hv₀_C1⟩, hWalkConn⟩ := hConnF1
  let x₀ : Fin K.n → ℝ := Pi.single v₀ (1 : ℝ)
  have hx₀_SC1 : x₀ ∈ S_C1 := by
    have hv₀_V : v₀ ∈ surf2Verts K.n F₁ := hVertsF1 ▸ hv₀_C1
    obtain ⟨_, ⟨f₀, hf₀_F1, hv₀_f₀⟩⟩ := Finset.mem_filter.mp hv₀_V
    exact ⟨f₀, hf₀_F1, hSingleSimp K.n f₀ v₀ hv₀_f₀⟩
  have hx₀_U : x₀ ∈ U_half := hSub_SU hx₀_SC1
  have hNe_Uhalf : U_half.Nonempty := ⟨x₀, hx₀_U⟩

  have hVertBridge : ∀ u : Fin K.n,
      Relation.ReflTransGen (fun a b => ∃ c ∈ F₁, a ∈ c ∧ b ∈ c) v₀ u →
      ∃ P : Set (Fin K.n → ℝ),
        IsPreconnected P ∧ P ⊆ S_C1 ∧ x₀ ∈ P ∧ Pi.single u (1 : ℝ) ∈ P := by
    intro u hRT
    induction hRT with
    | refl =>
      exact ⟨{x₀}, isPreconnected_singleton, Set.singleton_subset_iff.mpr hx₀_SC1, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨P_b, hPre_Pb, hSub_Pb, hx₀_Pb, hb_Pb⟩ := ih
      obtain ⟨f, hf_F1, hb_f, hc_f⟩ := hbc
      have hb_simp : Pi.single b (1 : ℝ) ∈ simplexCarrier K.n f := hSingleSimp K.n f b hb_f
      have hc_simp : Pi.single c (1 : ℝ) ∈ simplexCarrier K.n f := hSingleSimp K.n f c hc_f
      have hSub_f : simplexCarrier K.n f ⊆ S_C1 := fun z hz => ⟨f, hf_F1, hz⟩
      exact ⟨P_b ∪ simplexCarrier K.n f,
        hPre_Pb.union (Pi.single b (1 : ℝ)) hb_Pb hb_simp (hConvSimp K.n f).isPreconnected,
        Set.union_subset hSub_Pb hSub_f,
        Or.inl hx₀_Pb,
        Or.inr hc_simp⟩

  have hPtBridge : ∀ w ∈ U_half,
      ∃ Q : Set (Fin K.n → ℝ),
        IsPreconnected Q ∧ Q ⊆ U_half ∧ x₀ ∈ Q ∧ w ∈ Q := by
    intro w hw
    have hμ_pos : 0 < μ w := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hw.2
    obtain ⟨hr_SC1, hSeg⟩ := hr_props w hw.1 hμ_pos
    rcases hr_SC1 with ⟨f, hf_F1, hr_f⟩
    have hf_card3 : f.card = 3 := hClosedF1.2.2.1 f hf_F1
    obtain ⟨u, hu_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
    have hu_C1 : u ∈ C₁ := (hF1_props f hf_F1).1 hu_f
    obtain ⟨P_u, hPre_Pu, hSub_Pu, hx₀_Pu, hu_Pu⟩ :=
      hVertBridge u (hWalkConn v₀ hv₀_C1 u hu_C1)
    have hu_simp : Pi.single u (1 : ℝ) ∈ simplexCarrier K.n f := hSingleSimp K.n f u hu_f
    have hPre_P1 : IsPreconnected (P_u ∪ simplexCarrier K.n f) :=
      hPre_Pu.union (Pi.single u (1 : ℝ)) hu_Pu hu_simp (hConvSimp K.n f).isPreconnected
    have hSub_P1 : P_u ∪ simplexCarrier K.n f ⊆ U_half :=
      (Set.union_subset hSub_Pu (fun z hz => ⟨f, hf_F1, hz⟩)).trans hSub_SU
    have hSeg_sub_U : segment ℝ (r_C1 w) w ⊆ U_half := by
      rw [segment_eq_image ℝ (r_C1 w) w]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hK_s, hμ_s⟩ := hSeg s hs
      have hμ_gt : 1 / 2 < μ w := hw.2
      have hs_lo : 0 ≤ s := hs.1
      have hs_hi : s ≤ 1 := hs.2
      refine ⟨hK_s, ?_⟩
      change 1 / 2 < μ ((1 - s) • r_C1 w + s • w)
      rw [hμ_s]
      rcases eq_or_lt_of_le hs_lo with rfl | hs_pos
      · norm_num
      · nlinarith
    refine ⟨(P_u ∪ simplexCarrier K.n f) ∪ segment ℝ (r_C1 w) w,
      hPre_P1.union (r_C1 w) (Or.inr hr_f) (left_mem_segment ℝ (r_C1 w) w)
        (convex_segment (r_C1 w) w).isPreconnected,
      Set.union_subset hSub_P1 hSeg_sub_U,
      Or.inl (Or.inl hx₀_Pu),
      Or.inr (right_mem_segment ℝ (r_C1 w) w)⟩

  have hPre_Uhalf : IsPreconnected U_half := by
    intro U V hU hV hUV ⟨w₁, hw₁_U, hw₁_inU⟩ ⟨w₂, hw₂_U, hw₂_inV⟩
    rcases hUV hx₀_U with hx₀_inU | hx₀_inV
    · obtain ⟨Q, hPre_Q, hSub_Q, hx₀_Q, hw₂_Q⟩ := hPtBridge w₂ hw₂_U
      obtain ⟨z, hz_Q, hz_UV⟩ :=
        hPre_Q U V hU hV (hSub_Q.trans hUV) ⟨x₀, hx₀_Q, hx₀_inU⟩ ⟨w₂, hw₂_Q, hw₂_inV⟩
      exact ⟨z, hSub_Q hz_Q, hz_UV⟩
    · obtain ⟨Q, hPre_Q, hSub_Q, hx₀_Q, hw₁_Q⟩ := hPtBridge w₁ hw₁_U
      obtain ⟨z, hz_Q, hz_UV⟩ :=
        hPre_Q U V hU hV (hSub_Q.trans hUV) ⟨w₁, hw₁_Q, hw₁_inU⟩ ⟨x₀, hx₀_Q, hx₀_inV⟩
      exact ⟨z, hSub_Q hz_Q, hz_UV⟩

  
  have hCollarLaw : ∀ w ∈ K_bar, |τ_side w| = 1 - μ w := by
    rintro w ⟨⟨t, ht_K, hw_nn, hw_sum, hw_out⟩, hw_ge⟩
    have hμ_ne : ∑ v ∈ C₁, w v ≠ 0 := by
      change μ w ≠ 0
      linarith
    obtain ⟨v_c, hv_C1, hwv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ_ne
    have hv_t : v_c ∈ zhTetFinset t := by
      by_contra hv_not_t
      exact hwv_ne (hw_out v_c hv_not_t)
    have hNe_tC1 : (zhTetFinset t ∩ C₁).Nonempty := ⟨v_c, Finset.mem_inter.mpr ⟨hv_t, hv_C1⟩⟩
    have hNe_tX0 : (zhTetFinset t ∩ X₀).Nonempty :=
      ⟨v_c, Finset.mem_inter.mpr ⟨hv_t, hC1_sub_X0 hv_C1⟩⟩
    have hIso_t : zhTetFinset t ∩ X₀ = zhTetFinset t ∩ C₁ := hStarIso t ht_K hNe_tC1
    have hOut_pm : ∀ z ∈ zhTetFinset t, z ∉ C₁ → σ_side z = -1 ∨ σ_side z = 1 := by
      intro z hz_t hz_not_C1
      have hz_not_X0 : z ∉ X₀ := by
        intro hz_X0
        have hz_inter : z ∈ zhTetFinset t ∩ X₀ := Finset.mem_inter.mpr ⟨hz_t, hz_X0⟩
        rw [hIso_t] at hz_inter
        exact hz_not_C1 (Finset.mem_inter.mp hz_inter).2
      exact hSigPM t ht_K hNe_tX0 z hz_t hz_not_X0
    have hSdiff : (∑ z ∈ Finset.univ \ C₁, w z) + μ w = ∑ z : Fin K.n, w z :=
      Finset.sum_sdiff (Finset.subset_univ C₁)
    have hOutSum : ∑ z ∈ Finset.univ \ C₁, w z = 1 - μ w := by linarith [hw_sum, hSdiff]
    have h1Sub_nn : 0 ≤ 1 - μ w := by
      rw [← hOutSum]
      exact Finset.sum_nonneg (fun z _ => hw_nn z)
    by_cases hHasPos : ∃ u ∈ zhTetFinset t, u ∉ C₁ ∧ σ_side u = 1
    · rcases hHasPos with ⟨u_p, hup_t, _, hup_1⟩
      have hτ_eq : τ_side w = ∑ z ∈ Finset.univ \ C₁, w z := by
        refine Finset.sum_congr rfl (fun z hz => ?_)
        have hz_not_C1 : z ∉ C₁ := (Finset.mem_sdiff.mp hz).2
        by_cases hzt : z ∈ zhTetFinset t
        · rcases hOut_pm z hzt hz_not_C1 with h_neg | h_pos
          · exfalso
            exact hNoMix t ht_K hNe_tX0 ⟨⟨z, hzt, h_neg⟩, ⟨u_p, hup_t, hup_1⟩⟩
          · rw [h_pos]; norm_num
        · rw [hw_out z hzt, mul_zero]
      rw [hτ_eq, hOutSum, abs_of_nonneg h1Sub_nn]
    · have hτ_eq : τ_side w = -(∑ z ∈ Finset.univ \ C₁, w z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun z hz => ?_)
        have hz_not_C1 : z ∉ C₁ := (Finset.mem_sdiff.mp hz).2
        by_cases hzt : z ∈ zhTetFinset t
        · rcases hOut_pm z hzt hz_not_C1 with h_neg | h_pos
          · rw [h_neg]; ring
          · exfalso; exact hHasPos ⟨z, hzt, hz_not_C1, h_pos⟩
        · rw [hw_out z hzt, mul_zero, neg_zero]
      rw [hτ_eq, hOutSum, abs_neg, abs_of_nonneg h1Sub_nn]

  
  have hMaps_ιK : Set.MapsTo ι_K K.carrier W₁₁.carrier := by
    intro w hw
    have hmem : ι_K w ∈ ι_K '' K.carrier := ⟨w, hw, rfl⟩
    rw [hImg_K] at hmem
    exact hmem.1

  have hInj_Φι : Set.InjOn (Φ₁₁ ∘ ι_K) K.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    dsimp only [Function.comp_apply] at hEq
    have hι_eq : ι_K w₁ = ι_K w₂ := by
      calc ι_K w₁ = Φ₁₁_inv (Φ₁₁ (ι_K w₁)) := (hLeft_Φ11 _ (hMaps_ιK hw₁)).symm
        _ = Φ₁₁_inv (Φ₁₁ (ι_K w₂)) := by rw [hEq]
        _ = ι_K w₂ := hLeft_Φ11 _ (hMaps_ιK hw₂)
    exact hInj_ιK hw₁ hw₂ hι_eq

  have hStdTetInW11 : ∀ u ∈ stdTetSet3, zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier := by
    intro u ⟨hu0, hu1, hu2, husum⟩
    refine ⟨t₀, ht₀, ?_, ?_, ?_⟩
    · intro i
      unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hSingle_nn : ∀ a : Fin W₁₁.n, 0 ≤ (Pi.single a (1 : ℝ) : Fin W₁₁.n → ℝ) i := by
        intro a
        by_cases hia : i = a
        · subst hia; rw [Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hia]
      have hb0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hb0 (hSingle_nn t₀.1)) (mul_nonneg hu0 (hSingle_nn t₀.2.1)))
          (mul_nonneg hu1 (hSingle_nn t₀.2.2.1)))
        (mul_nonneg hu2 (hSingle_nn t₀.2.2.2))
    · unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hSingle_sum : ∀ a : Fin W₁₁.n, (∑ i : Fin W₁₁.n, (Pi.single a (1 : ℝ) : Fin W₁₁.n → ℝ) i) = 1 := by
        intro a
        rw [Finset.sum_eq_single a]
        · exact Pi.single_eq_same (M := fun _ => ℝ) a (1 : ℝ)
        · intro b _ hba; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hba (1 : ℝ)
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      rw [hSingle_sum, hSingle_sum, hSingle_sum, hSingle_sum]
      ring
    · intro i hi_not_t0
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi_not_t0
      rcases hi_not_t0 with ⟨hne0, hne1, hne2, hne3⟩
      unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
        Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3, mul_zero, add_zero]

  have hCompEq : W₁₁.carrier \ (ι_K '' U_half) =
      (ι_K '' (K.carrier \ U_half)) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) := by
    ext z
    constructor
    · rintro ⟨hz_W, hz_not_U⟩
      by_cases hz_open : z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)
      · right
        rcases hz_open with ⟨u, ⟨v, hv_open, rfl⟩, rfl⟩
        exact ⟨_, ⟨v, ⟨le_of_lt hv_open.1, le_of_lt hv_open.2.1, le_of_lt hv_open.2.2.1,
          le_of_lt hv_open.2.2.2⟩, rfl⟩, rfl⟩
      · left
        have hz_img : z ∈ ι_K '' K.carrier := by
          rw [hImg_K]
          exact ⟨hz_W, hz_open⟩
        rcases hz_img with ⟨w, hw_K, rfl⟩
        exact ⟨w, ⟨hw_K, fun hw_U => hz_not_U ⟨w, hw_U, rfl⟩⟩, rfl⟩
    · rintro (⟨w, ⟨hw_K, hw_not_U⟩, rfl⟩ | ⟨u, ⟨v, hv_std, rfl⟩, rfl⟩)
      · refine ⟨hMaps_ιK hw_K, ?_⟩
        rintro ⟨w', hw'_U, hEq⟩
        exact hw_not_U ((hInj_ιK hw'_U.1 hw_K hEq) ▸ hw'_U)
      · let u : R3 := (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v
        rcases hv_std with ⟨hv0, hv1, hv2, hvsum⟩
        have hu0_eq : u 0 = 3 / 16 + (1 / 4) * v 0 := by
          dsimp [u, wtBary3, BraidClosure.mkR3]; ring
        have hu1_eq : u 1 = 3 / 16 + (1 / 4) * v 1 := by
          dsimp [u, wtBary3, BraidClosure.mkR3]; ring
        have hu2_eq : u 2 = 3 / 16 + (1 / 4) * v 2 := by
          dsimp [u, wtBary3, BraidClosure.mkR3]; ring
        have hu_std : u ∈ stdTetSet3 := ⟨by linarith, by linarith, by linarith, by linarith⟩
        refine ⟨hStdTetInW11 u hu_std, ?_⟩
        rintro ⟨w', ⟨⟨t, ht_K, hw'_simp⟩, hw'_gt⟩, hEq_z⟩
        have hμ_ne : ∑ a ∈ C₁, w' a ≠ 0 := by
          change μ w' ≠ 0; linarith
        obtain ⟨a_c, ha_C1, hwa_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ_ne
        have ha_t : a_c ∈ zhTetFinset t := by
          by_contra ha_not_t
          exact hwa_ne (hw'_simp.2.2 a_c ha_not_t)
        have hNe_tX0 : (zhTetFinset t ∩ X₀).Nonempty :=
          ⟨a_c, Finset.mem_inter.mpr ⟨ha_t, hC1_sub_X0 ha_C1⟩⟩
        let v' : R3 := (1 / 3 : ℝ) • wtBary3 + (2 / 3 : ℝ) • v
        have hv'0 : v' 0 = 1 / 12 + (2 / 3) * v 0 := by
          dsimp [v', wtBary3, BraidClosure.mkR3]; ring
        have hv'1 : v' 1 = 1 / 12 + (2 / 3) * v 1 := by
          dsimp [v', wtBary3, BraidClosure.mkR3]; ring
        have hv'2 : v' 2 = 1 / 12 + (2 / 3) * v 2 := by
          dsimp [v', wtBary3, BraidClosure.mkR3]; ring
        have hv'_std : v' ∈ stdTetSet3 := ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hu_38 : u ∈ wtClosedHomTet (3 / 8) := by
          refine ⟨v', hv'_std, ?_⟩
          ext i
          fin_cases i <;> simp [u, v', wtBary3, BraidClosure.mkR3] <;> ring
        exact Set.disjoint_left.mp (hStarSafe t ht_K hNe_tX0).1
          ⟨w', hw'_simp, hEq_z⟩ ⟨u, hu_38, rfl⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCl : IsClosed stdTetSet3 :=
      (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)) continuous_const)))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl ?_
    rintro x ⟨hx0, hx1, hx2, hxsum⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0_hi : x 0 ≤ 1 := by linarith
    have hx1_hi : x 1 ≤ 1 := by linarith
    have hx2_hi : x 2 ≤ 1 := by linarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = (x 0) ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = (x 1) ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = (x 2) ^ 2 := by simp [Real.norm_eq_abs]
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hCont_ιK : Continuous ⇑ι_K := ι_K.continuous_of_finiteDimensional
  have hComp_leftArm : IsCompact (ι_K '' (K.carrier \ U_half)) := by
    have hDiffEq : K.carrier \ U_half = K.carrier ∩ {w : Fin K.n → ℝ | μ w ≤ 1 / 2} := by
      ext w
      simp only [U_half, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_inter_iff, not_and, not_lt]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, h hw⟩, fun ⟨hw, h⟩ => ⟨hw, fun _ => h⟩⟩
    rw [hDiffEq]
    exact (hComp_K.inter_right (isClosed_le hCont_μ continuous_const)).image hCont_ιK

  have hComp_rightArm : IsCompact (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) := by
    have hHomEq : wtClosedHomTet (1 / 4) =
        (fun v : R3 => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) '' stdTetSet3 := by
      ext u; simp [wtClosedHomTet, eq_comm]
    have hCont_hom : Continuous (fun v : R3 => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) :=
      (continuous_const : Continuous fun _ : R3 => (1 - (1 / 4 : ℝ)) • wtBary3).add
        ((continuous_const : Continuous fun _ : R3 => (1 / 4 : ℝ)).smul continuous_id)
    have hCont_emb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
      refine continuous_pi (fun i => ?_)
      have hFun : (fun u : R3 => zhStdTetEmbed W₁₁.n t₀ u i) =
          fun u : R3 =>
            (1 - u 0 - u 1 - u 2) * (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i +
            u 0 * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i +
            u 1 * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i +
            u 2 * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) i := by
        funext u
        unfold zhStdTetEmbed zhTetBaryComb
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hFun]
      exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub (hCont_coord 2)).mul
        continuous_const).add ((hCont_coord 0).mul continuous_const)).add
          ((hCont_coord 1).mul continuous_const)).add ((hCont_coord 2).mul continuous_const)
    rw [hHomEq]
    exact (hComp_stdTet.image hCont_hom).image hCont_emb

  have hClosed_Wcomp : IsClosed (W₁₁.carrier \ (ι_K '' U_half)) := by
    rw [hCompEq]
    exact (hComp_leftArm.union hComp_rightArm).isClosed

  let F_tor : (Fin K.n → ℝ) → Torus3 := Φ₁₁ ∘ ι_K
  let V_tor : Set Torus3 := F_tor '' U_half

  have hOpen_Vtor : IsOpen V_tor := by
    have hComplEq : V_torᶜ = Φ₁₁_inv ⁻¹' (W₁₁.carrier \ (ι_K '' U_half)) := by
      ext q
      simp only [V_tor, F_tor, Function.comp_apply, Set.mem_compl_iff, Set.mem_image,
        Set.mem_preimage, Set.mem_sdiff]
      constructor
      · intro hnot
        refine ⟨hMaps_Φ11inv (Set.mem_univ q), ?_⟩
        rintro ⟨w, hw_U, hEq⟩
        exact hnot ⟨w, hw_U, by rw [hEq, hRight_Φ11 q]⟩
      · rintro ⟨_, hnot_img⟩ ⟨w, hw_U, rfl⟩
        exact hnot_img ⟨w, hw_U, (hLeft_Φ11 (ι_K w) (hMaps_ιK hw_U.1)).symm⟩
    have hCl_Vcompl : IsClosed V_torᶜ := hComplEq ▸ hClosed_Wcomp.preimage hCont_Φ11inv
    exact isClosed_compl_iff.mp hCl_Vcompl

  
  have hCont_Ftor : ContinuousOn F_tor K_bar :=
    hCont_Φ11.comp hCont_ιK.continuousOn (fun w hw => hMaps_ιK hw.1)
  have hInj_Ftor_Kbar : Set.InjOn F_tor K_bar :=
    hInj_Φι.mono (fun w hw => hw.1)

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  let π_tor : Fin 3 → Torus3 → AddCircle (1 : ℝ) :=
    fun j p => if j.val = 0 then p.1 else if j.val = 1 then p.2.1 else p.2.2
  have hCont_π : ∀ j : Fin 3, Continuous (π_tor j) := by
    intro j
    fin_cases j <;> dsimp [π_tor]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

  have : CompactSpace ↥K_bar := isCompact_iff_compactSpace.mp hComp_Kbar
  let r_dom : ↥K_bar → (Fin K.n → ℝ) := K_bar.domRestrict r_C1
  have hCont_rdom : Continuous r_dom := continuousOn_iff_continuous_domRestrict.mp hCont_r
  let γ_hom : ↑unitInterval × ↥K_bar → ↥K_bar :=
    fun sw => ⟨(1 - (sw.1 : ℝ)) • r_dom sw.2 + (sw.1 : ℝ) • sw.2.1,
      (hr_Kbar sw.2.1 sw.2.2).2 (sw.1 : ℝ) sw.1.2⟩
  have hCont_γ : Continuous γ_hom := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hCont_rdom.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)))

  let r_res : ↥K_bar → ↥S_C1 := fun w => ⟨r_dom w, (hr_Kbar w.1 w.2).1⟩
  have hCont_rres : Continuous r_res := Continuous.subtype_mk hCont_rdom _
  let F_res : ↥K_bar → Torus3 := K_bar.domRestrict F_tor
  have hCont_Fres : Continuous F_res := continuousOn_iff_continuous_domRestrict.mp hCont_Ftor
  let ψ_res : ↥S_C1 → R3 := S_C1.domRestrict ψ₀
  have hCont_ψres : Continuous ψ_res := continuousOn_iff_continuous_domRestrict.mp hCont_ψ₀

  have hLiftCoord : ∀ j : Fin 3,
      ∃ g : ↥K_bar → ℝ, Continuous g ∧ ∀ w : ↥K_bar, q1 (g w) = π_tor j (F_tor w.1) := by
    intro j
    let H_j : C(↑unitInterval × ↥K_bar, AddCircle (1 : ℝ)) :=
      ⟨fun sw => π_tor j (F_res (γ_hom sw)), (hCont_π j).comp (hCont_Fres.comp hCont_γ)⟩
    let f0_j : C(↥K_bar, ℝ) :=
      ⟨fun w => (ψ_res (r_res w)) j, (hCont_coord j).comp (hCont_ψres.comp hCont_rres)⟩
    have hH0 : ∀ w : ↥K_bar, H_j (0, w) = q1 (f0_j w) := by
      intro w
      have hγ0 : (γ_hom (0, w)).1 = r_C1 w.1 := by
        change (1 - (0 : ℝ)) • r_C1 w.1 + (0 : ℝ) • w.1 = r_C1 w.1
        rw [sub_zero, one_smul, zero_smul, add_zero]
      have hF0 : F_res (γ_hom (0, w)) = torus3Proj (ψ₀ (r_C1 w.1)) := by
        change F_tor (γ_hom (0, w)).1 = torus3Proj (ψ₀ (r_C1 w.1))
        rw [hγ0]
        exact (hProj_ψ₀ (r_C1 w.1) (hr_Kbar w.1 w.2).1).symm
      change π_tor j (F_res (γ_hom (0, w))) = q1 ((ψ₀ (r_C1 w.1)) j)
      rw [hF0]
      fin_cases j <;> rfl
    let L_j := hc1.liftHomotopy H_j f0_j hH0
    refine ⟨fun w => L_j (1, w), L_j.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
    intro w
    have hLifts := congrFun (hc1.liftHomotopy_lifts H_j f0_j hH0) (1, w)
    dsimp only [Function.comp_apply] at hLifts
    have hγ1 : (γ_hom (1, w)).1 = w.1 := by
      change (1 - (1 : ℝ)) • r_C1 w.1 + (1 : ℝ) • w.1 = w.1
      rw [sub_self, zero_smul, one_smul, zero_add]
    rw [hLifts]
    change π_tor j (F_tor (γ_hom (1, w)).1) = π_tor j (F_tor w.1)
    rw [hγ1]

  obtain ⟨g0, hCont_g0, hLift_g0⟩ := hLiftCoord 0
  obtain ⟨g1, hCont_g1, hLift_g1⟩ := hLiftCoord 1
  obtain ⟨g2, hCont_g2, hLift_g2⟩ := hLiftCoord 2

  let Φ_sub : ↥K_bar → R3 := fun w => BraidClosure.mkR3 (g0 w) (g1 w) (g2 w)
  have hCont_Φsub : Continuous Φ_sub := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hCont_g0
    · exact hCont_g1
    · exact hCont_g2
  have hProj_Φsub : ∀ w : ↥K_bar, torus3Proj (Φ_sub w) = F_tor w.1 := by
    intro w
    have h0 : q1 (Φ_sub w 0) = (F_tor w.1).1 := hLift_g0 w
    have h1 : q1 (Φ_sub w 1) = (F_tor w.1).2.1 := hLift_g1 w
    have h2 : q1 (Φ_sub w 2) = (F_tor w.1).2.2 := hLift_g2 w
    exact Prod.ext h0 (Prod.ext h1 h2)

  let Φ_O : (Fin K.n → ℝ) → R3 := fun w => if hw : w ∈ K_bar then Φ_sub ⟨w, hw⟩ else 0
  have hΦO_eq : ∀ w (hw : w ∈ K_bar), Φ_O w = Φ_sub ⟨w, hw⟩ := by
    intro w hw; simp only [Φ_O, hw, ↓reduceDIte]
  have hCont_ΦO : ContinuousOn Φ_O K_bar := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hDomEq : K_bar.domRestrict Φ_O = Φ_sub := by
      funext w
      exact hΦO_eq w.1 w.2
    rw [hDomEq]
    exact hCont_Φsub
  have hProj_ΦO : ∀ w ∈ K_bar, torus3Proj (Φ_O w) = Φ₁₁ (ι_K w) := by
    intro w hw
    rw [hΦO_eq w hw]
    exact hProj_Φsub ⟨w, hw⟩
  have hInj_ΦO : Set.InjOn Φ_O K_bar := by
    intro w₁ hw₁ w₂ hw₂ hEq
    apply hInj_Ftor_Kbar hw₁ hw₂
    change Φ₁₁ (ι_K w₁) = Φ₁₁ (ι_K w₂)
    rw [← hProj_ΦO w₁ hw₁, ← hProj_ΦO w₂ hw₂, hEq]

  let K_tor : Set Torus3 := F_tor '' K_bar
  let K_til : Set R3 := Φ_O '' K_bar
  let U_til : Set R3 := Φ_O '' U_half
  let S_til : Set R3 := Φ_O '' S_C1

  let f_tor : ↥K_bar → ↥K_tor := fun w => ⟨F_tor w.1, ⟨w.1, w.2, rfl⟩⟩
  have hBij_ftor : Function.Bijective f_tor := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ hEq
      exact Subtype.ext (hInj_Ftor_Kbar w₁.2 w₂.2 (congrArg Subtype.val hEq))
    · rintro ⟨_, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e_tor : ↥K_bar ≃ ↥K_tor := Equiv.ofBijective f_tor hBij_ftor
  have hCont_etor : Continuous ⇑e_tor := Continuous.subtype_mk hCont_Fres _
  have hCont_etor_symm : Continuous ⇑e_tor.symm :=
    hCont_etor.continuous_symm_of_equiv_compact_to_t2

  let f_til : ↥K_bar → ↥K_til := fun w => ⟨Φ_O w.1, ⟨w.1, w.2, rfl⟩⟩
  have hBij_ftil : Function.Bijective f_til := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ hEq
      exact Subtype.ext (hInj_ΦO w₁.2 w₂.2 (congrArg Subtype.val hEq))
    · rintro ⟨_, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e_til : ↥K_bar ≃ ↥K_til := Equiv.ofBijective f_til hBij_ftil
  have hCont_etil : Continuous ⇑e_til := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_iff_continuous_domRestrict.mp hCont_ΦO)
  have hCont_etil_symm : Continuous ⇑e_til.symm :=
    hCont_etil.continuous_symm_of_equiv_compact_to_t2

  let τ_til : R3 → ℝ := fun x => if hx : x ∈ K_til then τ_side (e_til.symm ⟨x, hx⟩).1 else 0
  have hCont_τtil : ContinuousOn τ_til K_til := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hDomEq : K_til.domRestrict τ_til = fun x : ↥K_til => τ_side (e_til.symm x).1 := by
      funext x
      have hx : x.1 ∈ K_til := x.2
      simp only [Set.domRestrict, τ_til, hx, ↓reduceDIte]
    rw [hDomEq]
    exact hCont_τside.comp (continuous_subtype_val.comp hCont_etil_symm)

  have hEq_τtil : ∀ w ∈ K_bar, τ_til (Φ_O w) = τ_side w := by
    intro w hw
    have hx : Φ_O w ∈ K_til := ⟨w, hw, rfl⟩
    simp only [τ_til, hx, ↓reduceDIte]
    have hPair : (⟨Φ_O w, hx⟩ : ↥K_til) = e_til ⟨w, hw⟩ := rfl
    rw [hPair, e_til.symm_apply_apply]

  let s_sec : ↥K_tor → R3 := fun q => Φ_sub (e_tor.symm q)
  have hCont_ssec : Continuous s_sec := hCont_Φsub.comp hCont_etor_symm
  have hssec_apply : ∀ w (hw : w ∈ K_bar) (hq : F_tor w ∈ K_tor),
      s_sec ⟨F_tor w, hq⟩ = Φ_O w := by
    intro w hw hq
    have hPair : (⟨F_tor w, hq⟩ : ↥K_tor) = e_tor ⟨w, hw⟩ := rfl
    dsimp only [s_sec]
    rw [hPair, e_tor.symm_apply_apply, hΦO_eq w hw]

  have hCont_torus3Proj : Continuous torus3Proj :=
    (hc1.continuous.comp (hCont_coord 0)).prodMk
      ((hc1.continuous.comp (hCont_coord 1)).prodMk (hc1.continuous.comp (hCont_coord 2)))

  have hOpen_Util : IsOpen U_til := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨w₀, hw₀_U, rfl⟩
    have hw₀_K : w₀ ∈ K_bar := hSub_UK hw₀_U
    let q₀ : Torus3 := F_tor w₀
    have hq₀_V : q₀ ∈ V_tor := ⟨w₀, hw₀_U, rfl⟩
    have hq₀_K : q₀ ∈ K_tor := ⟨w₀, hw₀_K, rfl⟩
    let B₀ : Set R3 := {x : R3 | ∀ i : Fin 3, |x i - (Φ_O w₀) i| < 1 / 4}
    have hOpen_B₀ : IsOpen B₀ := by
      have hEq : B₀ = ⋂ i : Fin 3, {x : R3 | |x i - (Φ_O w₀) i| < 1 / 4} := by
        ext x; simp [B₀]
      rw [hEq]
      exact isOpen_iInter_of_finite
        (fun i => isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const)
    have hx₀_B₀ : Φ_O w₀ ∈ B₀ := by
      intro i
      rw [sub_self, abs_zero]
      norm_num
    have hInj_B₀ : Set.InjOn torus3Proj B₀ := by
      intro x hx y hy hProjEq
      have hq_coord : ∀ i : Fin 3, q1 (x i) = q1 (y i) := by
        intro i
        fin_cases i
        · exact congrArg Prod.fst hProjEq
        · exact congrArg (fun p : Torus3 => p.2.1) hProjEq
        · exact congrArg (fun p : Torus3 => p.2.2) hProjEq
      ext i
      have hSubZero : q1 (x i - y i) = 0 := by
        change QuotientAddGroup.mk (x i - y i) = 0
        rw [QuotientAddGroup.mk_sub]
        exact sub_eq_zero.mpr (hq_coord i)
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hSubZero
      have hk_eq : (k : ℝ) = x i - y i := by simpa using hk
      rcases abs_lt.mp (hx i) with ⟨hx_lo, hx_hi⟩
      rcases abs_lt.mp (hy i) with ⟨hy_lo, hy_hi⟩
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : (k : ℝ) < (1 : ℝ) := by linarith
      have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_eq
      norm_num at hk_eq
      linarith
    obtain ⟨W_amb, hOpen_Wamb, hPre_Wamb⟩ :=
      isOpen_induced_iff.mp (hOpen_B₀.preimage hCont_ssec)
    let W_open : Set R3 := B₀ ∩ torus3Proj ⁻¹' (V_tor ∩ W_amb)
    have hOpen_Wopen : IsOpen W_open :=
      hOpen_B₀.inter ((hOpen_Vtor.inter hOpen_Wamb).preimage hCont_torus3Proj)
    have hx₀_Wopen : Φ_O w₀ ∈ W_open := by
      refine ⟨hx₀_B₀, ?_, ?_⟩
      · rw [hProj_ΦO w₀ hw₀_K]; exact hq₀_V
      · have hMemSsec : (⟨q₀, hq₀_K⟩ : ↥K_tor) ∈ s_sec ⁻¹' B₀ := by
          change s_sec ⟨F_tor w₀, hq₀_K⟩ ∈ B₀
          rw [hssec_apply w₀ hw₀_K hq₀_K]
          exact hx₀_B₀
        rw [← hPre_Wamb] at hMemSsec
        change torus3Proj (Φ_O w₀) ∈ W_amb
        rw [hProj_ΦO w₀ hw₀_K]
        exact hMemSsec
    have hSub_Wopen : W_open ⊆ U_til := by
      rintro x ⟨hx_B₀, ⟨w, hw_U, hw_F⟩, hx_Wamb⟩
      have hw_K : w ∈ K_bar := hSub_UK hw_U
      have hq_K : F_tor w ∈ K_tor := ⟨w, hw_K, rfl⟩
      have hSubMem : (⟨F_tor w, hq_K⟩ : ↥K_tor) ∈ Subtype.val ⁻¹' W_amb := by
        change F_tor w ∈ W_amb
        rwa [hw_F]
      rw [hPre_Wamb] at hSubMem
      have hΦw_B₀ : Φ_O w ∈ B₀ := by
        rw [← hssec_apply w hw_K hq_K]
        exact hSubMem
      have hProj_w : torus3Proj (Φ_O w) = torus3Proj x :=
        (hProj_ΦO w hw_K).trans hw_F
      have hx_eq : Φ_O w = x := hInj_B₀ hΦw_B₀ hx_B₀ hProj_w
      exact ⟨w, hw_U, hx_eq⟩
    exact ⟨W_open, hSub_Wopen, hOpen_Wopen, hx₀_Wopen⟩

  have hDisj_shifts : ∀ h : ℤ × ℤ × ℤ, h ≠ (0, 0, 0) →
      Disjoint ((fun y : R3 => y + BraidClosure.mkR3 (h.1 : ℝ) (h.2.1 : ℝ) (h.2.2 : ℝ)) '' S_til) U_til := by
    intro h hh_ne
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨w₁, hw₁_S, rfl⟩, rfl⟩ ⟨w₂, hw₂_U, hEq_shift⟩
    let zVec : R3 := BraidClosure.mkR3 (h.1 : ℝ) (h.2.1 : ℝ) (h.2.2 : ℝ)
    have hIntZero : ∀ m : ℤ, (QuotientAddGroup.mk (m : ℝ) : AddCircle (1 : ℝ)) = 0 := fun m =>
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
    have hProjShift : torus3Proj (Φ_O w₁ + zVec) = torus3Proj (Φ_O w₁) := by
      have hAdd0 : q1 ((Φ_O w₁ + zVec) 0) = q1 (Φ_O w₁ 0) := by
        change (QuotientAddGroup.mk (Φ_O w₁ 0 + (h.1 : ℝ)) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (Φ_O w₁ 0)
        rw [QuotientAddGroup.mk_add, hIntZero h.1, add_zero]
      have hAdd1 : q1 ((Φ_O w₁ + zVec) 1) = q1 (Φ_O w₁ 1) := by
        change (QuotientAddGroup.mk (Φ_O w₁ 1 + (h.2.1 : ℝ)) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (Φ_O w₁ 1)
        rw [QuotientAddGroup.mk_add, hIntZero h.2.1, add_zero]
      have hAdd2 : q1 ((Φ_O w₁ + zVec) 2) = q1 (Φ_O w₁ 2) := by
        change (QuotientAddGroup.mk (Φ_O w₁ 2 + (h.2.2 : ℝ)) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (Φ_O w₁ 2)
        rw [QuotientAddGroup.mk_add, hIntZero h.2.2, add_zero]
      exact Prod.ext hAdd0 (Prod.ext hAdd1 hAdd2)
    have hw₁_K : w₁ ∈ K_bar := hSub_SK hw₁_S
    have hw₂_K : w₂ ∈ K_bar := hSub_UK hw₂_U
    have hF_eq : F_tor w₁ = F_tor w₂ := by
      change Φ₁₁ (ι_K w₁) = Φ₁₁ (ι_K w₂)
      rw [← hProj_ΦO w₁ hw₁_K, ← hProj_ΦO w₂ hw₂_K, ← hProjShift, hEq_shift]
    have hw_eq : w₁ = w₂ := hInj_Ftor_Kbar hw₁_K hw₂_K hF_eq
    subst hw_eq
    dsimp only at hEq_shift
    have hz0_vec : zVec = 0 := by
      calc zVec = (Φ_O w₁ + zVec) - Φ_O w₁ := (add_sub_cancel_left (Φ_O w₁) zVec).symm
        _ = Φ_O w₁ - Φ_O w₁ := by rw [← hEq_shift]
        _ = 0 := sub_self (Φ_O w₁)
    have hh1 : h.1 = 0 := Int.cast_eq_zero.mp (congrArg (fun u : R3 => u 0) hz0_vec)
    have hh2 : h.2.1 = 0 := Int.cast_eq_zero.mp (congrArg (fun u : R3 => u 1) hz0_vec)
    have hh3 : h.2.2 = 0 := Int.cast_eq_zero.mp (congrArg (fun u : R3 => u 2) hz0_vec)
    exact hh_ne (Prod.ext hh1 (Prod.ext hh2 hh3))

  
  refine ⟨Φ_O, τ_til,
    hComp_Kbar.image_of_continuousOn hCont_ΦO,
    hComp_SC1.image_of_continuousOn (hCont_ΦO.mono hSub_SK),
    hOpen_Util,
    hPre_Uhalf.image Φ_O (hCont_ΦO.mono hSub_UK),
    hNe_Uhalf.image Φ_O,
    Set.image_mono hSub_SU,
    Set.image_mono hSub_UK,
    hInj_Φι,
    hSub_SK,
    hProj_ΦO,
    hDisj_shifts,
    hCont_τtil,
    ?_, ?_, ?_,
    hEq_τtil⟩
  · rintro _ ⟨w, hw_Kbar, rfl⟩
    rw [hEq_τtil w hw_Kbar, hCollarLaw w hw_Kbar]
    linarith [hw_Kbar.2]
  · rintro _ ⟨w, hw_Kbar, rfl⟩
    constructor
    · intro h0
      rw [hEq_τtil w hw_Kbar] at h0
      have hLaw := hCollarLaw w hw_Kbar
      rw [h0, abs_zero] at hLaw
      have hμ1 : μ w = 1 := by linarith
      exact ⟨w, (hSC1_iff w).mpr ⟨hw_Kbar.1, hμ1⟩, rfl⟩
    · rintro ⟨w', hw'_S, hEq_w⟩
      have hw'_eq : w' = w := hInj_ΦO (hSub_SK hw'_S) hw_Kbar hEq_w
      subst hw'_eq
      have hμ1 : μ w' = 1 := ((hSC1_iff w').mp hw'_S).2
      have hLaw := hCollarLaw w' hw_Kbar
      rw [hμ1, sub_self] at hLaw
      rw [hEq_τtil w' hw_Kbar]
      exact abs_eq_zero.mp hLaw
  · rintro _ ⟨⟨w, hw_Kbar, rfl⟩, hx_not_U⟩
    have hw_not_U : w ∉ U_half := fun hw_U => hx_not_U ⟨w, hw_U, rfl⟩
    have hμ_le : μ w ≤ 1 / 2 := by
      by_contra hgt
      exact hw_not_U ⟨hw_Kbar.1, not_le.mp hgt⟩
    have hμ_half : μ w = 1 / 2 := le_antisymm hμ_le hw_Kbar.2
    have hAbsHalf : |τ_til (Φ_O w)| = 1 / 2 := by
      rw [hEq_τtil w hw_Kbar, hCollarLaw w hw_Kbar, hμ_half]
      norm_num
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hAbsHalf


theorem fc1s1_pontryagin_thom_periodic_mod2_sep : ∀ (K_til U_til S_til : Set R3) (τ_til : R3 → ℝ),
      IsCompact K_til →
      IsCompact S_til →
      IsOpen U_til →
      IsPreconnected U_til →
      U_til.Nonempty →
      S_til ⊆ U_til →
      U_til ⊆ K_til →
      (∀ h : ℤ × ℤ × ℤ, h ≠ (0, 0, 0) →
        Disjoint ((fun y : R3 => y + BraidClosure.mkR3 (h.1 : ℝ) (h.2.1 : ℝ) (h.2.2 : ℝ)) '' S_til) U_til) →
      ContinuousOn τ_til K_til →
      (∀ x ∈ K_til, |τ_til x| ≤ 1 / 2) →
      (∀ x ∈ K_til, τ_til x = 0 ↔ x ∈ S_til) →
      (∀ x ∈ K_til \ U_til, τ_til x = 1 / 2 ∨ τ_til x = -(1 / 2)) →
      ∃ (ε_tor : Torus3 → ZMod 2) (c_neg : ZMod 2),
        ContinuousOn ε_tor ((torus3Proj '' S_til)ᶜ) ∧
        (∀ x ∈ U_til, τ_til x < 0 → ε_tor (torus3Proj x) = c_neg) ∧
        (∀ x ∈ U_til, 0 < τ_til x → ε_tor (torus3Proj x) = c_neg + 1) :=
by
  classical
  intro K_til U_til S_til τ_til
    hComp_K hComp_S hOpen_U hPre_U hNe_U
    hSub_SU hSub_UK hDisj_shifts
    hCont_τ hAbs_τ hZero_τ hBdry_τ
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hq1_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ n : ℤ, (n : ℝ) = a := by
    intro a
    simpa [q1, zsmul_one] using (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := a))
  have hq1_sub : ∀ a b : ℝ, q1 (a - b) = q1 a - q1 b :=
    fun a b => QuotientAddGroup.mk_sub _ a b
  have hHalf_eq : q1 (-(1 / 2 : ℝ)) = q1 (1 / 2 : ℝ) := by
    refine sub_eq_zero.mp ?_
    rw [← hq1_sub]
    exact (hq1_zero_iff _).mpr ⟨-1, by norm_num⟩
  let g : R3 → AddCircle (1 : ℝ) := fun x =>
    if x ∈ K_til then q1 (τ_til x) else q1 (1 / 2 : ℝ)
  have hContOn_g_K : ContinuousOn g K_til := by
    refine (hCont_q1.comp_continuousOn hCont_τ).congr ?_
    intro x hx
    simp [g, hx]
  have hContOn_g_Uc : ContinuousOn g (U_tilᶜ) := by
    refine (continuousOn_const : ContinuousOn (fun _ : R3 => q1 (1 / 2 : ℝ)) (U_tilᶜ)).congr ?_
    intro x hx
    by_cases hxK : x ∈ K_til
    · have hx_diff : x ∈ K_til \ U_til := ⟨hxK, hx⟩
      rcases hBdry_τ x hx_diff with hpos | hneg
      · simp only [g, hxK, ↓reduceIte, hpos]
      · simp only [g, hxK, ↓reduceIte, hneg, hHalf_eq]
    · simp only [g, hxK, ↓reduceIte]
  have hUnion_KUc : K_til ∪ U_tilᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hxU : x ∈ U_til
    · exact Or.inl (hSub_UK hxU)
    · exact Or.inr hxU
  have hCont_g : Continuous g := by
    rw [← continuousOn_univ, ← hUnion_KUc]
    exact ContinuousOn.union_of_isClosed hContOn_g_K hContOn_g_Uc
      hComp_K.isClosed (isClosed_compl_iff.mpr hOpen_U)
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (g 0)
  let f_const : C(R3, ℝ) := ⟨fun _ => r₀, continuous_const⟩
  let H_hom : C(↑unitInterval × R3, AddCircle (1 : ℝ)) :=
    ⟨fun p => g ((p.1 : ℝ) • p.2),
     hCont_g.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)⟩
  have hH0 : ∀ x : R3, H_hom (0, x) = q1 (f_const x) := by
    intro x
    change g (((0 : unitInterval) : ℝ) • x) = QuotientAddGroup.mk r₀
    simp [hr₀]
  let H_lift := hc1.liftHomotopy H_hom f_const hH0
  let g_til : R3 → ℝ := fun x => H_lift ((1 : unitInterval), x)
  have hCont_gtil : Continuous g_til :=
    H_lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hLift_gtil : ∀ x : R3, q1 (g_til x) = g x := by
    intro x
    have hEq : q1 (g_til x) = H_hom ((1 : unitInterval), x) :=
      congrFun (hc1.liftHomotopy_lifts H_hom f_const hH0) ((1 : unitInterval), x)
    have h1 : H_hom ((1 : unitInterval), x) = g x := by
      change g (((1 : unitInterval) : ℝ) • x) = g x
      simp
    exact hEq.trans h1
  have hInt_g : ∀ x : R3, (∃ k : ℤ, g_til x = (k : ℝ)) ↔ x ∈ S_til := by
    intro x
    constructor
    · rintro ⟨k, hk⟩
      have hg_zero : g x = 0 := by
        rw [← hLift_gtil x, hk]
        exact (hq1_zero_iff _).mpr ⟨k, rfl⟩
      by_cases hxK : x ∈ K_til
      · simp only [g, hxK, ↓reduceIte] at hg_zero
        obtain ⟨n, hn⟩ := (hq1_zero_iff (τ_til x)).mp hg_zero
        have habs : |(n : ℝ)| ≤ 1 / 2 := by
          rw [hn]
          exact hAbs_τ x hxK
        rcases abs_le.mp habs with ⟨hlo, hhi⟩
        have hn_gt : ((-1 : ℤ) : ℝ) < (n : ℝ) := by norm_num; linarith
        have hn_lt : (n : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
        have hn_gt' : -1 < n := by exact_mod_cast hn_gt
        have hn_lt' : n < 1 := by exact_mod_cast hn_lt
        have hn0 : n = 0 := by omega
        have hτ0 : τ_til x = 0 := by
          rw [← hn, hn0]
          norm_num
        exact (hZero_τ x hxK).mp hτ0
      · simp only [g, hxK, ↓reduceIte] at hg_zero
        obtain ⟨n, hn⟩ := (hq1_zero_iff (1 / 2 : ℝ)).mp hg_zero
        have h2n : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
          push_cast
          linarith
        have h2n_int : 2 * n = 1 := by exact_mod_cast h2n
        omega
    · intro hxS
      have hxK : x ∈ K_til := hSub_UK (hSub_SU hxS)
      have hτ0 : τ_til x = 0 := (hZero_τ x hxK).mpr hxS
      have hq0 : q1 (g_til x) = 0 := by
        rw [hLift_gtil x]
        simp [g, hxK, hτ0, q1]
      obtain ⟨k, hk⟩ := (hq1_zero_iff (g_til x)).mp hq0
      exact ⟨k, hk.symm⟩
  have hDiff_g : ∀ x ∈ U_til, ∃ k : ℤ, g_til x - τ_til x = (k : ℝ) := by
    intro x hxU
    have hxK : x ∈ K_til := hSub_UK hxU
    have hq0 : q1 (g_til x - τ_til x) = 0 := by
      rw [hq1_sub, hLift_gtil x]
      simp [g, hxK]
    obtain ⟨k, hk⟩ := (hq1_zero_iff (g_til x - τ_til x)).mp hq0
    exact ⟨k, hk.symm⟩
  have hContFloor : ContinuousOn (fun w : R3 => Int.floor (g_til w)) (S_tilᶜ) := by
    intro z hz
    let m : ℤ := Int.floor (g_til z)
    have hm_le : (m : ℝ) ≤ g_til z := Int.floor_le (g_til z)
    have hm_lt1 : g_til z < (m : ℝ) + 1 := Int.lt_floor_add_one (g_til z)
    have hm_ne : (m : ℝ) ≠ g_til z := by
      intro hEq
      exact hz ((hInt_g z).mp ⟨m, hEq.symm⟩)
    have hm_lt : (m : ℝ) < g_til z := lt_of_le_of_ne hm_le hm_ne
    let O_z : Set R3 := {w : R3 | (m : ℝ) < g_til w ∧ g_til w < (m : ℝ) + 1}
    have hOpen_Oz : IsOpen O_z :=
      (isOpen_lt continuous_const hCont_gtil).inter (isOpen_lt hCont_gtil continuous_const)
    have hz_Oz : z ∈ O_z := ⟨hm_lt, hm_lt1⟩
    have hEq_Oz : ∀ w ∈ O_z, Int.floor (g_til w) = m :=
      fun w hw => Int.floor_eq_iff.mpr ⟨le_of_lt hw.1, hw.2⟩
    exact ((continuousAt_const : ContinuousAt (fun _ : R3 => m) z).congr
      (Filter.eventuallyEq_of_mem (hOpen_Oz.mem_nhds hz_Oz)
        (fun w hw => (hEq_Oz w hw).symm))).continuousWithinAt
  obtain ⟨R₀, hK_ball⟩ := hComp_K.isBounded.subset_ball (0 : R3)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hK_in_R : ∀ x ∈ K_til, ∀ i : Fin 3, |x i| < R := by
    intro x hxK i
    have hnorm : ‖x‖ < R₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hK_ball hxK
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact lt_of_le_of_lt hcoord (lt_of_lt_of_le hnorm (le_max_left R₀ 1))
  let E_out : Set R3 := {y : R3 | ∃ i : Fin 3, R ≤ |y i|}
  have hEout_sub_Sc : E_out ⊆ S_tilᶜ := by
    rintro y ⟨i, hi⟩ hyS
    have hlt : |y i| < R := hK_in_R y (hSub_UK (hSub_SU hyS)) i
    linarith
  let H_pos : Fin 3 → Set R3 := fun i => {y : R3 | R ≤ y i}
  let H_neg : Fin 3 → Set R3 := fun i => {y : R3 | y i ≤ -R}
  have hPre_pos : ∀ i : Fin 3, IsPreconnected (H_pos i) := by
    intro i
    refine (?_ : Convex ℝ (H_pos i)).isPreconnected
    intro x hx y hy a b ha hb hab
    change R ≤ (a • x + b • y) i
    have hlin : (a • x + b • y) i = a * x i + b * y i := by simp
    rw [hlin]
    have hx' : R ≤ x i := hx
    have hy' : R ≤ y i := hy
    calc R = (a + b) * R := by rw [hab, one_mul]
      _ = a * R + b * R := by ring
      _ ≤ a * x i + b * y i :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  have hPre_neg : ∀ i : Fin 3, IsPreconnected (H_neg i) := by
    intro i
    refine (?_ : Convex ℝ (H_neg i)).isPreconnected
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) i ≤ -R
    have hlin : (a • x + b • y) i = a * x i + b * y i := by simp
    rw [hlin]
    have hx' : x i ≤ -R := hx
    have hy' : y i ≤ -R := hy
    calc a * x i + b * y i
        ≤ a * (-R) + b * (-R) :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * (-R) := by ring
      _ = -R := by rw [hab, one_mul]
  have hPre_1 : IsPreconnected (H_pos 0 ∪ H_pos 1) := by
    refine (hPre_pos 0).union (BraidClosure.mkR3 R R 0) ?_ ?_ (hPre_pos 1)
    · simp [H_pos, BraidClosure.mkR3]
    · simp [H_pos, BraidClosure.mkR3]
  have hPre_2 : IsPreconnected ((H_pos 0 ∪ H_pos 1) ∪ H_neg 0) := by
    refine hPre_1.union (BraidClosure.mkR3 (-R) R 0) ?_ ?_ (hPre_neg 0)
    · right; simp [H_pos, BraidClosure.mkR3]
    · simp [H_neg, BraidClosure.mkR3]
  have hPre_3 : IsPreconnected (((H_pos 0 ∪ H_pos 1) ∪ H_neg 0) ∪ H_neg 1) := by
    refine hPre_2.union (BraidClosure.mkR3 (-R) (-R) 0) ?_ ?_ (hPre_neg 1)
    · right; simp [H_neg, BraidClosure.mkR3]
    · simp [H_neg, BraidClosure.mkR3]
  have hPre_4 : IsPreconnected ((((H_pos 0 ∪ H_pos 1) ∪ H_neg 0) ∪ H_neg 1) ∪ H_pos 2) := by
    refine hPre_3.union (BraidClosure.mkR3 R 0 R) ?_ ?_ (hPre_pos 2)
    · left; left; left; simp [H_pos, BraidClosure.mkR3]
    · simp [H_pos, BraidClosure.mkR3]
  have hPre_5 : IsPreconnected
      (((((H_pos 0 ∪ H_pos 1) ∪ H_neg 0) ∪ H_neg 1) ∪ H_pos 2) ∪ H_neg 2) := by
    refine hPre_4.union (BraidClosure.mkR3 R 0 (-R)) ?_ ?_ (hPre_neg 2)
    · left; left; left; left; simp [H_pos, BraidClosure.mkR3]
    · simp [H_neg, BraidClosure.mkR3]
  have hEout_eq :
      E_out = (((((H_pos 0 ∪ H_pos 1) ∪ H_neg 0) ∪ H_neg 1) ∪ H_pos 2) ∪ H_neg 2) := by
    ext y
    simp only [E_out, H_pos, H_neg, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> dsimp at hi
      · rcases le_abs.mp hi with hp | hn
        · left; left; left; left; left; exact hp
        · left; left; left; right; linarith
      · rcases le_abs.mp hi with hp | hn
        · left; left; left; left; right; exact hp
        · left; left; right; linarith
      · rcases le_abs.mp hi with hp | hn
        · left; right; exact hp
        · right; linarith
    · rintro (((((h0p | h1p) | h0n) | h1n) | h2p) | h2n)
      · exact ⟨0, le_trans h0p (le_abs_self _)⟩
      · exact ⟨1, le_trans h1p (le_abs_self _)⟩
      · exact ⟨0, le_trans (by linarith) (neg_le_abs _)⟩
      · exact ⟨1, le_trans (by linarith) (neg_le_abs _)⟩
      · exact ⟨2, le_trans h2p (le_abs_self _)⟩
      · exact ⟨2, le_trans (by linarith) (neg_le_abs _)⟩
  have hPre_Eout : IsPreconnected E_out := by
    rw [hEout_eq]
    exact hPre_5
  let p_out : R3 := BraidClosure.mkR3 R 0 0
  have hp_out : p_out ∈ E_out :=
    ⟨0, by simp [p_out, BraidClosure.mkR3, abs_of_pos hR_pos]⟩
  let m_out : ℤ := Int.floor (g_til p_out)
  have hFloor_Eout : ∀ y ∈ E_out, Int.floor (g_til y) = m_out :=
    fun y hy => hPre_Eout.constant (hContFloor.mono hEout_sub_Sc) hy hp_out
  let δ_fn : R3 → ℝ := fun x => g_til x - τ_til x
  have hCont_δ : ContinuousOn δ_fn U_til :=
    hCont_gtil.continuousOn.sub (hCont_τ.mono hSub_UK)
  have hFloor_δ_eq : ∀ x ∈ U_til, (Int.floor (δ_fn x) : ℝ) = δ_fn x := by
    intro x hxU
    obtain ⟨k, hk⟩ := hDiff_g x hxU
    dsimp only [δ_fn] at hk ⊢
    rw [hk, Int.floor_intCast]
  have hContFloor_δ : ContinuousOn (fun x : R3 => Int.floor (δ_fn x)) U_til := by
    intro x₀ hx₀
    have hAt_δ : ContinuousAt δ_fn x₀ := hCont_δ.continuousAt (hOpen_U.mem_nhds hx₀)
    have hBall_mem : (U_til ∩ δ_fn ⁻¹' Metric.ball (δ_fn x₀) (1 / 2)) ∈ nhds x₀ :=
      Filter.inter_mem (hOpen_U.mem_nhds hx₀)
        (hAt_δ.preimage_mem_nhds (Metric.ball_mem_nhds (δ_fn x₀) (by norm_num)))
    have hEq_V : ∀ x ∈ U_til ∩ δ_fn ⁻¹' Metric.ball (δ_fn x₀) (1 / 2),
        Int.floor (δ_fn x) = Int.floor (δ_fn x₀) := by
      rintro x ⟨hxU, hxBall⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxBall
      rw [← hFloor_δ_eq x hxU, ← hFloor_δ_eq x₀ hx₀] at hxBall
      rcases abs_lt.mp hxBall with ⟨hlo, hhi⟩
      have hgt : ((-1 : ℤ) : ℝ) < ((Int.floor (δ_fn x) - Int.floor (δ_fn x₀) : ℤ) : ℝ) := by
        push_cast; linarith
      have hlt : ((Int.floor (δ_fn x) - Int.floor (δ_fn x₀) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hgt' : -1 < Int.floor (δ_fn x) - Int.floor (δ_fn x₀) := by exact_mod_cast hgt
      have hlt' : Int.floor (δ_fn x) - Int.floor (δ_fn x₀) < 1 := by exact_mod_cast hlt
      omega
    exact ((continuousAt_const : ContinuousAt (fun _ : R3 => Int.floor (δ_fn x₀)) x₀).congr
      (Filter.eventuallyEq_of_mem hBall_mem (fun x hx => (hEq_V x hx).symm))).continuousWithinAt
  obtain ⟨x_base, hx_base⟩ := hNe_U
  let m₀ : ℤ := Int.floor (δ_fn x_base)
  have hgtil_U : ∀ x ∈ U_til, g_til x = (m₀ : ℝ) + τ_til x := by
    intro x hxU
    have hfl : Int.floor (δ_fn x) = m₀ :=
      hPre_U.constant hContFloor_δ hxU hx_base
    have hd : δ_fn x = (m₀ : ℝ) := by
      rw [← hFloor_δ_eq x hxU, hfl]
    dsimp only [δ_fn] at hd
    linarith
  let b_pt : R3 → ZMod 2 := fun y => ((Int.floor (g_til y) - m_out : ℤ) : ZMod 2)
  let c₀ : ZMod 2 := (((m₀ - 1) - m_out : ℤ) : ZMod 2)
  have hCont_b : ContinuousOn b_pt (S_tilᶜ) :=
    (continuous_of_discreteTopology : Continuous (fun k : ℤ => ((k - m_out : ℤ) : ZMod 2))).comp_continuousOn
      hContFloor
  have hOut_b : ∀ y : R3, (∃ i : Fin 3, R ≤ |y i|) → b_pt y = 0 := by
    intro y hy
    dsimp only [b_pt]
    rw [hFloor_Eout y hy, sub_self, Int.cast_zero]
  have hNeg_b : ∀ x ∈ U_til, τ_til x < 0 → b_pt x = c₀ := by
    intro x hxU hlt
    have habs : |τ_til x| ≤ 1 / 2 := hAbs_τ x (hSub_UK hxU)
    have hlo_τ : -(1 / 2 : ℝ) ≤ τ_til x := (abs_le.mp habs).1
    have hfl : Int.floor (g_til x) = m₀ - 1 := by
      rw [Int.floor_eq_iff, hgtil_U x hxU]
      push_cast
      constructor <;> linarith
    dsimp only [b_pt, c₀]
    rw [hfl]
  have hPos_b : ∀ x ∈ U_til, 0 < τ_til x → b_pt x = c₀ + 1 := by
    intro x hxU hgt
    have habs : |τ_til x| ≤ 1 / 2 := hAbs_τ x (hSub_UK hxU)
    have hhi_τ : τ_til x ≤ 1 / 2 := (abs_le.mp habs).2
    have hfl : Int.floor (g_til x) = m₀ := by
      rw [Int.floor_eq_iff, hgtil_U x hxU]
      constructor <;> linarith
    dsimp only [b_pt, c₀]
    rw [hfl]
    push_cast
    ring
  let zVec : ℤ × ℤ × ℤ → R3 := fun h => BraidClosure.mkR3 (h.1 : ℝ) (h.2.1 : ℝ) (h.2.2 : ℝ)
  have hzVec_zero : zVec (0, 0, 0) = 0 := by
    ext i; fin_cases i <;> simp [zVec, BraidClosure.mkR3]
  have hzVec_add : ∀ h k : ℤ × ℤ × ℤ, zVec (h + k) = zVec h + zVec k := by
    intro h k
    ext i; fin_cases i <;> simp [zVec, BraidClosure.mkR3]
  have hb_supp : ∀ w : R3, b_pt w ≠ 0 → ∀ i : Fin 3, |w i| < R := by
    intro w hne i
    by_contra hge
    exact hne (hOut_b w ⟨i, not_lt.mp hge⟩)
  let N_R : ℤ := Int.ceil R + 2
  have hNR_ge : R + 2 ≤ (N_R : ℝ) := by
    dsimp only [N_R]
    push_cast
    linarith [Int.le_ceil R]
  have hNR_pos : 0 < N_R := by
    have hpos_real : ((0 : ℤ) : ℝ) < (N_R : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hpos_real
  let box : R3 → Finset (ℤ × ℤ × ℤ) := fun x =>
    Finset.Icc (Int.floor (x 0) - N_R) (Int.floor (x 0) + N_R) ×ˢ
      (Finset.Icc (Int.floor (x 1) - N_R) (Int.floor (x 1) + N_R) ×ˢ
        Finset.Icc (Int.floor (x 2) - N_R) (Int.floor (x 2) + N_R))
  let ε_hat : R3 → ZMod 2 := fun y => ∑ h ∈ box y, b_pt (y - zVec h)
  have h1D_box : ∀ (u v : ℝ) (m : ℤ), |v - u| < 1 / 2 → |v - (m : ℝ)| < R →
      m ∈ Finset.Icc (Int.floor u - N_R) (Int.floor u + N_R) := by
    intro u v m hvu hvm
    rcases abs_lt.mp hvu with ⟨hvu1, hvu2⟩
    rcases abs_lt.mp hvm with ⟨hvm1, hvm2⟩
    have hfl_le : (Int.floor u : ℝ) ≤ u := Int.floor_le u
    have hfl_lt : u < (Int.floor u : ℝ) + 1 := Int.lt_floor_add_one u
    have hlo_real : ((Int.floor u - N_R : ℤ) : ℝ) < (m : ℝ) := by
      push_cast; linarith
    have hhi_real : (m : ℝ) < ((Int.floor u + N_R : ℤ) : ℝ) := by
      push_cast; linarith
    have hlo_int : Int.floor u - N_R < m := by exact_mod_cast hlo_real
    have hhi_int : m < Int.floor u + N_R := by exact_mod_cast hhi_real
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hNear_box : ∀ (x₀ y : R3) (h : ℤ × ℤ × ℤ),
      (∀ i : Fin 3, |y i - x₀ i| < 1 / 2) → b_pt (y - zVec h) ≠ 0 → h ∈ box x₀ := by
    intro x₀ y h hnear hne
    have hsupp := hb_supp (y - zVec h) hne
    have h0 : |y 0 - (h.1 : ℝ)| < R := by simpa [zVec, BraidClosure.mkR3] using hsupp 0
    have h1 : |y 1 - (h.2.1 : ℝ)| < R := by simpa [zVec, BraidClosure.mkR3] using hsupp 1
    have h2 : |y 2 - (h.2.2 : ℝ)| < R := by simpa [zVec, BraidClosure.mkR3] using hsupp 2
    exact Finset.mem_product.mpr ⟨h1D_box (x₀ 0) (y 0) h.1 (hnear 0) h0,
      Finset.mem_product.mpr ⟨h1D_box (x₀ 1) (y 1) h.2.1 (hnear 1) h1,
        h1D_box (x₀ 2) (y 2) h.2.2 (hnear 2) h2⟩⟩
  have hActive_self : ∀ (y : R3) (h : ℤ × ℤ × ℤ), b_pt (y - zVec h) ≠ 0 → h ∈ box y :=
    fun y h hne => hNear_box y y h (fun i => by simp) hne
  have hWin_indep : ∀ (y : R3) (B : Finset (ℤ × ℤ × ℤ)),
      (∀ h : ℤ × ℤ × ℤ, b_pt (y - zVec h) ≠ 0 → h ∈ B) →
      ε_hat y = ∑ h ∈ B, b_pt (y - zVec h) := by
    intro y B hB
    have h1 : (∑ h ∈ box y, b_pt (y - zVec h)) = ∑ h ∈ box y ∪ B, b_pt (y - zVec h) :=
      Finset.sum_subset Finset.subset_union_left
        (fun h _ hh => by_contra fun hne => hh (hActive_self y h hne))
    have h2 : (∑ h ∈ B, b_pt (y - zVec h)) = ∑ h ∈ box y ∪ B, b_pt (y - zVec h) :=
      Finset.sum_subset Finset.subset_union_right
        (fun h _ hh => by_contra fun hne => hh (hB h hne))
    exact h1.trans h2.symm
  have hPer : ∀ (x : R3) (k : ℤ × ℤ × ℤ), ε_hat (x + zVec k) = ε_hat x := by
    intro x k
    let B_sh : Finset (ℤ × ℤ × ℤ) := (box x).image (fun h => h + k)
    have hShift_eq : ∀ h : ℤ × ℤ × ℤ, (x + zVec k) - zVec (h + k) = x - zVec h := by
      intro h
      rw [hzVec_add]
      abel
    have hAct_sh : ∀ h' : ℤ × ℤ × ℤ, b_pt ((x + zVec k) - zVec h') ≠ 0 → h' ∈ B_sh := by
      intro h' hne
      have heq : (x + zVec k) - zVec h' = x - zVec (h' - k) := by
        have hsub : (h' - k) + k = h' := sub_add_cancel h' k
        rw [← hShift_eq (h' - k), hsub]
      rw [heq] at hne
      exact Finset.mem_image.mpr ⟨h' - k, hActive_self x (h' - k) hne, sub_add_cancel h' k⟩
    rw [hWin_indep (x + zVec k) B_sh hAct_sh]
    rw [Finset.sum_image (fun h₁ _ h₂ _ heq => add_right_cancel heq)]
    exact Finset.sum_congr rfl (fun h _ => by rw [hShift_eq h])
  have hOpen_Sc : IsOpen (S_tilᶜ) := isOpen_compl_iff.mpr hComp_S.isClosed
  have hLoc_b : ∀ z ∈ S_tilᶜ, ∃ V : Set R3, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V, b_pt w = b_pt z := by
    intro z hz
    have hAt : ContinuousAt b_pt z := hCont_b.continuousAt (hOpen_Sc.mem_nhds hz)
    have hMem : b_pt ⁻¹' {b_pt z} ∈ nhds z :=
      hAt.preimage_mem_nhds ((isOpen_discrete ({b_pt z} : Set (ZMod 2))).mem_nhds rfl)
    obtain ⟨V, hV_sub, hV_open, hz_V⟩ := mem_nhds_iff.mp hMem
    exact ⟨V, hV_open, hz_V, fun w hw => hV_sub hw⟩
  have hLoc_εhat : ∀ x₀ : R3, (∀ h : ℤ × ℤ × ℤ, x₀ - zVec h ∈ S_tilᶜ) →
      ∃ W₀ : Set R3, IsOpen W₀ ∧ x₀ ∈ W₀ ∧ ∀ y ∈ W₀, ε_hat y = ε_hat x₀ := by
    intro x₀ hx₀
    choose V_fn hV_open hx_V hV_eq using fun h : ℤ × ℤ × ℤ => hLoc_b (x₀ - zVec h) (hx₀ h)
    let W_near : Set R3 := ⋂ i : Fin 3, {y : R3 | |y i - x₀ i| < 1 / 2}
    let W_val : Set R3 := ⋂ h ∈ box x₀, {y : R3 | y - zVec h ∈ V_fn h}
    have hOpen_near : IsOpen W_near := by
      refine isOpen_iInter_of_finite (fun i => ?_)
      exact isOpen_lt
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).sub continuous_const).abs)
        continuous_const
    have hOpen_val : IsOpen W_val :=
      isOpen_biInter_finset (fun h _ => (hV_open h).preimage (continuous_id.sub continuous_const))
    refine ⟨W_near ∩ W_val, hOpen_near.inter hOpen_val, ?_, ?_⟩
    · refine ⟨Set.mem_iInter.mpr (fun i => by simp), ?_⟩
      exact Set.mem_iInter₂.mpr (fun h _ => hx_V h)
    · rintro y ⟨hy_near, hy_val⟩
      have hnear_y : ∀ i : Fin 3, |y i - x₀ i| < 1 / 2 :=
        fun i => Set.mem_iInter.mp hy_near i
      rw [hWin_indep y (box x₀) (fun h hne => hNear_box x₀ y h hnear_y hne)]
      refine Finset.sum_congr rfl (fun h hh => ?_)
      exact hV_eq h (y - zVec h) (Set.mem_iInter₂.mp hy_val h hh)
  let M_big : ℤ := 2 * N_R
  let I_big : Finset ℤ := Finset.Icc (-M_big) M_big
  let B_big : Finset (ℤ × ℤ × ℤ) := I_big ×ˢ (I_big ×ˢ I_big)
  have h0_mem_Bbig : ((0, 0, 0) : ℤ × ℤ × ℤ) ∈ B_big := by
    have h0_I : (0 : ℤ) ∈ I_big := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_product.mpr ⟨h0_I, Finset.mem_product.mpr ⟨h0_I, h0_I⟩⟩
  have h1D_big : ∀ (v : ℝ) (m : ℤ), |v| < R → |v - (m : ℝ)| < R → m ∈ I_big := by
    intro v m hv hvm
    rcases abs_lt.mp hv with ⟨hv1, hv2⟩
    rcases abs_lt.mp hvm with ⟨hvm1, hvm2⟩
    have hlo_real : ((-M_big : ℤ) : ℝ) < (m : ℝ) := by
      dsimp only [M_big]; push_cast; linarith
    have hhi_real : (m : ℝ) < (M_big : ℝ) := by
      dsimp only [M_big]; push_cast; linarith
    have hlo_int : -M_big < m := by exact_mod_cast hlo_real
    have hhi_int : m < M_big := by exact_mod_cast hhi_real
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let rem_fn : R3 → ZMod 2 := fun x => ∑ h ∈ B_big.erase (0, 0, 0), b_pt (x - zVec h)
  have hεhat_split : ∀ x ∈ U_til, ε_hat x = b_pt x + rem_fn x := by
    intro x hxU
    have hxR : ∀ i : Fin 3, |x i| < R := hK_in_R x (hSub_UK hxU)
    have hAct_big : ∀ h : ℤ × ℤ × ℤ, b_pt (x - zVec h) ≠ 0 → h ∈ B_big := by
      intro h hne
      have hsupp := hb_supp (x - zVec h) hne
      have h0 : |x 0 - (h.1 : ℝ)| < R := by simpa [zVec, BraidClosure.mkR3] using hsupp 0
      have h1 : |x 1 - (h.2.1 : ℝ)| < R := by simpa [zVec, BraidClosure.mkR3] using hsupp 1
      have h2 : |x 2 - (h.2.2 : ℝ)| < R := by simpa [zVec, BraidClosure.mkR3] using hsupp 2
      exact Finset.mem_product.mpr ⟨h1D_big (x 0) h.1 (hxR 0) h0,
        Finset.mem_product.mpr ⟨h1D_big (x 1) h.2.1 (hxR 1) h1,
          h1D_big (x 2) h.2.2 (hxR 2) h2⟩⟩
    rw [hWin_indep x B_big hAct_big]
    rw [← Finset.add_sum_erase B_big (fun h => b_pt (x - zVec h)) h0_mem_Bbig]
    rw [hzVec_zero, sub_zero]
  have hCont_rem : ContinuousOn rem_fn U_til := by
    refine continuousOn_finsetSum (B_big.erase (0, 0, 0)) (fun h hh => ?_)
    have hne : h ≠ (0, 0, 0) := (Finset.mem_erase.mp hh).1
    refine hCont_b.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro x hxU hxS
    have hx_img : x ∈ (fun y : R3 => y + zVec h) '' S_til :=
      ⟨x - zVec h, hxS, sub_add_cancel x (zVec h)⟩
    exact Set.disjoint_left.mp (hDisj_shifts h hne) hx_img hxU
  let c_rem : ZMod 2 := rem_fn x_base
  have hεhat_U : ∀ x ∈ U_til, ε_hat x = b_pt x + c_rem := by
    intro x hxU
    rw [hεhat_split x hxU, hPre_U.constant hCont_rem hxU hx_base]
  let sec1 : AddCircle (1 : ℝ) → ℝ := fun a =>
    Classical.choose (QuotientAddGroup.mk_surjective a)
  have hsec1 : ∀ a : AddCircle (1 : ℝ), q1 (sec1 a) = a :=
    fun a => Classical.choose_spec (QuotientAddGroup.mk_surjective a)
  let sec3 : Torus3 → R3 := fun q =>
    BraidClosure.mkR3 (sec1 q.1) (sec1 q.2.1) (sec1 q.2.2)
  have hsec3 : ∀ q : Torus3, torus3Proj (sec3 q) = q := by
    rintro ⟨a0, a1, a2⟩
    simp only [torus3Proj, sec3, BraidClosure.mkR3]
    exact Prod.ext (hsec1 a0) (Prod.ext (hsec1 a1) (hsec1 a2))
  let ε_tor : Torus3 → ZMod 2 := fun q => ε_hat (sec3 q)
  have hProj_eq : ∀ x : R3, ε_tor (torus3Proj x) = ε_hat x := by
    intro x
    have hEq_proj : torus3Proj (sec3 (torus3Proj x)) = torus3Proj x := hsec3 (torus3Proj x)
    have h0 : q1 ((sec3 (torus3Proj x)) 0 - x 0) = 0 := by
      rw [hq1_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hEq_proj)
    have h1 : q1 ((sec3 (torus3Proj x)) 1 - x 1) = 0 := by
      rw [hq1_sub]
      exact sub_eq_zero.mpr (congrArg (fun p : Torus3 => p.2.1) hEq_proj)
    have h2 : q1 ((sec3 (torus3Proj x)) 2 - x 2) = 0 := by
      rw [hq1_sub]
      exact sub_eq_zero.mpr (congrArg (fun p : Torus3 => p.2.2) hEq_proj)
    obtain ⟨k0, hk0⟩ := (hq1_zero_iff _).mp h0
    obtain ⟨k1, hk1⟩ := (hq1_zero_iff _).mp h1
    obtain ⟨k2, hk2⟩ := (hq1_zero_iff _).mp h2
    have hsec_shift : sec3 (torus3Proj x) = x + zVec (k0, k1, k2) := by
      have hz0 : (x + zVec (k0, k1, k2)) 0 = x 0 + (k0 : ℝ) := by simp [zVec, BraidClosure.mkR3]
      have hz1 : (x + zVec (k0, k1, k2)) 1 = x 1 + (k1 : ℝ) := by simp [zVec, BraidClosure.mkR3]
      have hz2 : (x + zVec (k0, k1, k2)) 2 = x 2 + (k2 : ℝ) := by simp [zVec, BraidClosure.mkR3]
      ext i; fin_cases i
      · change (sec3 (torus3Proj x)) 0 = (x + zVec (k0, k1, k2)) 0
        rw [hz0]; linarith
      · change (sec3 (torus3Proj x)) 1 = (x + zVec (k0, k1, k2)) 1
        rw [hz1]; linarith
      · change (sec3 (torus3Proj x)) 2 = (x + zVec (k0, k1, k2)) 2
        rw [hz2]; linarith
    dsimp only [ε_tor]
    rw [hsec_shift, hPer x (k0, k1, k2)]
  have hProj_sub_zVec : ∀ (x : R3) (h : ℤ × ℤ × ℤ),
      torus3Proj (x - zVec h) = torus3Proj x := by
    intro x h
    have hsub : ∀ (a : ℝ) (n : ℤ), q1 (a - (n : ℝ)) = q1 a := by
      intro a n
      rw [hq1_sub, (hq1_zero_iff (n : ℝ)).mpr ⟨n, rfl⟩, sub_zero]
    have c0 : (x - zVec h) 0 = x 0 - (h.1 : ℝ) := by simp [zVec, BraidClosure.mkR3]
    have c1 : (x - zVec h) 1 = x 1 - (h.2.1 : ℝ) := by simp [zVec, BraidClosure.mkR3]
    have c2 : (x - zVec h) 2 = x 2 - (h.2.2 : ℝ) := by simp [zVec, BraidClosure.mkR3]
    simp only [torus3Proj, c0, c1, c2]
    exact Prod.ext (hsub (x 0) h.1) (Prod.ext (hsub (x 1) h.2.1) (hsub (x 2) h.2.2))
  have hCont_εtor : ContinuousOn ε_tor ((torus3Proj '' S_til)ᶜ) := by
    intro q₀ hq₀
    let x₀ : R3 := sec3 q₀
    have hx₀_avoid : ∀ h : ℤ × ℤ × ℤ, x₀ - zVec h ∈ S_tilᶜ := by
      intro h hxS
      refine hq₀ ⟨x₀ - zVec h, hxS, ?_⟩
      rw [hProj_sub_zVec x₀ h, hsec3 q₀]
    obtain ⟨W₀, hOpen_W₀, hx₀_W₀, hEq_W₀⟩ := hLoc_εhat x₀ hx₀_avoid
    obtain ⟨δ, hδ_pos, hBall_W₀⟩ := Metric.isOpen_iff.mp hOpen_W₀ x₀ hx₀_W₀
    let r : ℝ := δ / 4
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    let I₀ : Set ℝ := Set.Ioo (x₀ 0 - r) (x₀ 0 + r)
    let I₁ : Set ℝ := Set.Ioo (x₀ 1 - r) (x₀ 1 + r)
    let I₂ : Set ℝ := Set.Ioo (x₀ 2 - r) (x₀ 2 + r)
    let U_tor : Set Torus3 := (q1 '' I₀) ×ˢ ((q1 '' I₁) ×ˢ (q1 '' I₂))
    have hOpen_Utor : IsOpen U_tor :=
      (hc1.isOpenMap _ isOpen_Ioo).prod
        ((hc1.isOpenMap _ isOpen_Ioo).prod (hc1.isOpenMap _ isOpen_Ioo))
    have hq₀_Utor : q₀ ∈ U_tor := by
      rw [← hsec3 q₀]
      refine ⟨⟨x₀ 0, ⟨by linarith, by linarith⟩, rfl⟩,
        ⟨x₀ 1, ⟨by linarith, by linarith⟩, rfl⟩,
        ⟨x₀ 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hEq_Utor : ∀ q ∈ U_tor, ε_tor q = ε_tor q₀ := by
      rintro ⟨a0, a1, a2⟩ ⟨⟨y0, hy0, rfl⟩, ⟨y1, hy1, rfl⟩, ⟨y2, hy2, rfl⟩⟩
      let y : R3 := BraidClosure.mkR3 y0 y1 y2
      have hy_proj : torus3Proj y = (q1 y0, q1 y1, q1 y2) := by
        simp [torus3Proj, y, BraidClosure.mkR3, q1]
      have hy_ball : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖y - x₀‖ ^ 2 = ∑ i : Fin 3, ‖(y - x₀).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - x₀)
        rw [Fin.sum_univ_three] at hsq
        have d0 : |(y - x₀) 0| < r := by
          have : (y - x₀) 0 = y0 - x₀ 0 := by simp [y, BraidClosure.mkR3]
          rw [this, abs_lt]; exact ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
        have d1 : |(y - x₀) 1| < r := by
          have : (y - x₀) 1 = y1 - x₀ 1 := by simp [y, BraidClosure.mkR3]
          rw [this, abs_lt]; exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
        have d2 : |(y - x₀) 2| < r := by
          have : (y - x₀) 2 = y2 - x₀ 2 := by simp [y, BraidClosure.mkR3]
          rw [this, abs_lt]; exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
        have s0 : ‖(y - x₀).ofLp 0‖ ^ 2 ≤ r ^ 2 := by
          simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg ((y - x₀) 0)]
        have s1 : ‖(y - x₀).ofLp 1‖ ^ 2 ≤ r ^ 2 := by
          simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg ((y - x₀) 1)]
        have s2 : ‖(y - x₀).ofLp 2‖ ^ 2 ≤ r ^ 2 := by
          simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg ((y - x₀) 2)]
        have hnorm_nn : 0 ≤ ‖y - x₀‖ := norm_nonneg _
        have hδ_eq : δ = 4 * r := by dsimp only [r]; ring
        nlinarith
      rw [← hy_proj, hProj_eq y, hEq_W₀ y (hBall_W₀ hy_ball)]
    exact ((continuousAt_const : ContinuousAt (fun _ : Torus3 => ε_tor q₀) q₀).congr
      (Filter.eventuallyEq_of_mem (hOpen_Utor.mem_nhds hq₀_Utor)
        (fun q hq => (hEq_Utor q hq).symm))).continuousWithinAt
  refine ⟨ε_tor, c₀ + c_rem, hCont_εtor, ?_, ?_⟩
  · intro x hxU hlt
    rw [hProj_eq x, hεhat_U x hxU, hNeg_b x hxU hlt]
  · intro x hxU hgt
    rw [hProj_eq x, hεhat_U x hxU, hPos_b x hxU hgt]
    ring


theorem fc1s1_walk_midpoint_mod2_telescoping : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1S1PreSelectedSurf W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
      let S_C1 := surf2Carrier K.n F₁
      let μ : (Fin K.n → ℝ) → ℝ := fun w => ∑ v ∈ C₁, w v
      let τ_side : (Fin K.n → ℝ) → ℝ := fun w => ∑ z ∈ Finset.univ \ C₁, (σ_side z : ℝ) * w z
      let U_half : Set (Fin K.n → ℝ) := {w ∈ K.carrier | 1 / 2 < μ w}
      ∀ (φ_sep : (Fin K.n → ℝ) → ZMod 2) (c_neg : ZMod 2),
        ContinuousOn φ_sep (K.carrier \ S_C1) →
        (∀ w ∈ U_half, τ_side w < 0 → φ_sep w = c_neg) →
        (∀ w ∈ U_half, 0 < τ_side w → φ_sep w = c_neg + 1) →
        False :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori
    hState hPre F₁ S_C1 μ τ_side U_half φ_sep c_neg hCont_φ hNeg_φ hPos_φ
  rcases hState with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSignDich, _, _, hLen3, hWalkEdges, _⟩
  rcases hPre with
    ⟨_, hC1_sub_X0, _, _, _, _, _, _, _, _, _, _, hOddCross, _⟩
  have hNotInSC1 : ∀ w : Fin K.n → ℝ, w ∈ K.carrier → μ w < 1 → w ∈ K.carrier \ S_C1 := by
    intro w hw_K hμ_lt
    refine ⟨hw_K, ?_⟩
    rintro ⟨f, hf_F1, _, hw_sum, hw_zero⟩
    have hf_sub : f ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf_F1).2
    have hsum_eq : (∑ v ∈ C₁, w v) = ∑ v : Fin K.n, w v :=
      Finset.sum_subset (Finset.subset_univ C₁)
        (fun v _ hv_not_C1 => hw_zero v (fun hv_f => hv_not_C1 (hf_sub hv_f)))
    dsimp only [μ] at hμ_lt
    linarith [hsum_eq, hw_sum]
  let e : Fin K.n → (Fin K.n → ℝ) := fun u => Pi.single u (1 : ℝ)
  have hSingleSame : ∀ u : Fin K.n, e u u = 1 :=
    fun u => Pi.single_eq_same (M := fun _ => ℝ) u (1 : ℝ)
  have hSingleNe : ∀ {u v : Fin K.n}, v ≠ u → e u v = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
  have hMuLin : ∀ (a b : ℝ) (x y : Fin K.n → ℝ), μ (a • x + b • y) = a * μ x + b * μ y := by
    intro a b x y
    dsimp only [μ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hTauLin : ∀ (a b : ℝ) (x y : Fin K.n → ℝ),
      τ_side (a • x + b • y) = a * τ_side x + b * τ_side y := by
    intro a b x y
    dsimp only [τ_side]
    have hpt : ∀ z ∈ Finset.univ \ C₁,
        (σ_side z : ℝ) * (a • x + b • y) z =
          a * ((σ_side z : ℝ) * x z) + b * ((σ_side z : ℝ) * y z) := by
      intro z _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSingleMem : ∀ (s : Finset (Fin K.n)) (u : Fin K.n),
      u ∈ s → e u ∈ zhSimplexCarrier K.n s := by
    intro s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiu : i = u
      · rw [hiu, hSingleSame]; norm_num
      · rw [hSingleNe hiu]
    · rw [Finset.sum_eq_single u]
      · exact hSingleSame u
      · intro i _ hiu; exact hSingleNe hiu
      · intro hmem; exact False.elim (hmem (Finset.mem_univ u))
    · intro i hi_not_s
      exact hSingleNe (fun hiu => hi_not_s (hiu ▸ hu))
  have hConvSimp : ∀ (s : Finset (Fin K.n)) {x y : Fin K.n → ℝ},
      x ∈ zhSimplexCarrier K.n s → y ∈ zhSimplexCarrier K.n s →
      ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
        α • x + β • y ∈ zhSimplexCarrier K.n s := by
    intro s x y hx hy α β hα hβ hαβ
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one]
      exact hαβ
    · intro i hi_not_s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hx.2.2 i hi_not_s, hy.2.2 i hi_not_s, mul_zero, add_zero]
  have hMuSingle : ∀ u : Fin K.n, μ (e u) = if u ∈ C₁ then 1 else 0 := by
    intro u
    dsimp only [μ]
    by_cases hu : u ∈ C₁
    · rw [if_pos hu, Finset.sum_eq_single u]
      · exact hSingleSame u
      · intro v _ hvu; exact hSingleNe hvu
      · intro hnc; exact False.elim (hnc hu)
    · rw [if_neg hu]
      exact Finset.sum_eq_zero (fun v hv => hSingleNe (fun hvu => hu (hvu ▸ hv)))
  have hTauSingle : ∀ u : Fin K.n, τ_side (e u) = if u ∈ C₁ then 0 else (σ_side u : ℝ) := by
    intro u
    dsimp only [τ_side]
    by_cases hu : u ∈ C₁
    · rw [if_pos hu]
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hz_not : z ∉ C₁ := (Finset.mem_sdiff.mp hz).2
      have hzu : z ≠ u := fun hEq => hz_not (hEq ▸ hu)
      rw [hSingleNe hzu, mul_zero]
    · rw [if_neg hu]
      have hu_mem : u ∈ Finset.univ \ C₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      rw [Finset.sum_eq_single u]
      · rw [hSingleSame u, mul_one]
      · intro z _ hzu; rw [hSingleNe hzu, mul_zero]
      · intro hnc; exact False.elim (hnc hu_mem)
  have hConvSub : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      Convex ℝ {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | μ w < 1} := by
    intro t a ha b hb α β hα hβ hαβ
    refine ⟨hConvSimp (zhTetFinset t) ha.1 hb.1 hα hβ hαβ, ?_⟩
    change μ (α • a + β • b) < 1
    rw [hMuLin α β a b]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; linarith [hb.2]
    · have h1 : α * μ a < α * 1 := mul_lt_mul_of_pos_left ha.2 hα_pos
      have h2 : β * μ b ≤ β * 1 := mul_le_mul_of_nonneg_left (le_of_lt hb.2) hβ
      linarith
  have hSegConst : ∀ t ∈ K.tets, ∀ {a b : Fin K.n → ℝ},
      a ∈ zhSimplexCarrier K.n (zhTetFinset t) →
      b ∈ zhSimplexCarrier K.n (zhTetFinset t) →
      μ a < 1 → μ b < 1 → φ_sep a = φ_sep b := by
    intro t ht a b ha hb hμa hμb
    have hSegSubD : segment ℝ a b ⊆ {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | μ w < 1} :=
      (hConvSub t).segment_subset ⟨ha, hμa⟩ ⟨hb, hμb⟩
    have hSegSubCompl : segment ℝ a b ⊆ K.carrier \ S_C1 := by
      intro w hw
      obtain ⟨hw_simp, hw_lt⟩ := hSegSubD hw
      exact hNotInSC1 w ⟨t, ht, hw_simp⟩ hw_lt
    exact (convex_segment a b).isPreconnected.constant (hCont_φ.mono hSegSubCompl)
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  let L : ℕ := W_loop.length
  have hL_pos : 0 < L := by dsimp only [L]; omega
  let prevIdx : Fin L → Fin L := fun k => ⟨(k.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩
  let nextIdx : Fin L → Fin L := fun k => ⟨(k.val + 1) % L, Nat.mod_lt _ hL_pos⟩
  have hNextPrev : ∀ k : Fin L, ((k.val + L - 1) % L + 1) % L = k.val := by
    intro k
    have hk_lt : k.val < L := k.isLt
    by_cases hk0 : k.val = 0
    · have hsub : k.val + L - 1 = L - 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega : L - 1 < L),
        show L - 1 + 1 = L from by omega, Nat.mod_self, hk0]
    · have hsub : k.val + L - 1 = (k.val - 1) + L := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < L),
        show k.val - 1 + 1 = k.val from by omega, Nat.mod_eq_of_lt hk_lt]
  have hPrevNext : ∀ k : Fin L, ((k.val + 1) % L + L - 1) % L = k.val := by
    intro k
    have hk_lt : k.val < L := k.isLt
    by_cases hlast : k.val + 1 = L
    · rw [hlast, Nat.mod_self, show 0 + L - 1 = L - 1 from by omega,
        Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      omega
    · have hk1_lt : k.val + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hk1_lt, show (k.val + 1) + L - 1 = k.val + L from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
  let e_prev : Fin L ≃ Fin L :=
    { toFun := prevIdx
      invFun := nextIdx
      left_inv := fun k => Fin.ext (hNextPrev k)
      right_inv := fun k => Fin.ext (hPrevNext k) }
  have hGetCongr : ∀ {i j : ℕ} (hi : i < L) (hj : j < L),
      i = j → W_loop[i]'hi = W_loop[j]'hj := by
    rintro i j hi hj rfl
    rfl
  let m_pt : Fin L → (Fin K.n → ℝ) := fun k =>
    (1 / 2 : ℝ) • e (W_loop[k.val]'k.isLt) +
    (1 / 2 : ℝ) • e (W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos))
  have hMidLt1 : ∀ k : Fin L, μ (m_pt k) < 1 := by
    intro k
    let u := W_loop[k.val]'k.isLt
    let v := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)
    have hNotBoth : ¬ (u ∈ X₀ ∧ v ∈ X₀) := (hWalkEdges k).2
    change μ ((1 / 2 : ℝ) • e u + (1 / 2 : ℝ) • e v) < 1
    rw [hMuLin (1 / 2) (1 / 2) (e u) (e v), hMuSingle u, hMuSingle v]
    by_cases hu : u ∈ C₁ <;> by_cases hv : v ∈ C₁
    · exfalso
      exact hNotBoth ⟨hC1_sub_X0 hu, hC1_sub_X0 hv⟩
    · simp only [hu, hv, ↓reduceIte]; norm_num
    · simp only [hu, hv, ↓reduceIte]; norm_num
    · simp only [hu, hv, ↓reduceIte]; norm_num
  let P_cross : Fin L → Bool := fun k =>
    let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let cur  := W_loop[k.val]'k.isLt
    let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1)
  have hStepDiff : ∀ k : Fin L,
      φ_sep (m_pt k) - φ_sep (m_pt (e_prev k)) =
        if P_cross k = true then (1 : ZMod 2) else 0 := by
    intro k
    let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    let cur  := W_loop[k.val]'k.isLt
    let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hPrevNextVert :
        W_loop[((prevIdx k).val + 1) % L]'(Nat.mod_lt _ hL_pos) = cur :=
      hGetCongr _ _ (hNextPrev k)
    have hm_prev_eq : m_pt (prevIdx k) = (1 / 2 : ℝ) • e prev + (1 / 2 : ℝ) • e cur := by
      dsimp only [m_pt]
      rw [hPrevNextVert]
    have hm_cur_eq : m_pt k = (1 / 2 : ℝ) • e cur + (1 / 2 : ℝ) • e next := rfl
    obtain ⟨⟨t_prev, ht_prev, hSub_prev⟩, hNotBoth_prev⟩ := hWalkEdges (prevIdx k)
    have hSub_prev' : ({prev, cur} : Finset (Fin K.n)) ⊆ zhTetFinset t_prev := by
      have hEq : W_loop[((prevIdx k).val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (prevIdx k).isLt)) = cur :=
        hGetCongr _ _ (hNextPrev k)
      simpa only [hEq] using hSub_prev
    have hNotBoth_prev' : ¬ (prev ∈ X₀ ∧ cur ∈ X₀) := by
      have hEq : W_loop[((prevIdx k).val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (prevIdx k).isLt)) = cur :=
        hGetCongr _ _ (hNextPrev k)
      simpa only [hEq] using hNotBoth_prev
    obtain ⟨⟨t_cur, ht_cur, hSub_cur⟩, hNotBoth_cur⟩ := hWalkEdges k
    have hprev_in_tp : prev ∈ zhTetFinset t_prev :=
      hSub_prev' (Finset.mem_insert_self prev {cur})
    have hcur_in_tp : cur ∈ zhTetFinset t_prev :=
      hSub_prev' (Finset.mem_insert_of_mem (Finset.mem_singleton_self cur))
    have hcur_in_tc : cur ∈ zhTetFinset t_cur :=
      hSub_cur (Finset.mem_insert_self cur {next})
    have hnext_in_tc : next ∈ zhTetFinset t_cur :=
      hSub_cur (Finset.mem_insert_of_mem (Finset.mem_singleton_self next))
    have hm_prev_simp : m_pt (prevIdx k) ∈ zhSimplexCarrier K.n (zhTetFinset t_prev) := by
      rw [hm_prev_eq]
      exact hConvSimp (zhTetFinset t_prev)
        (hSingleMem _ prev hprev_in_tp) (hSingleMem _ cur hcur_in_tp)
        (by norm_num) (by norm_num) (by norm_num)
    have hm_cur_simp : m_pt k ∈ zhSimplexCarrier K.n (zhTetFinset t_cur) := by
      rw [hm_cur_eq]
      exact hConvSimp (zhTetFinset t_cur)
        (hSingleMem _ cur hcur_in_tc) (hSingleMem _ next hnext_in_tc)
        (by norm_num) (by norm_num) (by norm_num)
    by_cases hcur : cur ∈ C₁
    · have hcur_X0 : cur ∈ X₀ := hC1_sub_X0 hcur
      have hprev_not_X0 : prev ∉ X₀ := fun hp => hNotBoth_prev' ⟨hp, hcur_X0⟩
      have hnext_not_X0 : next ∉ X₀ := fun hn => hNotBoth_cur ⟨hcur_X0, hn⟩
      have hprev_not_C1 : prev ∉ C₁ := fun hp => hprev_not_X0 (hC1_sub_X0 hp)
      have hnext_not_C1 : next ∉ C₁ := fun hn => hnext_not_X0 (hC1_sub_X0 hn)
      have hSign_prev : σ_side prev = -1 ∨ σ_side prev = 1 :=
        hSignDich t_prev ht_prev ⟨cur, Finset.mem_inter.mpr ⟨hcur_in_tp, hcur_X0⟩⟩
          prev hprev_in_tp hprev_not_X0
      have hSign_next : σ_side next = -1 ∨ σ_side next = 1 :=
        hSignDich t_cur ht_cur ⟨cur, Finset.mem_inter.mpr ⟨hcur_in_tc, hcur_X0⟩⟩
          next hnext_in_tc hnext_not_X0
      let p_prev : Fin K.n → ℝ := (3 / 4 : ℝ) • e cur + (1 / 4 : ℝ) • e prev
      let p_next : Fin K.n → ℝ := (3 / 4 : ℝ) • e cur + (1 / 4 : ℝ) • e next
      have hp_prev_simp : p_prev ∈ zhSimplexCarrier K.n (zhTetFinset t_prev) :=
        hConvSimp (zhTetFinset t_prev)
          (hSingleMem _ cur hcur_in_tp) (hSingleMem _ prev hprev_in_tp)
          (by norm_num) (by norm_num) (by norm_num)
      have hp_next_simp : p_next ∈ zhSimplexCarrier K.n (zhTetFinset t_cur) :=
        hConvSimp (zhTetFinset t_cur)
          (hSingleMem _ cur hcur_in_tc) (hSingleMem _ next hnext_in_tc)
          (by norm_num) (by norm_num) (by norm_num)
      have hμ_p_prev : μ p_prev = 3 / 4 := by
        dsimp only [p_prev]
        rw [hMuLin (3 / 4) (1 / 4) (e cur) (e prev), hMuSingle cur, hMuSingle prev,
          if_pos hcur, if_neg hprev_not_C1]
        norm_num
      have hμ_p_next : μ p_next = 3 / 4 := by
        dsimp only [p_next]
        rw [hMuLin (3 / 4) (1 / 4) (e cur) (e next), hMuSingle cur, hMuSingle next,
          if_pos hcur, if_neg hnext_not_C1]
        norm_num
      have hp_prev_U : p_prev ∈ U_half :=
        ⟨⟨t_prev, ht_prev, hp_prev_simp⟩, by rw [hμ_p_prev]; norm_num⟩
      have hp_next_U : p_next ∈ U_half :=
        ⟨⟨t_cur, ht_cur, hp_next_simp⟩, by rw [hμ_p_next]; norm_num⟩
      have hφ_prev : φ_sep (m_pt (prevIdx k)) = φ_sep p_prev :=
        hSegConst t_prev ht_prev hm_prev_simp hp_prev_simp
          (hMidLt1 (prevIdx k)) (by rw [hμ_p_prev]; norm_num)
      have hφ_next : φ_sep (m_pt k) = φ_sep p_next :=
        hSegConst t_cur ht_cur hm_cur_simp hp_next_simp
          (hMidLt1 k) (by rw [hμ_p_next]; norm_num)
      have hτ_p_prev : τ_side p_prev = (1 / 4 : ℝ) * (σ_side prev : ℝ) := by
        dsimp only [p_prev]
        rw [hTauLin (3 / 4) (1 / 4) (e cur) (e prev), hTauSingle cur, hTauSingle prev,
          if_pos hcur, if_neg hprev_not_C1]
        ring
      have hτ_p_next : τ_side p_next = (1 / 4 : ℝ) * (σ_side next : ℝ) := by
        dsimp only [p_next]
        rw [hTauLin (3 / 4) (1 / 4) (e cur) (e next), hTauSingle cur, hTauSingle next,
          if_pos hcur, if_neg hnext_not_C1]
        ring
      change φ_sep (m_pt k) - φ_sep (m_pt (prevIdx k)) =
        if decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = true then (1 : ZMod 2) else 0
      rw [hφ_next, hφ_prev]
      rcases hSign_prev with hp_neg | hp_pos <;> rcases hSign_next with hn_neg | hn_pos
      · have hφ1 : φ_sep p_prev = c_neg :=
          hNeg_φ p_prev hp_prev_U (by rw [hτ_p_prev, hp_neg]; norm_num)
        have hφ2 : φ_sep p_next = c_neg :=
          hNeg_φ p_next hp_next_U (by rw [hτ_p_next, hn_neg]; norm_num)
        have hDec : decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = false := by
          rw [hp_neg, hn_neg]; simp [hcur]
        rw [hφ1, hφ2, hDec, sub_self]; rfl
      · have hφ1 : φ_sep p_prev = c_neg :=
          hNeg_φ p_prev hp_prev_U (by rw [hτ_p_prev, hp_neg]; norm_num)
        have hφ2 : φ_sep p_next = c_neg + 1 :=
          hPos_φ p_next hp_next_U (by rw [hτ_p_next, hn_pos]; norm_num)
        have hDec : decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = true := by
          rw [hp_neg, hn_pos]; simp [hcur]
        rw [hφ1, hφ2, hDec, add_sub_cancel_left]; rfl
      · have hφ1 : φ_sep p_prev = c_neg + 1 :=
          hPos_φ p_prev hp_prev_U (by rw [hτ_p_prev, hp_pos]; norm_num)
        have hφ2 : φ_sep p_next = c_neg :=
          hNeg_φ p_next hp_next_U (by rw [hτ_p_next, hn_neg]; norm_num)
        have hDec : decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = true := by
          rw [hp_pos, hn_neg]; simp [hcur]
        rw [hφ1, hφ2, hDec, sub_add_eq_sub_sub, sub_self, zero_sub]
        decide
      · have hφ1 : φ_sep p_prev = c_neg + 1 :=
          hPos_φ p_prev hp_prev_U (by rw [hτ_p_prev, hp_pos]; norm_num)
        have hφ2 : φ_sep p_next = c_neg + 1 :=
          hPos_φ p_next hp_next_U (by rw [hτ_p_next, hn_pos]; norm_num)
        have hDec : decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = false := by
          rw [hp_pos, hn_pos]; simp [hcur]
        rw [hφ1, hφ2, hDec, sub_self]; rfl
    · have hμ_cur : μ (e cur) < 1 := by
        rw [hMuSingle cur, if_neg hcur]; norm_num
      have hφ_prev : φ_sep (m_pt (prevIdx k)) = φ_sep (e cur) :=
        hSegConst t_prev ht_prev hm_prev_simp (hSingleMem _ cur hcur_in_tp)
          (hMidLt1 (prevIdx k)) hμ_cur
      have hφ_next : φ_sep (m_pt k) = φ_sep (e cur) :=
        hSegConst t_cur ht_cur hm_cur_simp (hSingleMem _ cur hcur_in_tc)
          (hMidLt1 k) hμ_cur
      have hDec : decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = false := by
        simp [hcur]
      change φ_sep (m_pt k) - φ_sep (m_pt (prevIdx k)) =
        if decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) = true then (1 : ZMod 2) else 0
      rw [hφ_next, hφ_prev, hDec, sub_self]
      rfl
  have hSumZero :
      (∑ k : Fin L, (φ_sep (m_pt k) - φ_sep (m_pt (e_prev k)))) = 0 := by
    rw [Finset.sum_sub_distrib,
      Equiv.sum_comp e_prev (fun j : Fin L => φ_sep (m_pt j)), sub_self]
  have hSumCross :
      (∑ k : Fin L, if P_cross k = true then (1 : ZMod 2) else 0) =
        fc1WalkCrossMod2 C₁ σ_side W_loop := by
    have hDef : fc1WalkCrossMod2 C₁ σ_side W_loop =
        (((List.finRange L).filter P_cross).length : ZMod 2) := rfl
    have hLen : ((List.finRange L).filter P_cross).length =
        ((List.finRange L).filter P_cross).toFinset.card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange L).filter P_cross)).symm
    rw [hDef, hLen, List.toFinset_filter, List.toFinset_finRange,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [Finset.sum_filter]
  have hZeroEqOne : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2)
        = ∑ k : Fin L, (φ_sep (m_pt k) - φ_sep (m_pt (e_prev k))) := hSumZero.symm
      _ = ∑ k : Fin L, if P_cross k = true then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl (fun k _ => hStepDiff k)
      _ = fc1WalkCrossMod2 C₁ σ_side W_loop := hSumCross
      _ = 1 := hOddCross
  exact zero_ne_one hZeroEqOne


theorem fc1s1_refute_sphere_euler_via_mod2_sep : CombDisk2SquareParamProp →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n))
        (C₁ : Finset (Fin K.n))
        (tris_ori : List (CombTri C₁.card)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        IsFC1S1PreSelectedSurf W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
        (C₁.card : ℤ) - ((combUndirEdges C₁.card tris_ori).card : ℤ) + (tris_ori.length : ℤ) ≠ 2 :=
by
  intro _hDiskParam W₁₁ t₀ Φ₁₁ Φ₁₁_inv
    _hMan_W11 _hBdry_W11 _hPre_W11 ht0
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori
    hState hPre hChi2
  have hImg_K : ι_K '' K.carrier =
      W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) :=
    hState.2.2.2.1
  have hMaps_ιK : Set.MapsTo ι_K K.carrier W₁₁.carrier := by
    intro w hw
    have hmem : ι_K w ∈ ι_K '' K.carrier := Set.mem_image_of_mem ι_K hw
    rw [hImg_K] at hmem
    exact hmem.1
  let F₁ : List (Finset (Fin K.n)) :=
    (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let S_C1 : Set (Fin K.n → ℝ) := surf2Carrier K.n F₁
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let S : PBTCCombSurf2 := { n := C₁.card, tris := tris_ori }
  let emb : (Fin C₁.card → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1tEmbedSub C₁
  let projSub : (Fin K.n → ℝ) → (Fin C₁.card → ℝ) := fun w i => w (vOf i)
  have hOri : IsClosedOriSurf2 C₁.card tris_ori := hPre.2.2.2.2.2.1
  have hNodupFin : (tris_ori.map dTriFinset).Nodup := hPre.2.2.2.2.2.2.1
  have hF₁_iff : ∀ f : Finset (Fin K.n),
      f ∈ F₁ ↔ ∃ τ ∈ tris_ori, f = {vOf τ.1, vOf τ.2.1, vOf τ.2.2} :=
    hPre.2.2.2.2.2.2.2.1
  have hTriInTet : ∀ τ ∈ tris_ori,
      ∃ t_pos ∈ K.tets,
        ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) ⊆ zhTetFinset t_pos ∧
        (∀ u ∈ zhTetFinset t_pos \ {vOf τ.1, vOf τ.2.1, vOf τ.2.2}, σ_side u = 1) ∧
        zhTetHasOrientedFace t_pos (vOf τ.1) (vOf τ.2.1) (vOf τ.2.2) = true :=
    hPre.2.2.2.2.2.2.2.2.1
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hvOf_inj : Function.Injective vOf := by
    intro i j hij
    exact C₁.equivFin.symm.injective (Subtype.ext hij)
  have hSingleNe : ∀ {m : ℕ} {a b : Fin m}, b ≠ a →
      (Pi.single a (1 : ℝ) : Fin m → ℝ) b = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
  have hEmb_apply_vOf : ∀ (u : Fin C₁.card → ℝ) (i : Fin C₁.card),
      emb u (vOf i) = u i := by
    intro u i
    change (∑ j : Fin C₁.card, u j • Pi.single (vOf j) (1 : ℝ)) (vOf i) = u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same (M := fun _ => ℝ) (vOf i) (1 : ℝ), mul_one]
    · intro j _ hji
      rw [hSingleNe (fun hEq => hji (hvOf_inj hEq.symm)), mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hEmb_apply_out : ∀ (u : Fin C₁.card → ℝ) (k : Fin K.n),
      k ∉ C₁ → emb u k = 0 := by
    intro u k hk
    change (∑ j : Fin C₁.card, u j • Pi.single (vOf j) (1 : ℝ)) k = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : k ≠ vOf j := by
      intro hEq
      rw [hEq] at hk
      exact hk (hvOf_mem j)
    rw [hSingleNe hne, mul_zero]
  have hEmb_sum : ∀ u : Fin C₁.card → ℝ,
      (∑ k : Fin K.n, emb u k) = ∑ i : Fin C₁.card, u i := by
    intro u
    change (∑ k : Fin K.n, (∑ i : Fin C₁.card, u i • Pi.single (vOf i) (1 : ℝ)) k) =
      ∑ i : Fin C₁.card, u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_eq_single (vOf i)]
    · rw [Pi.single_eq_same (M := fun _ => ℝ) (vOf i) (1 : ℝ), mul_one]
    · intro k _ hki
      exact hSingleNe hki
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (vOf i)))
  have hEmb_projSub : ∀ w : Fin K.n → ℝ, (∀ k : Fin K.n, k ∉ C₁ → w k = 0) →
      emb (projSub w) = w := by
    intro w hw_out
    ext k
    by_cases hk : k ∈ C₁
    · let i : Fin C₁.card := C₁.equivFin ⟨k, hk⟩
      have hki : vOf i = k :=
        congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨k, hk⟩)
      rw [← hki, hEmb_apply_vOf (projSub w) i]
    · rw [hEmb_apply_out (projSub w) k hk, hw_out k hk]
  have hMaps_emb : Set.MapsTo emb S.carrier S_C1 := by
    rintro u ⟨τ, hτ_mem, hu_nn, hu_sum, hu_zero⟩
    let f : Finset (Fin K.n) := {vOf τ.1, vOf τ.2.1, vOf τ.2.2}
    have hf_mem : f ∈ F₁ := (hF₁_iff f).mpr ⟨τ, hτ_mem, rfl⟩
    refine ⟨f, hf_mem, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k ∈ C₁
      · let i : Fin C₁.card := C₁.equivFin ⟨k, hk⟩
        have hki : vOf i = k :=
          congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨k, hk⟩)
        rw [← hki, hEmb_apply_vOf u i]
        exact hu_nn i
      · rw [hEmb_apply_out u k hk]
    · rw [hEmb_sum u]
      exact hu_sum
    · intro k hk_not_f
      by_cases hk : k ∈ C₁
      · let i : Fin C₁.card := C₁.equivFin ⟨k, hk⟩
        have hki : vOf i = k :=
          congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨k, hk⟩)
        rw [← hki, hEmb_apply_vOf u i]
        refine hu_zero i (fun hi_τ => hk_not_f ?_)
        rw [← hki]
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_τ
        simp only [f, Finset.mem_insert, Finset.mem_singleton]
        rcases hi_τ with h | h | h
        · exact Or.inl (congrArg vOf h)
        · exact Or.inr (Or.inl (congrArg vOf h))
        · exact Or.inr (Or.inr (congrArg vOf h))
      · exact hEmb_apply_out u k hk
  have hSC1_out_zero : ∀ w ∈ S_C1, ∀ k : Fin K.n, k ∉ C₁ → w k = 0 := by
    rintro w ⟨f, hf_mem, _, _, hw_zero⟩ k hk_not_C₁
    obtain ⟨τ, _, rfl⟩ := (hF₁_iff f).mp hf_mem
    refine hw_zero k (fun hkf => hk_not_C₁ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkf
    rcases hkf with rfl | rfl | rfl <;> exact hvOf_mem _
  have hSC1_sub_K : S_C1 ⊆ K.carrier := by
    rintro w ⟨f, hf_mem, hw_nn, hw_sum, hw_zero⟩
    obtain ⟨τ, hτ_mem, rfl⟩ := (hF₁_iff f).mp hf_mem
    obtain ⟨t_pos, ht_mem, hf_sub_t, _, _⟩ := hTriInTet τ hτ_mem
    exact ⟨t_pos, ht_mem, hw_nn, hw_sum, fun k hk_not_t =>
      hw_zero k (fun hkf => hk_not_t (hf_sub_t hkf))⟩
  have hMaps_projSub : Set.MapsTo projSub S_C1 S.carrier := by
    intro w hw
    rcases hw with ⟨f, hf_mem, hw_nn, hw_sum, hw_zero⟩
    obtain ⟨τ, hτ_mem, hf_eq⟩ := (hF₁_iff f).mp hf_mem
    have hw_emb : emb (projSub w) = w :=
      hEmb_projSub w (hSC1_out_zero w ⟨f, hf_mem, hw_nn, hw_sum, hw_zero⟩)
    refine ⟨τ, hτ_mem, fun i => hw_nn (vOf i), ?_, ?_⟩
    · rw [← hEmb_sum (projSub w), hw_emb]
      exact hw_sum
    · intro i hi_not_τ
      refine hw_zero (vOf i) (fun hvi_f => hi_not_τ ?_)
      rw [hf_eq] at hvi_f
      simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at hvi_f
      simpa only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] using hvi_f
  have hCont_emb : Continuous ⇑emb := emb.continuous_of_finiteDimensional
  have hCont_ιK : Continuous ⇑ι_K := ι_K.continuous_of_finiteDimensional
  have hCont_projSub : Continuous projSub :=
    continuous_pi (fun i => continuous_apply (vOf i))
  let F_surf : (Fin C₁.card → ℝ) → Torus3 := fun u => Φ₁₁ (ι_K (emb u))
  have hCont_Fsurf : ContinuousOn F_surf S.carrier := by
    refine hCont_Φ11.comp' (hCont_ιK.comp hCont_emb).continuousOn ?_
    intro u hu
    exact hMaps_ιK (hSC1_sub_K (hMaps_emb hu))
  obtain ⟨ψ_lift, hCont_lift, hProj_lift⟩ :=
    fc1s1_ori_sphere_pbtc_and_r3_lift C₁.card tris_ori hOri hNodupFin hChi2 F_surf hCont_Fsurf
  let ψ₀ : (Fin K.n → ℝ) → R3 := fun w => ψ_lift (projSub w)
  have hCont_ψ₀ : ContinuousOn ψ₀ S_C1 :=
    hCont_lift.comp' hCont_projSub.continuousOn hMaps_projSub
  have hProj_ψ₀ : ∀ w ∈ S_C1, torus3Proj (ψ₀ w) = Φ₁₁ (ι_K w) := by
    intro w hw
    dsimp only [ψ₀]
    rw [hProj_lift (projSub w) (hMaps_projSub hw)]
    dsimp only [F_surf]
    rw [hEmb_projSub w (hSC1_out_zero w hw)]
  obtain ⟨Φ_O, τ_til,
      hComp_Ktil, hComp_Stil, hOpen_Util, hPre_Util, hNe_Util,
      hSub_SU, hSub_UK, hInj_Φι, hSub_SC1_Kbar, hProj_ΦO,
      hDisj_shifts, hCont_τtil, hAbs_τtil, hZero_τtil, hBdry_τtil, hEq_τtil⟩ :=
    fc1s1_collar_star_lift_and_open_image W₁₁ t₀ Φ₁₁ Φ₁₁_inv
      ht0 hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori
      hState hPre ψ₀ hCont_ψ₀ hProj_ψ₀
  obtain ⟨ε_tor, c_neg, hCont_ε, hNeg_ε, hPos_ε⟩ :=
    fc1s1_pontryagin_thom_periodic_mod2_sep
      (Φ_O '' {w ∈ K.carrier | 1 / 2 ≤ ∑ v ∈ C₁, w v})
      (Φ_O '' {w ∈ K.carrier | 1 / 2 < ∑ v ∈ C₁, w v})
      (Φ_O '' S_C1)
      τ_til
      hComp_Ktil hComp_Stil hOpen_Util hPre_Util hNe_Util
      hSub_SU hSub_UK hDisj_shifts hCont_τtil hAbs_τtil hZero_τtil hBdry_τtil
  let φ_sep : (Fin K.n → ℝ) → ZMod 2 := fun w => ε_tor (Φ₁₁ (ι_K w))
  have hCont_Φι_K : ContinuousOn (fun w => Φ₁₁ (ι_K w)) (K.carrier \ S_C1) :=
    hCont_Φ11.comp' hCont_ιK.continuousOn (fun w hw => hMaps_ιK hw.1)
  have hMaps_off_SC1 :
      Set.MapsTo (fun w => Φ₁₁ (ι_K w)) (K.carrier \ S_C1) ((torus3Proj '' (Φ_O '' S_C1))ᶜ) := by
    rintro w ⟨hw_K, hw_not_SC1⟩ ⟨_, ⟨w', hw'_SC1, rfl⟩, hEq_proj⟩
    have hw'_Kbar : w' ∈ {z ∈ K.carrier | 1 / 2 ≤ ∑ v ∈ C₁, z v} := hSub_SC1_Kbar hw'_SC1
    have hProj_w' : torus3Proj (Φ_O w') = Φ₁₁ (ι_K w') := hProj_ΦO w' hw'_Kbar
    have hΦι_eq : (Φ₁₁ ∘ ι_K) w' = (Φ₁₁ ∘ ι_K) w := by
      dsimp only [Function.comp_apply]
      exact hProj_w'.symm.trans hEq_proj
    have hw'_eq_w : w' = w := hInj_Φι (hSC1_sub_K hw'_SC1) hw_K hΦι_eq
    exact hw_not_SC1 (hw'_eq_w ▸ hw'_SC1)
  have hCont_φsep : ContinuousOn φ_sep (K.carrier \ S_C1) :=
    hCont_ε.comp' hCont_Φι_K hMaps_off_SC1
  have hNeg_φsep :
      ∀ w ∈ {z ∈ K.carrier | 1 / 2 < ∑ v ∈ C₁, z v},
        (∑ z ∈ Finset.univ \ C₁, (σ_side z : ℝ) * w z) < 0 → φ_sep w = c_neg := by
    intro w hw hlt
    have hw_Kbar : w ∈ {z ∈ K.carrier | 1 / 2 ≤ ∑ v ∈ C₁, z v} :=
      ⟨hw.1, le_of_lt hw.2⟩
    have hProj_w : torus3Proj (Φ_O w) = Φ₁₁ (ι_K w) := hProj_ΦO w hw_Kbar
    have hτ_w : τ_til (Φ_O w) = ∑ z ∈ Finset.univ \ C₁, (σ_side z : ℝ) * w z :=
      hEq_τtil w hw_Kbar
    dsimp only [φ_sep]
    rw [← hProj_w]
    exact hNeg_ε (Φ_O w) (Set.mem_image_of_mem Φ_O hw) (hτ_w ▸ hlt)
  have hPos_φsep :
      ∀ w ∈ {z ∈ K.carrier | 1 / 2 < ∑ v ∈ C₁, z v},
        0 < (∑ z ∈ Finset.univ \ C₁, (σ_side z : ℝ) * w z) → φ_sep w = c_neg + 1 := by
    intro w hw hgt
    have hw_Kbar : w ∈ {z ∈ K.carrier | 1 / 2 ≤ ∑ v ∈ C₁, z v} :=
      ⟨hw.1, le_of_lt hw.2⟩
    have hProj_w : torus3Proj (Φ_O w) = Φ₁₁ (ι_K w) := hProj_ΦO w hw_Kbar
    have hτ_w : τ_til (Φ_O w) = ∑ z ∈ Finset.univ \ C₁, (σ_side z : ℝ) * w z :=
      hEq_τtil w hw_Kbar
    dsimp only [φ_sep]
    rw [← hProj_w]
    exact hPos_ε (Φ_O w) (Set.mem_image_of_mem Φ_O hw) (hτ_w ▸ hgt)
  exact fc1s1_walk_midpoint_mod2_telescoping W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori
    hState hPre φ_sep c_neg hCont_φsep hNeg_φsep hPos_φsep


theorem fc1t_select_odd_crossing_torus_comp : CombDisk2SquareParamProp →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        ¬ HasFC1CompressibleComp W₁₁ K ι_K X₀ →
        ∃ (C₁ : Finset (Fin K.n)) (tris_ori : List (CombTri C₁.card)),
          IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori :=
by
  intro hDiskParam W₁₁ t₀ Φ₁₁ Φ₁₁_inv
    hMan_W11 hBdry_W11 hPre_W11 ht0
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    K ι_K f_minus_K X₀ σ_side W_loop hState hIncomp
  obtain ⟨C₁, tris_ori, hPre⟩ :=
    fc1s1_select_and_orient_odd_comp W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop hState hIncomp
  have hOri : IsClosedOriSurf2 C₁.card tris_ori := hPre.2.2.2.2.2.1
  obtain ⟨hChiLe2, ⟨r_chi, hChiEven⟩, hDimEq⟩ :=
    fc1s1_ori_surf_cohom_dim_and_even_chi C₁.card tris_ori hOri
  have hH1Le3 :=
    fc1s1_incomp_surf_h1_le_three W₁₁ t₀ Φ₁₁ Φ₁₁_inv
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori hState hPre
  have hChiNe2 :=
    fc1s1_refute_sphere_euler_via_mod2_sep hDiskParam W₁₁ t₀ Φ₁₁ Φ₁₁_inv
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori hState hPre
  have h2SubChiLe3 :
      2 - ((C₁.card : ℤ) - ((combUndirEdges C₁.card tris_ori).card : ℤ) + (tris_ori.length : ℤ)) ≤ 3 := by
    linarith [hDimEq, hH1Le3]
  have hChi0 :
      (C₁.card : ℤ) - ((combUndirEdges C₁.card tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 0 := by
    omega
  rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩
  exact ⟨C₁, tris_ori, h1, h2, h3, h4, h5, h6, h7, h8, h9, hChi0, h11, h12, h13, h14, h15⟩


theorem fc1tp_bary_tree_cotree_primal_cycle : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      (N₁ : ℤ) - ((combUndirEdges N₁ tris_ori).card : ℤ) + (tris_ori.length : ℤ) = 0 →
      ∃ (T_star : Finset (Fin N₁ × Fin N₁)) (α₀ : List (Fin N₁)),
        IsFC1TPBTreeCotreeCycle tris_ori T_star α₀ :=
by
  intro N₁ tris_ori hOri _hNodup hChi
  rcases hOri with ⟨_hN_pos, hTris_ne, _hTris_nodup, hTri_dist, hDir_nodup, hDir_symm,
    hLink, hSkelConn⟩
  let E₁ : Finset (Fin N₁ × Fin N₁) := combUndirEdges N₁ tris_ori
  have hF_pos : 0 < tris_ori.length := List.length_pos_of_ne_nil hTris_ne
  
  let triEdges : CombTri N₁ → List (Fin N₁ × Fin N₁) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  have hMemTriEdges : ∀ (t : CombTri N₁) (u w : Fin N₁),
      (u, w) ∈ triEdges t ↔ fc1tpbTriHasDirEdge t u w := by
    rintro ⟨t1, t2, t3⟩ u w
    simp [triEdges, fc1tpbTriHasDirEdge]
  have hPW : List.Pairwise (Function.onFun List.Disjoint triEdges) tris_ori :=
    (List.nodup_flatMap.mp hDir_nodup).2
  have hOwner : ∀ (i₁ i₂ : Fin tris_ori.length) (u w : Fin N₁),
      fc1tpbTriHasDirEdge (tris_ori[i₁.val]'i₁.isLt) u w →
      fc1tpbTriHasDirEdge (tris_ori[i₂.val]'i₂.isLt) u w →
      i₁ = i₂ := by
    intro i₁ i₂ u w h1 h2
    have hm1 : (u, w) ∈ triEdges (tris_ori.get i₁) := by
      rw [List.get_eq_getElem]
      exact (hMemTriEdges _ u w).mpr h1
    have hm2 : (u, w) ∈ triEdges (tris_ori.get i₂) := by
      rw [List.get_eq_getElem]
      exact (hMemTriEdges _ u w).mpr h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hPW.rel_get_of_lt hlt) hm1 hm2
    · exact (hPW.rel_get_of_lt hgt) hm2 hm1
  
  have hAdjSymm : ∀ (T : Finset (Fin N₁ × Fin N₁)) (a b : Fin tris_ori.length),
      fc1tpbDualTreeAdj tris_ori T a b → fc1tpbDualTreeAdj tris_ori T b a := by
    rintro T a b ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, he, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨e, he, Or.inl ⟨h2, h1⟩⟩
  have hReflSymm : ∀ (T : Finset (Fin N₁ × Fin N₁)) (a b : Fin tris_ori.length),
      Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori T) a b →
      Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori T) b a := by
    intro T a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hAdjSymm T _ _ hbc)).trans ih
  have hOppAdj : ∀ (i j : Fin tris_ori.length) (u w : Fin N₁),
      fc1tpbTriHasDirEdge (tris_ori[i.val]'i.isLt) u w →
      fc1tpbTriHasDirEdge (tris_ori[j.val]'j.isLt) w u →
      fc1tpbDualTreeAdj tris_ori E₁ i j := by
    intro i j u w hi hj
    have hti_mem : tris_ori[i.val]'i.isLt ∈ tris_ori := List.getElem_mem i.isLt
    have huw_dir : (u, w) ∈ combDirEdges tris_ori :=
      List.mem_flatMap.mpr ⟨tris_ori[i.val]'i.isLt, hti_mem, (hMemTriEdges _ u w).mpr hi⟩
    have hwu_dir : (w, u) ∈ combDirEdges tris_ori := hDir_symm (u, w) huw_dir
    obtain ⟨hd12, hd23, hd31⟩ := hTri_dist (tris_ori[i.val]'i.isLt) hti_mem
    have huw_ne : u ≠ w := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd12
      · exact hd23
      · exact hd31
    by_cases hlt : u < w
    · have he_E1 : (u, w) ∈ E₁ :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huw_dir, hlt⟩
      exact ⟨(u, w), he_E1, Or.inl ⟨hi, hj⟩⟩
    · have hgt : w < u := lt_of_le_of_ne (le_of_not_gt hlt) huw_ne.symm
      have he_E1 : (w, u) ∈ E₁ :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwu_dir, hgt⟩
      exact ⟨(w, u), he_E1, Or.inr ⟨hi, hj⟩⟩
  let hasVert : CombTri N₁ → Fin N₁ → Prop :=
    fun t v => v = t.1 ∨ v = t.2.1 ∨ v = t.2.2
  have hLinkFwd : ∀ (v : Fin N₁) (i : Fin tris_ori.length),
      hasVert (tris_ori[i.val]'i.isLt) v →
      ∃ a b : Fin N₁,
        (a, b) ∈ combLinkArrows tris_ori v ∧
        fc1tpbTriHasDirEdge (tris_ori[i.val]'i.isLt) v a := by
    intro v i hv
    let t := tris_ori[i.val]'i.isLt
    have ht_mem : t ∈ tris_ori := List.getElem_mem i.isLt
    by_cases h1 : v = t.1
    · refine ⟨t.2.1, t.2.2, List.mem_filterMap.mpr ⟨t, ht_mem, ?_⟩, Or.inl ⟨h1, rfl⟩⟩
      simp only [eq_true h1, ↓reduceIte]
    · by_cases h2 : v = t.2.1
      · refine ⟨t.2.2, t.1, List.mem_filterMap.mpr ⟨t, ht_mem, ?_⟩, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
        simp only [eq_false h1, eq_true h2, ↓reduceIte]
      · have h3 : v = t.2.2 := by
          rcases hv with h | h | h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact h
        refine ⟨t.1, t.2.1, List.mem_filterMap.mpr ⟨t, ht_mem, ?_⟩, Or.inr (Or.inr ⟨h3, rfl⟩)⟩
        simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte]
  have hLinkBwd : ∀ (v a b : Fin N₁),
      (a, b) ∈ combLinkArrows tris_ori v →
      ∃ idx : Fin tris_ori.length,
        fc1tpbTriHasDirEdge (tris_ori[idx.val]'idx.isLt) v a ∧
        fc1tpbTriHasDirEdge (tris_ori[idx.val]'idx.isLt) b v := by
    intro v a b hab
    rcases List.mem_filterMap.mp hab with ⟨t, ht_mem, ht_eq⟩
    rcases List.mem_iff_getElem.mp ht_mem with ⟨k, hk, rfl⟩
    let tk := tris_ori[k]'hk
    change (if v = tk.1 then some (tk.2.1, tk.2.2)
      else if v = tk.2.1 then some (tk.2.2, tk.1)
      else if v = tk.2.2 then some (tk.1, tk.2.1)
      else none) = some (a, b) at ht_eq
    refine ⟨⟨k, hk⟩, ?_⟩
    dsimp only
    by_cases h1 : v = tk.1
    · simp only [eq_true h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ht_eq
      rcases ht_eq with ⟨rfl, rfl⟩
      exact ⟨Or.inl ⟨h1, rfl⟩, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
    · by_cases h2 : v = tk.2.1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ht_eq
        rcases ht_eq with ⟨rfl, rfl⟩
        exact ⟨Or.inr (Or.inl ⟨h2, rfl⟩), Or.inl ⟨rfl, h2⟩⟩
      · by_cases h3 : v = tk.2.2
        · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at ht_eq
          rcases ht_eq with ⟨rfl, rfl⟩
          exact ⟨Or.inr (Or.inr ⟨h3, rfl⟩), Or.inr (Or.inl ⟨rfl, h3⟩)⟩
        · simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte, reduceCtorEq] at ht_eq
  have hFan : ∀ (v : Fin N₁) (i j : Fin tris_ori.length),
      hasVert (tris_ori[i.val]'i.isLt) v →
      hasVert (tris_ori[j.val]'j.isLt) v →
      Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori E₁) i j := by
    intro v i j hvi hvj
    obtain ⟨us, _hus_nodup, _hv_not, hus_len3, hus_perm⟩ := hLink v
    have hd_pos : 0 < us.length := by omega
    have hExIdx : ∀ (r : ℕ) (hr : r < us.length),
        ∃ idx : Fin tris_ori.length,
          fc1tpbTriHasDirEdge (tris_ori[idx.val]'idx.isLt) v (us[r]'hr) ∧
          fc1tpbTriHasDirEdge (tris_ori[idx.val]'idx.isLt)
            (us[(r + 1) % us.length]'(Nat.mod_lt _ hd_pos)) v := by
      intro r hr
      have hmem_map :
          (us[r]'hr, us[(r + 1) % us.length]'(Nat.mod_lt _ hd_pos)) ∈
            (List.finRange us.length).map (fun m =>
              (us[m.val]'m.isLt,
               us[(m.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) :=
        List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange ⟨r, hr⟩, rfl⟩
      exact hLinkBwd v _ _ (hus_perm.mem_iff.mpr hmem_map)
    let idxOf : ∀ (r : ℕ) (_hr : r < us.length), Fin tris_ori.length :=
      fun r hr => Classical.choose (hExIdx r hr)
    have hIdxSpec : ∀ (r : ℕ) (hr : r < us.length),
        fc1tpbTriHasDirEdge (tris_ori[(idxOf r hr).val]'(idxOf r hr).isLt) v (us[r]'hr) ∧
        fc1tpbTriHasDirEdge (tris_ori[(idxOf r hr).val]'(idxOf r hr).isLt)
          (us[(r + 1) % us.length]'(Nat.mod_lt _ hd_pos)) v :=
      fun r hr => Classical.choose_spec (hExIdx r hr)
    have hReachIdx : ∀ (r : ℕ) (hr : r < us.length),
        Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori E₁)
          (idxOf 0 hd_pos) (idxOf r hr) := by
      intro r
      induction r with
      | zero =>
        intro hr
        exact .refl
      | succ r ih =>
        intro hr1
        have hr : r < us.length := Nat.lt_of_succ_lt hr1
        have hmod : (r + 1) % us.length = r + 1 := Nat.mod_eq_of_lt hr1
        have h_right :
            fc1tpbTriHasDirEdge (tris_ori[(idxOf r hr).val]'(idxOf r hr).isLt)
              (us[r + 1]'hr1) v := by
          have h2 := (hIdxSpec r hr).2
          simpa [hmod] using h2
        have h_left :
            fc1tpbTriHasDirEdge (tris_ori[(idxOf (r + 1) hr1).val]'(idxOf (r + 1) hr1).isLt)
              v (us[r + 1]'hr1) :=
          (hIdxSpec (r + 1) hr1).1
        have hadj : fc1tpbDualTreeAdj tris_ori E₁ (idxOf r hr) (idxOf (r + 1) hr1) :=
          hOppAdj (idxOf r hr) (idxOf (r + 1) hr1) (us[r + 1]'hr1) v h_right h_left
        exact (ih hr).tail hadj
    have hToZero : ∀ (q : Fin tris_ori.length),
        hasVert (tris_ori[q.val]'q.isLt) v →
        Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori E₁) (idxOf 0 hd_pos) q := by
      intro q hvq
      obtain ⟨a, b, hab_mem, hq_va⟩ := hLinkFwd v q hvq
      have hab_map := hus_perm.mem_iff.mp hab_mem
      rcases List.mem_map.mp hab_map with ⟨m, _hm, hm_eq⟩
      have ha_eq : us[m.val]'m.isLt = a := congrArg Prod.fst hm_eq
      have hq_vm : fc1tpbTriHasDirEdge (tris_ori[q.val]'q.isLt) v (us[m.val]'m.isLt) :=
        ha_eq.symm ▸ hq_va
      have hq_eq : q = idxOf m.val m.isLt :=
        hOwner q (idxOf m.val m.isLt) v (us[m.val]'m.isLt) hq_vm (hIdxSpec m.val m.isLt).1
      rw [hq_eq]
      exact hReachIdx m.val m.isLt
    exact (hReflSymm E₁ _ _ (hToZero i hvi)).trans (hToZero j hvj)
  have hSkelDual : ∀ (u w : Fin N₁),
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges tris_ori ∨ (y, x) ∈ combDirEdges tris_ori) u w →
      ∀ (i j : Fin tris_ori.length),
        hasVert (tris_ori[i.val]'i.isLt) u →
        hasVert (tris_ori[j.val]'j.isLt) w →
        Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori E₁) i j := by
    intro u w hwalk
    induction hwalk with
    | refl =>
      intro i j hu hw
      exact hFan u i j hu hw
    | @tail x y _ hxy ih =>
      intro i j hu hy
      have hShared : ∃ k : Fin tris_ori.length,
          hasVert (tris_ori[k.val]'k.isLt) x ∧ hasVert (tris_ori[k.val]'k.isLt) y := by
        rcases hxy with hdir | hrev
        · rcases List.mem_flatMap.mp hdir with ⟨t, ht_mem, ht_edge⟩
          rcases List.mem_iff_getElem.mp ht_mem with ⟨k, hk, rfl⟩
          refine ⟨⟨k, hk⟩, ?_⟩
          dsimp only [hasVert]
          rcases (hMemTriEdges _ x y).mp ht_edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
        · rcases List.mem_flatMap.mp hrev with ⟨t, ht_mem, ht_edge⟩
          rcases List.mem_iff_getElem.mp ht_mem with ⟨k, hk, rfl⟩
          refine ⟨⟨k, hk⟩, ?_⟩
          dsimp only [hasVert]
          rcases (hMemTriEdges _ y x).mp ht_edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
          · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
      obtain ⟨k, hkx, hky⟩ := hShared
      exact (ih i k hu hkx).trans (hFan y k j hky hy)
  have hDualConn : ∀ i j : Fin tris_ori.length,
      Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori E₁) i j := by
    intro i j
    exact hSkelDual (tris_ori[i.val]'i.isLt).1 (tris_ori[j.val]'j.isLt).1
      (hSkelConn _ _) i j (Or.inl rfl) (Or.inl rfl)
  
  have hCutStep : ∀ (Vis : Finset (Fin tris_ori.length)) (a b : Fin tris_ori.length),
      Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori E₁) a b →
      a ∈ Vis → b ∉ Vis →
      ∃ x y : Fin tris_ori.length,
        x ∈ Vis ∧ y ∉ Vis ∧ fc1tpbDualTreeAdj tris_ori E₁ x y := by
    intro Vis a b hab
    induction hab with
    | refl =>
      intro ha hb
      exact (hb ha).elim
    | @tail c d _ hcd ih =>
      intro ha hd
      by_cases hc : c ∈ Vis
      · exact ⟨c, d, hc, hd, hcd⟩
      · exact ih ha hc
  let i₀ : Fin tris_ori.length := ⟨0, hF_pos⟩
  have hGrowTree : ∀ (r : ℕ), r < tris_ori.length →
      ∃ (Vis : Finset (Fin tris_ori.length)) (T : Finset (Fin N₁ × Fin N₁)),
        i₀ ∈ Vis ∧
        Vis.card = r + 1 ∧
        T ⊆ E₁ ∧
        T.card = r ∧
        (∀ e ∈ T, ∃ x ∈ Vis, ∃ y ∈ Vis,
          fc1tpbTriHasDirEdge (tris_ori[x.val]'x.isLt) e.1 e.2 ∧
          fc1tpbTriHasDirEdge (tris_ori[y.val]'y.isLt) e.2 e.1) ∧
        (∀ j ∈ Vis, Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori T) i₀ j) := by
    intro r
    induction r with
    | zero =>
      intro _hr
      refine ⟨{i₀}, ∅, Finset.mem_singleton_self i₀, Finset.card_singleton i₀,
        Finset.empty_subset E₁, Finset.card_empty, ?_, ?_⟩
      · intro e he
        exact (Finset.notMem_empty e he).elim
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
    | succ r ih =>
      intro hr1
      obtain ⟨Vis, T, hi₀, hVis_card, hT_sub, hT_card, hT_own, hT_conn⟩ :=
        ih (Nat.lt_of_succ_lt hr1)
      have hCompl_card :
          (Finset.univ \ Vis).card + Vis.card =
            (Finset.univ : Finset (Fin tris_ori.length)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vis)
      have hUniv_card : (Finset.univ : Finset (Fin tris_ori.length)).card = tris_ori.length :=
        Finset.card_fin tris_ori.length
      have hCompl_pos : 0 < (Finset.univ \ Vis).card := by omega
      obtain ⟨j_out, hj_sdiff⟩ := Finset.card_pos.mp hCompl_pos
      have hj_out : j_out ∉ Vis := (Finset.mem_sdiff.mp hj_sdiff).2
      obtain ⟨x, y, hx_in, hy_out, e_r, he_E1, h_br⟩ :=
        hCutStep Vis i₀ j_out (hDualConn i₀ j_out) hi₀ hj_out
      have he_not_T : e_r ∉ T := by
        intro he_in_T
        obtain ⟨x', hx'_in, y', hy'_in, hx'_edge, hy'_edge⟩ := hT_own e_r he_in_T
        rcases h_br with ⟨_hx_12, hy_21⟩ | ⟨_hx_21, hy_12⟩
        · have hy_eq : y = y' := hOwner y y' e_r.2 e_r.1 hy_21 hy'_edge
          exact hy_out (hy_eq ▸ hy'_in)
        · have hy_eq : y = x' := hOwner y x' e_r.1 e_r.2 hy_12 hx'_edge
          exact hy_out (hy_eq ▸ hx'_in)
      let Vis' : Finset (Fin tris_ori.length) := insert y Vis
      let T' : Finset (Fin N₁ × Fin N₁) := insert e_r T
      have hMono : ∀ a b : Fin tris_ori.length,
          fc1tpbDualTreeAdj tris_ori T a b → fc1tpbDualTreeAdj tris_ori T' a b := by
        rintro a b ⟨e, he, hcases⟩
        exact ⟨e, Finset.mem_insert_of_mem he, hcases⟩
      have hLift : ∀ j : Fin tris_ori.length,
          Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori T) i₀ j →
          Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori T') i₀ j := by
        intro j hij
        induction hij with
        | refl => exact .refl
        | tail _ hbc ih_rt => exact ih_rt.tail (hMono _ _ hbc)
      refine ⟨Vis', T', Finset.mem_insert_of_mem hi₀, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hy_out, hVis_card]
      · exact Finset.insert_subset_iff.mpr ⟨he_E1, hT_sub⟩
      · rw [Finset.card_insert_of_notMem he_not_T, hT_card]
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heT
        · rcases h_br with ⟨hx_12, hy_21⟩ | ⟨hx_21, hy_12⟩
          · exact ⟨x, Finset.mem_insert_of_mem hx_in, y, Finset.mem_insert_self y Vis,
              hx_12, hy_21⟩
          · exact ⟨y, Finset.mem_insert_self y Vis, x, Finset.mem_insert_of_mem hx_in,
              hy_12, hx_21⟩
        · obtain ⟨x', hx', y', hy', h1, h2⟩ := hT_own e heT
          exact ⟨x', Finset.mem_insert_of_mem hx', y', Finset.mem_insert_of_mem hy', h1, h2⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hj_eq | hjVis
        · rw [hj_eq]
          have hxy_T' : fc1tpbDualTreeAdj tris_ori T' x y :=
            ⟨e_r, Finset.mem_insert_self e_r T, h_br⟩
          exact (hLift x (hT_conn x hx_in)).tail hxy_T'
        · exact hLift j (hT_conn j hjVis)
  obtain ⟨Vis_all, T_star, _hi₀_all, hVis_all_card, hT_sub, hT_card, _hT_own_all, hT_conn_i0⟩ :=
    hGrowTree (tris_ori.length - 1) (by omega)
  have hVis_univ : Vis_all = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    omega
  have hT_conn : ∀ i j : Fin tris_ori.length,
      Relation.ReflTransGen (fc1tpbDualTreeAdj tris_ori T_star) i j := by
    intro i j
    have hi : i ∈ Vis_all := hVis_univ ▸ Finset.mem_univ i
    have hj : j ∈ Vis_all := hVis_univ ▸ Finset.mem_univ j
    exact (hReflSymm T_star i₀ i (hT_conn_i0 i hi)).trans (hT_conn_i0 j hj)
  
  let E_c : Finset (Fin N₁ × Fin N₁) := E₁ \ T_star
  have hSdiff_card : E_c.card + T_star.card = (combUndirEdges N₁ tris_ori).card :=
    Finset.card_sdiff_add_card_eq_card hT_sub
  have hEc_gt : N₁ < E_c.card := by omega
  have hEc_lt : ∀ e ∈ E_c, e.1 < e.2 := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hPeelCycle : ∀ (m : ℕ) (V_act : Finset (Fin N₁))
      (E_act : Finset (Fin N₁ × Fin N₁)),
      V_act.card = m →
      E_act ⊆ E_c →
      (∀ e ∈ E_act, e.1 ∈ V_act ∧ e.2 ∈ V_act) →
      V_act.card < E_act.card →
      ∃ α₀ : List (Fin N₁),
        3 ≤ α₀.length ∧ α₀.Nodup ∧
        (∀ k : Fin α₀.length,
          let u := α₀[k.val]'k.isLt
          let w := α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          u ≠ w ∧ fc1tpbMinMaxPair u w ∈ E_c) := by
    intro m
    refine Nat.strongRecOn m (fun m ih V_act E_act hm hSub hEnd hGt => ?_)
    let pInc : Fin N₁ → Fin N₁ × Fin N₁ → Prop := fun v e => e.1 = v ∨ e.2 = v
    let inc : Fin N₁ → Finset (Fin N₁ × Fin N₁) := fun v => E_act.filter (pInc v)
    by_cases hLow : ∃ v ∈ V_act, (inc v).card ≤ 1
    · obtain ⟨v, hv_mem, hv_deg⟩ := hLow
      let V_act' : Finset (Fin N₁) := V_act.erase v
      let E_act' : Finset (Fin N₁ × Fin N₁) := E_act.filter (fun e => ¬ pInc v e)
      have hCardV' : V_act'.card + 1 = V_act.card := Finset.card_erase_add_one hv_mem
      have hCardE' : (inc v).card + E_act'.card = E_act.card :=
        Finset.card_filter_add_card_filter_not (pInc v)
      have hSub' : E_act' ⊆ E_c := fun e he => hSub (Finset.mem_filter.mp he).1
      have hEnd' : ∀ e ∈ E_act', e.1 ∈ V_act' ∧ e.2 ∈ V_act' := by
        intro e he
        obtain ⟨he_in, hnot⟩ := Finset.mem_filter.mp he
        obtain ⟨he1, he2⟩ := hEnd e he_in
        have hne1 : e.1 ≠ v := fun h => hnot (Or.inl h)
        have hne2 : e.2 ≠ v := fun h => hnot (Or.inr h)
        exact ⟨Finset.mem_erase.mpr ⟨hne1, he1⟩, Finset.mem_erase.mpr ⟨hne2, he2⟩⟩
      exact ih V_act'.card (by omega) V_act' E_act' rfl hSub' hEnd' (by omega)
    · have hDeg2 : ∀ v ∈ V_act, 2 ≤ (inc v).card := by
        intro v hv
        by_contra hlt2
        exact hLow ⟨v, hv, by omega⟩
      let otherEnd : Fin N₁ → Fin N₁ × Fin N₁ → Fin N₁ :=
        fun v e => if e.1 = v then e.2 else e.1
      have hOtherSpec : ∀ (v : Fin N₁) (e : Fin N₁ × Fin N₁), e ∈ inc v →
          otherEnd v e ∈ V_act ∧ v ≠ otherEnd v e ∧ fc1tpbMinMaxPair v (otherEnd v e) = e := by
        intro v e he
        obtain ⟨he_act, he_inc⟩ := Finset.mem_filter.mp he
        have he_lt : e.1 < e.2 := hEc_lt e (hSub he_act)
        obtain ⟨he1_V, he2_V⟩ := hEnd e he_act
        by_cases h1 : e.1 = v
        · have h_oth : otherEnd v e = e.2 := by simp only [otherEnd, eq_true h1, ↓reduceIte]
          rw [h_oth]
          have hv_lt : v < e.2 := h1 ▸ he_lt
          refine ⟨he2_V, ne_of_lt hv_lt, ?_⟩
          simp only [fc1tpbMinMaxPair, hv_lt, ↓reduceIte]
          exact Prod.ext h1.symm rfl
        · have h2 : e.2 = v := he_inc.resolve_left h1
          have h_oth : otherEnd v e = e.1 := by simp only [otherEnd, eq_false h1, ↓reduceIte]
          rw [h_oth]
          have he1_lt : e.1 < v := h2 ▸ he_lt
          have hnot_lt : ¬ v < e.1 := not_lt_of_gt he1_lt
          refine ⟨he1_V, ne_of_gt he1_lt, ?_⟩
          simp only [fc1tpbMinMaxPair, hnot_lt, ↓reduceIte]
          exact Prod.ext rfl h2.symm
      have hInjOther : ∀ v : Fin N₁, Set.InjOn (otherEnd v) ↑(inc v) := by
        intro v e₁ he₁ e₂ he₂ hEq
        have he₁' : e₁ ∈ inc v := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ inc v := Finset.mem_coe.mp he₂
        calc e₁ = fc1tpbMinMaxPair v (otherEnd v e₁) := (hOtherSpec v e₁ he₁').2.2.symm
          _ = fc1tpbMinMaxPair v (otherEnd v e₂) := by rw [hEq]
          _ = e₂ := (hOtherSpec v e₂ he₂').2.2
      have hNext : ∀ v ∈ V_act, ∀ prev : Fin N₁,
          ∃ w : Fin N₁,
            w ∈ V_act ∧ w ≠ prev ∧ v ≠ w ∧ fc1tpbMinMaxPair v w ∈ E_act := by
        intro v hv prev
        let N_v : Finset (Fin N₁) := (inc v).image (otherEnd v)
        have hNv_card : N_v.card = (inc v).card :=
          Finset.card_image_of_injOn (hInjOther v)
        have hNv_ge2 : 2 ≤ N_v.card := hNv_card ▸ hDeg2 v hv
        have hErase_card : (N_v.erase prev).card =
            if prev ∈ N_v then N_v.card - 1 else N_v.card :=
          Finset.card_erase_eq_ite
        have hErase_pos : 0 < (N_v.erase prev).card := by
          rw [hErase_card]
          split_ifs <;> omega
        obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hErase_pos
        obtain ⟨hw_ne_prev, hw_Nv⟩ := Finset.mem_erase.mp hw_er
        rcases Finset.mem_image.mp hw_Nv with ⟨e, he_inc, rfl⟩
        obtain ⟨hw_V, hv_ne_w, hpair_e⟩ := hOtherSpec v e he_inc
        exact ⟨otherEnd v e, hw_V, hw_ne_prev, hv_ne_w,
          hpair_e.symm ▸ (Finset.mem_filter.mp he_inc).1⟩
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < E_act.card by omega)
      have he₀_lt : e₀.1 < e₀.2 := hEc_lt e₀ (hSub he₀)
      obtain ⟨he₀_1, he₀_2⟩ := hEnd e₀ he₀
      have he₀_pair : fc1tpbMinMaxPair e₀.1 e₀.2 ∈ E_act := by
        have h_eq : fc1tpbMinMaxPair e₀.1 e₀.2 = e₀ := by
          simp only [fc1tpbMinMaxPair, he₀_lt, ↓reduceIte, Prod.mk.eta]
        exact h_eq.symm ▸ he₀
      let EdgeState := {p : Fin N₁ × Fin N₁ //
        p.1 ∈ V_act ∧ p.2 ∈ V_act ∧ p.1 ≠ p.2 ∧ fc1tpbMinMaxPair p.1 p.2 ∈ E_act}
      let initState : EdgeState := ⟨(e₀.1, e₀.2), he₀_1, he₀_2, ne_of_lt he₀_lt, he₀_pair⟩
      let stepState : EdgeState → EdgeState := fun s =>
        let hExW := hNext s.1.2 s.2.2.1 s.1.1
        let c := Classical.choose hExW
        have hc := Classical.choose_spec hExW
        ⟨(s.1.2, c), s.2.2.1, hc.1, hc.2.2.1, hc.2.2.2⟩
      let state : ℕ → EdgeState := fun r => Nat.rec initState (fun _ s => stepState s) r
      let walk : ℕ → Fin N₁ := fun r => (state r).1.1
      have hWalkSucc : ∀ r : ℕ, walk (r + 1) = (state r).1.2 := fun _ => rfl
      have hWalkStepNe : ∀ r : ℕ, walk r ≠ walk (r + 1) := fun r => (state r).2.2.2.1
      have hWalkStepEc : ∀ r : ℕ, fc1tpbMinMaxPair (walk r) (walk (r + 1)) ∈ E_c :=
        fun r => hSub (state r).2.2.2.2
      have hWalkNoBack : ∀ r : ℕ, walk (r + 2) ≠ walk r := by
        intro r
        change (state (r + 1)).1.2 ≠ (state r).1.1
        exact (Classical.choose_spec (hNext (state r).1.2 (state r).2.2.1 (state r).1.1)).2.1
      have hCardLt : Fintype.card (Fin N₁) < Fintype.card (Fin (N₁ + 1)) := by simp
      obtain ⟨r₁, r₂, hr_ne, hwalk_eq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (N₁ + 1) => walk r.val) hCardLt
      have hExRep : ∃ j : ℕ, ∃ i < j, walk i = walk j := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
        · exact ⟨r₂.val, r₁.val, hlt, hwalk_eq⟩
        · exact ⟨r₁.val, r₂.val, hgt, hwalk_eq.symm⟩
      let decRep : DecidablePred (fun j : ℕ => ∃ i < j, walk i = walk j) := Classical.decPred _
      let j_star : ℕ := @Nat.find _ decRep hExRep
      obtain ⟨i_star, hi_lt_j, hEq_ij⟩ : ∃ i < j_star, walk i = walk j_star :=
        @Nat.find_spec _ decRep hExRep
      have hj_min : ∀ m : ℕ, m < j_star → ¬ ∃ i < m, walk i = walk m :=
        fun m hm => @Nat.find_min _ decRep hExRep m hm
      let L : ℕ := j_star - i_star
      have hne_j1 : j_star ≠ i_star + 1 := by
        intro h1
        exact hWalkStepNe i_star (h1 ▸ hEq_ij)
      have hne_j2 : j_star ≠ i_star + 2 := by
        intro h2
        exact hWalkNoBack i_star (h2 ▸ hEq_ij).symm
      have hL3 : 3 ≤ L := by omega
      let α₀ : List (Fin N₁) := (List.range L).map (fun k => walk (i_star + k))
      have hLen_α₀ : α₀.length = L := by simp [α₀]
      have hNodup_α₀ : α₀.Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range
        intro k₁ hk₁ k₂ hk₂ hEq
        have hk₁L : k₁ < L := List.mem_range.mp hk₁
        have hk₂L : k₂ < L := List.mem_range.mp hk₂
        by_contra hkne
        rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
        · exact hj_min (i_star + k₂) (by omega) ⟨i_star + k₁, by omega, hEq⟩
        · exact hj_min (i_star + k₁) (by omega) ⟨i_star + k₂, by omega, hEq.symm⟩
      refine ⟨α₀, by omega, hNodup_α₀, ?_⟩
      intro k
      have hkL : k.val < L := hLen_α₀ ▸ k.isLt
      have hu_eq : α₀[k.val]'k.isLt = walk (i_star + k.val) := by
        simp [α₀]
      have hw_eq :
          α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            walk ((i_star + k.val) + 1) := by
        have h_get :
            α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              walk (i_star + (k.val + 1) % L) := by
          simp [α₀, hLen_α₀]
        rw [h_get]
        by_cases hk1 : k.val + 1 < L
        · rw [Nat.mod_eq_of_lt hk1, Nat.add_assoc]
        · have hk1_eq : k.val + 1 = L := by omega
          have hj_eq : j_star = (i_star + k.val) + 1 := by omega
          rw [hk1_eq, Nat.mod_self, Nat.add_zero, hEq_ij, hj_eq]
      dsimp only
      rw [hu_eq, hw_eq]
      exact ⟨hWalkStepNe (i_star + k.val), hWalkStepEc (i_star + k.val)⟩
  obtain ⟨α₀, hLen3, hNodup_α₀, hEdges_α₀⟩ :=
    hPeelCycle (Finset.univ : Finset (Fin N₁)).card Finset.univ E_c rfl Finset.Subset.rfl
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (by simpa only [Finset.card_fin] using hEc_gt)
  
  refine ⟨T_star, α₀, hT_sub, hT_conn, hLen3, hNodup_α₀, fun k => ?_⟩
  obtain ⟨huw_ne, hpair_Ec⟩ := hEdges_α₀ k
  obtain ⟨hpair_E1, hpair_not_T⟩ := Finset.mem_sdiff.mp hpair_Ec
  have hpair_dir :
      fc1tpbMinMaxPair (α₀[k.val]'k.isLt)
        (α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
        combDirEdges tris_ori :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hpair_E1).1
  dsimp only
  refine ⟨?_, hpair_not_T⟩
  by_cases hlt :
      α₀[k.val]'k.isLt <
        α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
  · simpa only [fc1tpbMinMaxPair, hlt, ↓reduceIte] using hpair_dir
  · have hrev_dir :
        (α₀[(k.val + 1) % α₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
         α₀[k.val]'k.isLt) ∈ combDirEdges tris_ori := by
      simpa only [fc1tpbMinMaxPair, hlt, ↓reduceIte] using hpair_dir
    exact hDir_symm _ hrev_dir

