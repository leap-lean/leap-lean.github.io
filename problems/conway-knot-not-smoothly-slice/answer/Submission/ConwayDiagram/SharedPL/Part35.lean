import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem simplicial_2complex_f2_euler_le_one : Simplicial2EulerLeOneProp :=
by
  intro n verts tris hNodup hTris hVertConn hDualConn hEdgeLe2 hBdryEdge edgesSet
  have hEdgesMem : ∀ e : Finset (Fin n), e ∈ edgesSet ↔ e.card = 2 ∧ ∃ f ∈ tris, e ⊆ f := by
    intro e
    simp [edgesSet]
  let edgeTris : Finset (Fin n) → List (Finset (Fin n)) :=
    fun e => tris.filter (fun f => decide (e ⊆ f))
  have hEdgeTrisMem : ∀ e f : Finset (Fin n), f ∈ edgeTris e ↔ f ∈ tris ∧ e ⊆ f := by
    intro e f
    simp [edgeTris]
  have hEdgeLe2' : ∀ e : Finset (Fin n), e.card = 2 → (∃ f ∈ tris, e ⊆ f) →
      (edgeTris e).length ≤ 2 := hEdgeLe2
  have hBdryEdge' : ∃ e₀ : Finset (Fin n), e₀.card = 2 ∧ (edgeTris e₀).length = 1 := hBdryEdge
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTwoZero : ((2 : ℕ) : ZMod 2) = 0 := rfl
  let trisSet : Finset (Finset (Fin n)) := tris.toFinset
  have hCardTris : trisSet.card = tris.length := List.toFinset_card_of_nodup hNodup
  have hDim₂ : Module.finrank (ZMod 2) (↥trisSet → ZMod 2) = tris.length := by
    rw [Module.finrank_pi (ZMod 2), Fintype.card_coe, hCardTris]
  have hDim₁ : Module.finrank (ZMod 2) (↥edgesSet → ZMod 2) = edgesSet.card := by
    rw [Module.finrank_pi (ZMod 2), Fintype.card_coe]
  have hDim₀ : Module.finrank (ZMod 2) (↥verts → ZMod 2) = verts.card := by
    rw [Module.finrank_pi (ZMod 2), Fintype.card_coe]
  let d₂ : (↥trisSet → ZMod 2) →ₗ[ZMod 2] (↥edgesSet → ZMod 2) := {
    toFun := fun c e => ∑ f : ↥trisSet, if e.1 ⊆ f.1 then c f else 0
    map_add' := fun c₁ c₂ => by
      ext e
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    map_smul' := fun r c => by
      ext e
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
  }
  let d₁ : (↥edgesSet → ZMod 2) →ₗ[ZMod 2] (↥verts → ZMod 2) := {
    toFun := fun z v => ∑ e : ↥edgesSet, if v.1 ∈ e.1 then z e else 0
    map_add' := fun z₁ z₂ => by
      ext v
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    map_smul' := fun r z => by
      ext v
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
  }
  let aug₀ : Module.Dual (ZMod 2) (↥verts → ZMod 2) := {
    toFun := fun x => ∑ v : ↥verts, x v
    map_add' := fun x₁ x₂ => by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
  }
  have hRangeLeKer : LinearMap.range d₂ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    change (∑ e : ↥edgesSet,
      if v.1 ∈ e.1 then (∑ f : ↥trisSet, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
    have hPush : ∀ e : ↥edgesSet,
        (if v.1 ∈ e.1 then (∑ f : ↥trisSet, if e.1 ⊆ f.1 then c f else 0) else 0) =
        ∑ f : ↥trisSet, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
      intro e
      by_cases hv : v.1 ∈ e.1 <;> simp [hv]
    simp_rw [hPush]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hf_mem : f.1 ∈ tris := List.mem_toFinset.mp f.2
    have hf_card : f.1.card = 3 := (hTris f.1 hf_mem).1
    have hCoe : (∑ e : ↥edgesSet, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0) =
        ∑ e ∈ edgesSet.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1), c f := by
      rw [Finset.sum_filter]
      exact Finset.sum_coe_sort edgesSet (fun e => if v.1 ∈ e ∧ e ⊆ f.1 then c f else 0)
    rw [hCoe, Finset.sum_const, nsmul_eq_mul]
    set S := edgesSet.filter (fun e => v.1 ∈ e ∧ e ⊆ f.1)
    by_cases hv_f : v.1 ∈ f.1
    · have hS_eq : S = (f.1.erase v.1).image (fun u => ({v.1, u} : Finset (Fin n))) := by
        ext e
        simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, hEdgesMem]
        constructor
        · rintro ⟨⟨he_card, _⟩, hv_e, he_sub⟩
          have hcard1 : (e.erase v.1).card = 1 := by
            rw [Finset.card_erase_of_mem hv_e, he_card]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
          have hu_mem : u ∈ e.erase v.1 := by
            rw [hu_eq]
            exact Finset.mem_singleton_self u
          obtain ⟨hu_ne, hu_e⟩ := Finset.mem_erase.mp hu_mem
          refine ⟨u, ⟨hu_ne, he_sub hu_e⟩, ?_⟩
          calc ({v.1, u} : Finset (Fin n))
              = insert v.1 ({u} : Finset (Fin n)) := rfl
            _ = insert v.1 (e.erase v.1) := by rw [← hu_eq]
            _ = e := Finset.insert_erase hv_e
        · rintro ⟨u, ⟨hu_ne, hu_f⟩, rfl⟩
          have he_sub : ({v.1, u} : Finset (Fin n)) ⊆ f.1 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hv_f
            · rw [Finset.mem_singleton.mp hx']; exact hu_f
          refine ⟨⟨Finset.card_pair hu_ne.symm, ⟨f.1, hf_mem, he_sub⟩⟩,
            Finset.mem_insert_self v.1 {u}, he_sub⟩
      have hInj : Set.InjOn (fun u : Fin n => ({v.1, u} : Finset (Fin n))) (f.1.erase v.1) := by
        intro u₁ hu₁ u₂ _ hEq
        have hEq' : ({v.1, u₁} : Finset (Fin n)) = {v.1, u₂} := hEq
        have hu₁_ne : u₁ ≠ v.1 := (Finset.mem_erase.mp hu₁).1
        have hu₁_in : u₁ ∈ ({v.1, u₂} : Finset (Fin n)) := by
          rw [← hEq']
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hu₁_in with h1 | h2
        · exact absurd h1 hu₁_ne
        · exact Finset.mem_singleton.mp h2
      have hCardS : S.card = 2 := by
        rw [hS_eq, Finset.card_image_of_injOn hInj, Finset.card_erase_of_mem hv_f, hf_card]
      rw [hCardS, hTwoZero, zero_mul]
    · have hS_empty : S = ∅ := by
        ext e
        simp only [S, Finset.mem_filter]
        constructor
        · rintro ⟨_, hv_e, he_sub⟩
          exact False.elim (hv_f (he_sub hv_e))
        · intro he
          simp at he
      rw [hS_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
  have hRank₂_le_Ker₁ :
      Module.finrank (ZMod 2) (LinearMap.range d₂) ≤ Module.finrank (ZMod 2) (LinearMap.ker d₁) :=
    Submodule.finrank_mono hRangeLeKer
  have hInj₂ : Function.Injective d₂ := by
    intro c₁ c₂ hEq
    suffices hZero : ∀ c : ↥trisSet → ZMod 2, d₂ c = 0 → c = 0 by
      have hSub : d₂ (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
      exact sub_eq_zero.mp (hZero (c₁ - c₂) hSub)
    intro c hc
    let cExt : Finset (Fin n) → ZMod 2 := fun f => if hf : f ∈ trisSet then c ⟨f, hf⟩ else 0
    have hcExt_coe : ∀ f : ↥trisSet, c f = cExt f.1 := by
      intro f
      simp [cExt, f.2]
    have hSumZero : ∀ e : Finset (Fin n), e ∈ edgesSet →
        ∑ f ∈ trisSet.filter (fun f => e ⊆ f), cExt f = 0 := by
      intro e he
      have hEval : d₂ c ⟨e, he⟩ = 0 := congr_fun hc ⟨e, he⟩
      have hEval' : (∑ f : ↥trisSet, if e ⊆ f.1 then cExt f.1 else 0) = 0 := by
        calc (∑ f : ↥trisSet, if e ⊆ f.1 then cExt f.1 else 0)
            = ∑ f : ↥trisSet, if e ⊆ f.1 then c f else 0 := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [hcExt_coe f]
          _ = d₂ c ⟨e, he⟩ := rfl
          _ = 0 := hEval
      rw [Finset.sum_filter]
      rw [← Finset.sum_coe_sort trisSet (fun f => if e ⊆ f then cExt f else 0)]
      exact hEval'
    have hDualStep : ∀ a b : Finset (Fin n),
        (a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) → cExt a = cExt b := by
      rintro a b ⟨ha, hb, hab_card⟩
      by_cases hab : a = b
      · rw [hab]
      · let e := a ∩ b
        have he_a : e ⊆ a := Finset.inter_subset_left
        have he_b : e ⊆ b := Finset.inter_subset_right
        have he : e ∈ edgesSet := (hEdgesMem e).mpr ⟨hab_card, a, ha, he_a⟩
        have hSubPair : ({a, b} : Finset (Finset (Fin n))) ⊆ trisSet.filter (fun f => e ⊆ f) := by
          intro f hf
          rw [Finset.mem_filter]
          rcases Finset.mem_insert.mp hf with rfl | hf'
          · exact ⟨List.mem_toFinset.mpr ha, he_a⟩
          · rw [Finset.mem_singleton.mp hf']
            exact ⟨List.mem_toFinset.mpr hb, he_b⟩
        have hFilterEq : trisSet.filter (fun f => e ⊆ f) = (edgeTris e).toFinset := by
          ext f
          simp only [trisSet, Finset.mem_filter, List.mem_toFinset, hEdgeTrisMem]
        have hCardLe2 : (trisSet.filter (fun f => e ⊆ f)).card ≤ 2 := by
          rw [hFilterEq]
          exact le_trans (List.toFinset_card_le (edgeTris e)) (hEdgeLe2' e hab_card ⟨a, ha, he_a⟩)
        have hPairCard : ({a, b} : Finset (Finset (Fin n))).card = 2 := Finset.card_pair hab
        have hSetEq : ({a, b} : Finset (Finset (Fin n))) = trisSet.filter (fun f => e ⊆ f) :=
          Finset.eq_of_subset_of_card_le hSubPair (by omega)
        have hPairSum : ∑ f ∈ ({a, b} : Finset (Finset (Fin n))), cExt f = 0 := by
          rw [hSetEq]
          exact hSumZero e he
        rw [Finset.sum_pair hab] at hPairSum
        exact CharTwo.add_eq_zero.mp hPairSum
    have hDualPath : ∀ a b : Finset (Fin n),
        Relation.ReflTransGen (fun x y => x ∈ tris ∧ y ∈ tris ∧ (x ∩ y).card = 2) a b →
        cExt a = cExt b := by
      intro a b hRel
      exact Relation.ReflTransGen.head_induction_on hRel rfl
        (fun hStep _ ih => (hDualStep _ _ hStep).trans ih)
    obtain ⟨e₀, he₀_card, he₀_len⟩ := hBdryEdge'
    obtain ⟨f₀, hf₀_eq⟩ := List.length_eq_one_iff.mp he₀_len
    have hf₀_in : f₀ ∈ edgeTris e₀ := by
      rw [hf₀_eq]
      simp
    obtain ⟨hf₀_mem, he₀_sub⟩ := (hEdgeTrisMem e₀ f₀).mp hf₀_in
    have he₀ : e₀ ∈ edgesSet := (hEdgesMem e₀).mpr ⟨he₀_card, f₀, hf₀_mem, he₀_sub⟩
    have hBdrySetEq : trisSet.filter (fun f => e₀ ⊆ f) = {f₀} := by
      ext f
      simp only [trisSet, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      rw [← hEdgeTrisMem e₀ f, hf₀_eq, List.mem_singleton]
    have hcExt_f₀ : cExt f₀ = 0 := by
      have h0 := hSumZero e₀ he₀
      rwa [hBdrySetEq, Finset.sum_singleton] at h0
    ext f
    rw [Pi.zero_apply, hcExt_coe f]
    have hf_mem : f.1 ∈ tris := List.mem_toFinset.mp f.2
    rw [hDualPath f.1 f₀ (hDualConn f.1 hf_mem f₀ hf₀_mem), hcExt_f₀]
  have hRank₂ : Module.finrank (ZMod 2) (LinearMap.range d₂) = tris.length := by
    rw [LinearMap.finrank_range_of_inj hInj₂, hDim₂]
  obtain ⟨hVertsNe, hConn⟩ := hVertConn
  obtain ⟨v₀_val, hv₀_mem⟩ := hVertsNe
  let v₀ : ↥verts := ⟨v₀_val, hv₀_mem⟩
  have hAug₀_ne : aug₀ ≠ 0 := by
    intro hZero
    have h1 : aug₀ (Pi.single v₀ (1 : ZMod 2)) = 0 := by
      rw [hZero]
      rfl
    have h2 : aug₀ (Pi.single v₀ (1 : ZMod 2)) = 1 := by
      change (∑ v : ↥verts, (Pi.single v₀ (1 : ZMod 2) : ↥verts → ZMod 2) v) = 1
      simp [Pi.single_apply]
    rw [h2] at h1
    exact one_ne_zero h1
  have hRange₁_le_Ker₀ : LinearMap.range d₁ ≤ LinearMap.ker aug₀ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change (∑ v : ↥verts, ∑ e : ↥edgesSet, if v.1 ∈ e.1 then z e else 0) = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    obtain ⟨he_card, f, hf_mem, he_f⟩ := (hEdgesMem e.1).mp e.2
    have he_verts : e.1 ⊆ verts := fun v hv => (hTris f hf_mem).2 (he_f hv)
    have hCoe : (∑ v : ↥verts, if v.1 ∈ e.1 then z e else 0) =
        ∑ v ∈ verts.filter (fun v => v ∈ e.1), z e := by
      rw [Finset.sum_filter]
      exact Finset.sum_coe_sort verts (fun v => if v ∈ e.1 then z e else 0)
    have hFiltEq : verts.filter (fun v => v ∈ e.1) = e.1 := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hv => ⟨he_verts hv, hv⟩⟩
    rw [hCoe, hFiltEq, Finset.sum_const, nsmul_eq_mul, he_card, hTwoZero, zero_mul]
  have hKer₀_le_Range₁ : LinearMap.ker aug₀ ≤ LinearMap.range d₁ := by
    let delta₀ : Fin n → (↥verts → ZMod 2) :=
      fun a => if ha : a ∈ verts then Pi.single ⟨a, ha⟩ (1 : ZMod 2) else 0
    have hAddSelfC₀ : ∀ y : ↥verts → ZMod 2, y + y = 0 := by
      intro y
      ext w
      exact CharTwo.add_self_eq_zero (y w)
    have hStep₁ : ∀ a c : Fin n, (∃ f ∈ tris, a ∈ f ∧ c ∈ f) →
        delta₀ a + delta₀ c ∈ LinearMap.range d₁ := by
      rintro a c ⟨f, hf_mem, ha_f, hc_f⟩
      by_cases hac : a = c
      · rw [hac, hAddSelfC₀]
        exact Submodule.zero_mem _
      · have hf_verts : f ⊆ verts := (hTris f hf_mem).2
        have ha : a ∈ verts := hf_verts ha_f
        have hc : c ∈ verts := hf_verts hc_f
        let e : Finset (Fin n) := {a, c}
        have he_sub : e ⊆ f := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha_f
          · rw [Finset.mem_singleton.mp hx']; exact hc_f
        have he : e ∈ edgesSet :=
          (hEdgesMem e).mpr ⟨Finset.card_pair hac, f, hf_mem, he_sub⟩
        let z_e : ↥edgesSet → ZMod 2 := Pi.single ⟨e, he⟩ (1 : ZMod 2)
        refine ⟨z_e, ?_⟩
        ext w
        change (∑ e' : ↥edgesSet, if w.1 ∈ e'.1 then z_e e' else 0) =
          delta₀ a w + delta₀ c w
        have hLHS : (∑ e' : ↥edgesSet, if w.1 ∈ e'.1 then z_e e' else 0) =
            if w.1 ∈ e then (1 : ZMod 2) else 0 := by
          have hSummand : ∀ e' : ↥edgesSet,
              (if w.1 ∈ e'.1 then z_e e' else 0) =
              if e' = ⟨e, he⟩ then (if w.1 ∈ e then (1 : ZMod 2) else 0) else 0 := by
            intro e'
            by_cases hEq : e' = ⟨e, he⟩
            · subst hEq; simp [z_e]
            · simp [z_e, hEq]
          simp_rw [hSummand]
          simp
        rw [hLHS]
        simp only [delta₀, ha, hc, ↓reduceDIte, Pi.single_apply, Subtype.ext_iff, e,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hwa : w.1 = a
        · simp [hwa, hac]
        · by_cases hwc : w.1 = c
          · simp [hwc, Ne.symm hac]
          · simp [hwa, hwc]
    have hPath₁ : ∀ a b : Fin n,
        Relation.ReflTransGen (fun x y => ∃ f ∈ tris, x ∈ f ∧ y ∈ f) a b →
        delta₀ a + delta₀ b ∈ LinearMap.range d₁ := by
      intro a b hRel
      refine Relation.ReflTransGen.head_induction_on hRel ?_ fun {a' c'} hStep _ ih => ?_
      · rw [hAddSelfC₀]
        exact Submodule.zero_mem _
      · have hSumMem : (delta₀ a' + delta₀ c') + (delta₀ c' + delta₀ b) ∈ LinearMap.range d₁ :=
          Submodule.add_mem _ (hStep₁ a' c' hStep) ih
        have hCancel : (delta₀ a' + delta₀ c') + (delta₀ c' + delta₀ b) = delta₀ a' + delta₀ b := by
          ext w
          simp only [Pi.add_apply]
          calc (delta₀ a' w + delta₀ c' w) + (delta₀ c' w + delta₀ b w)
              = delta₀ a' w + (delta₀ c' w + delta₀ c' w) + delta₀ b w := by ring
            _ = delta₀ a' w + 0 + delta₀ b w := by rw [CharTwo.add_self_eq_zero]
            _ = delta₀ a' w + delta₀ b w := by ring
        rwa [hCancel] at hSumMem
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx_sum : ∑ u : ↥verts, x u = 0 := hx
    let basis₀ : ↥verts → (↥verts → ZMod 2) := fun u => Pi.single u (1 : ZMod 2)
    have hPairMem : ∀ u : ↥verts, basis₀ u + basis₀ v₀ ∈ LinearMap.range d₁ := by
      intro u
      have hMem := hPath₁ u.1 v₀.1 (hConn u.1 u.2 v₀.1 v₀.2)
      have hu_eq : delta₀ u.1 = basis₀ u := by simp [delta₀, basis₀, u.2]
      have hv₀_eq : delta₀ v₀.1 = basis₀ v₀ := by simp [delta₀, basis₀, v₀.2]
      rwa [hu_eq, hv₀_eq] at hMem
    have hDecomp : x = ∑ u : ↥verts, x u • (basis₀ u + basis₀ v₀) := by
      ext w
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, hx_sum, zero_mul, add_zero]
      have hTerm : ∀ u : ↥verts, x u * basis₀ u w = if w = u then x u else 0 := by
        intro u
        simp only [basis₀, Pi.single_apply]
        split_ifs <;> simp
      simp_rw [hTerm]
      simp
    rw [hDecomp]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (x u) (hPairMem u)
  have hRange₁_eq : LinearMap.range d₁ = LinearMap.ker aug₀ :=
    le_antisymm hRange₁_le_Ker₀ hKer₀_le_Range₁
  have hRank₁ : Module.finrank (ZMod 2) (LinearMap.range d₁) + 1 = verts.card := by
    rw [hRange₁_eq, Module.Dual.finrank_ker_add_one_of_ne_zero hAug₀_ne, hDim₀]
  have hRN₁ : Module.finrank (ZMod 2) (LinearMap.range d₁) +
      Module.finrank (ZMod 2) (LinearMap.ker d₁) = edgesSet.card := by
    rw [LinearMap.finrank_range_add_finrank_ker d₁, hDim₁]
  omega


theorem polytope_and_central_arrangement_euler_eq_two : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid →
      ArrPolytopeAndCentralEulerSpec planes R_box :=
by
  classical
  have hFin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have exists_pos_lt_all : ∀ (L : List ℝ), (∀ x ∈ L, 0 < x) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ L, δ < x := by
    intro L hL
    induction L with
    | nil => exact ⟨1, zero_lt_one, by simp⟩
    | cons a rest ih =>
      have ha : 0 < a := hL a List.mem_cons_self
      obtain ⟨δ₀, hδ₀, hrest⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
      refine ⟨min (a / 2) δ₀, lt_min (by linarith) hδ₀, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (hrest x hmem)
  have exists_nonzero_inner_finset : ∀ (D : Finset R3), (∀ d ∈ D, d ≠ 0) →
      ∃ e : R3, ∀ d ∈ D, inner ℝ d e ≠ 0 := by
    intro D hD
    induction D using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert d rest hd_not_mem ih =>
      have hd : d ≠ 0 := hD d (Finset.mem_insert_self d rest)
      obtain ⟨e₀, he₀⟩ := ih (fun m hm => hD m (Finset.mem_insert_of_mem hm))
      by_cases h0 : inner ℝ d e₀ ≠ 0
      · refine ⟨e₀, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · exact h0
        · exact he₀ m hmem
      · have hd0 : inner ℝ d e₀ = 0 := not_not.mp h0
        by_cases hRestNe : rest.Nonempty
        · let stepFn : R3 → ℝ := fun m => |inner ℝ m e₀| / (|inner ℝ m d| + 1)
          obtain ⟨m_min, hm_min_mem, hm_min_le⟩ := Finset.exists_min_image rest stepFn hRestNe
          have hm_min_pos : 0 < stepFn m_min :=
            div_pos (abs_pos.mpr (he₀ m_min hm_min_mem)) (by positivity)
          let t : ℝ := stepFn m_min / 2
          have ht_pos : 0 < t := half_pos hm_min_pos
          refine ⟨e₀ + t • d, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hmem
          · rw [inner_add_right, inner_smul_right, hd0, zero_add]
            exact mul_ne_zero (ne_of_gt ht_pos) (inner_self_eq_zero.not.mpr hd)
          · rw [inner_add_right, inner_smul_right]
            have hlt : t < stepFn m := lt_of_lt_of_le (half_lt_self hm_min_pos) (hm_min_le m hmem)
            have hmul : t * (|inner ℝ m d| + 1) < |inner ℝ m e₀| :=
              (lt_div_iff₀ (by positivity)).mp hlt
            intro hsum0
            have heq_neg : inner ℝ m e₀ = -(t * inner ℝ m d) := by linarith
            have habs_eq : |inner ℝ m e₀| = t * |inner ℝ m d| := by
              rw [heq_neg, abs_neg, abs_mul, abs_of_pos ht_pos]
            linarith
        · refine ⟨e₀ + d, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hmem
          · rw [inner_add_right, hd0, zero_add]
            exact inner_self_eq_zero.not.mpr hd
          · exact absurd ⟨m, hmem⟩ hRestNe
  have arrHomSign_zero_iff : ∀ (normals : List R3) (v : R3) (i : Fin normals.length),
      arrHomSign normals v i = 0 ↔ inner ℝ (normals[i.val]'i.isLt) v < 0 := by
    intro normals v i
    dsimp only [arrHomSign]
    split_ifs with h1 h2 <;> simp [h1]
  have arrHomSign_one_iff : ∀ (normals : List R3) (v : R3) (i : Fin normals.length),
      arrHomSign normals v i = 1 ↔ inner ℝ (normals[i.val]'i.isLt) v = 0 := by
    intro normals v i
    dsimp only [arrHomSign]
    split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h0 => absurd (h0 ▸ h1) (lt_irrefl 0)⟩
    · simp [h2]
    · simp [h2]
  have arrHomSign_two_iff : ∀ (normals : List R3) (v : R3) (i : Fin normals.length),
      arrHomSign normals v i = 2 ↔ 0 < inner ℝ (normals[i.val]'i.isLt) v := by
    intro normals v i
    dsimp only [arrHomSign]
    split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun hpos => absurd (lt_trans hpos h1) (lt_irrefl _)⟩
    · exact ⟨fun h => absurd h (by decide), fun hpos => absurd h2 (ne_of_gt hpos)⟩
    · have hpos : 0 < inner ℝ (normals[i.val]'i.isLt) v :=
        lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      simp [hpos]
  have arrHomRealizable_alt_sum : ∀ (normals : List R3), (∀ n ∈ normals, n ≠ 0) →
      ∑ σ ∈ arrHomRealizable normals, (-1 : ℤ) ^ (arrHomRank normals σ) = -1 := by
    intro normals
    induction normals with
    | nil =>
      intro _
      let σ₀ : ArrSign 0 := arrHomSign [] (0 : R3)
      have hEq : arrHomRealizable [] = {σ₀} := by
        ext σ
        simp only [arrHomRealizable, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl; exact ⟨0, rfl⟩
      have hSub : arrHomDirSubmod [] σ₀ = (⊤ : Submodule ℝ R3) := by
        ext v
        simp only [arrHomDirSubmod, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
        intro i; exact Fin.elim0 i
      have hRk : arrHomRank [] σ₀ = 3 := by
        dsimp only [arrHomRank]
        rw [hSub, finrank_top, finrank_euclideanSpace_fin]
      rw [hEq, Finset.sum_singleton, hRk]
      norm_num
    | cons n rest ih =>
      intro hne
      have hn : n ≠ 0 := hne n List.mem_cons_self
      have hrest : ∀ m ∈ rest, m ≠ 0 := fun m hm => hne m (List.mem_cons_of_mem n hm)
      let tailSign : ArrSign (n :: rest).length → ArrSign rest.length :=
        fun σ' j => σ' j.succ
      have hTailHom : ∀ v : R3, tailSign (arrHomSign (n :: rest) v) = arrHomSign rest v := by
        intro v; funext j; dsimp only [tailSign, arrHomSign]; rfl
      have hMaps : ∀ σ' ∈ arrHomRealizable (n :: rest), tailSign σ' ∈ arrHomRealizable rest := by
        intro σ' hσ'
        simp only [arrHomRealizable, Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
        rcases hσ' with ⟨v, rfl⟩
        exact ⟨v, hTailHom v⟩
      rw [← Finset.sum_fiberwise_of_maps_to hMaps]
      suffices hFib : ∀ σ ∈ arrHomRealizable rest,
          ∑ σ' ∈ (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ),
            (-1 : ℤ) ^ (arrHomRank (n :: rest) σ') = (-1 : ℤ) ^ (arrHomRank rest σ) by
        rw [Finset.sum_congr rfl hFib]
        exact ih hrest
      intro σ hσ
      have hσ_real : ∃ v : R3, arrHomSign rest v = σ := by
        simpa only [arrHomRealizable, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
      rcases hσ_real with ⟨v_base, hv_base⟩
      let W : Submodule ℝ R3 := arrHomDirSubmod rest σ
      let d : ℕ := arrHomRank rest σ
      let C_open : Set R3 := {v : R3 | arrHomSign rest v = σ}
      have hv_base_C : v_base ∈ C_open := hv_base
      have hC_sub_W : C_open ⊆ (W : Set R3) := by
        intro v hv j hj
        exact (arrHomSign_one_iff rest v j).mp (hv.symm ▸ hj)
      have hC_conv : Convex ℝ C_open := by
        intro v₁ hv₁ v₂ hv₂ a b ha hb hab
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hv₂
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · simp only [add_zero] at hab; subst hab; simpa using hv₁
          · funext j
            have hj1 : arrHomSign rest v₁ j = σ j := congrFun hv₁ j
            have hj2 : arrHomSign rest v₂ j = σ j := congrFun hv₂ j
            have hlin : inner ℝ (rest[j.val]'j.isLt) (a • v₁ + b • v₂) =
                a * inner ℝ (rest[j.val]'j.isLt) v₁ + b * inner ℝ (rest[j.val]'j.isLt) v₂ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
            rcases hFin3 (σ j) with h0 | h1 | h2
            · rw [h0] at hj1 hj2 ⊢
              have s1 := (arrHomSign_zero_iff rest v₁ j).mp hj1
              have s2 := (arrHomSign_zero_iff rest v₂ j).mp hj2
              exact (arrHomSign_zero_iff rest _ j).mpr (by rw [hlin]; nlinarith)
            · rw [h1] at hj1 hj2 ⊢
              have s1 := (arrHomSign_one_iff rest v₁ j).mp hj1
              have s2 := (arrHomSign_one_iff rest v₂ j).mp hj2
              exact (arrHomSign_one_iff rest _ j).mpr (by rw [hlin, s1, s2]; ring)
            · rw [h2] at hj1 hj2 ⊢
              have s1 := (arrHomSign_two_iff rest v₁ j).mp hj1
              have s2 := (arrHomSign_two_iff rest v₂ j).mp hj2
              exact (arrHomSign_two_iff rest _ j).mpr (by rw [hlin]; nlinarith)
      have hC_relOpen : ∀ v₀ ∈ C_open, ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ u ∈ W, ‖u‖ < δ₀ → v₀ + u ∈ C_open := by
        intro v₀ hv₀
        let activeJ := (List.finRange rest.length).filter (fun j => decide (σ j ≠ 1))
        let radii := activeJ.map (fun j =>
          |inner ℝ (rest[j.val]'j.isLt) v₀| / (2 * ‖rest[j.val]'j.isLt‖))
        have hRadiiPos : ∀ r ∈ radii, 0 < r := by
          intro r hr
          rcases List.mem_map.mp hr with ⟨j, hj_mem, rfl⟩
          rw [List.mem_filter] at hj_mem
          have hj_ne1 : σ j ≠ 1 := of_decide_eq_true hj_mem.2
          have hval_ne0 : inner ℝ (rest[j.val]'j.isLt) v₀ ≠ 0 := by
            intro h0
            have h1 : arrHomSign rest v₀ j = 1 := (arrHomSign_one_iff rest v₀ j).mpr h0
            rw [hv₀] at h1; exact hj_ne1 h1
          have hm_ne0 : rest[j.val]'j.isLt ≠ 0 := hrest _ (List.getElem_mem _)
          exact div_pos (abs_pos.mpr hval_ne0) (mul_pos (by norm_num) (norm_pos_iff.mpr hm_ne0))
        obtain ⟨δ₀, hδ₀, hlt_all⟩ := exists_pos_lt_all radii hRadiiPos
        refine ⟨δ₀, hδ₀, ?_⟩
        intro u hu_W hu_norm
        funext j
        have hj0 : arrHomSign rest v₀ j = σ j := congrFun hv₀ j
        by_cases hj1 : σ j = 1
        · rw [hj1] at hj0 ⊢
          have s0 := (arrHomSign_one_iff rest v₀ j).mp hj0
          have su : inner ℝ (rest[j.val]'j.isLt) u = 0 := hu_W j hj1
          exact (arrHomSign_one_iff rest _ j).mpr (by rw [inner_add_right, s0, su, add_zero])
        · have hj_act : j ∈ activeJ := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj1⟩
          have hδ_lt : δ₀ < |inner ℝ (rest[j.val]'j.isLt) v₀| / (2 * ‖rest[j.val]'j.isLt‖) :=
            hlt_all _ (List.mem_map_of_mem hj_act)
          have hm_pos : 0 < ‖rest[j.val]'j.isLt‖ := norm_pos_iff.mpr (hrest _ (List.getElem_mem _))
          have hcs : |inner ℝ (rest[j.val]'j.isLt) u| ≤ ‖rest[j.val]'j.isLt‖ * ‖u‖ :=
            abs_real_inner_le_norm _ _
          have hsmall : |inner ℝ (rest[j.val]'j.isLt) u| < |inner ℝ (rest[j.val]'j.isLt) v₀| / 2 := by
            have hmul : ‖rest[j.val]'j.isLt‖ * δ₀ < |inner ℝ (rest[j.val]'j.isLt) v₀| / 2 := by
              have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * ‖rest[j.val]'j.isLt‖ by linarith)).mp hδ_lt
              linarith
            have h2 : ‖rest[j.val]'j.isLt‖ * ‖u‖ < ‖rest[j.val]'j.isLt‖ * δ₀ :=
              mul_lt_mul_of_pos_left hu_norm hm_pos
            linarith
          rcases hFin3 (σ j) with hs0 | hs1 | hs2
          · rw [hs0] at hj0 ⊢
            have s0 := (arrHomSign_zero_iff rest v₀ j).mp hj0
            have habs0 : |inner ℝ (rest[j.val]'j.isLt) v₀| = -inner ℝ (rest[j.val]'j.isLt) v₀ := abs_of_neg s0
            have hub := (abs_lt.mp hsmall).2
            exact (arrHomSign_zero_iff rest _ j).mpr (by rw [inner_add_right]; linarith)
          · exact absurd hs1 hj1
          · rw [hs2] at hj0 ⊢
            have s0 := (arrHomSign_two_iff rest v₀ j).mp hj0
            have habs0 : |inner ℝ (rest[j.val]'j.isLt) v₀| = inner ℝ (rest[j.val]'j.isLt) v₀ := abs_of_pos s0
            have hlb := (abs_lt.mp hsmall).1
            exact (arrHomSign_two_iff rest _ j).mpr (by rw [inner_add_right]; linarith)
      have hConsEq : ∀ σ' : ArrSign (rest.length + 1),
          tailSign σ' = σ ↔ σ' = Fin.cons (σ' 0) σ := by
        intro σ'
        constructor
        · intro hEq; funext i; refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]
          · intro j; simp only [Fin.cons_succ]; exact congrFun hEq j
        · intro hEq; funext j; change σ' j.succ = σ j; conv_lhs => rw [hEq]; simp only [Fin.cons_succ]
      have hConsInj : ∀ s₁ s₂ : Fin 3,
          (Fin.cons s₁ σ : ArrSign (rest.length + 1)) = Fin.cons s₂ σ → s₁ = s₂ := by
        intro s₁ s₂ hEq; simpa only [Fin.cons_zero] using congrFun hEq 0
      have hFibMem : ∀ s : Fin 3,
          (Fin.cons s σ : ArrSign (n :: rest).length) ∈
            (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) ↔
          ∃ v ∈ C_open, arrHomSign (n :: rest) v 0 = s := by
        intro s
        simp only [Finset.mem_filter, arrHomRealizable, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨v, hv⟩, _⟩
          refine ⟨v, ?_, ?_⟩
          · change arrHomSign rest v = σ; rw [← hTailHom v, hv]; funext j; simp only [tailSign, Fin.cons_succ]
          · rw [hv]; simp only [Fin.cons_zero]
        · rintro ⟨v, hv_C, hv0⟩
          refine ⟨⟨v, ?_⟩, ?_⟩
          · funext i; refine Fin.cases ?_ ?_ i
            · simpa only [Fin.cons_zero] using hv0
            · intro j; simp only [Fin.cons_succ]; exact congrFun (hTailHom v) j |>.trans (congrFun hv_C j)
          · funext j; simp only [tailSign, Fin.cons_succ]
      have hSubmodNot1 : ∀ s : Fin 3, s ≠ 1 →
          arrHomDirSubmod (n :: rest) (Fin.cons s σ) = W := by
        intro s hs; ext v
        simp only [arrHomDirSubmod, W, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        constructor
        · intro hv j hj; exact hv j.succ (by simpa only [Fin.cons_succ] using hj)
        · intro hv i hi; refine Fin.cases ?_ ?_ i hi
          · intro h0; simp only [Fin.cons_zero] at h0; exact absurd h0 hs
          · intro j hj; simp only [Fin.cons_succ] at hj; exact hv j hj
      have hRank0 : arrHomRank (n :: rest) (Fin.cons 0 σ) = d := by
        dsimp only [arrHomRank, d]; rw [hSubmodNot1 0 (by decide)]
      have hRank2 : arrHomRank (n :: rest) (Fin.cons 2 σ) = d := by
        dsimp only [arrHomRank, d]; rw [hSubmodNot1 2 (by decide)]
      by_cases hAllZero : ∀ u ∈ W, inner ℝ n u = 0
      · have hSubmod1 : arrHomDirSubmod (n :: rest) (Fin.cons 1 σ) = W := by
          ext v
          simp only [arrHomDirSubmod, W, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
          constructor
          · intro hv j hj; exact hv j.succ (by simpa only [Fin.cons_succ] using hj)
          · intro hv i hi; refine Fin.cases ?_ ?_ i hi
            · intro _; exact hAllZero v hv
            · intro j hj; simp only [Fin.cons_succ] at hj; exact hv j hj
        have hFibSingleton :
            (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) = {Fin.cons 1 σ} := by
          ext σ'; rw [Finset.mem_singleton]
          constructor
          · intro hmem
            have hcons : σ' = Fin.cons (σ' 0) σ := (hConsEq σ').mp (Finset.mem_filter.mp hmem).2
            rw [hcons] at hmem ⊢
            obtain ⟨v, hv_C, hv0⟩ := (hFibMem (σ' 0)).mp hmem
            have hs1 : arrHomSign (n :: rest) v 0 = 1 :=
              (arrHomSign_one_iff (n :: rest) v 0).mpr (hAllZero v (hC_sub_W hv_C))
            rw [← hv0, hs1]
          · rintro rfl
            exact (hFibMem 1).mpr ⟨v_base, hv_base_C,
              (arrHomSign_one_iff (n :: rest) v_base 0).mpr (hAllZero v_base (hC_sub_W hv_base_C))⟩
        rw [hFibSingleton, Finset.sum_singleton]; dsimp only [arrHomRank, d]; rw [hSubmod1]
      · have hExRaw : ∃ u_raw ∈ W, inner ℝ n u_raw ≠ 0 := by
          by_contra hnone; exact hAllZero fun u hu => by_contra fun hne0 => hnone ⟨u, hu, hne0⟩
        rcases hExRaw with ⟨u_raw, hu_raw_W, hu_raw_ne⟩
        have hExPos : ∃ u₀ ∈ W, 0 < inner ℝ n u₀ := by
          rcases lt_or_gt_of_ne hu_raw_ne with hneg | hpos
          · exact ⟨-u_raw, W.neg_mem hu_raw_W, by rw [inner_neg_right]; linarith⟩
          · exact ⟨u_raw, hu_raw_W, hpos⟩
        obtain ⟨u₀, hu₀_W, hu₀_pos⟩ := hExPos
        have hu₀_ne : u₀ ≠ 0 := by
          intro h0
          rw [h0, inner_zero_right] at hu₀_pos
          exact lt_irrefl 0 hu₀_pos
        have hd_pos : 0 < d := by
          dsimp only [d, arrHomRank]; rw [Module.finrank_pos_iff]
          exact ⟨⟨0, ⟨u₀, hu₀_W⟩, fun h => hu₀_ne (congrArg Subtype.val h).symm⟩⟩
        have hd_ge1 : 1 ≤ d := hd_pos
        have hRank1 : arrHomRank (n :: rest) (Fin.cons 1 σ) = d - 1 := by
          let φ : ↥W →ₗ[ℝ] ℝ := {
            toFun := fun w => inner ℝ n w.1
            map_add' := fun x y => inner_add_right n x.1 y.1
            map_smul' := fun r x => by
              simp only [Submodule.coe_smul_of_tower, inner_smul_right, RingHom.id_apply, smul_eq_mul]
          }
          have hRangeTop : LinearMap.range φ = ⊤ := by
            rw [Submodule.eq_top_iff']; intro r
            refine ⟨(r / inner ℝ n u₀) • ⟨u₀, hu₀_W⟩, ?_⟩
            change inner ℝ n ((r / inner ℝ n u₀) • u₀) = r
            rw [inner_smul_right, div_mul_cancel₀ r (ne_of_gt hu₀_pos)]
          have hRangeRk : Module.finrank ℝ ↥(LinearMap.range φ) = 1 := by
            rw [hRangeTop, finrank_top, Module.finrank_self]
          have hMapEq : Submodule.map W.subtype (LinearMap.ker φ) =
              arrHomDirSubmod (n :: rest) (Fin.cons 1 σ) := by
            ext v; rw [Submodule.mem_map]
            constructor
            · rintro ⟨⟨w, hwW⟩, hker, rfl⟩ i hi
              refine Fin.cases ?_ ?_ i hi
              · intro _; exact hker
              · intro j hj; simp only [Fin.cons_succ] at hj; exact hwW j hj
            · intro hv
              refine ⟨⟨v, fun j hj => hv j.succ (by simpa only [Fin.cons_succ] using hj)⟩,
                hv 0 (by simp [Fin.cons_zero]), rfl⟩
          have hKerRk : Module.finrank ℝ ↥(LinearMap.ker φ) = arrHomRank (n :: rest) (Fin.cons 1 σ) := by
            have h1 := LinearEquiv.finrank_eq
              (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker φ))
            rw [h1, hMapEq]; rfl
          have hAdd := LinearMap.finrank_range_add_finrank_ker φ
          rw [hRangeRk, hKerRk] at hAdd
          change 1 + arrHomRank (n :: rest) (Fin.cons 1 σ) = d at hAdd
          omega
        by_cases hAllNeg : ∀ v ∈ C_open, inner ℝ n v < 0
        · have hFib0 : (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) = {Fin.cons 0 σ} := by
            ext σ'; rw [Finset.mem_singleton]
            constructor
            · intro hmem
              have hcons : σ' = Fin.cons (σ' 0) σ := (hConsEq σ').mp (Finset.mem_filter.mp hmem).2
              rw [hcons] at hmem ⊢
              obtain ⟨v, hv_C, hv0⟩ := (hFibMem (σ' 0)).mp hmem
              rw [← hv0, (arrHomSign_zero_iff (n :: rest) v 0).mpr (hAllNeg v hv_C)]
            · rintro rfl
              exact (hFibMem 0).mpr ⟨v_base, hv_base_C,
                (arrHomSign_zero_iff (n :: rest) v_base 0).mpr (hAllNeg v_base hv_base_C)⟩
          rw [hFib0, Finset.sum_singleton, hRank0]
        · by_cases hAllPos : ∀ v ∈ C_open, 0 < inner ℝ n v
          · have hFib2 : (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) = {Fin.cons 2 σ} := by
              ext σ'; rw [Finset.mem_singleton]
              constructor
              · intro hmem
                have hcons : σ' = Fin.cons (σ' 0) σ := (hConsEq σ').mp (Finset.mem_filter.mp hmem).2
                rw [hcons] at hmem ⊢
                obtain ⟨v, hv_C, hv0⟩ := (hFibMem (σ' 0)).mp hmem
                rw [← hv0, (arrHomSign_two_iff (n :: rest) v 0).mpr (hAllPos v hv_C)]
              · rintro rfl
                exact (hFibMem 2).mpr ⟨v_base, hv_base_C,
                  (arrHomSign_two_iff (n :: rest) v_base 0).mpr (hAllPos v_base hv_base_C)⟩
            rw [hFib2, Finset.sum_singleton, hRank2]
          · have hExNonneg : ∃ v₁ ∈ C_open, 0 ≤ inner ℝ n v₁ := by
              by_contra hnone; exact hAllNeg fun v hv => lt_of_not_ge fun hge => hnone ⟨v, hv, hge⟩
            have hExNonpos : ∃ v₂ ∈ C_open, inner ℝ n v₂ ≤ 0 := by
              by_contra hnone; exact hAllPos fun v hv => lt_of_not_ge fun hle => hnone ⟨v, hv, hle⟩
            rcases hExNonneg with ⟨v₁, hv₁_C, hv₁_nonneg⟩
            rcases hExNonpos with ⟨v₂, hv₂_C, hv₂_nonpos⟩
            have hExZero : ∃ v₀ ∈ C_open, inner ℝ n v₀ = 0 := by
              rcases eq_or_lt_of_le hv₁_nonneg with h0 | hpos
              · exact ⟨v₁, hv₁_C, h0.symm⟩
              · rcases eq_or_lt_of_le hv₂_nonpos with h0 | hneg
                · exact ⟨v₂, hv₂_C, h0⟩
                · let vp := inner ℝ n v₁; let vn := inner ℝ n v₂
                  have hdenom : 0 < vp - vn := by dsimp [vp, vn]; linarith
                  let a := -vn / (vp - vn); let b := vp / (vp - vn)
                  have ha : 0 ≤ a := div_nonneg (by dsimp [vn]; linarith) (le_of_lt hdenom)
                  have hb : 0 ≤ b := div_nonneg (by dsimp [vp]; linarith) (le_of_lt hdenom)
                  have hab : a + b = 1 := by
                    dsimp [a, b]; rw [← add_div, show -vn + vp = vp - vn by ring, div_self (ne_of_gt hdenom)]
                  refine ⟨a • v₁ + b • v₂, hC_conv hv₁_C hv₂_C ha hb hab, ?_⟩
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
                  change a * vp + b * vn = 0; dsimp [a, b]; field_simp [ne_of_gt hdenom]; ring
            obtain ⟨v₀, hv₀_C, hv₀_zero⟩ := hExZero
            obtain ⟨δ₀, hδ₀, hOpen₀⟩ := hC_relOpen v₀ hv₀_C
            let η : ℝ := δ₀ / (2 * (‖u₀‖ + 1))
            have hη_pos : 0 < η := div_pos hδ₀ (by positivity)
            have hη_norm : ‖η • u₀‖ < δ₀ := by
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]; dsimp only [η]
              have h1 : (δ₀ / (2 * (‖u₀‖ + 1))) * ‖u₀‖ < (δ₀ / (2 * (‖u₀‖ + 1))) * (2 * (‖u₀‖ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith [norm_nonneg u₀]) hη_pos
              rwa [div_mul_cancel₀ _ (by positivity)] at h1
            have hv_plus_C : v₀ + η • u₀ ∈ C_open := hOpen₀ (η • u₀) (W.smul_mem η hu₀_W) hη_norm
            have hv_minus_C : v₀ + (-(η • u₀)) ∈ C_open :=
              hOpen₀ (-(η • u₀)) (W.neg_mem (W.smul_mem η hu₀_W)) (by rwa [norm_neg])
            have hMem0 : (Fin.cons 0 σ : ArrSign (n :: rest).length) ∈
                (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) := by
              refine (hFibMem 0).mpr ⟨v₀ + (-(η • u₀)), hv_minus_C, (arrHomSign_zero_iff (n :: rest) _ 0).mpr ?_⟩
              change inner ℝ n (v₀ + (-(η • u₀))) < 0
              rw [inner_add_right, inner_neg_right, inner_smul_right, hv₀_zero]; nlinarith
            have hMem1 : (Fin.cons 1 σ : ArrSign (n :: rest).length) ∈
                (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) :=
              (hFibMem 1).mpr ⟨v₀, hv₀_C, (arrHomSign_one_iff (n :: rest) v₀ 0).mpr hv₀_zero⟩
            have hMem2 : (Fin.cons 2 σ : ArrSign (n :: rest).length) ∈
                (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) := by
              refine (hFibMem 2).mpr ⟨v₀ + η • u₀, hv_plus_C, (arrHomSign_two_iff (n :: rest) _ 0).mpr ?_⟩
              change 0 < inner ℝ n (v₀ + η • u₀)
              rw [inner_add_right, inner_smul_right, hv₀_zero]; nlinarith
            have hFibAll3 : (arrHomRealizable (n :: rest)).filter (fun σ' => tailSign σ' = σ) =
                {Fin.cons 0 σ, Fin.cons 1 σ, Fin.cons 2 σ} := by
              ext σ'; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hmem
                have hcons : σ' = Fin.cons (σ' 0) σ := (hConsEq σ').mp (Finset.mem_filter.mp hmem).2
                rcases hFin3 (σ' 0) with hs0 | hs1 | hs2
                · left; rw [hcons, hs0]
                · right; left; rw [hcons, hs1]
                · right; right; rw [hcons, hs2]
              · rintro (rfl | rfl | rfl); exacts [hMem0, hMem1, hMem2]
            have h01 : (Fin.cons 0 σ : ArrSign (rest.length + 1)) ≠ Fin.cons 1 σ :=
              fun h => absurd (hConsInj 0 1 h) (by decide)
            have h02 : (Fin.cons 0 σ : ArrSign (rest.length + 1)) ≠ Fin.cons 2 σ :=
              fun h => absurd (hConsInj 0 2 h) (by decide)
            have h12 : (Fin.cons 1 σ : ArrSign (rest.length + 1)) ≠ Fin.cons 2 σ :=
              fun h => absurd (hConsInj 1 2 h) (by decide)
            rw [hFibAll3, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
              Finset.sum_singleton, hRank0, hRank1, hRank2]
            have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_ge1).symm
            have hpow : (-1 : ℤ) ^ d = -((-1 : ℤ) ^ (d - 1)) := by
              conv_lhs => rw [hd_eq]; rw [pow_succ]; ring
            rw [hpow]; ring
  
  intro planes R_box N_grid hGrid hSpec
  rcases hSpec with ⟨hLe_refl, hLe_trans, _hLe_antisymm, hPtReal, hClosedChar, hSubIff,
    hGeom, hRankStrict, hLocalBall, hVerts0, hRank0Single, hRank3Open, _hOpenUp, _hDiam,
    hDownStep, _hMidStep, hD01, hD02, hD13, _hD23_int, _hCombBundle⟩
  have hRankLe3 : ∀ τ ∈ arrRealizable planes R_box, arrRank planes τ ≤ 3 :=
    fun τ hτ => (hGeom τ hτ).1
  have hVerts0Nonempty : ∀ τ ∈ arrRealizable planes R_box, (arrVerts0 planes R_box τ).Nonempty :=
    fun τ hτ => (hVerts0 τ hτ).1
  have hBaryRel : ∀ τ ∈ arrRealizable planes R_box, arrBary planes R_box τ ∈ arrRelInt planes R_box τ :=
    fun τ hτ => (hVerts0 τ hτ).2.2.1
  have hRank3No1 : ∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
      ∀ i : Fin planes.length, τ i ≠ 1 :=
    fun τ hτ hrk3 => (hRank3Open τ hτ hrk3).1
  
  
  
  have hSliceSpec : ArrLocalSliceHullSpec planes R_box := by
    rcases hGrid with ⟨hR_pos, hN_ge1, hPlanesNe0, hGridSub⟩
    have hInnerAxis : ∀ (j : Fin 3) (y : R3), inner ℝ (arrAxisVec j) y = y j := by
      intro j y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]
    have hPtZeroIff : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp only [arrPtSign]; split_ifs with h1 h2 <;> simp [h1]
    have hPtOneIff : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp only [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h0 => absurd (h0 ▸ h1) (lt_irrefl _)⟩
      · simp [h2]
      · simp [h2]
    have hPtTwoIff : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i; dsimp only [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun hpos => absurd (lt_trans hpos h1) (lt_irrefl _)⟩
      · exact ⟨fun h => absurd h (by decide), fun hpos => absurd h2 (ne_of_gt hpos)⟩
      · have hpos : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x :=
          lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        simp [hpos]
    have hClosedCone : ∀ (v' τ' : ArrSign planes.length),
        IsClosed (arrEulerLocalCone planes v' τ') := by
      intro v' τ'
      have hEq : arrEulerLocalCone planes v' τ' =
          ⋂ i : Fin planes.length,
            if v' i = 1 then
              (if τ' i ≠ 2 then {u : R3 | inner ℝ (planes[i.val]'i.isLt).1 u ≤ 0} else Set.univ) ∩
              (if τ' i ≠ 0 then {u : R3 | 0 ≤ inner ℝ (planes[i.val]'i.isLt).1 u} else Set.univ)
            else Set.univ := by
        ext u
        simp only [arrEulerLocalCone, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hu i
          by_cases hv1 : v' i = 1
          · simp only [hv1, ↓reduceIte, Set.mem_inter_iff]
            obtain ⟨h1, h2⟩ := hu i hv1
            exact ⟨by split_ifs with ht2; exacts [h1 ht2, trivial],
                   by split_ifs with ht0; exacts [h2 ht0, trivial]⟩
          · simp [hv1]
        · intro hu i hv1
          have hi := hu i
          simp only [hv1, ↓reduceIte, Set.mem_inter_iff] at hi
          refine ⟨fun ht2 => ?_, fun ht0 => ?_⟩
          · have h1 := hi.1; split_ifs at h1 with hc; exacts [h1, absurd ht2 hc]
          · have h2 := hi.2; split_ifs at h2 with hc; exacts [h2, absurd ht0 hc]
      rw [hEq]
      refine isClosed_iInter fun i => ?_
      by_cases hv1 : v' i = 1
      · simp only [hv1, ↓reduceIte]
        refine IsClosed.inter ?_ ?_
        · split_ifs
          · exact isClosed_le (continuous_const.inner continuous_id) continuous_const
          · exact isClosed_univ
        · split_ifs
          · exact isClosed_le continuous_const (continuous_const.inner continuous_id)
          · exact isClosed_univ
      · simp [hv1, isClosed_univ]
    have hConvCone : ∀ (v' τ' : ArrSign planes.length),
        Convex ℝ (arrEulerLocalCone planes v' τ') := by
      intro v' τ' u₁ hu₁ u₂ hu₂ a b ha hb _ i hvi
      obtain ⟨h1a, h1b⟩ := hu₁ i hvi; obtain ⟨h2a, h2b⟩ := hu₂ i hvi
      refine ⟨fun ht2 => ?_, fun ht0 => ?_⟩
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h1a ht2))
          (mul_nonpos_of_nonneg_of_nonpos hb (h2a ht2))
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact add_nonneg (mul_nonneg ha (h1b ht0)) (mul_nonneg hb (h2b ht0))
    have hSmulCone : ∀ (v' τ' : ArrSign planes.length) {u : R3} {c : ℝ},
        u ∈ arrEulerLocalCone planes v' τ' → 0 ≤ c → c • u ∈ arrEulerLocalCone planes v' τ' := by
      intro v' τ' u c hu hc i hvi
      obtain ⟨h1, h2⟩ := hu i hvi
      refine ⟨fun ht2 => ?_, fun ht0 => ?_⟩
      · rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hc (h1 ht2)
      · rw [inner_smul_right]; exact mul_nonneg hc (h2 ht0)
    have hLocalSignGen : ∀ τ' ∈ arrRealizable planes R_box, ∀ v' ∈ arrVerts0 planes R_box τ',
        ∀ u ∈ arrEulerLocalCone planes v' τ',
          let σ := arrEulerLocalSign planes v' u
          σ ∈ arrRealizable planes R_box ∧
          arrSignLe v' σ ∧
          arrSignLe σ τ' ∧
          u ∈ arrDirSubmod planes σ ∧
          (u ≠ 0 → 1 ≤ arrRank planes σ) := by
      intro τ' hτ' v' hv' u hu
      have hv'_mem := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv'
      have hv'_real : v' ∈ arrRealizable planes R_box := hv'_mem.1
      have hv'_rk0 : arrRank planes v' = 0 := hv'_mem.2.1
      have hv'_le_τ' : arrSignLe v' τ' := hv'_mem.2.2
      let p_v' := arrBary planes R_box v'
      have hp_v'_rel : p_v' ∈ arrRelInt planes R_box v' := hBaryRel v' hv'_real
      have hp_v'_cube : p_v' ∈ closedCube3 R_box := hp_v'_rel.1
      have hp_v'_sign : arrPtSign planes p_v' = v' := hp_v'_rel.2
      let p_τ' := arrBary planes R_box τ'
      have hp_τ'_rel : p_τ' ∈ arrRelInt planes R_box τ' := hBaryRel τ' hτ'
      have hBdryLo : ∀ j : Fin 3, p_v' j = -R_box → 0 ≤ u j := by
        intro j hpj
        have hGridLo : (arrAxisVec j, -R_box) ∈ arrGridPlanes R_box N_grid := by
          simp only [arrGridPlanes, List.mem_flatMap, List.mem_map, List.bind_eq_flatMap,
            List.pure_def, List.mem_singleton, List.mem_finRange, List.mem_range,
            Prod.mk.injEq, true_and]
          exact ⟨j, (0 : ℝ), ⟨0, by omega, by norm_num⟩, rfl, by ring⟩
        obtain ⟨i_lo, hi_lo_lt, hi_lo_eq⟩ := List.mem_iff_getElem.mp (hGridSub _ hGridLo)
        let idx_lo : Fin planes.length := ⟨i_lo, hi_lo_lt⟩
        have hPlEq : planes[idx_lo.val]'idx_lo.isLt = (arrAxisVec j, -R_box) := hi_lo_eq
        have hv_one : v' idx_lo = 1 := by
          rw [← hp_v'_sign, hPtOneIff p_v' idx_lo, hPlEq, hInnerAxis j p_v', hpj]
        have hτ_ne0 : τ' idx_lo ≠ 0 := by
          intro h0
          rw [← hp_τ'_rel.2, hPtZeroIff p_τ' idx_lo, hPlEq, hInnerAxis j p_τ'] at h0
          linarith [(abs_le.mp (hp_τ'_rel.1 j)).1]
        have hge0 := (hu idx_lo hv_one).2 hτ_ne0
        rwa [hPlEq, hInnerAxis j u] at hge0
      have hBdryHi : ∀ j : Fin 3, p_v' j = R_box → u j ≤ 0 := by
        intro j hpj
        have hN_ne : (N_grid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hGridHi : (arrAxisVec j, R_box) ∈ arrGridPlanes R_box N_grid := by
          simp only [arrGridPlanes, List.mem_flatMap, List.mem_map, List.bind_eq_flatMap,
            List.pure_def, List.mem_singleton, List.mem_finRange, List.mem_range,
            Prod.mk.injEq, true_and]
          refine ⟨j, ((2 * N_grid : ℕ) : ℝ), ⟨2 * N_grid, by omega, rfl⟩, rfl, ?_⟩
          push_cast; field_simp [hN_ne]; ring
        obtain ⟨i_hi, hi_hi_lt, hi_hi_eq⟩ := List.mem_iff_getElem.mp (hGridSub _ hGridHi)
        let idx_hi : Fin planes.length := ⟨i_hi, hi_hi_lt⟩
        have hPlEq : planes[idx_hi.val]'idx_hi.isLt = (arrAxisVec j, R_box) := hi_hi_eq
        have hv_one : v' idx_hi = 1 := by
          rw [← hp_v'_sign, hPtOneIff p_v' idx_hi, hPlEq, hInnerAxis j p_v', hpj]
        have hτ_ne2 : τ' idx_hi ≠ 2 := by
          intro h2
          rw [← hp_τ'_rel.2, hPtTwoIff p_τ' idx_hi, hPlEq, hInnerAxis j p_τ'] at h2
          linarith [(abs_le.mp (hp_τ'_rel.1 j)).2]
        have hle0 := (hu idx_hi hv_one).1 hτ_ne2
        rwa [hPlEq, hInnerAxis j u] at hle0
      obtain ⟨ε, hε, hBallLe, _⟩ := hLocalBall v' hv'_real p_v' hp_v'_rel
      let δ_lo : Fin 3 → ℝ := fun j =>
        if p_v' j = -R_box then 1 else (p_v' j + R_box) / (|u j| + 1)
      let δ_hi : Fin 3 → ℝ := fun j =>
        if p_v' j = R_box then 1 else (R_box - p_v' j) / (|u j| + 1)
      have hδ_lo_pos : ∀ j : Fin 3, 0 < δ_lo j := by
        intro j; dsimp only [δ_lo]; split_ifs with heq
        · exact zero_lt_one
        · have hgt : -R_box < p_v' j := lt_of_le_of_ne (abs_le.mp (hp_v'_cube j)).1 (Ne.symm heq)
          exact div_pos (by linarith) (by positivity)
      have hδ_hi_pos : ∀ j : Fin 3, 0 < δ_hi j := by
        intro j; dsimp only [δ_hi]; split_ifs with heq
        · exact zero_lt_one
        · have hlt : p_v' j < R_box := lt_of_le_of_ne (abs_le.mp (hp_v'_cube j)).2 heq
          exact div_pos (by linarith) (by positivity)
      let δ_ball : ℝ := ε / (2 * (‖u‖ + 1))
      have hδ_ball_pos : 0 < δ_ball := div_pos hε (by positivity)
      let δ : ℝ := min δ_ball
        (min (min (δ_lo 0) (δ_hi 0)) (min (min (δ_lo 1) (δ_hi 1)) (min (δ_lo 2) (δ_hi 2))))
      have hδ_pos : 0 < δ := lt_min hδ_ball_pos
        (lt_min (lt_min (hδ_lo_pos 0) (hδ_hi_pos 0))
          (lt_min (lt_min (hδ_lo_pos 1) (hδ_hi_pos 1)) (lt_min (hδ_lo_pos 2) (hδ_hi_pos 2))))
      have hδ_le_lo : ∀ j : Fin 3, δ ≤ δ_lo j := by
        intro j; fin_cases j
        · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
        · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_left _ _) (min_le_left _ _)))
        · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hδ_le_hi : ∀ j : Fin 3, δ ≤ δ_hi j := by
        intro j; fin_cases j
        · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
        · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_left _ _) (min_le_right _ _)))
        · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_right _ _)))
      let y : R3 := p_v' + δ • u
      have hy_ball : y ∈ Metric.ball p_v' ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have h1 : δ * ‖u‖ ≤ δ_ball * ‖u‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg u)
        have h2 : δ_ball * ‖u‖ < δ_ball * (2 * (‖u‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg u]) hδ_ball_pos
        have h3 : δ_ball * (2 * (‖u‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
        linarith
      have hy_cube : y ∈ closedCube3 R_box := by
        intro j
        have hyj : y j = p_v' j + δ * u j := rfl
        rw [hyj, abs_le]
        refine ⟨?_, ?_⟩
        · by_cases heq : p_v' j = -R_box
          · have huj := hBdryLo j heq; rw [heq]; nlinarith
          · have hle := hδ_le_lo j; dsimp only [δ_lo] at hle; simp only [heq, ↓reduceIte] at hle
            have hmul : δ * (|u j| + 1) ≤ p_v' j + R_box := (le_div_iff₀ (by positivity)).mp hle
            have hneg : -(δ * |u j|) ≤ δ * u j := by nlinarith [neg_abs_le (u j)]
            nlinarith [abs_nonneg (u j)]
        · by_cases heq : p_v' j = R_box
          · have huj := hBdryHi j heq; rw [heq]; nlinarith
          · have hle := hδ_le_hi j; dsimp only [δ_hi] at hle; simp only [heq, ↓reduceIte] at hle
            have hmul : δ * (|u j| + 1) ≤ R_box - p_v' j := (le_div_iff₀ (by positivity)).mp hle
            have hpos : δ * u j ≤ δ * |u j| := by nlinarith [le_abs_self (u j)]
            nlinarith [abs_nonneg (u j)]
      have hy_le : arrSignLe v' (arrPtSign planes y) := hBallLe y ⟨hy_ball, hy_cube⟩
      let σ := arrEulerLocalSign planes v' u
      have hy_sign : arrPtSign planes y = σ := by
        funext i
        by_cases hv1 : v' i = 1
        · have hp_eq : inner ℝ (planes[i.val]'i.isLt).1 p_v' = (planes[i.val]'i.isLt).2 :=
            (hPtOneIff p_v' i).mp (hp_v'_sign.symm ▸ hv1)
          have hy_in : inner ℝ (planes[i.val]'i.isLt).1 y =
              (planes[i.val]'i.isLt).2 + δ * inner ℝ (planes[i.val]'i.isLt).1 u := by
            dsimp only [y]; rw [inner_add_right, inner_smul_right, hp_eq]
          have hδ_lt_iff : (planes[i.val]'i.isLt).2 + δ * inner ℝ (planes[i.val]'i.isLt).1 u <
              (planes[i.val]'i.isLt).2 ↔ inner ℝ (planes[i.val]'i.isLt).1 u < 0 :=
            ⟨fun h => by nlinarith, fun h => by nlinarith [mul_neg_of_pos_of_neg hδ_pos h]⟩
          dsimp only [arrPtSign, σ, arrEulerLocalSign]
          simp only [hv1, ↓reduceIte, hy_in, hδ_lt_iff, add_eq_left,
            mul_eq_zero, ne_of_gt hδ_pos, false_or]
        · dsimp only [σ, arrEulerLocalSign]; simp only [hv1, ↓reduceIte]
          rcases hy_le i with hEq | h1; exacts [hEq.symm, absurd h1 hv1]
      have hσ_real : σ ∈ arrRealizable planes R_box := hy_sign ▸ (hPtReal y hy_cube).1
      have hLe_vσ : arrSignLe v' σ := hy_sign ▸ hy_le
      have hLe_στ : arrSignLe σ τ' := by
        intro i; dsimp only [σ, arrEulerLocalSign]
        by_cases hv1 : v' i = 1
        · simp only [hv1, ↓reduceIte]; obtain ⟨hc1, hc2⟩ := hu i hv1
          split_ifs with hlt heq
          · left; by_contra hne0; linarith [hc2 (Ne.symm hne0)]
          · right; rfl
          · left
            have hgt : 0 < inner ℝ (planes[i.val]'i.isLt).1 u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            by_contra hne2; linarith [hc1 (Ne.symm hne2)]
        · simp only [hv1, ↓reduceIte]; exact Or.inl ((hv'_le_τ' i).resolve_right hv1)
      have hu_dir : u ∈ arrDirSubmod planes σ := by
        intro i hσ1; dsimp only [σ, arrEulerLocalSign] at hσ1
        by_cases hv1 : v' i = 1
        · simp only [hv1, ↓reduceIte] at hσ1
          split_ifs at hσ1 with hlt heq
          · exact absurd hσ1 (by decide)
          · exact heq
          · exact absurd hσ1 (by decide)
        · simp only [hv1, ↓reduceIte] at hσ1
      have hv'_sub_bot : arrDirSubmod planes v' = ⊥ := Submodule.finrank_eq_zero.mp hv'_rk0
      have hRkPos : u ≠ 0 → 1 ≤ arrRank planes σ := by
        intro hu_ne
        have hσ_ne_v : σ ≠ v' := by
          intro hEq
          have hu_in_v : u ∈ arrDirSubmod planes v' := hEq ▸ hu_dir
          rw [hv'_sub_bot, Submodule.mem_bot] at hu_in_v; exact hu_ne hu_in_v
        have hlt := hRankStrict v' hv'_real σ hσ_real ⟨hLe_vσ, hσ_ne_v.symm⟩
        omega
      exact ⟨hσ_real, hLe_vσ, hLe_στ, hu_dir, hRkPos⟩
    intro τ hτ v hv
    dsimp only
    let p_v := arrBary planes R_box v
    let ξ := arrEulerSuppVec planes v τ
    let E_v := @Finset.filter _
      (fun e : ArrSign planes.length => arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e τ)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hv_mem := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv
    have hv_real : v ∈ arrRealizable planes R_box := hv_mem.1
    have hv_rk0 : arrRank planes v = 0 := hv_mem.2.1
    have hv_le_τ : arrSignLe v τ := hv_mem.2.2
    have hp_v_rel : p_v ∈ arrRelInt planes R_box v := hBaryRel v hv_real
    have hp_v_sign : arrPtSign planes p_v = v := hp_v_rel.2
    have hv_sub_bot : arrDirSubmod planes v = ⊥ := Submodule.finrank_eq_zero.mp hv_rk0
    have hConeInc : ∀ x ∈ arrClosedFace planes R_box τ, x - p_v ∈ arrEulerLocalCone planes v τ := by
      intro x hx i hvi
      have hp_eq : inner ℝ (planes[i.val]'i.isLt).1 p_v = (planes[i.val]'i.isLt).2 :=
        (hPtOneIff p_v i).mp (hp_v_sign.symm ▸ hvi)
      obtain ⟨hx1, hx2⟩ := hx.2 i
      exact ⟨fun ht2 => by rw [inner_sub_right, hp_eq]; linarith [hx1 ht2],
             fun ht0 => by rw [inner_sub_right, hp_eq]; linarith [hx2 ht0]⟩
    let F : R3 → ℝ := fun w =>
      ∑ i : Fin planes.length, if v i = 1 then |inner ℝ (planes[i.val]'i.isLt).1 w| else 0
    have hXiEqF : ∀ u ∈ arrEulerLocalCone planes v τ, inner ℝ ξ u = F u := by
      intro u hu; dsimp only [ξ, arrEulerSuppVec, F]; rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hv1 : v i = 1
      · simp only [hv1, ↓reduceIte]; obtain ⟨hc1, hc2⟩ := hu i hv1
        rcases hFin3 (τ i) with ht0 | ht1 | ht2
        · simp only [ht0, ↓reduceIte, inner_neg_left]; rw [abs_of_nonpos (hc1 (by rw [ht0]; decide))]
        · have heq0 : inner ℝ (planes[i.val]'i.isLt).1 u = 0 :=
            le_antisymm (hc1 (by rw [ht1]; decide)) (hc2 (by rw [ht1]; decide))
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          have h12 : (1 : Fin 3) ≠ 2 := by decide
          simp only [ht1, h10, h12, ↓reduceIte, inner_zero_left, heq0, abs_zero]
        · have h20 : (2 : Fin 3) ≠ 0 := by decide
          simp only [ht2, h20, ↓reduceIte]; rw [abs_of_nonneg (hc2 (by rw [ht2]; decide))]
      · simp only [hv1, ↓reduceIte, inner_zero_left]
    have hF_nonneg : ∀ w : R3, 0 ≤ F w :=
      fun w => Finset.sum_nonneg fun i _ => by split_ifs; exacts [abs_nonneg _, le_rfl]
    have hF_pos_of_ne : ∀ w : R3, w ≠ 0 → 0 < F w := by
      intro w hw_ne
      rcases lt_or_eq_of_le (hF_nonneg w) with hpos | hzero
      · exact hpos
      · exfalso
        have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) => by
          split_ifs; exacts [abs_nonneg (inner ℝ (planes[i.val]'i.isLt).1 w), le_rfl]).mp hzero.symm
        have hw_dir : w ∈ arrDirSubmod planes v := by
          intro i hvi
          have hi := hAll0 i (Finset.mem_univ i)
          simp only [hvi, ↓reduceIte, abs_eq_zero] at hi; exact hi
        rw [hv_sub_bot, Submodule.mem_bot] at hw_dir; exact hw_ne hw_dir
    have hXiPos : ∀ u ∈ arrEulerLocalCone planes v τ, u ≠ 0 → 0 < inner ℝ ξ u := by
      intro u hu hu_ne; rw [hXiEqF u hu]; exact hF_pos_of_ne u hu_ne
    have hContF : Continuous F := by
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      by_cases hv1 : v i = 1
      · simp only [hv1, ↓reduceIte]; exact (continuous_const.inner continuous_id).abs
      · simp only [hv1, ↓reduceIte]; exact continuous_const
    have hAxisSphere : arrAxisVec 0 ∈ Metric.sphere (0 : R3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖arrAxisVec 0‖ ^ 2 = ∑ i : Fin 3, ‖(arrAxisVec 0).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (arrAxisVec 0)
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖(arrAxisVec 0).ofLp 0‖ ^ 2 = 1 := by simp [arrAxisVec, BraidClosure.mkR3]
      have h1 : ‖(arrAxisVec 0).ofLp 1‖ ^ 2 = 0 := by simp [arrAxisVec, BraidClosure.mkR3]
      have h2 : ‖(arrAxisVec 0).ofLp 2‖ ^ 2 = 0 := by simp [arrAxisVec, BraidClosure.mkR3]
      rw [h0, h1, h2] at hsq
      nlinarith [norm_nonneg (arrAxisVec 0)]
    obtain ⟨w₀, hw₀_sph, hw₀_min⟩ :=
      (isCompact_sphere (0 : R3) 1).exists_isMinOn ⟨arrAxisVec 0, hAxisSphere⟩ hContF.continuousOn
    have hw₀_min' : ∀ w ∈ Metric.sphere (0 : R3) 1, F w₀ ≤ F w := isMinOn_iff.mp hw₀_min
    have hw₀_norm1 : ‖w₀‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hw₀_sph
    have hw₀_ne : w₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw₀_norm1; norm_num at hw₀_norm1
    let m_min : ℝ := F w₀
    have hm_pos : 0 < m_min := hF_pos_of_ne w₀ hw₀_ne
    have hSliceBound : ∀ u ∈ arrEulerSlice planes v τ, ‖u‖ ≤ 1 / m_min := by
      intro u ⟨hu_cone, hu_xi⟩
      have hu_ne : u ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at hu_xi; norm_num at hu_xi
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let w : R3 := (‖u‖⁻¹) • u
      have hw_sph : w ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu_norm_pos), inv_mul_cancel₀ (ne_of_gt hu_norm_pos)]
      have hFw : F w = ‖u‖⁻¹ * F u := by
        dsimp only [F, w]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hv1 : v i = 1
        · simp only [hv1, ↓reduceIte, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hu_norm_pos)]
        · simp only [hv1, ↓reduceIte, mul_zero]
      have hle : m_min ≤ ‖u‖⁻¹ * 1 := by
        calc m_min ≤ F w := hw₀_min' w hw_sph
          _ = ‖u‖⁻¹ * F u := hFw
          _ = ‖u‖⁻¹ * inner ℝ ξ u := by rw [hXiEqF u hu_cone]
          _ = ‖u‖⁻¹ * 1 := by rw [hu_xi]
      have hmul : m_min * ‖u‖ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hu_norm_pos)
        rwa [mul_one, inv_mul_cancel₀ (ne_of_gt hu_norm_pos)] at h1
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    have hClosedSlice : IsClosed (arrEulerSlice planes v τ) :=
      (hClosedCone v τ).inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    have hCompSlice : IsCompact (arrEulerSlice planes v τ) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (1 / m_min)) hClosedSlice ?_
      intro u hu; rw [Metric.mem_closedBall, dist_zero_right]; exact hSliceBound u hu
    have hConvSlice : Convex ℝ (arrEulerSlice planes v τ) := by
      intro u₁ ⟨hc₁, hx₁⟩ u₂ ⟨hc₂, hx₂⟩ a b ha hb hab
      refine ⟨hConvCone v τ hc₁ hc₂ ha hb hab, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx₁, hx₂]; linarith
    have hLocalSign := hLocalSignGen τ hτ v hv
    have hLocalSignRelInt : ∀ σ ∈ arrRealizable planes R_box, arrSignLe v σ → arrSignLe σ τ →
        ∀ x ∈ arrRelInt planes R_box σ, ∀ c : ℝ, 0 < c →
          arrEulerLocalSign planes v (c • (x - p_v)) = σ := by
      intro σ _ hv_σ _ x hx c hc; funext i; dsimp only [arrEulerLocalSign]
      by_cases hv1 : v i = 1
      · simp only [hv1, ↓reduceIte]
        have hp_eq : inner ℝ (planes[i.val]'i.isLt).1 p_v = (planes[i.val]'i.isLt).2 :=
          (hPtOneIff p_v i).mp (hp_v_sign.symm ▸ hv1)
        have hc_neg_iff : c * (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2) < 0 ↔
            inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 < 0 :=
          ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
        rw [← hx.2]; dsimp only [arrPtSign]
        simp only [inner_smul_right, inner_sub_right, hp_eq,
          hc_neg_iff, mul_eq_zero, ne_of_gt hc, false_or, sub_lt_zero, sub_eq_zero]
      · simp only [hv1, ↓reduceIte]; rcases hv_σ i with hEq | h1; exacts [hEq, absurd h1 hv1]
    have hRepEqBary0 : ∀ ν ∈ arrRealizable planes R_box, arrRank planes ν = 0 →
        arrRepPt planes R_box ν = arrBary planes R_box ν := by
      intro ν hν hν0
      have hne : (arrRelInt planes R_box ν).Nonempty :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν).2
      have hmem : arrRepPt planes R_box ν ∈ arrRelInt planes R_box ν := by
        dsimp only [arrRepPt]; simp only [hne, ↓reduceDIte]; exact Classical.choose_spec hne
      rw [(hRank0Single ν hν hν0).1, Set.mem_singleton_iff] at hmem; exact hmem
    have hEdgeRay : ∀ e ∈ E_v,
        arrEulerEdgeRayPt planes R_box v τ e ∈ arrEulerSlice planes v τ ∧
        arrEulerLocalSign planes v (arrEulerEdgeRayPt planes R_box v τ e) = e ∧
        ∃ w ∈ arrVerts0 planes R_box e,
          w ≠ v ∧
          arrVerts0 planes R_box e = {v, w} ∧
          ∃ c : ℝ, 0 < c ∧
            arrEulerEdgeRayPt planes R_box v τ e = c • (arrBary planes R_box w - p_v) := by
      intro e he
      have he_mem := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
      have he_real : e ∈ arrRealizable planes R_box := he_mem.1
      have he_rk1 : arrRank planes e = 1 := he_mem.2.1
      have hv_le_e : arrSignLe v e := he_mem.2.2.1
      have he_le_τ : arrSignLe e τ := he_mem.2.2.2
      have hv_in_e : v ∈ arrVerts0 planes R_box e :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hv_real, hv_rk0, hv_le_e⟩
      obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp (hD01 e he_real he_rk1)
      have hv_ab : v = a ∨ v = b := by rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hv_in_e; exact hv_in_e
      have hExW : ∃ w ∈ arrVerts0 planes R_box e, w ≠ v ∧ arrVerts0 planes R_box e = {v, w} := by
        rcases hv_ab with hv_eq | hv_eq
        · refine ⟨b, ?_, fun hbw => hab (hv_eq.symm.trans hbw.symm), hv_eq ▸ hpair⟩
          rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        · refine ⟨a, ?_, fun haw => hab (haw.trans hv_eq), ?_⟩
          · rw [hpair]; exact Finset.mem_insert_self a {b}
          · rw [hpair, hv_eq]; ext z; simp [or_comm]
      obtain ⟨w, hw_mem, hw_ne, hVertsPair⟩ := hExW
      have hw_mem' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw_mem
      let p_w := arrBary planes R_box w
      have hp_w_rel : p_w ∈ arrRelInt planes R_box w := hBaryRel w hw_mem'.1
      have hpw_ne_pv : p_w ≠ p_v := fun hEq => hw_ne (by rw [← hp_w_rel.2, hEq, hp_v_sign])
      have hBaryE : arrBary planes R_box e = (2 : ℝ)⁻¹ • (p_v + p_w) := by
        dsimp only [arrBary]
        rw [hVertsPair, Finset.card_pair hw_ne.symm, Finset.sum_pair hw_ne.symm,
          hRepEqBary0 v hv_real hv_rk0, hRepEqBary0 w hw_mem'.1 hw_mem'.2.1]
        push_cast; rfl
      let diff := arrBary planes R_box e - p_v
      have hDiffEq : diff = (2 : ℝ)⁻¹ • (p_w - p_v) := by
        dsimp only [diff]; rw [hBaryE]; ext j
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      have hDiffNe0 : diff ≠ 0 := by rw [hDiffEq]; exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hpw_ne_pv)
      have hBaryE_rel : arrBary planes R_box e ∈ arrRelInt planes R_box e := hBaryRel e he_real
      have hBaryE_cl_e : arrBary planes R_box e ∈ arrClosedFace planes R_box e := by
        rw [hClosedChar e he_real _ hBaryE_rel.1, hBaryE_rel.2]; exact hLe_refl e
      have hBaryE_cl_τ : arrBary planes R_box e ∈ arrClosedFace planes R_box τ :=
        ((hSubIff e he_real τ hτ).mpr he_le_τ) hBaryE_cl_e
      have hDiffCone : diff ∈ arrEulerLocalCone planes v τ := hConeInc _ hBaryE_cl_τ
      have hd_pos : 0 < inner ℝ ξ diff := hXiPos diff hDiffCone hDiffNe0
      have hRaySlice : arrEulerEdgeRayPt planes R_box v τ e ∈ arrEulerSlice planes v τ := by
        refine ⟨hSmulCone v τ hDiffCone (le_of_lt (inv_pos.mpr hd_pos)), ?_⟩
        dsimp only [arrEulerEdgeRayPt]; rw [inner_smul_right]; exact inv_mul_cancel₀ (ne_of_gt hd_pos)
      have hRaySign : arrEulerLocalSign planes v (arrEulerEdgeRayPt planes R_box v τ e) = e :=
        hLocalSignRelInt e he_real hv_le_e he_le_τ (arrBary planes R_box e) hBaryE_rel
          (inner ℝ ξ diff)⁻¹ (inv_pos.mpr hd_pos)
      refine ⟨hRaySlice, hRaySign, w, hw_mem, hw_ne, hVertsPair,
        (inner ℝ ξ diff)⁻¹ * (2 : ℝ)⁻¹, mul_pos (inv_pos.mpr hd_pos) (by norm_num), ?_⟩
      dsimp only [arrEulerEdgeRayPt]
      change (inner ℝ ξ diff)⁻¹ • diff = ((inner ℝ ξ diff)⁻¹ * (2 : ℝ)⁻¹) • (p_w - p_v)
      rw [hDiffEq, smul_smul]
    have hRank1EqRay : ∀ u ∈ arrEulerSlice planes v τ,
        arrRank planes (arrEulerLocalSign planes v u) = 1 →
        let e := arrEulerLocalSign planes v u
        e ∈ E_v ∧ u = arrEulerEdgeRayPt planes R_box v τ e := by
      intro u ⟨hu_cone, hu_xi⟩ hrk1
      let e := arrEulerLocalSign planes v u
      obtain ⟨he_real, hv_e, he_τ, hu_dir, _⟩ := hLocalSign u hu_cone
      have he_Ev : e ∈ E_v :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he_real, hrk1, hv_e, he_τ⟩
      obtain ⟨⟨hw_ray_cone, hw_ray_xi⟩, hw_ray_sign, _⟩ := hEdgeRay e he_Ev
      have hw_ray_dir : arrEulerEdgeRayPt planes R_box v τ e ∈ arrDirSubmod planes e := by
        have hloc := (hLocalSign _ hw_ray_cone).2.2.2.1; rwa [hw_ray_sign] at hloc
      let W_e := arrDirSubmod planes e
      let ψ : ↥W_e →ₗ[ℝ] ℝ := {
        toFun := fun z => inner ℝ ξ z.1
        map_add' := fun x y => inner_add_right ξ x.1 y.1
        map_smul' := fun r x => by
          simp only [Submodule.coe_smul_of_tower, inner_smul_right, RingHom.id_apply, smul_eq_mul]
      }
      have hRangeTop : LinearMap.range ψ = ⊤ := by
        rw [Submodule.eq_top_iff']; intro r
        refine ⟨r • ⟨arrEulerEdgeRayPt planes R_box v τ e, hw_ray_dir⟩, ?_⟩
        change inner ℝ ξ (r • arrEulerEdgeRayPt planes R_box v τ e) = r
        rw [inner_smul_right, hw_ray_xi, mul_one]
      have hRangeRk : Module.finrank ℝ ↥(LinearMap.range ψ) = 1 := by
        rw [hRangeTop, finrank_top, Module.finrank_self]
      have hAdd := LinearMap.finrank_range_add_finrank_ker ψ
      have hWeRk : Module.finrank ℝ ↥W_e = 1 := hrk1
      rw [hRangeRk, hWeRk] at hAdd
      have hKerBot : LinearMap.ker ψ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hDiffKer : (⟨u, hu_dir⟩ : ↥W_e) - ⟨arrEulerEdgeRayPt planes R_box v τ e, hw_ray_dir⟩ ∈
          LinearMap.ker ψ := by
        rw [LinearMap.mem_ker, map_sub]
        change inner ℝ ξ u - inner ℝ ξ (arrEulerEdgeRayPt planes R_box v τ e) = 0
        rw [hu_xi, hw_ray_xi, sub_self]
      rw [hKerBot, Submodule.mem_bot, sub_eq_zero] at hDiffKer
      exact ⟨he_Ev, congrArg Subtype.val hDiffKer⟩
    have hSubFaceHull : ∀ f ∈ arrRealizable planes R_box, arrSignLe v f → arrSignLe f τ →
        {u : R3 | u ∈ arrEulerSlice planes v τ ∧ arrSignLe (arrEulerLocalSign planes v u) f} =
          convexHull ℝ ((arrEulerEdgeRayPt planes R_box v τ) ''
            ({e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e f})) := by
      intro f hf_real hv_le_f hf_le_τ
      let Q_f : Set R3 :=
        {u : R3 | u ∈ arrEulerSlice planes v τ ∧ arrSignLe (arrEulerLocalSign planes v u) f}
      let S_f : Set R3 :=
        (arrEulerEdgeRayPt planes R_box v τ) '' {e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e f}
      have hQf_eq : Q_f = {u : R3 | u ∈ arrEulerLocalCone planes v f ∧ inner ℝ ξ u = 1} := by
        ext u; simp only [Q_f, arrEulerSlice, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hu_cone, hu_xi⟩, hu_le_f⟩
          refine ⟨fun i hvi => ?_, hu_xi⟩
          have hloc_i := hu_le_f i; dsimp only [arrEulerLocalSign] at hloc_i
          simp only [hvi, ↓reduceIte] at hloc_i
          refine ⟨fun hf2 => ?_, fun hf0 => ?_⟩
          · by_contra hgt
            have hgt' : 0 < inner ℝ (planes[i.val]'i.isLt).1 u := not_le.mp hgt
            have hnotlt : ¬ inner ℝ (planes[i.val]'i.isLt).1 u < 0 := by linarith
            have hnoteq : ¬ inner ℝ (planes[i.val]'i.isLt).1 u = 0 := by linarith
            simp only [hnotlt, hnoteq, ↓reduceIte] at hloc_i
            rcases hloc_i with h2 | h21; exacts [hf2 h2.symm, absurd h21 (by decide)]
          · by_contra hlt
            have hlt' : inner ℝ (planes[i.val]'i.isLt).1 u < 0 := not_le.mp hlt
            simp only [hlt', ↓reduceIte] at hloc_i
            rcases hloc_i with h0 | h01; exacts [hf0 h0.symm, absurd h01 (by decide)]
        · rintro ⟨hu_cone_f, hu_xi⟩
          have hu_cone_τ : u ∈ arrEulerLocalCone planes v τ := by
            intro i hvi; obtain ⟨hc1, hc2⟩ := hu_cone_f i hvi
            refine ⟨fun ht2 => hc1 (fun hf2 => ?_), fun ht0 => hc2 (fun hf0 => ?_)⟩
            · rcases hf_le_τ i with hEq | h1; exacts [ht2 (hEq ▸ hf2), absurd (hf2 ▸ h1) (by decide)]
            · rcases hf_le_τ i with hEq | h1; exacts [ht0 (hEq ▸ hf0), absurd (hf0 ▸ h1) (by decide)]
          have hv_in_f : v ∈ arrVerts0 planes R_box f :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hv_real, hv_rk0, hv_le_f⟩
          exact ⟨⟨hu_cone_τ, hu_xi⟩, (hLocalSignGen f hf_real v hv_in_f u hu_cone_f).2.2.1⟩
      have hClosedQf : IsClosed Q_f := by
        rw [hQf_eq]
        exact (hClosedCone v f).inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      have hConvQf : Convex ℝ Q_f := by
        rw [hQf_eq]
        intro u₁ ⟨hc₁, hx₁⟩ u₂ ⟨hc₂, hx₂⟩ a b ha hb hab
        refine ⟨hConvCone v f hc₁ hc₂ ha hb hab, ?_⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right, hx₁, hx₂]; linarith
      have hPerturbQf : ∀ w ∈ Q_f,
          ∀ d ∈ arrDirSubmod planes (arrEulerLocalSign planes v w),
          inner ℝ ξ d = 0 →
          ∃ η : ℝ, 0 < η ∧ w + η • d ∈ Q_f ∧ w - η • d ∈ Q_f := by
        intro w hw d hd_dir hd_xi
        rw [hQf_eq] at hw ⊢; rcases hw with ⟨hw_cone, hw_xi⟩
        let strictI := (List.finRange planes.length).filter (fun i =>
          @decide (v i = 1 ∧ inner ℝ (planes[i.val]'i.isLt).1 w ≠ 0) (Classical.propDecidable _))
        let steps := strictI.map (fun i =>
          |inner ℝ (planes[i.val]'i.isLt).1 w| / (|inner ℝ (planes[i.val]'i.isLt).1 d| + 1))
        have hStepsPos : ∀ s ∈ steps, 0 < s := by
          intro s hs; rcases List.mem_map.mp hs with ⟨i, hi_mem, rfl⟩
          rw [List.mem_filter] at hi_mem
          have hne0 := (@of_decide_eq_true _ (Classical.propDecidable _) hi_mem.2).2
          exact div_pos (abs_pos.mpr hne0) (by positivity)
        obtain ⟨η, hη_pos, hη_lt⟩ := exists_pos_lt_all steps hStepsPos
        have hStepMem : ∀ sgn : ℝ, |sgn| = 1 →
            w + (sgn * η) • d ∈ arrEulerLocalCone planes v f ∧
            inner ℝ ξ (w + (sgn * η) • d) = 1 := by
          intro sgn hsgn
          refine ⟨fun i hvi => ?_, by rw [inner_add_right, inner_smul_right, hw_xi, hd_xi, mul_zero, add_zero]⟩
          obtain ⟨hc1, hc2⟩ := hw_cone i hvi
          by_cases hw0 : inner ℝ (planes[i.val]'i.isLt).1 w = 0
          · have hloc1 : arrEulerLocalSign planes v w i = 1 := by
              dsimp only [arrEulerLocalSign]; simp [hvi, hw0]
            have hd0 : inner ℝ (planes[i.val]'i.isLt).1 d = 0 := hd_dir i hloc1
            dsimp only; rw [inner_add_right, inner_smul_right, hw0, hd0, mul_zero, add_zero]
            exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
          · have hi_mem : i ∈ strictI := List.mem_filter.mpr ⟨List.mem_finRange i,
              @decide_eq_true _ (Classical.propDecidable _) ⟨hvi, hw0⟩⟩
            have hmul : η * (|inner ℝ (planes[i.val]'i.isLt).1 d| + 1) < |inner ℝ (planes[i.val]'i.isLt).1 w| :=
              (lt_div_iff₀ (by positivity)).mp (hη_lt _ (List.mem_map_of_mem hi_mem))
            have habs_pert : |(sgn * η) * inner ℝ (planes[i.val]'i.isLt).1 d| < |inner ℝ (planes[i.val]'i.isLt).1 w| := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hη_pos]; linarith
            rcases lt_or_gt_of_ne hw0 with hw_neg | hw_pos
            · have habs_w : |inner ℝ (planes[i.val]'i.isLt).1 w| = -inner ℝ (planes[i.val]'i.isLt).1 w := abs_of_neg hw_neg
              have hsum_neg : inner ℝ (planes[i.val]'i.isLt).1 (w + (sgn * η) • d) < 0 := by
                rw [inner_add_right, inner_smul_right]; linarith [(abs_lt.mp habs_pert).2]
              have hf0 : f i = 0 := by by_contra hne0; linarith [hc2 hne0]
              exact ⟨fun _ => le_of_lt hsum_neg, fun hne0 => absurd hf0 hne0⟩
            · have habs_w : |inner ℝ (planes[i.val]'i.isLt).1 w| = inner ℝ (planes[i.val]'i.isLt).1 w := abs_of_pos hw_pos
              have hsum_pos : 0 < inner ℝ (planes[i.val]'i.isLt).1 (w + (sgn * η) • d) := by
                rw [inner_add_right, inner_smul_right]; linarith [(abs_lt.mp habs_pert).1]
              have hf2 : f i = 2 := by by_contra hne2; linarith [hc1 hne2]
              exact ⟨fun hne2 => absurd hf2 hne2, fun _ => le_of_lt hsum_pos⟩
        refine ⟨η, hη_pos, ?_, ?_⟩
        · rw [Set.mem_ofPred_eq]; simpa only [one_mul] using hStepMem 1 (by norm_num)
        · rw [Set.mem_ofPred_eq]; simpa only [neg_one_mul, neg_smul, sub_eq_add_neg] using hStepMem (-1) (by norm_num)
      refine Set.Subset.antisymm ?_ ?_
      · have hByRank : ∀ r : ℕ, ∀ u ∈ Q_f,
            arrRank planes (arrEulerLocalSign planes v u) = r → u ∈ convexHull ℝ S_f := by
          intro r; refine Nat.strongRecOn r ?_
          intro r ih u hu hr
          have hu_slice : u ∈ arrEulerSlice planes v τ := hu.1
          have hu_ne0 : u ≠ 0 := by
            intro h0; have hx0 := hu_slice.2; rw [h0, inner_zero_right] at hx0; norm_num at hx0
          let σ := arrEulerLocalSign planes v u
          obtain ⟨hσ_real, _, _, hu_dir, hRkGe1⟩ := hLocalSign u hu_slice.1
          have hr_ge1 : 1 ≤ r := hr ▸ hRkGe1 hu_ne0
          rcases eq_or_lt_of_le hr_ge1 with hr1 | hr_gt1
          · obtain ⟨he_Ev, hu_eq_ray⟩ := hRank1EqRay u hu_slice (hr.trans hr1.symm)
            rw [hu_eq_ray]; exact subset_convexHull ℝ S_f ⟨σ, ⟨he_Ev, hu.2⟩, rfl⟩
          · let W_σ := arrDirSubmod planes σ
            let ψ : ↥W_σ →ₗ[ℝ] ℝ := {
              toFun := fun z => inner ℝ ξ z.1
              map_add' := fun x y => inner_add_right ξ x.1 y.1
              map_smul' := fun c x => by
                simp only [Submodule.coe_smul_of_tower, inner_smul_right, RingHom.id_apply, smul_eq_mul]
            }
            have hRangeLe1 : Module.finrank ℝ ↥(LinearMap.range ψ) ≤ 1 := by
              calc Module.finrank ℝ ↥(LinearMap.range ψ)
                  ≤ Module.finrank ℝ ℝ := Submodule.finrank_le (LinearMap.range ψ)
                _ = 1 := Module.finrank_self ℝ
            have hAdd := LinearMap.finrank_range_add_finrank_ker ψ
            have hWσ_rk : Module.finrank ℝ ↥W_σ = r := hr
            rw [hWσ_rk] at hAdd
            have hKerPos : 0 < Module.finrank ℝ ↥(LinearMap.ker ψ) := by omega
            have hKerNontriv : Nontrivial ↥(LinearMap.ker ψ) := Module.finrank_pos_iff.mp hKerPos
            obtain ⟨z₀, hz₀_ne⟩ := exists_ne (0 : ↥(LinearMap.ker ψ))
            let d : R3 := z₀.1.1
            have hd_dir : d ∈ W_σ := z₀.1.2
            have hd_xi : inner ℝ ξ d = 0 := z₀.2
            have hd_ne : d ≠ 0 := fun h0 => hz₀_ne (Subtype.ext (Subtype.ext h0))
            have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
            let S_d : Set ℝ := {t : ℝ | u + t • d ∈ Q_f}
            have hClosedSd : IsClosed S_d :=
              hClosedQf.preimage (continuous_const.add (continuous_id.smul continuous_const))
            let B : ℝ := (‖u‖ + 1 / m_min) / ‖d‖
            have hSubIcc : S_d ⊆ Set.Icc (-B) B := by
              intro t ht
              have hbound : ‖u + t • d‖ ≤ 1 / m_min := hSliceBound (u + t • d) ht.1
              have htd : |t| * ‖d‖ ≤ ‖u‖ + 1 / m_min := by
                calc |t| * ‖d‖ = ‖t • d‖ := by rw [norm_smul, Real.norm_eq_abs]
                  _ = ‖(u + t • d) - u‖ := by rw [add_sub_cancel_left]
                  _ ≤ ‖u + t • d‖ + ‖u‖ := norm_sub_le _ _
                  _ ≤ 1 / m_min + ‖u‖ := by linarith
                  _ = ‖u‖ + 1 / m_min := add_comm _ _
              exact abs_le.mp ((le_div_iff₀ hd_norm_pos).mpr htd)
            have hCompSd : IsCompact S_d := IsCompact.of_isClosed_subset isCompact_Icc hClosedSd hSubIcc
            have h0_Sd : (0 : ℝ) ∈ S_d := by simpa only [S_d, Set.mem_ofPred_eq, zero_smul, add_zero] using hu
            obtain ⟨t_lo, ht_lo_mem, ht_lo_min⟩ := hCompSd.exists_isMinOn ⟨0, h0_Sd⟩ continuous_id.continuousOn
            obtain ⟨t_hi, ht_hi_mem, ht_hi_max⟩ := hCompSd.exists_isMaxOn ⟨0, h0_Sd⟩ continuous_id.continuousOn
            have ht_lo_le : ∀ t ∈ S_d, t_lo ≤ t := isMinOn_iff.mp ht_lo_min
            have ht_hi_ge : ∀ t ∈ S_d, t ≤ t_hi := isMaxOn_iff.mp ht_hi_max
            obtain ⟨η₀, hη₀_pos, hη₀_plus, hη₀_minus⟩ := hPerturbQf u hu d hd_dir hd_xi
            have hneg_Sd : -η₀ ∈ S_d := by
              simpa only [S_d, Set.mem_ofPred_eq, neg_smul, ← sub_eq_add_neg] using hη₀_minus
            have ht_lo_neg : t_lo < 0 := lt_of_le_of_lt (ht_lo_le (-η₀) hneg_Sd) (by linarith)
            have ht_hi_pos : 0 < t_hi := lt_of_lt_of_le hη₀_pos (ht_hi_ge η₀ hη₀_plus)
            have hRaySignLe : ∀ t ∈ S_d, arrSignLe (arrEulerLocalSign planes v (u + t • d)) σ := by
              intro t ht i
              have hu_cf : u ∈ arrEulerLocalCone planes v f := ((Set.ext_iff.mp hQf_eq u).mp hu).1
              have ht_cf : u + t • d ∈ arrEulerLocalCone planes v f :=
                ((Set.ext_iff.mp hQf_eq (u + t • d)).mp ht).1
              by_cases hv1 : v i = 1
              · by_cases hσ1 : σ i = 1
                · left
                  have hu0 : inner ℝ (planes[i.val]'i.isLt).1 u = 0 := hu_dir i hσ1
                  have hd0 : inner ℝ (planes[i.val]'i.isLt).1 d = 0 := hd_dir i hσ1
                  dsimp only [arrEulerLocalSign]
                  simp only [hv1, ↓reduceIte, inner_add_right, inner_smul_right,
                    hu0, hd0, mul_zero, add_zero, lt_irrefl, hσ1]
                · rcases hFin3 (σ i) with hσ0 | hσ1' | hσ2
                  · have hu_neg : inner ℝ (planes[i.val]'i.isLt).1 u < 0 := by
                      dsimp only [σ, arrEulerLocalSign] at hσ0; simp only [hv1, ↓reduceIte] at hσ0
                      split_ifs at hσ0 with h1 h2; exacts [h1, absurd hσ0 (by decide), absurd hσ0 (by decide)]
                    have hf0 : f i = 0 := by by_contra hne0; linarith [(hu_cf i hv1).2 hne0]
                    have ht_nonpos : inner ℝ (planes[i.val]'i.isLt).1 (u + t • d) ≤ 0 :=
                      (ht_cf i hv1).1 (by rw [hf0]; decide)
                    dsimp only [arrEulerLocalSign]; simp only [hv1, ↓reduceIte, hσ0]
                    rcases lt_or_eq_of_le ht_nonpos with hlt | heq <;> simp [*]
                  · exact absurd hσ1' hσ1
                  · have hu_pos : 0 < inner ℝ (planes[i.val]'i.isLt).1 u := by
                      dsimp only [σ, arrEulerLocalSign] at hσ2; simp only [hv1, ↓reduceIte] at hσ2
                      split_ifs at hσ2 with h1 h2
                      · exact absurd hσ2 (by decide)
                      · exact absurd hσ2 (by decide)
                      · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
                    have hf2 : f i = 2 := by by_contra hne2; linarith [(hu_cf i hv1).1 hne2]
                    have ht_nonneg : 0 ≤ inner ℝ (planes[i.val]'i.isLt).1 (u + t • d) :=
                      (ht_cf i hv1).2 (by rw [hf2]; decide)
                    dsimp only [arrEulerLocalSign]; simp only [hv1, ↓reduceIte, hσ2]
                    rcases eq_or_lt_of_le ht_nonneg with heq | hgt
                    · simp [heq.symm]
                    · have hnotlt : ¬ inner ℝ (planes[i.val]'i.isLt).1 (u + t • d) < 0 := by linarith
                      have hnoteq : inner ℝ (planes[i.val]'i.isLt).1 (u + t • d) ≠ 0 := ne_of_gt hgt
                      simp [hnotlt, hnoteq]
              · left; dsimp only [σ, arrEulerLocalSign]; simp only [hv1, ↓reduceIte]
            let u_lo := u + t_lo • d; let u_hi := u + t_hi • d
            let σ_lo := arrEulerLocalSign planes v u_lo; let σ_hi := arrEulerLocalSign planes v u_hi
            have hσ_lo_ne : σ_lo ≠ σ := by
              intro hEq
              have hd_lo : d ∈ arrDirSubmod planes σ_lo := hEq.symm ▸ hd_dir
              obtain ⟨η', _, _, hminus⟩ := hPerturbQf u_lo ht_lo_mem d hd_lo hd_xi
              have hmem' : t_lo - η' ∈ S_d := by
                have hEqVec : u + (t_lo - η') • d = u_lo - η' • d := by
                  dsimp only [u_lo]; rw [sub_smul, add_sub_assoc]
                dsimp only [S_d]; rw [Set.mem_ofPred_eq, hEqVec]; exact hminus
              linarith [ht_lo_le (t_lo - η') hmem']
            have hσ_hi_ne : σ_hi ≠ σ := by
              intro hEq
              have hd_hi : d ∈ arrDirSubmod planes σ_hi := hEq.symm ▸ hd_dir
              obtain ⟨η', _, hplus, _⟩ := hPerturbQf u_hi ht_hi_mem d hd_hi hd_xi
              have hmem' : t_hi + η' ∈ S_d := by
                have hEqVec : u + (t_hi + η') • d = u_hi + η' • d := by
                  dsimp only [u_hi]; rw [add_smul, add_assoc]
                dsimp only [S_d]; rw [Set.mem_ofPred_eq, hEqVec]; exact hplus
              linarith [ht_hi_ge (t_hi + η') hmem']
            have hσ_lo_real : σ_lo ∈ arrRealizable planes R_box := (hLocalSign u_lo ht_lo_mem.1.1).1
            have hσ_hi_real : σ_hi ∈ arrRealizable planes R_box := (hLocalSign u_hi ht_hi_mem.1.1).1
            have hu_lo_hull := ih (arrRank planes σ_lo)
              (hr ▸ hRankStrict σ_lo hσ_lo_real σ hσ_real ⟨hRaySignLe t_lo ht_lo_mem, hσ_lo_ne⟩)
              u_lo ht_lo_mem rfl
            have hu_hi_hull := ih (arrRank planes σ_hi)
              (hr ▸ hRankStrict σ_hi hσ_hi_real σ hσ_real ⟨hRaySignLe t_hi ht_hi_mem, hσ_hi_ne⟩)
              u_hi ht_hi_mem rfl
            have hdenom_pos : 0 < t_hi - t_lo := by linarith
            let a := t_hi / (t_hi - t_lo); let b := -t_lo / (t_hi - t_lo)
            have ha : 0 ≤ a := div_nonneg (le_of_lt ht_hi_pos) (le_of_lt hdenom_pos)
            have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hdenom_pos)
            have hab : a + b = 1 := by
              dsimp only [a, b]
              rw [← add_div, show t_hi + -t_lo = t_hi - t_lo by ring, div_self (ne_of_gt hdenom_pos)]
            have hCombEq : a • u_lo + b • u_hi = u := by
              dsimp only [u_lo, u_hi, a, b]; ext j
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [ne_of_gt hdenom_pos]; ring
            rw [← hCombEq]
            exact (convex_convexHull ℝ S_f) hu_lo_hull hu_hi_hull ha hb hab
        intro u hu; exact hByRank (arrRank planes (arrEulerLocalSign planes v u)) u hu rfl
      · refine convexHull_min ?_ hConvQf
        rintro u ⟨e, ⟨he_Ev, he_le_f⟩, rfl⟩
        obtain ⟨he_slice, he_sign, _⟩ := hEdgeRay e he_Ev
        exact ⟨he_slice, he_sign.symm ▸ he_le_f⟩
    exact ⟨hConeInc, hXiPos, hCompSlice, hConvSlice, hLocalSign, hLocalSignRelInt,
      hEdgeRay, hRank1EqRay, hSubFaceHull⟩
  
  
  
  have hBalinskiAndPoly :
      (∀ τ ∈ arrRealizable planes R_box,
        let V₀ := @Finset.filter _
          (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ)
          (Classical.decPred _) (arrRealizable planes R_box)
        let E₁ := @Finset.filter _
          (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ)
          (Classical.decPred _) (arrRealizable planes R_box)
        ∀ u ∈ V₀, ∀ v ∈ V₀,
          Relation.ReflTransGen (fun a b =>
            a ∈ V₀ ∧ b ∈ V₀ ∧ ∃ e ∈ E₁, arrSignLe a e ∧ arrSignLe b e) u v) ∧
      (∀ τ₂ ∈ arrRealizable planes R_box, arrRank planes τ₂ = 2 →
        let V₀ := @Finset.filter _
          (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ₂)
          (Classical.decPred _) (arrRealizable planes R_box)
        let E₁ := @Finset.filter _
          (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ₂)
          (Classical.decPred _) (arrRealizable planes R_box)
        V₀.card = E₁.card) := by
    refine ⟨?_, ?_⟩
    · intro τ hτ; dsimp only
      let V₀ := @Finset.filter _
        (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ)
        (Classical.decPred _) (arrRealizable planes R_box)
      let E₁ := @Finset.filter _
        (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ)
        (Classical.decPred _) (arrRealizable planes R_box)
      let step : ArrSign planes.length → ArrSign planes.length → Prop :=
        fun a b => a ∈ V₀ ∧ b ∈ V₀ ∧ ∃ e ∈ E₁, arrSignLe a e ∧ arrSignLe b e
      have hStepSymm : ∀ {a b}, step a b → step b a :=
        fun ⟨ha, hb, e, he, hae, hbe⟩ => ⟨hb, ha, e, he, hbe, hae⟩
      have hRtgSymm : ∀ {a b}, Relation.ReflTransGen step a b → Relation.ReflTransGen step b a := by
        intro a b hab; induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact Relation.ReflTransGen.head (hStepSymm hbc) ih
      have hV₀_ne : V₀.Nonempty := hVerts0Nonempty τ hτ
      have hBaryInj : ∀ a ∈ V₀, ∀ b ∈ V₀, arrBary planes R_box a = arrBary planes R_box b → a = b := by
        intro a ha b hb hEq
        have ha_real := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha).1
        have hb_real := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hb).1
        rw [← (hBaryRel a ha_real).2, hEq, (hBaryRel b hb_real).2]
      let diffFn : ArrSign planes.length × ArrSign planes.length → R3 :=
        fun p => arrBary planes R_box p.1 - arrBary planes R_box p.2
      let pairSet := (V₀ ×ˢ V₀).filter (fun p => p.1 ≠ p.2)
      let diffSet := pairSet.image diffFn
      have hds_ne0 : ∀ d ∈ diffSet, d ≠ 0 := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨p, hp_mem, rfl⟩
        have hp_filt := Finset.mem_filter.mp hp_mem
        have hp_prod := Finset.mem_product.mp hp_filt.1
        exact sub_ne_zero.mpr fun hEq => hp_filt.2 (hBaryInj p.1 hp_prod.1 p.2 hp_prod.2 hEq)
      obtain ⟨e_dir, he_dir⟩ := exists_nonzero_inner_finset diffSet hds_ne0
      let h : ArrSign planes.length → ℝ := fun ν => inner ℝ e_dir (arrBary planes R_box ν)
      have hh_inj : ∀ a ∈ V₀, ∀ b ∈ V₀, h a = h b → a = b := by
        intro a ha b hb hEq; by_contra hab
        have hp_mem : (a, b) ∈ pairSet := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
        have hne := he_dir _ (Finset.mem_image_of_mem diffFn hp_mem)
        dsimp only [diffFn] at hne; rw [real_inner_comm, inner_sub_right] at hne
        exact hne (sub_eq_zero.mpr hEq)
      obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := Finset.exists_min_image V₀ h hV₀_ne
      have hDownhill : ∀ v ∈ V₀, v ≠ v_min → ∃ w ∈ V₀, step v w ∧ h w < h v := by
        intro v hv hv_ne
        have hv_lt : h v_min < h v :=
          lt_of_le_of_ne (hv_min_le v hv) (fun hEq => hv_ne (hh_inj v_min hv_min_mem v hv hEq).symm)
        obtain ⟨hConeInc, hXiPos, _, _, _, _, hEdgeRay, _, hSubFaceHull⟩ := hSliceSpec τ hτ v hv
        let p_v := arrBary planes R_box v; let p_min := arrBary planes R_box v_min
        let ξ := arrEulerSuppVec planes v τ
        let E_v := @Finset.filter _
          (fun e : ArrSign planes.length => arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e τ)
          (Classical.decPred _) (arrRealizable planes R_box)
        have hv_min_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv_min_mem
        have hp_min_rel : p_min ∈ arrRelInt planes R_box v_min := hBaryRel v_min hv_min_filt.1
        have hp_min_cl_v : p_min ∈ arrClosedFace planes R_box v_min := by
          rw [hClosedChar v_min hv_min_filt.1 _ hp_min_rel.1, hp_min_rel.2]; exact hLe_refl v_min
        have hp_min_cl_τ : p_min ∈ arrClosedFace planes R_box τ :=
          ((hSubIff v_min hv_min_filt.1 τ hτ).mpr hv_min_filt.2.2) hp_min_cl_v
        have hDiffCone : p_min - p_v ∈ arrEulerLocalCone planes v τ := hConeInc p_min hp_min_cl_τ
        have hDiffNe0 : p_min - p_v ≠ 0 :=
          sub_ne_zero.mpr fun hEq => hv_ne (hBaryInj v hv v_min hv_min_mem hEq.symm)
        have hd_pos : 0 < inner ℝ ξ (p_min - p_v) := hXiPos _ hDiffCone hDiffNe0
        let u_min : R3 := (inner ℝ ξ (p_min - p_v))⁻¹ • (p_min - p_v)
        have hu_min_cone : u_min ∈ arrEulerLocalCone planes v τ := by
          intro i hvi; obtain ⟨hc1, hc2⟩ := hDiffCone i hvi
          have hinv_nonneg : 0 ≤ (inner ℝ ξ (p_min - p_v))⁻¹ := le_of_lt (inv_pos.mpr hd_pos)
          exact ⟨fun ht2 => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hinv_nonneg (hc1 ht2),
                 fun ht0 => by rw [inner_smul_right]; exact mul_nonneg hinv_nonneg (hc2 ht0)⟩
        have hu_min_slice : u_min ∈ arrEulerSlice planes v τ :=
          ⟨hu_min_cone, by dsimp only [u_min]; rw [inner_smul_right]; exact inv_mul_cancel₀ (ne_of_gt hd_pos)⟩
        have hv_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv
        have hu_min_hull : u_min ∈ convexHull ℝ ((arrEulerEdgeRayPt planes R_box v τ) ''
            {e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e τ}) := by
          rw [← hSubFaceHull τ hτ hv_filt.2.2 (hLe_refl τ)]
          exact ⟨hu_min_slice, ((hSliceSpec τ hτ v hv).2.2.2.2.1 u_min hu_min_cone).2.2.1⟩
        have hu_min_neg : inner ℝ e_dir u_min < 0 := by
          change inner ℝ e_dir ((inner ℝ ξ (p_min - p_v))⁻¹ • (p_min - p_v)) < 0
          rw [inner_smul_right]; refine mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos) ?_
          rw [inner_sub_right]; dsimp only [h, p_min, p_v] at hv_lt ⊢; linarith
        have hExNegRay : ∃ e ∈ E_v, inner ℝ e_dir (arrEulerEdgeRayPt planes R_box v τ e) < 0 := by
          by_contra hAllNonneg
          have hConvNonneg : Convex ℝ {u : R3 | 0 ≤ inner ℝ e_dir u} := by
            intro x₁ hx₁ x₂ hx₂ a b ha hb _
            change 0 ≤ inner ℝ e_dir (a • x₁ + b • x₂)
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
          have hSub : ((arrEulerEdgeRayPt planes R_box v τ) ''
              {e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e τ}) ⊆
              {u : R3 | 0 ≤ inner ℝ e_dir u} := by
            rintro _ ⟨e, ⟨he_Ev, _⟩, rfl⟩; exact not_lt.mp fun hlt => hAllNonneg ⟨e, he_Ev, hlt⟩
          have hge0 : 0 ≤ inner ℝ e_dir u_min := (convexHull_min hSub hConvNonneg) hu_min_hull
          linarith
        obtain ⟨e, he_Ev, he_neg⟩ := hExNegRay
        have he_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_Ev
        obtain ⟨_, _, w, hw_e, _, _, c, hc_pos, hRayEq⟩ := hEdgeRay e he_Ev
        have hw_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw_e
        have hw_V₀ : w ∈ V₀ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hw_filt.1, hw_filt.2.1, hLe_trans w e τ hw_filt.2.2 he_filt.2.2.2⟩
        have he_E₁ : e ∈ E₁ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he_filt.1, he_filt.2.1, he_filt.2.2.2⟩
        rw [hRayEq, inner_smul_right, inner_sub_right] at he_neg
        have hhw_lt : h w < h v := by dsimp only [h, p_v] at he_neg ⊢; nlinarith
        exact ⟨w, hw_V₀, ⟨hv, hw_V₀, e, he_E₁, he_filt.2.2.1, hw_filt.2.2⟩, hhw_lt⟩
      have hToMin : ∀ k : ℕ, ∀ v ∈ V₀,
          (V₀.filter (fun z => h z < h v)).card = k →
          Relation.ReflTransGen step v v_min := by
        intro k; refine Nat.strongRecOn k ?_
        intro k ih v hv hk
        by_cases hv_eq : v = v_min
        · rw [hv_eq]
        · obtain ⟨w, hw_V₀, hstep_vw, hhw_lt⟩ := hDownhill v hv hv_eq
          have hSsub : V₀.filter (fun z => h z < h w) ⊂ V₀.filter (fun z => h z < h v) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hhw_lt⟩, fun hEq => ?_⟩
            have hw_in_rhs : w ∈ V₀.filter (fun z => h z < h v) := Finset.mem_filter.mpr ⟨hw_V₀, hhw_lt⟩
            rw [← hEq] at hw_in_rhs
            exact lt_irrefl (h w) (Finset.mem_filter.mp hw_in_rhs).2
          exact Relation.ReflTransGen.head hstep_vw (ih _ (hk ▸ Finset.card_lt_card hSsub) w hw_V₀ rfl)
      intro u hu v hv
      exact (hToMin _ u hu rfl).trans (hRtgSymm (hToMin _ v hv rfl))
    · intro τ₂ hτ₂ hrk2; dsimp only
      let V₀ := @Finset.filter _
        (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ₂)
        (Classical.decPred _) (arrRealizable planes R_box)
      let E₁ := @Finset.filter _
        (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ₂)
        (Classical.decPred _) (arrRealizable planes R_box)
      let inc : ArrSign planes.length → ArrSign planes.length → ℕ :=
        fun u e => if arrSignLe u e then 1 else 0
      have hRow : ∀ u ∈ V₀, ∑ e ∈ E₁, inc u e = 2 := by
        intro u hu
        have hu_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
        dsimp only [inc]; rw [Finset.sum_boole]
        have hEqSet : E₁.filter (fun e => arrSignLe u e) =
            @Finset.filter _ (fun τ₁ : ArrSign planes.length =>
              arrRank planes τ₁ = 1 ∧ arrSignLe u τ₁ ∧ arrSignLe τ₁ τ₂)
              (Classical.decPred _) (arrRealizable planes R_box) := by
          ext e; rw [Finset.mem_filter]; constructor
          · rintro ⟨he, hue⟩
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, hue, he'.2.2⟩
          · intro he
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
            exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, he'.2.2.2⟩, he'.2.2.1⟩
        simp only [Nat.cast_id]; rw [hEqSet]; exact hD02 u hu_filt.1 τ₂ hτ₂ hu_filt.2.1 hrk2 hu_filt.2.2
      have hCol : ∀ e ∈ E₁, ∑ u ∈ V₀, inc u e = 2 := by
        intro e he
        have he_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
        dsimp only [inc]; rw [Finset.sum_boole]
        have hEqSet : V₀.filter (fun u => arrSignLe u e) = arrVerts0 planes R_box e := by
          ext u; rw [Finset.mem_filter]; constructor
          · rintro ⟨hu, hue⟩
            have hu' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hu'.1, hu'.2.1, hue⟩
          · intro hu
            have hu' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
            exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hu'.1, hu'.2.1, hLe_trans u e τ₂ hu'.2.2 he_filt.2.2⟩, hu'.2.2⟩
        simp only [Nat.cast_id]; rw [hEqSet]; exact hD01 e he_filt.1 he_filt.2.1
      have hSum1 : ∑ u ∈ V₀, ∑ e ∈ E₁, inc u e = 2 * V₀.card := by
        rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul, mul_comm]
      have hSum2 : ∑ e ∈ E₁, ∑ u ∈ V₀, inc u e = 2 * E₁.card := by
        rw [Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul, mul_comm]
      have hComm : ∑ u ∈ V₀, ∑ e ∈ E₁, inc u e = ∑ e ∈ E₁, ∑ u ∈ V₀, inc u e := Finset.sum_comm
      change V₀.card = E₁.card; omega
  
  
  
  have hCentralEuler : ∀ τ₀ ∈ arrRealizable planes R_box,
      arrRank planes τ₀ = 0 → arrBary planes R_box τ₀ ∈ openCube3 R_box →
      let R := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe τ₀ σ)
        (Classical.decPred _) (arrRealizable planes R_box)
      let S := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 2 ∧ arrSignLe τ₀ σ)
        (Classical.decPred _) (arrRealizable planes R_box)
      let C := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 3 ∧ arrSignLe τ₀ σ)
        (Classical.decPred _) (arrRealizable planes R_box)
      (R.card : ℤ) - (S.card : ℤ) + (C.card : ℤ) = 2 := by
    intro τ₀ hτ₀ hrk0 hp₀_open R S C
    have hPlanesNe0 := hGrid.2.2.1
    let p₀ := arrBary planes R_box τ₀
    have hp₀_rel : p₀ ∈ arrRelInt planes R_box τ₀ := hBaryRel τ₀ hτ₀
    have hp₀_sign : arrPtSign planes p₀ = τ₀ := hp₀_rel.2
    have hPtOneIff : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp only [arrPtSign]; split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h0 => absurd (h0 ▸ h1) (lt_irrefl _)⟩
      · simp [h2]
      · simp [h2]
    let idxList : List (Fin planes.length) :=
      (List.finRange planes.length).filter (fun i => decide (τ₀ i = 1))
    let normals₀ : List R3 := idxList.map (fun i => (planes[i.val]'i.isLt).1)
    have hLenEq : normals₀.length = idxList.length := List.length_map _
    have hNormalsNe0 : ∀ m ∈ normals₀, m ≠ 0 := by
      intro m hm; rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
      exact hPlanesNe0 _ (List.getElem_mem _)
    let toHom : ArrSign planes.length → ArrSign normals₀.length :=
      fun σ k => σ (idxList[k.val]'(hLenEq ▸ k.isLt))
    have hIdxActive : ∀ k : Fin normals₀.length, τ₀ (idxList[k.val]'(hLenEq ▸ k.isLt)) = 1 := by
      intro k
      have hmem : idxList[k.val]'(hLenEq ▸ k.isLt) ∈ idxList := List.getElem_mem _
      rw [List.mem_filter] at hmem; exact of_decide_eq_true hmem.2
    have hPtDiffSign : ∀ (x : R3) (k : Fin normals₀.length),
        arrHomSign normals₀ (x - p₀) k = arrPtSign planes x (idxList[k.val]'(hLenEq ▸ k.isLt)) := by
      intro x k
      let i : Fin planes.length := idxList[k.val]'(hLenEq ▸ k.isLt)
      have hp₀_eq : inner ℝ (planes[i.val]'i.isLt).1 p₀ = (planes[i.val]'i.isLt).2 :=
        (hPtOneIff p₀ i).mp (hp₀_sign.symm ▸ hIdxActive k)
      have hnorm_k : normals₀[k.val]'k.isLt = (planes[i.val]'i.isLt).1 := by simp [normals₀, i]
      have hinner_diff : inner ℝ (normals₀[k.val]'k.isLt) (x - p₀) =
          inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 := by
        rw [hnorm_k, inner_sub_right, hp₀_eq]
      dsimp only [arrHomSign, arrPtSign]
      simp only [hinner_diff, sub_lt_zero, sub_eq_zero]; rfl
    let U := @Finset.filter _ (fun σ : ArrSign planes.length => arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hSumBij : ∑ σ ∈ U, (-1 : ℤ) ^ (arrRank planes σ) =
        ∑ η ∈ arrHomRealizable normals₀, (-1 : ℤ) ^ (arrHomRank normals₀ η) := by
      refine Finset.sum_bij (fun σ _ => toHom σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        have hσ_real : σ ∈ arrRealizable planes R_box :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).1
        have hne : (arrRelInt planes R_box σ).Nonempty :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ_real).2
        rcases hne with ⟨x, _, hx_sign⟩
        simp only [arrHomRealizable, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x - p₀, by funext k; rw [hPtDiffSign x k, hx_sign]⟩
      · intro σ₁ hσ₁ σ₂ hσ₂ hEq
        have hle₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₁).2
        have hle₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ₂).2
        funext i
        by_cases hi : τ₀ i = 1
        · have hmem : i ∈ idxList := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
          obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
          let k : Fin normals₀.length := ⟨k_nat, hLenEq.symm ▸ hk_lt⟩
          have hk_eval := congrFun hEq k
          dsimp only [toHom, k] at hk_eval; simpa only [hk_eq] using hk_eval
        · rcases hle₁ i with h1 | h1
          · rcases hle₂ i with h2 | h2
            · rw [← h1, ← h2]
            · exact absurd h2 hi
          · exact absurd h1 hi
      · intro η hη
        have hη_ex : ∃ v : R3, arrHomSign normals₀ v = η := by
          simpa only [arrHomRealizable, Finset.mem_filter, Finset.mem_univ, true_and] using hη
        rcases hη_ex with ⟨v, rfl⟩
        obtain ⟨ε₁, hε₁, hBallLe, _⟩ := hLocalBall τ₀ hτ₀ p₀ hp₀_rel
        let ε₂ : ℝ := min (R_box - |p₀ 0|) (min (R_box - |p₀ 1|) (R_box - |p₀ 2|))
        have hε₂ : 0 < ε₂ := lt_min (sub_pos.mpr (hp₀_open 0))
          (lt_min (sub_pos.mpr (hp₀_open 1)) (sub_pos.mpr (hp₀_open 2)))
        have hε₂_le : ∀ j : Fin 3, ε₂ ≤ R_box - |p₀ j| := by
          intro j; fin_cases j
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        let ε_m : ℝ := min ε₁ ε₂
        have hε_m : 0 < ε_m := lt_min hε₁ hε₂
        let t : ℝ := ε_m / (2 * (‖v‖ + 1))
        have ht_pos : 0 < t := div_pos hε_m (by positivity)
        have ht_norm : ‖t • v‖ < ε_m := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]; dsimp only [t]
          have h1 : (ε_m / (2 * (‖v‖ + 1))) * ‖v‖ < (ε_m / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) ht_pos
          rwa [div_mul_cancel₀ _ (by positivity)] at h1
        let y : R3 := p₀ + t • v
        have hy_ball : y ∈ Metric.ball p₀ ε₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le ht_norm (min_le_left _ _)
        have hy_cube : y ∈ closedCube3 R_box := by
          intro j
          have hcoord : |(t • v) j| ≤ ‖t • v‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (t • v) j
          have hlt_ε2 : |(t • v) j| < ε₂ :=
            lt_of_le_of_lt hcoord (lt_of_lt_of_le ht_norm (min_le_right _ _))
          have hle2 : ε₂ ≤ R_box - |p₀ j| := hε₂_le j
          have htri : |p₀ j + (t • v) j| ≤ |p₀ j| + |(t • v) j| := abs_add_le _ _
          have hyj : y j = p₀ j + (t • v) j := rfl
          rw [hyj]; linarith
        have hy_real : arrPtSign planes y ∈ arrRealizable planes R_box := (hPtReal y hy_cube).1
        have hy_le : arrSignLe τ₀ (arrPtSign planes y) := hBallLe y ⟨hy_ball, hy_cube⟩
        refine ⟨arrPtSign planes y,
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hy_real, hy_le⟩, ?_⟩
        funext k; dsimp only [toHom]; rw [← hPtDiffSign y k]
        have hsub : y - p₀ = t • v := add_sub_cancel_left p₀ (t • v)
        have ht_neg_iff : t * inner ℝ (normals₀[k.val]'k.isLt) v < 0 ↔
            inner ℝ (normals₀[k.val]'k.isLt) v < 0 :=
          ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg ht_pos h⟩
        rw [hsub]; dsimp only [arrHomSign]
        simp only [inner_smul_right, ht_neg_iff, mul_eq_zero, ne_of_gt ht_pos, false_or]
      · intro σ hσ
        have hle := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
        have hSubEq : arrDirSubmod planes σ = arrHomDirSubmod normals₀ (toHom σ) := by
          ext w
          simp only [arrDirSubmod, arrHomDirSubmod, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
          constructor
          · intro hw k hk; dsimp only [toHom] at hk
            have hnorm_k : normals₀[k.val]'k.isLt =
                (planes[(idxList[k.val]'(hLenEq ▸ k.isLt)).val]'(idxList[k.val]'(hLenEq ▸ k.isLt)).isLt).1 := by
              simp [normals₀]
            rw [hnorm_k]; exact hw _ hk
          · intro hw i hi
            have hτi : τ₀ i = 1 := by rcases hle i with h1 | h1; exacts [h1.trans hi, h1]
            have hmem : i ∈ idxList := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hτi⟩
            obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
            let k : Fin normals₀.length := ⟨k_nat, hLenEq.symm ▸ hk_lt⟩
            have hk_one : toHom σ k = 1 := by dsimp only [toHom, k]; simpa only [hk_eq] using hi
            have hwk := hw k hk_one
            have hnorm_k : normals₀[k.val]'k.isLt = (planes[i.val]'i.isLt).1 := by simp [normals₀, k, hk_eq]
            rwa [hnorm_k] at hwk
        dsimp only [arrRank, arrHomRank]; rw [hSubEq]
    have hAltEq : ∑ σ ∈ U, (-1 : ℤ) ^ (arrRank planes σ) = -1 :=
      hSumBij.trans (arrHomRealizable_alt_sum normals₀ hNormalsNe0)
    let U₀ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hU₀_eq : U₀ = {τ₀} := by
      ext σ; rw [Finset.mem_singleton]
      constructor
      · intro hmem
        obtain ⟨hσ_real, hσ_rk0, hle⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem
        by_contra hne
        have hlt := hRankStrict τ₀ hτ₀ σ hσ_real ⟨hle, Ne.symm hne⟩
        omega
      · intro hEq; rw [hEq]
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ₀, hrk0, hLe_refl τ₀⟩
    have hU₀_card : U₀.card = 1 := by rw [hU₀_eq, Finset.card_singleton]
    have hFilterEq : ∀ (k : ℕ),
        U.filter (fun σ => arrRank planes σ = k) =
          @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = k ∧ arrSignLe τ₀ σ)
            (Classical.decPred _) (arrRealizable planes R_box) := by
      intro k; ext σ; rw [Finset.mem_filter]
      constructor
      · rintro ⟨hU, hrk⟩
        have hU' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hU
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hU'.1, hrk, hU'.2⟩
      · intro hF
        have hF' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF
        exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hF'.1, hF'.2.2⟩, hF'.2.1⟩
    have hTermSplit : ∀ σ ∈ U,
        (-1 : ℤ) ^ (arrRank planes σ) =
          (if arrRank planes σ = 0 then (1 : ℤ) else 0) -
          (if arrRank planes σ = 1 then (1 : ℤ) else 0) +
          (if arrRank planes σ = 2 then (1 : ℤ) else 0) -
          (if arrRank planes σ = 3 then (1 : ℤ) else 0) := by
      intro σ hσ
      have hrk_le : arrRank planes σ ≤ 3 :=
        hRankLe3 σ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).1
      interval_cases (arrRank planes σ) <;> simp
    rw [Finset.sum_congr rfl hTermSplit,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hAltEq
    simp only [Finset.sum_boole, hFilterEq 0, hFilterEq 1, hFilterEq 2, hFilterEq 3] at hAltEq
    change ((U₀.card : ℤ) - (R.card : ℤ) + (S.card : ℤ) - (C.card : ℤ)) = -1 at hAltEq
    rw [hU₀_card] at hAltEq
    omega
  
  
  
  have hZieglerAndVfig : ∀ τ₃ ∈ arrRealizable planes R_box, arrRank planes τ₃ = 3 →
      let V₀ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)
      let E₁ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)
      let F₂ := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 2 ∧ arrSignLe σ τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)
      (V₀.card : ℤ) - (E₁.card : ℤ) + (F₂.card : ℤ) = 2 ∧
      (∀ τ₀ ∈ V₀, ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, arrSignLe τ₀ e₁ → arrSignLe τ₀ e₂ →
        Relation.ReflTransGen (fun a b =>
          a ∈ E₁ ∧ b ∈ E₁ ∧ arrSignLe τ₀ a ∧ arrSignLe τ₀ b ∧
          ∃ f ∈ F₂, arrSignLe a f ∧ arrSignLe b f) e₁ e₂) := by
    intro τ₃ hτ₃ hrk3 V₀ E₁ F₂
    have hτ₃_no1 : ∀ i : Fin planes.length, τ₃ i ≠ 1 := hRank3No1 τ₃ hτ₃ hrk3
    have hCrossOrth1 : ∀ a b : R3, inner ℝ a (crossR3 a b) = 0 := by
      intro a b
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      simp [crossR3, BraidClosure.mkR3]; ring
    have hCrossOrth2 : ∀ a b : R3, inner ℝ b (crossR3 a b) = 0 := by
      intro a b
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      simp [crossR3, BraidClosure.mkR3]; ring
    have hBinetCauchy : ∀ a b c d : R3,
        inner ℝ (crossR3 a b) (crossR3 c d) =
          inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
      intro a b c d
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      simp [crossR3, BraidClosure.mkR3]; ring
    have hBacCab : ∀ a b c : R3,
        crossR3 (crossR3 a b) c = (inner ℝ a c) • b - (inner ℝ b c) • a := by
      intro a b c; ext i
      fin_cases i <;> {
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
        simp [crossR3, BraidClosure.mkR3]; ring
      }
    have hClosedCone3 : ∀ v' : ArrSign planes.length,
        IsClosed (arrEulerLocalCone planes v' τ₃) := by
      intro v'
      have hEq : arrEulerLocalCone planes v' τ₃ =
          ⋂ i : Fin planes.length,
            if v' i = 1 then
              (if τ₃ i ≠ 2 then {u : R3 | inner ℝ (planes[i.val]'i.isLt).1 u ≤ 0} else Set.univ) ∩
              (if τ₃ i ≠ 0 then {u : R3 | 0 ≤ inner ℝ (planes[i.val]'i.isLt).1 u} else Set.univ)
            else Set.univ := by
        ext u; simp only [arrEulerLocalCone, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hu i
          by_cases hv1 : v' i = 1
          · simp only [hv1, ↓reduceIte, Set.mem_inter_iff]
            obtain ⟨h1, h2⟩ := hu i hv1
            exact ⟨by split_ifs with ht2; exacts [h1 ht2, trivial],
                   by split_ifs with ht0; exacts [h2 ht0, trivial]⟩
          · simp [hv1]
        · intro hu i hv1
          have hi := hu i; simp only [hv1, ↓reduceIte, Set.mem_inter_iff] at hi
          refine ⟨fun ht2 => ?_, fun ht0 => ?_⟩
          · have h1 := hi.1; split_ifs at h1 with hc; exacts [h1, absurd ht2 hc]
          · have h2 := hi.2; split_ifs at h2 with hc; exacts [h2, absurd ht0 hc]
      rw [hEq]; refine isClosed_iInter fun i => ?_
      by_cases hv1 : v' i = 1
      · simp only [hv1, ↓reduceIte]; refine IsClosed.inter ?_ ?_
        · split_ifs
          · exact isClosed_le (continuous_const.inner continuous_id) continuous_const
          · exact isClosed_univ
        · split_ifs
          · exact isClosed_le continuous_const (continuous_const.inner continuous_id)
          · exact isClosed_univ
      · simp [hv1, isClosed_univ]
    have hCrossFacesTwo : ∀ v ∈ V₀, ∀ g_dir : R3,
        let E_v := @Finset.filter _
          (fun e : ArrSign planes.length => arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)
        let F_v := @Finset.filter _
          (fun f : ArrSign planes.length => arrRank planes f = 2 ∧ arrSignLe v f ∧ arrSignLe f τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)
        let w_ray := arrEulerEdgeRayPt planes R_box v τ₃
        (∀ e ∈ E_v, inner ℝ g_dir (w_ray e) ≠ 0) →
        (∃ u_neg ∈ arrEulerSlice planes v τ₃, inner ℝ g_dir u_neg < 0) →
        (∃ u_pos ∈ arrEulerSlice planes v τ₃, 0 < inner ℝ g_dir u_pos) →
        (F_v.filter (fun f =>
          (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e))).card = 1)).card = 2 := by
      intro v hv g_dir E_v F_v w_ray hAvoid ⟨u_neg, hu_neg_sl, hu_neg_lt⟩ ⟨u_pos, hu_pos_sl, hu_pos_gt⟩
      obtain ⟨hConeInc, hXiPos, hCompSlice, hConvSlice, hLocalSign, hLocalSignRelInt,
        hEdgeRay, hRank1EqRay, hSubFaceHull⟩ := hSliceSpec τ₃ hτ₃ v hv
      let p_v := arrBary planes R_box v
      let ξ := arrEulerSuppVec planes v τ₃
      have hv_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv
      have hv_real : v ∈ arrRealizable planes R_box := hv_filt.1
      have hv_rk0 : arrRank planes v = 0 := hv_filt.2.1
      have hv_le_τ₃ : arrSignLe v τ₃ := hv_filt.2.2
      have hSubSliceConv : ∀ f ∈ arrRealizable planes R_box, arrSignLe v f → arrSignLe f τ₃ →
          Convex ℝ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧ arrSignLe (arrEulerLocalSign planes v u) f} := by
        intro f hf hv_f hf_τ₃; rw [hSubFaceHull f hf hv_f hf_τ₃]; exact convex_convexHull ℝ _
      have hComboTop : ∀ a ∈ arrEulerLocalCone planes v τ₃, ∀ b : R3,
          arrEulerLocalSign planes v b = τ₃ →
          ∀ α β : ℝ, 0 ≤ α → 0 < β →
            arrEulerLocalSign planes v (α • a + β • b) = τ₃ := by
        intro a ha b hb α β hα hβ; funext i
        have hbi : arrEulerLocalSign planes v b i = τ₃ i := congrFun hb i
        dsimp only [arrEulerLocalSign] at hbi ⊢
        by_cases hv1 : v i = 1
        · simp only [hv1, ↓reduceIte] at hbi ⊢; obtain ⟨ha1, ha2⟩ := ha i hv1
          rcases hFin3 (τ₃ i) with ht0 | ht1 | ht2
          · rw [ht0] at hbi ⊢
            have hb_neg : inner ℝ (planes[i.val]'i.isLt).1 b < 0 := by
              split_ifs at hbi with h1 h2; exacts [h1, absurd hbi (by decide), absurd hbi (by decide)]
            have ha_nonpos : inner ℝ (planes[i.val]'i.isLt).1 a ≤ 0 := ha1 (by rw [ht0]; decide)
            have hsum_neg : inner ℝ (planes[i.val]'i.isLt).1 (α • a + β • b) < 0 := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
            simp [hsum_neg]
          · exact absurd ht1 (hτ₃_no1 i)
          · rw [ht2] at hbi ⊢
            have hb_pos : 0 < inner ℝ (planes[i.val]'i.isLt).1 b := by
              split_ifs at hbi with h1 h2
              · exact absurd hbi (by decide)
              · exact absurd hbi (by decide)
              · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
            have ha_nonneg : 0 ≤ inner ℝ (planes[i.val]'i.isLt).1 a := ha2 (by rw [ht2]; decide)
            have hsum_pos : 0 < inner ℝ (planes[i.val]'i.isLt).1 (α • a + β • b) := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
            have hnotlt : ¬ inner ℝ (planes[i.val]'i.isLt).1 (α • a + β • b) < 0 := by linarith
            have hnoteq : inner ℝ (planes[i.val]'i.isLt).1 (α • a + β • b) ≠ 0 := ne_of_gt hsum_pos
            simp [hnotlt, hnoteq]
        · simp only [hv1, ↓reduceIte] at hbi ⊢; exact hbi
      let p₃ := arrBary planes R_box τ₃
      have hp₃_rel : p₃ ∈ arrRelInt planes R_box τ₃ := hBaryRel τ₃ hτ₃
      have hp₃_cl : p₃ ∈ arrClosedFace planes R_box τ₃ := by
        rw [hClosedChar τ₃ hτ₃ _ hp₃_rel.1, hp₃_rel.2]; exact hLe_refl τ₃
      have hp₃_ne_pv : p₃ ≠ p_v := by
        intro hEq
        have htv : τ₃ = v := by rw [← hp₃_rel.2, hEq, (hBaryRel v hv_real).2]
        rw [htv, hv_rk0] at hrk3; norm_num at hrk3
      have hDiff3_cone : p₃ - p_v ∈ arrEulerLocalCone planes v τ₃ := hConeInc p₃ hp₃_cl
      have hd₃_pos : 0 < inner ℝ ξ (p₃ - p_v) := hXiPos (p₃ - p_v) hDiff3_cone (sub_ne_zero.mpr hp₃_ne_pv)
      let u_int : R3 := (inner ℝ ξ (p₃ - p_v))⁻¹ • (p₃ - p_v)
      have hu_int_sl : u_int ∈ arrEulerSlice planes v τ₃ := by
        refine ⟨fun i hvi => ?_, ?_⟩
        · obtain ⟨hc1, hc2⟩ := hDiff3_cone i hvi
          have hinv0 : 0 ≤ (inner ℝ ξ (p₃ - p_v))⁻¹ := le_of_lt (inv_pos.mpr hd₃_pos)
          exact ⟨fun ht2 => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hinv0 (hc1 ht2),
                 fun ht0 => by rw [inner_smul_right]; exact mul_nonneg hinv0 (hc2 ht0)⟩
        · dsimp only [u_int]; rw [inner_smul_right]; exact inv_mul_cancel₀ (ne_of_gt hd₃_pos)
      have hu_int_sign : arrEulerLocalSign planes v u_int = τ₃ :=
        hLocalSignRelInt τ₃ hτ₃ hv_le_τ₃ (hLe_refl τ₃) p₃ hp₃_rel
          (inner ℝ ξ (p₃ - p_v))⁻¹ (inv_pos.mpr hd₃_pos)
      let θ₁ : ℝ := (-inner ℝ g_dir u_neg) / (2 * (|inner ℝ g_dir (u_int - u_neg)| + 1))
      let θ₂ : ℝ := (inner ℝ g_dir u_pos) / (2 * (|inner ℝ g_dir (u_int - u_pos)| + 1))
      let θ : ℝ := min (1 / 2 : ℝ) (min θ₁ θ₂)
      have hθ_pos : 0 < θ := lt_min (by norm_num)
        (lt_min (div_pos (by linarith) (by positivity)) (div_pos hu_pos_gt (by positivity)))
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      let u'_neg : R3 := (1 - θ) • u_neg + θ • u_int
      let u'_pos : R3 := (1 - θ) • u_pos + θ • u_int
      have hu'_neg_sl : u'_neg ∈ arrEulerSlice planes v τ₃ :=
        hConvSlice hu_neg_sl hu_int_sl (by linarith) (le_of_lt hθ_pos) (by ring)
      have hu'_pos_sl : u'_pos ∈ arrEulerSlice planes v τ₃ :=
        hConvSlice hu_pos_sl hu_int_sl (by linarith) (le_of_lt hθ_pos) (by ring)
      have hu'_pos_sign : arrEulerLocalSign planes v u'_pos = τ₃ :=
        hComboTop u_pos hu_pos_sl.1 u_int hu_int_sign (1 - θ) θ (by linarith) hθ_pos
      have hu'_neg_lt : inner ℝ g_dir u'_neg < 0 := by
        have hrew : u'_neg = u_neg + θ • (u_int - u_neg) := by
          dsimp only [u'_neg]; ext j; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
        rw [hrew, inner_add_right, inner_smul_right]
        have hle1 : θ ≤ θ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        have hmul : θ * (2 * (|inner ℝ g_dir (u_int - u_neg)| + 1)) ≤ -inner ℝ g_dir u_neg :=
          (le_div_iff₀ (by positivity)).mp hle1
        nlinarith [le_abs_self (inner ℝ g_dir (u_int - u_neg)), abs_nonneg (inner ℝ g_dir (u_int - u_neg))]
      have hu'_pos_gt : 0 < inner ℝ g_dir u'_pos := by
        have hrew : u'_pos = u_pos + θ • (u_int - u_pos) := by
          dsimp only [u'_pos]; ext j; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
        rw [hrew, inner_add_right, inner_smul_right]
        have hle2 : θ ≤ θ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
        have hmul : θ * (2 * (|inner ℝ g_dir (u_int - u_pos)| + 1)) ≤ inner ℝ g_dir u_pos :=
          (le_div_iff₀ (by positivity)).mp hle2
        nlinarith [neg_abs_le (inner ℝ g_dir (u_int - u_pos)), abs_nonneg (inner ℝ g_dir (u_int - u_pos))]
      let val_neg := inner ℝ g_dir u'_neg
      let val_pos := inner ℝ g_dir u'_pos
      have hval_diff_pos : 0 < val_pos - val_neg := by dsimp [val_pos, val_neg]; linarith
      let α₀ := val_pos / (val_pos - val_neg)
      let β₀ := -val_neg / (val_pos - val_neg)
      have hα₀_pos : 0 < α₀ := div_pos hu'_pos_gt hval_diff_pos
      have hβ₀_pos : 0 < β₀ := div_pos (by dsimp [val_neg]; linarith) hval_diff_pos
      have hαβ₀_sum : α₀ + β₀ = 1 := by
        dsimp only [α₀, β₀]
        rw [← add_div, show val_pos + -val_neg = val_pos - val_neg by ring, div_self (ne_of_gt hval_diff_pos)]
      let q₀ : R3 := α₀ • u'_neg + β₀ • u'_pos
      have hq₀_sl : q₀ ∈ arrEulerSlice planes v τ₃ :=
        hConvSlice hu'_neg_sl hu'_pos_sl (le_of_lt hα₀_pos) (le_of_lt hβ₀_pos) hαβ₀_sum
      have hq₀_sign : arrEulerLocalSign planes v q₀ = τ₃ :=
        hComboTop u'_neg hu'_neg_sl.1 u'_pos hu'_pos_sign α₀ β₀ (le_of_lt hα₀_pos) hβ₀_pos
      have hq₀_g0 : inner ℝ g_dir q₀ = 0 := by
        dsimp only [q₀]; rw [inner_add_right, inner_smul_right, inner_smul_right]
        change α₀ * val_neg + β₀ * val_pos = 0
        dsimp only [α₀, β₀]; field_simp [ne_of_gt hval_diff_pos]; ring
      let d_L : R3 := crossR3 ξ g_dir
      have hd_L_xi : inner ℝ ξ d_L = 0 := hCrossOrth1 ξ g_dir
      have hd_L_g : inner ℝ g_dir d_L = 0 := hCrossOrth2 ξ g_dir
      have hd_L_ne0 : d_L ≠ 0 := by
        let d₀ : R3 := u'_pos - u'_neg
        have hd₀_xi : inner ℝ d₀ ξ = 0 := by
          rw [real_inner_comm, inner_sub_right, hu'_pos_sl.2, hu'_neg_sl.2, sub_self]
        have hd₀_g : inner ℝ d₀ g_dir = val_pos - val_neg := by rw [real_inner_comm, inner_sub_right]
        have hq₀_xi' : inner ℝ q₀ ξ = 1 := by rw [real_inner_comm]; exact hq₀_sl.2
        have hq₀_g' : inner ℝ q₀ g_dir = 0 := by rw [real_inner_comm]; exact hq₀_g0
        have hbc := hBinetCauchy q₀ d₀ ξ g_dir
        rw [hq₀_xi', hd₀_g, hq₀_g', hd₀_xi] at hbc
        intro h0; change inner ℝ (crossR3 q₀ d₀) d_L = 1 * (val_pos - val_neg) - 0 * 0 at hbc
        rw [h0, inner_zero_right] at hbc; linarith
      have hd_L_norm_pos : 0 < ‖d_L‖ := norm_pos_iff.mpr hd_L_ne0
      have hd_L_inner_pos : 0 < inner ℝ d_L d_L :=
        lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hd_L_ne0))
      have hChordSpan : ∀ z : R3, inner ℝ ξ z = 0 → inner ℝ g_dir z = 0 →
          z = (inner ℝ d_L z / inner ℝ d_L d_L) • d_L := by
        intro z hxz hgz
        have hcross0 : crossR3 d_L z = 0 := by
          dsimp only [d_L]; rw [hBacCab ξ g_dir z, hxz, hgz, zero_smul, zero_smul, sub_zero]
        have hdouble := hBacCab d_L z d_L; rw [hcross0] at hdouble
        have hzero_cross : crossR3 0 d_L = 0 := by
          ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
        rw [hzero_cross, real_inner_comm d_L z] at hdouble
        have heq_smul : (inner ℝ d_L d_L) • z = (inner ℝ d_L z) • d_L := sub_eq_zero.mp hdouble.symm
        calc z = (inner ℝ d_L d_L)⁻¹ • ((inner ℝ d_L d_L) • z) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hd_L_inner_pos), one_smul]
          _ = (inner ℝ d_L d_L)⁻¹ • ((inner ℝ d_L z) • d_L) := by rw [heq_smul]
          _ = (inner ℝ d_L z / inner ℝ d_L d_L) • d_L := by rw [smul_smul, div_eq_inv_mul]
      have hPerturbTop : ∀ w ∈ arrEulerSlice planes v τ₃,
          arrEulerLocalSign planes v w = τ₃ →
          ∃ η : ℝ, 0 < η ∧ w + η • d_L ∈ arrEulerSlice planes v τ₃ ∧
            w - η • d_L ∈ arrEulerSlice planes v τ₃ := by
        intro w ⟨hw_cone, hw_xi⟩ hw_sign
        let actI := (List.finRange planes.length).filter (fun i => decide (v i = 1))
        let steps := actI.map (fun i =>
          |inner ℝ (planes[i.val]'i.isLt).1 w| / (|inner ℝ (planes[i.val]'i.isLt).1 d_L| + 1))
        have hStepsPos : ∀ s ∈ steps, 0 < s := by
          intro s hs; rcases List.mem_map.mp hs with ⟨i, hi_mem, rfl⟩
          rw [List.mem_filter] at hi_mem; have hv1 : v i = 1 := of_decide_eq_true hi_mem.2
          have hw_ne0 : inner ℝ (planes[i.val]'i.isLt).1 w ≠ 0 := by
            intro h0
            have hloc1 : arrEulerLocalSign planes v w i = 1 := by
              dsimp only [arrEulerLocalSign]; simp [hv1, h0]
            rw [hw_sign] at hloc1; exact hτ₃_no1 i hloc1
          exact div_pos (abs_pos.mpr hw_ne0) (by positivity)
        obtain ⟨η, hη_pos, hη_lt⟩ := exists_pos_lt_all steps hStepsPos
        have hStep : ∀ sgn : ℝ, |sgn| = 1 → w + (sgn * η) • d_L ∈ arrEulerSlice planes v τ₃ := by
          intro sgn hsgn
          refine ⟨fun i hvi => ?_, by rw [inner_add_right, inner_smul_right, hw_xi, hd_L_xi, mul_zero, add_zero]⟩
          have hi_mem : i ∈ actI := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hvi⟩
          have hmul : η * (|inner ℝ (planes[i.val]'i.isLt).1 d_L| + 1) < |inner ℝ (planes[i.val]'i.isLt).1 w| :=
            (lt_div_iff₀ (by positivity)).mp (hη_lt _ (List.mem_map_of_mem hi_mem))
          have habs_pert : |(sgn * η) * inner ℝ (planes[i.val]'i.isLt).1 d_L| < |inner ℝ (planes[i.val]'i.isLt).1 w| := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hη_pos]; linarith
          have hw_i := congrFun hw_sign i; dsimp only [arrEulerLocalSign] at hw_i
          simp only [hvi, ↓reduceIte] at hw_i
          rcases hFin3 (τ₃ i) with ht0 | ht1 | ht2
          · rw [ht0] at hw_i
            have hw_neg : inner ℝ (planes[i.val]'i.isLt).1 w < 0 := by
              split_ifs at hw_i with h1 h2; exacts [h1, absurd hw_i (by decide), absurd hw_i (by decide)]
            have habs_w : |inner ℝ (planes[i.val]'i.isLt).1 w| = -inner ℝ (planes[i.val]'i.isLt).1 w := abs_of_neg hw_neg
            have hsum_neg : inner ℝ (planes[i.val]'i.isLt).1 (w + (sgn * η) • d_L) < 0 := by
              rw [inner_add_right, inner_smul_right]; linarith [(abs_lt.mp habs_pert).2]
            exact ⟨fun _ => le_of_lt hsum_neg, fun hne0 => absurd ht0 hne0⟩
          · exact absurd ht1 (hτ₃_no1 i)
          · rw [ht2] at hw_i
            have hw_pos : 0 < inner ℝ (planes[i.val]'i.isLt).1 w := by
              split_ifs at hw_i with h1 h2
              · exact absurd hw_i (by decide)
              · exact absurd hw_i (by decide)
              · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
            have habs_w : |inner ℝ (planes[i.val]'i.isLt).1 w| = inner ℝ (planes[i.val]'i.isLt).1 w := abs_of_pos hw_pos
            have hsum_pos : 0 < inner ℝ (planes[i.val]'i.isLt).1 (w + (sgn * η) • d_L) := by
              rw [inner_add_right, inner_smul_right]; linarith [(abs_lt.mp habs_pert).1]
            exact ⟨fun hne2 => absurd ht2 hne2, fun _ => le_of_lt hsum_pos⟩
        exact ⟨η, hη_pos, by simpa only [one_mul] using hStep 1 (by norm_num),
          by simpa only [neg_one_mul, neg_smul, ← sub_eq_add_neg] using hStep (-1) (by norm_num)⟩
      obtain ⟨u_max_n, _, hu_max_n⟩ := hCompSlice.exists_isMaxOn ⟨q₀, hq₀_sl⟩ continuous_norm.continuousOn
      have hNormMax : ∀ u ∈ arrEulerSlice planes v τ₃, ‖u‖ ≤ ‖u_max_n‖ := isMaxOn_iff.mp hu_max_n
      let S_L : Set ℝ := {t : ℝ | q₀ + t • d_L ∈ arrEulerSlice planes v τ₃}
      have hClosedSL : IsClosed S_L :=
        ((hClosedCone3 v).inter
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const)).preimage
          (continuous_const.add (continuous_id.smul continuous_const))
      let B_L : ℝ := (‖q₀‖ + ‖u_max_n‖) / ‖d_L‖
      have hSubIccL : S_L ⊆ Set.Icc (-B_L) B_L := by
        intro t ht
        have hbd := hNormMax (q₀ + t • d_L) ht
        have htd : |t| * ‖d_L‖ ≤ ‖q₀‖ + ‖u_max_n‖ := by
          calc |t| * ‖d_L‖ = ‖t • d_L‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ = ‖(q₀ + t • d_L) - q₀‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖q₀ + t • d_L‖ + ‖q₀‖ := norm_sub_le _ _
            _ ≤ ‖u_max_n‖ + ‖q₀‖ := by linarith
            _ = ‖q₀‖ + ‖u_max_n‖ := add_comm _ _
        exact abs_le.mp ((le_div_iff₀ hd_L_norm_pos).mpr htd)
      have hCompSL : IsCompact S_L := IsCompact.of_isClosed_subset isCompact_Icc hClosedSL hSubIccL
      have h0_SL : (0 : ℝ) ∈ S_L := by simpa only [S_L, Set.mem_ofPred_eq, zero_smul, add_zero] using hq₀_sl
      obtain ⟨t_lo, ht_lo_mem, ht_lo_min⟩ := hCompSL.exists_isMinOn ⟨0, h0_SL⟩ continuous_id.continuousOn
      obtain ⟨t_hi, ht_hi_mem, ht_hi_max⟩ := hCompSL.exists_isMaxOn ⟨0, h0_SL⟩ continuous_id.continuousOn
      have ht_lo_le : ∀ t ∈ S_L, t_lo ≤ t := isMinOn_iff.mp ht_lo_min
      have ht_hi_ge : ∀ t ∈ S_L, t ≤ t_hi := isMaxOn_iff.mp ht_hi_max
      obtain ⟨η_c, hη_c_pos, hη_c_plus, hη_c_minus⟩ := hPerturbTop q₀ hq₀_sl hq₀_sign
      have ht_lo_neg : t_lo < 0 := by
        have hm : -η_c ∈ S_L := by simpa only [S_L, Set.mem_ofPred_eq, neg_smul, ← sub_eq_add_neg] using hη_c_minus
        linarith [ht_lo_le (-η_c) hm]
      have ht_hi_pos : 0 < t_hi := lt_of_lt_of_le hη_c_pos (ht_hi_ge η_c hη_c_plus)
      let q_lo : R3 := q₀ + t_lo • d_L
      let q_hi : R3 := q₀ + t_hi • d_L
      have hq_lo_g0 : inner ℝ g_dir q_lo = 0 := by
        dsimp only [q_lo]; rw [inner_add_right, inner_smul_right, hq₀_g0, hd_L_g, mul_zero, add_zero]
      have hq_hi_g0 : inner ℝ g_dir q_hi = 0 := by
        dsimp only [q_hi]; rw [inner_add_right, inner_smul_right, hq₀_g0, hd_L_g, mul_zero, add_zero]
      have hIntChordTop : ∀ t : ℝ, t_lo < t → t < t_hi →
          arrEulerLocalSign planes v (q₀ + t • d_L) = τ₃ := by
        intro t ht1 ht2
        rcases lt_trichotomy t 0 with hneg | rfl | hpos
        · let α := t / t_lo; let β := 1 - α
          have hα_pos : 0 < α := div_pos_of_neg_of_neg hneg ht_lo_neg
          have hα_lt1 : α < 1 := (div_lt_one_of_neg ht_lo_neg).mpr ht1
          have hEqVec : q₀ + t • d_L = α • q_lo + β • q₀ := by
            dsimp only [q_lo, α, β]; ext j
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [ne_of_lt ht_lo_neg]; ring
          rw [hEqVec]; exact hComboTop q_lo ht_lo_mem.1 q₀ hq₀_sign α β (le_of_lt hα_pos) (by dsimp [β]; linarith)
        · simpa only [zero_smul, add_zero] using hq₀_sign
        · let α := t / t_hi; let β := 1 - α
          have hα_pos : 0 < α := div_pos hpos ht_hi_pos
          have hα_lt1 : α < 1 := (div_lt_one ht_hi_pos).mpr ht2
          have hEqVec : q₀ + t • d_L = α • q_hi + β • q₀ := by
            dsimp only [q_hi, α, β]; ext j
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [ne_of_gt ht_hi_pos]; ring
          rw [hEqVec]; exact hComboTop q_hi ht_hi_mem.1 q₀ hq₀_sign α β (le_of_lt hα_pos) (by dsimp [β]; linarith)
      let f_lo := arrEulerLocalSign planes v q_lo
      let f_hi := arrEulerLocalSign planes v q_hi
      have hEndFace : ∀ (q_end : R3), q_end ∈ arrEulerSlice planes v τ₃ →
          inner ℝ g_dir q_end = 0 →
          arrEulerLocalSign planes v q_end ≠ τ₃ →
          arrEulerLocalSign planes v q_end ∈ F_v := by
        intro q_end hq_sl hq_g0 hq_ne_top
        let f_end := arrEulerLocalSign planes v q_end
        have hq_ne0 : q_end ≠ 0 := fun h0 => by
          have hx := hq_sl.2; rw [h0, inner_zero_right] at hx; norm_num at hx
        obtain ⟨hf_real, hv_f, hf_τ₃, _, hRkGe1⟩ := hLocalSign q_end hq_sl.1
        have hrk_ge1 : 1 ≤ arrRank planes f_end := hRkGe1 hq_ne0
        have hrk_lt3 : arrRank planes f_end < 3 := hrk3 ▸ hRankStrict f_end hf_real τ₃ hτ₃ ⟨hf_τ₃, hq_ne_top⟩
        have hrk_ne1 : arrRank planes f_end ≠ 1 := fun hr1 => by
          obtain ⟨he_Ev, hq_eq_ray⟩ := hRank1EqRay q_end hq_sl hr1
          rw [hq_eq_ray] at hq_g0; exact hAvoid f_end he_Ev hq_g0
        have hrk2 : arrRank planes f_end = 2 := by omega
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf_real, hrk2, hv_f, hf_τ₃⟩
      have hf_lo_ne_top : f_lo ≠ τ₃ := by
        intro hEq
        obtain ⟨η', _, _, hminus⟩ := hPerturbTop q_lo ht_lo_mem hEq
        have hmem' : t_lo - η' ∈ S_L := by
          have hEqVec : q₀ + (t_lo - η') • d_L = (q₀ + t_lo • d_L) - η' • d_L := by rw [sub_smul, add_sub_assoc]
          dsimp only [S_L]; rw [Set.mem_ofPred_eq, hEqVec]; exact hminus
        linarith [ht_lo_le (t_lo - η') hmem']
      have hf_hi_ne_top : f_hi ≠ τ₃ := by
        intro hEq
        obtain ⟨η', _, hplus, _⟩ := hPerturbTop q_hi ht_hi_mem hEq
        have hmem' : t_hi + η' ∈ S_L := by
          have hEqVec : q₀ + (t_hi + η') • d_L = (q₀ + t_hi • d_L) + η' • d_L := by
            ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          dsimp only [S_L]; rw [Set.mem_ofPred_eq, hEqVec]; exact hplus
        linarith [ht_hi_ge (t_hi + η') hmem']
      have hf_lo_Fv : f_lo ∈ F_v := hEndFace q_lo ht_lo_mem hq_lo_g0 hf_lo_ne_top
      have hf_hi_Fv : f_hi ∈ F_v := hEndFace q_hi ht_hi_mem hq_hi_g0 hf_hi_ne_top
      have hf_lo_ne_hi : f_lo ≠ f_hi := by
        intro hEq
        have hfl_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_lo_Fv
        have hConvFl := hSubSliceConv f_lo hfl_filt.1 hfl_filt.2.2.1 hfl_filt.2.2.2
        have hq_lo_in : q_lo ∈ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧
            arrSignLe (arrEulerLocalSign planes v u) f_lo} := ⟨ht_lo_mem, hLe_refl f_lo⟩
        have hq_hi_in : q_hi ∈ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧
            arrSignLe (arrEulerLocalSign planes v u) f_lo} := ⟨ht_hi_mem, hEq ▸ hLe_refl f_hi⟩
        have hdenom : 0 < t_hi - t_lo := by linarith
        let a := t_hi / (t_hi - t_lo); let b := -t_lo / (t_hi - t_lo)
        have ha_nn : 0 ≤ a := div_nonneg (le_of_lt ht_hi_pos) (le_of_lt hdenom)
        have hb_nn : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hdenom)
        have hab_1 : a + b = 1 := by
          dsimp only [a, b]; rw [← add_div, show t_hi + -t_lo = t_hi - t_lo by ring, div_self (ne_of_gt hdenom)]
        have hq₀_comb : a • q_lo + b • q_hi = q₀ := by
          dsimp only [q_lo, q_hi, a, b]; ext j
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hdenom]; ring
        have hq₀_in : a • q_lo + b • q_hi ∈ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧
            arrSignLe (arrEulerLocalSign planes v u) f_lo} := hConvFl hq_lo_in hq_hi_in ha_nn hb_nn hab_1
        rw [hq₀_comb] at hq₀_in
        have hle_top_fl : arrSignLe τ₃ f_lo := hq₀_sign ▸ hq₀_in.2
        by_cases hteq : τ₃ = f_lo
        · rw [hteq, hfl_filt.2.1] at hrk3; norm_num at hrk3
        · have hlt := hRankStrict τ₃ hτ₃ f_lo hfl_filt.1 ⟨hle_top_fl, hteq⟩; omega
      have hFaceEdges2 : ∀ f ∈ F_v, (E_v.filter (fun e => arrSignLe e f)).card = 2 := by
        intro f hf
        have hf_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf
        have hSetEq : E_v.filter (fun e => arrSignLe e f) =
            @Finset.filter _ (fun e : ArrSign planes.length =>
              arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e f)
              (Classical.decPred _) (arrRealizable planes R_box) := by
          ext e; rw [Finset.mem_filter]; constructor
          · rintro ⟨he_Ev, he_f⟩
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_Ev
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, he'.2.2.1, he_f⟩
          · intro he
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
            exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨he'.1, he'.2.1, he'.2.2.1, hLe_trans e f τ₃ he'.2.2.2 hf_filt.2.2.2⟩, he'.2.2.2⟩
        rw [hSetEq]; exact hD02 v hv_real f hf_filt.1 hv_rk0 hf_filt.2.1 hf_filt.2.2.1
      have hCrossSetEq :
          F_v.filter (fun f =>
            (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e))).card = 1) =
            {f_lo, f_hi} := by
        have hEndInCross : ∀ (q_end : R3), q_end ∈ arrEulerSlice planes v τ₃ →
            inner ℝ g_dir q_end = 0 →
            arrEulerLocalSign planes v q_end ∈ F_v →
            arrEulerLocalSign planes v q_end ∈ F_v.filter (fun f =>
              (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e))).card = 1) := by
          intro q_end hq_sl hq_g0 hf_Fv
          let f := arrEulerLocalSign planes v q_end
          have hf_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_Fv
          obtain ⟨e₁, e₂, _, he12_pair⟩ := Finset.card_eq_two.mp (hFaceEdges2 f hf_Fv)
          have he₁_Ev : e₁ ∈ E_v := (Finset.mem_filter.mp (he12_pair ▸ Finset.mem_insert_self e₁ {e₂})).1
          have he₂_Ev : e₂ ∈ E_v :=
            (Finset.mem_filter.mp (he12_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))).1
          have hImgEq : w_ray '' {e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e f} = {w_ray e₁, w_ray e₂} := by
            have hDomEq : {e : ArrSign planes.length | e ∈ E_v ∧ arrSignLe e f} = ({e₁, e₂} : Set _) := by
              ext e; change e ∈ E_v ∧ arrSignLe e f ↔ e ∈ ({e₁, e₂} : Set _)
              have hiff : (e ∈ E_v ∧ arrSignLe e f) ↔ e ∈ E_v.filter (fun z => arrSignLe z f) :=
                ⟨fun h => Finset.mem_filter.mpr h, fun h => Finset.mem_filter.mp h⟩
              rw [hiff, he12_pair]; simp
            rw [hDomEq, Set.image_pair]
          have hq_seg : q_end ∈ segment ℝ (w_ray e₁) (w_ray e₂) := by
            rw [← convexHull_pair, ← hImgEq, ← hSubFaceHull f hf_filt.1 hf_filt.2.2.1 hf_filt.2.2.2]
            exact ⟨hq_sl, hLe_refl f⟩
          rw [segment_eq_image] at hq_seg
          rcases hq_seg with ⟨θ_s, ⟨hθ0, hθ1⟩, hq_eq⟩
          have hsum0 : (1 - θ_s) * inner ℝ g_dir (w_ray e₁) + θ_s * inner ℝ g_dir (w_ray e₂) = 0 := by
            rw [← hq_g0, ← hq_eq, inner_add_right, inner_smul_right, inner_smul_right]
          have hs1_ne0 : inner ℝ g_dir (w_ray e₁) ≠ 0 := hAvoid e₁ he₁_Ev
          have hs2_ne0 : inner ℝ g_dir (w_ray e₂) ≠ 0 := hAvoid e₂ he₂_Ev
          have hFiltRew : E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) =
              ({e₁, e₂} : Finset _).filter (fun e => 0 < inner ℝ g_dir (w_ray e)) := by
            rw [← he12_pair]; ext e; simp only [Finset.mem_filter]; tauto
          refine Finset.mem_filter.mpr ⟨hf_Fv, ?_⟩
          rw [hFiltRew]
          have h1θ : 0 ≤ 1 - θ_s := by linarith
          rcases lt_or_gt_of_ne hs1_ne0 with hs1_neg | hs1_pos <;>
            rcases lt_or_gt_of_ne hs2_ne0 with hs2_neg | hs2_pos
          · exfalso
            rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
            · linarith
            · nlinarith
          · have hSet1 : ({e₁, e₂} : Finset _).filter (fun e => 0 < inner ℝ g_dir (w_ray e)) = {e₂} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hpos⟩
                · exfalso; linarith
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hs2_pos⟩
            rw [hSet1, Finset.card_singleton]
          · have hSet1 : ({e₁, e₂} : Finset _).filter (fun e => 0 < inner ℝ g_dir (w_ray e)) = {e₁} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hpos⟩
                · rfl
                · exfalso; linarith
              · rintro rfl; exact ⟨Or.inl rfl, hs1_pos⟩
            rw [hSet1, Finset.card_singleton]
          · exfalso
            rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
            · linarith
            · nlinarith
        ext f; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hmem
          obtain ⟨hf_Fv, hcard1⟩ := Finset.mem_filter.mp hmem
          have hf_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_Fv
          obtain ⟨e_p, he_p_singleton⟩ := Finset.card_eq_one.mp hcard1
          have he_p_mem : e_p ∈ E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) :=
            he_p_singleton ▸ Finset.mem_singleton_self e_p
          obtain ⟨he_p_Ev, he_p_f, he_p_pos⟩ := Finset.mem_filter.mp he_p_mem
          have he_p_in_Ef : e_p ∈ E_v.filter (fun e => arrSignLe e f) := Finset.mem_filter.mpr ⟨he_p_Ev, he_p_f⟩
          have hEraseCard : ((E_v.filter (fun e => arrSignLe e f)).erase e_p).card = 1 := by
            rw [Finset.card_erase_of_mem he_p_in_Ef, hFaceEdges2 f hf_Fv]
          obtain ⟨e_n, he_n_singleton⟩ := Finset.card_eq_one.mp hEraseCard
          have he_n_mem : e_n ∈ (E_v.filter (fun e => arrSignLe e f)).erase e_p :=
            he_n_singleton ▸ Finset.mem_singleton_self e_n
          obtain ⟨he_n_ne_p, he_n_in_Ef⟩ := Finset.mem_erase.mp he_n_mem
          obtain ⟨he_n_Ev, he_n_f⟩ := Finset.mem_filter.mp he_n_in_Ef
          have he_n_not_pos : ¬ (0 < inner ℝ g_dir (w_ray e_n)) := fun hpos => by
            have hm : e_n ∈ E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) :=
              Finset.mem_filter.mpr ⟨he_n_Ev, he_n_f, hpos⟩
            rw [he_p_singleton, Finset.mem_singleton] at hm; exact he_n_ne_p hm
          have he_n_neg : inner ℝ g_dir (w_ray e_n) < 0 :=
            lt_of_le_of_ne (not_lt.mp he_n_not_pos) (hAvoid e_n he_n_Ev)
          let vp := inner ℝ g_dir (w_ray e_p); let vn := inner ℝ g_dir (w_ray e_n)
          have hvp_vn : 0 < vp - vn := by dsimp [vp, vn]; linarith
          let α_f := -vn / (vp - vn); let β_f := vp / (vp - vn)
          let q_f : R3 := α_f • w_ray e_p + β_f • w_ray e_n
          have hw_p_in : w_ray e_p ∈ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧
              arrSignLe (arrEulerLocalSign planes v u) f} := by
            obtain ⟨hsl, hsg, _⟩ := hEdgeRay e_p he_p_Ev; exact ⟨hsl, hsg.symm ▸ he_p_f⟩
          have hw_n_in : w_ray e_n ∈ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧
              arrSignLe (arrEulerLocalSign planes v u) f} := by
            obtain ⟨hsl, hsg, _⟩ := hEdgeRay e_n he_n_Ev; exact ⟨hsl, hsg.symm ▸ he_n_f⟩
          have hαf_nn : 0 ≤ α_f := div_nonneg (by dsimp only [vn]; linarith) (le_of_lt hvp_vn)
          have hβf_nn : 0 ≤ β_f := div_nonneg (le_of_lt he_p_pos) (le_of_lt hvp_vn)
          have hαβf_1 : α_f + β_f = 1 := by
            dsimp only [α_f, β_f]; rw [← add_div, show -vn + vp = vp - vn by ring, div_self (ne_of_gt hvp_vn)]
          have hq_f_in : q_f ∈ {u : R3 | u ∈ arrEulerSlice planes v τ₃ ∧
              arrSignLe (arrEulerLocalSign planes v u) f} :=
            (hSubSliceConv f hf_filt.1 hf_filt.2.2.1 hf_filt.2.2.2) hw_p_in hw_n_in hαf_nn hβf_nn hαβf_1
          have hq_f_g0 : inner ℝ g_dir q_f = 0 := by
            dsimp only [q_f]; rw [inner_add_right, inner_smul_right, inner_smul_right]
            change α_f * vp + β_f * vn = 0; dsimp only [α_f, β_f]; field_simp [ne_of_gt hvp_vn]; ring
          let σ_f := arrEulerLocalSign planes v q_f
          have hq_f_ne0 : q_f ≠ 0 := fun h0 => by
            have hx := hq_f_in.1.2; rw [h0, inner_zero_right] at hx; norm_num at hx
          obtain ⟨hσf_real, _, _, _, hσf_ge1⟩ := hLocalSign q_f hq_f_in.1.1
          have hσf_rk_ge1 : 1 ≤ arrRank planes σ_f := hσf_ge1 hq_f_ne0
          have hσf_rk_ne1 : arrRank planes σ_f ≠ 1 := fun hr1 => by
            obtain ⟨he_Ev', hq_eq⟩ := hRank1EqRay q_f hq_f_in.1 hr1
            rw [hq_eq] at hq_f_g0; exact hAvoid σ_f he_Ev' hq_f_g0
          have hσf_eq_f : σ_f = f := by
            by_contra hne
            have hlt := hRankStrict σ_f hσf_real f hf_filt.1 ⟨hq_f_in.2, hne⟩; omega
          have hdiff_xi : inner ℝ ξ (q_f - q₀) = 0 := by rw [inner_sub_right, hq_f_in.1.2, hq₀_sl.2, sub_self]
          have hdiff_g : inner ℝ g_dir (q_f - q₀) = 0 := by rw [inner_sub_right, hq_f_g0, hq₀_g0, sub_self]
          let t_f := inner ℝ d_L (q_f - q₀) / inner ℝ d_L d_L
          have hqf_line : q_f = q₀ + t_f • d_L := by
            have hsp := hChordSpan (q_f - q₀) hdiff_xi hdiff_g
            change q_f - q₀ = t_f • d_L at hsp
            calc q_f = q₀ + (q_f - q₀) := (add_sub_cancel q₀ q_f).symm
              _ = q₀ + t_f • d_L := by rw [hsp]
          have htf_SL : t_f ∈ S_L := by dsimp only [S_L]; rw [Set.mem_ofPred_eq, ← hqf_line]; exact hq_f_in.1
          rcases eq_or_lt_of_le (ht_lo_le t_f htf_SL) with rfl | hgt_lo
          · left; change f = arrEulerLocalSign planes v q_lo; rw [← hσf_eq_f]; dsimp only [σ_f, q_lo]; rw [hqf_line]
          · rcases eq_or_lt_of_le (ht_hi_ge t_f htf_SL) with rfl | hlt_hi
            · right; change f = arrEulerLocalSign planes v q_hi; rw [← hσf_eq_f]; dsimp only [σ_f, q_hi]; rw [hqf_line]
            · exfalso
              have htop := hIntChordTop t_f hgt_lo hlt_hi
              rw [← hqf_line] at htop; change σ_f = τ₃ at htop
              rw [hσf_eq_f] at htop; rw [htop, hrk3] at hf_filt
              exact absurd hf_filt.2.1 (by decide)
        · rintro (rfl | rfl)
          · exact hEndInCross q_lo ht_lo_mem hq_lo_g0 hf_lo_Fv
          · exact hEndInCross q_hi ht_hi_mem hq_hi_g0 hf_hi_Fv
      rw [hCrossSetEq, Finset.card_pair hf_lo_ne_hi]
    have hDoubleCountSplit : ∀ (F_sub E_sub : Finset (ArrSign planes.length))
        (P : ArrSign planes.length → Prop),
        (∀ f ∈ F_sub, (E_sub.filter (fun e => arrSignLe e f)).card = 2) →
        ∑ f ∈ F_sub, (E_sub.filter (fun e => arrSignLe e f ∧ P e)).card =
          2 * (F_sub.filter (fun f => ∀ e ∈ E_sub, arrSignLe e f → P e)).card +
          (F_sub.filter (fun f =>
            (E_sub.filter (fun e => arrSignLe e f ∧ P e)).card = 1)).card := by
      intro F_sub E_sub P hCard2
      have hSubCard : ∀ f ∈ F_sub,
          (E_sub.filter (fun e => arrSignLe e f ∧ P e)).card ≤ 2 ∧
          ((E_sub.filter (fun e => arrSignLe e f ∧ P e)).card = 2 ↔
            ∀ e ∈ E_sub, arrSignLe e f → P e) := by
        intro f hf
        have hsub : E_sub.filter (fun e => arrSignLe e f ∧ P e) ⊆
            E_sub.filter (fun e => arrSignLe e f) :=
          fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
        refine ⟨hCard2 f hf ▸ Finset.card_le_card hsub, ?_⟩
        constructor
        · intro h2 e he_in he_f
          have hEqSet := Finset.eq_of_subset_of_card_le hsub (by rw [hCard2 f hf, h2])
          have hm : e ∈ E_sub.filter (fun e => arrSignLe e f ∧ P e) :=
            hEqSet ▸ Finset.mem_filter.mpr ⟨he_in, he_f⟩
          exact (Finset.mem_filter.mp hm).2.2
        · intro hAll
          have hEqSet : E_sub.filter (fun e => arrSignLe e f ∧ P e) = E_sub.filter (fun e => arrSignLe e f) := by
            ext e; simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hAll e h.1 h.2⟩⟩
          rw [hEqSet, hCard2 f hf]
      have hTerm : ∀ f ∈ F_sub,
          (E_sub.filter (fun e => arrSignLe e f ∧ P e)).card =
            (if ∀ e ∈ E_sub, arrSignLe e f → P e then 2 else 0) +
            (if (E_sub.filter (fun e => arrSignLe e f ∧ P e)).card = 1 then 1 else 0) := by
        intro f hf; obtain ⟨hle2, hiff2⟩ := hSubCard f hf
        set k := (E_sub.filter (fun e => arrSignLe e f ∧ P e)).card
        have hiff2' : (∀ e ∈ E_sub, arrSignLe e f → P e) ↔ k = 2 := hiff2.symm
        simp only [hiff2']; interval_cases k <;> rfl
      rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib]
      have hTwoSum : ∑ f ∈ F_sub, (if ∀ e ∈ E_sub, arrSignLe e f → P e then 2 else 0) =
          2 * (F_sub.filter (fun f => ∀ e ∈ E_sub, arrSignLe e f → P e)).card := by
        have h2 : ∀ f : ArrSign planes.length,
            (if ∀ e ∈ E_sub, arrSignLe e f → P e then 2 else 0) =
              2 * (if ∀ e ∈ E_sub, arrSignLe e f → P e then 1 else 0) := by intro f; split_ifs <;> rfl
        simp_rw [h2, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
      rw [hTwoSum, Finset.sum_boole, Nat.cast_id]
    refine ⟨?_, ?_⟩
    · obtain ⟨f₀, hf₀_real, hf₀_lt, hf₀_rk⟩ := hDownStep τ₃ hτ₃ (by omega)
      have hf₀_rk2 : arrRank planes f₀ = 2 := by omega
      obtain ⟨e₀, he₀_real, he₀_lt, he₀_rk⟩ := hDownStep f₀ hf₀_real (by omega)
      have he₀_rk1 : arrRank planes e₀ = 1 := by omega
      have he₀_le_τ₃ : arrSignLe e₀ τ₃ := hLe_trans e₀ f₀ τ₃ he₀_lt.1 hf₀_lt.1
      have hSubVerts : arrVerts0 planes R_box e₀ ⊆ V₀ := by
        intro u hu
        have hu' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hu'.1, hu'.2.1, hLe_trans u e₀ τ₃ hu'.2.2 he₀_le_τ₃⟩
      have hV₀_ge2 : 2 ≤ V₀.card := by
        calc 2 = (arrVerts0 planes R_box e₀).card := (hD01 e₀ he₀_real he₀_rk1).symm
          _ ≤ V₀.card := Finset.card_le_card hSubVerts
      have hV₀_ne : V₀.Nonempty := Finset.card_pos.mp (by omega)
      have hBaryInj : ∀ a ∈ V₀, ∀ b ∈ V₀, arrBary planes R_box a = arrBary planes R_box b → a = b := by
        intro a ha b hb hEq
        have ha_r := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha).1
        have hb_r := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hb).1
        rw [← (hBaryRel a ha_r).2, hEq, (hBaryRel b hb_r).2]
      let diffFnV : ArrSign planes.length × ArrSign planes.length → R3 :=
        fun p => arrBary planes R_box p.1 - arrBary planes R_box p.2
      let pairSet := (V₀ ×ˢ V₀).filter (fun p => p.1 ≠ p.2)
      let diffSet := pairSet.image diffFnV
      have hds_ne0 : ∀ d ∈ diffSet, d ≠ 0 := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨p, hp_m, rfl⟩
        have hp_f := Finset.mem_filter.mp hp_m; have hp_p := Finset.mem_product.mp hp_f.1
        exact sub_ne_zero.mpr fun hEq => hp_f.2 (hBaryInj p.1 hp_p.1 p.2 hp_p.2 hEq)
      obtain ⟨e_dir, he_dir⟩ := exists_nonzero_inner_finset diffSet hds_ne0
      let h : ArrSign planes.length → ℝ := fun ν => inner ℝ e_dir (arrBary planes R_box ν)
      have hh_inj : ∀ a ∈ V₀, ∀ b ∈ V₀, h a = h b → a = b := by
        intro a ha b hb hEq; by_contra hab
        have hp_m : (a, b) ∈ pairSet := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
        have hne := he_dir _ (Finset.mem_image_of_mem diffFnV hp_m)
        dsimp only [diffFnV] at hne; rw [real_inner_comm, inner_sub_right] at hne
        exact hne (sub_eq_zero.mpr hEq)
      obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := Finset.exists_min_image V₀ h hV₀_ne
      obtain ⟨v_max, hv_max_mem, hv_max_ge⟩ := Finset.exists_max_image V₀ h hV₀_ne
      have hv_min_ne_max : v_min ≠ v_max := by
        intro hEq
        have hErasePos : 0 < (V₀.erase v_min).card := by rw [Finset.card_erase_of_mem hv_min_mem]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hErasePos
        obtain ⟨hz_ne, hz_V₀⟩ := Finset.mem_erase.mp hz
        have h1 := hv_min_le z hz_V₀; have h2 := hv_max_ge z hz_V₀; rw [← hEq] at h2
        exact hz_ne (hh_inj z hz_V₀ v_min hv_min_mem (le_antisymm h2 h1))
      let isMinVert : ArrSign planes.length → ArrSign planes.length → Prop :=
        fun σ v => v ∈ arrVerts0 planes R_box σ ∧ ∀ z ∈ arrVerts0 planes R_box σ, h v ≤ h z
      have hPartitionMin : ∀ S : Finset (ArrSign planes.length),
          (∀ σ ∈ S, σ ∈ arrRealizable planes R_box ∧ arrSignLe σ τ₃) →
          S.card = ∑ v ∈ V₀, (S.filter (fun σ => isMinVert σ v)).card := by
        intro S hS_sub
        have hUniqueMin : ∀ σ ∈ S, (V₀.filter (fun v => isMinVert σ v)).card = 1 := by
          intro σ hσ; obtain ⟨hσ_real, hσ_le⟩ := hS_sub σ hσ
          obtain ⟨v₀, hv₀_in, hv₀_min⟩ :=
            Finset.exists_min_image (arrVerts0 planes R_box σ) h (hVerts0Nonempty σ hσ_real)
          have hv₀_f := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv₀_in
          have hv₀_V₀ : v₀ ∈ V₀ :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hv₀_f.1, hv₀_f.2.1, hLe_trans v₀ σ τ₃ hv₀_f.2.2 hσ_le⟩
          have hEqSing : V₀.filter (fun v => isMinVert σ v) = {v₀} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hv_V₀, hv_in, hv_le⟩
              exact hh_inj v hv_V₀ v₀ hv₀_V₀ (le_antisymm (hv_le v₀ hv₀_in) (hv₀_min v hv_in))
            · rintro rfl; exact ⟨hv₀_V₀, hv₀_in, hv₀_min⟩
          rw [hEqSing, Finset.card_singleton]
        calc S.card = ∑ σ ∈ S, 1 := by simp
          _ = ∑ σ ∈ S, (V₀.filter (fun v => isMinVert σ v)).card :=
              Finset.sum_congr rfl fun σ hσ => (hUniqueMin σ hσ).symm
          _ = ∑ σ ∈ S, ∑ v ∈ V₀, (if isMinVert σ v then 1 else 0) := by
              refine Finset.sum_congr rfl fun σ _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
          _ = ∑ v ∈ V₀, ∑ σ ∈ S, (if isMinVert σ v then 1 else 0) := Finset.sum_comm
          _ = ∑ v ∈ V₀, (S.filter (fun σ => isMinVert σ v)).card := by
              refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
      have hE₁_sum : E₁.card = ∑ v ∈ V₀, (E₁.filter (fun e => isMinVert e v)).card :=
        hPartitionMin E₁ fun e he => ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).1,
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).2.2⟩
      have hF₂_sum : F₂.card = ∑ v ∈ V₀, (F₂.filter (fun f => isMinVert f v)).card :=
        hPartitionMin F₂ fun f hf => ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).1,
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2.2⟩
      have hVertexContrib : ∀ v ∈ V₀,
          let upE := E₁.filter (fun e => isMinVert e v)
          let upF := F₂.filter (fun f => isMinVert f v)
          ((v = v_min ∨ v = v_max) → (1 : ℤ) - (upE.card : ℤ) + (upF.card : ℤ) = 1) ∧
          ((v ≠ v_min ∧ v ≠ v_max) → (1 : ℤ) - (upE.card : ℤ) + (upF.card : ℤ) = 0) := by
        intro v hv
        obtain ⟨hConeInc, hXiPos, _, _, _, _, hEdgeRay, _, hSubFaceHull⟩ := hSliceSpec τ₃ hτ₃ v hv
        let p_v := arrBary planes R_box v; let ξ := arrEulerSuppVec planes v τ₃
        let w_ray := arrEulerEdgeRayPt planes R_box v τ₃
        let E_v := @Finset.filter _
          (fun e : ArrSign planes.length => arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)
        let F_v := @Finset.filter _
          (fun f : ArrSign planes.length => arrRank planes f = 2 ∧ arrSignLe v f ∧ arrSignLe f τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)
        have hv_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv
        have hEv_ray : ∀ e ∈ E_v, inner ℝ e_dir (w_ray e) ≠ 0 ∧
            (isMinVert e v ↔ 0 < inner ℝ e_dir (w_ray e)) := by
          intro e he
          have he_f := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
          obtain ⟨_, _, w, hw_e, hw_ne, hpair, c, hc_pos, hRayEq⟩ := hEdgeRay e he
          have hw_f := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw_e
          have hw_V₀ : w ∈ V₀ :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hw_f.1, hw_f.2.1, hLe_trans w e τ₃ hw_f.2.2 he_f.2.2.2⟩
          have hhw_ne : h w ≠ h v := fun hEq => hw_ne (hh_inj w hw_V₀ v hv hEq)
          have hInEq : inner ℝ e_dir (w_ray e) = c * (h w - h v) := by
            dsimp only [w_ray, h, p_v]; rw [hRayEq, inner_smul_right, inner_sub_right]
          refine ⟨by rw [hInEq]; exact mul_ne_zero (ne_of_gt hc_pos) (sub_ne_zero.mpr hhw_ne), ?_⟩
          rw [hInEq]; constructor
          · intro hmin
            have hv_lt_w : h v < h w := lt_of_le_of_ne (hmin.2 w hw_e) hhw_ne.symm
            nlinarith
          · intro hpos
            have hv_lt_w : h v < h w := by nlinarith
            refine ⟨by rw [hpair]; exact Finset.mem_insert_self v {w}, fun z hz => ?_⟩
            rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exacts [le_rfl, le_of_lt hv_lt_w]
        have hUpE_eq : E₁.filter (fun e => isMinVert e v) =
            E_v.filter (fun e => 0 < inner ℝ e_dir (w_ray e)) := by
          ext e; simp only [Finset.mem_filter]; constructor
          · rintro ⟨he_E₁, hmin⟩
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_E₁
            have hv_le_e := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmin.1).2.2
            have he_Ev : e ∈ E_v :=
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, hv_le_e, he'.2.2⟩
            exact ⟨he_Ev, (hEv_ray e he_Ev).2.mp hmin⟩
          · rintro ⟨he_Ev, hpos⟩
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_Ev
            exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, he'.2.2.2⟩,
              (hEv_ray e he_Ev).2.mpr hpos⟩
        have hUpF_eq : F₂.filter (fun f => isMinVert f v) =
            F_v.filter (fun f => ∀ e ∈ E_v, arrSignLe e f → 0 < inner ℝ e_dir (w_ray e)) := by
          ext f; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hf_F₂, hmin⟩
            have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_F₂
            have hv_le_f := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmin.1).2.2
            refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf'.1, hf'.2.1, hv_le_f, hf'.2.2⟩,
              fun e he_Ev he_f => (hEv_ray e he_Ev).2.mp ⟨?_, fun z hz => hmin.2 z ?_⟩⟩
            · have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_Ev
              exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hv_filt.1, hv_filt.2.1, he'.2.2.1⟩
            · have hz' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz
              exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hz'.1, hz'.2.1, hLe_trans z e f hz'.2.2 he_f⟩
          · rintro ⟨hf_Fv, hAllPos⟩
            have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_Fv
            refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf'.1, hf'.2.1, hf'.2.2.2⟩,
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hv_filt.1, hv_filt.2.1, hf'.2.2.1⟩,
              fun z hz => ?_⟩
            by_cases hzv : z = v
            · rw [hzv]
            · have hz' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz
              have hz_V₀ : z ∈ V₀ :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                  ⟨hz'.1, hz'.2.1, hLe_trans z f τ₃ hz'.2.2 hf'.2.2.2⟩
              let p_z := arrBary planes R_box z
              have hp_z_rel : p_z ∈ arrRelInt planes R_box z := hBaryRel z hz'.1
              have hp_z_cl_z : p_z ∈ arrClosedFace planes R_box z := by
                rw [hClosedChar z hz'.1 _ hp_z_rel.1, hp_z_rel.2]; exact hLe_refl z
              have hp_z_cl_f : p_z ∈ arrClosedFace planes R_box f :=
                ((hSubIff z hz'.1 f hf'.1).mpr hz'.2.2) hp_z_cl_z
              have hp_z_cl_τ₃ : p_z ∈ arrClosedFace planes R_box τ₃ :=
                ((hSubIff f hf'.1 τ₃ hτ₃).mpr hf'.2.2.2) hp_z_cl_f
              have hDiffCone : p_z - p_v ∈ arrEulerLocalCone planes v τ₃ := hConeInc p_z hp_z_cl_τ₃
              have hd_z_pos : 0 < inner ℝ ξ (p_z - p_v) :=
                hXiPos _ hDiffCone (sub_ne_zero.mpr fun hEq => hzv (hBaryInj z hz_V₀ v hv hEq))
              let u_z : R3 := (inner ℝ ξ (p_z - p_v))⁻¹ • (p_z - p_v)
              have hu_z_sl : u_z ∈ arrEulerSlice planes v τ₃ := by
                refine ⟨fun i hvi => ?_, ?_⟩
                · obtain ⟨hc1, hc2⟩ := hDiffCone i hvi
                  have hinv0 : 0 ≤ (inner ℝ ξ (p_z - p_v))⁻¹ := le_of_lt (inv_pos.mpr hd_z_pos)
                  exact ⟨fun ht2 => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hinv0 (hc1 ht2),
                         fun ht0 => by rw [inner_smul_right]; exact mul_nonneg hinv0 (hc2 ht0)⟩
                · dsimp only [u_z]; rw [inner_smul_right]; exact inv_mul_cancel₀ (ne_of_gt hd_z_pos)
              have hu_z_sign_f : arrSignLe (arrEulerLocalSign planes v u_z) f := by
                have hv_in_f : v ∈ arrVerts0 planes R_box f :=
                  (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hv_filt.1, hv_filt.2.1, hf'.2.2.1⟩
                obtain ⟨hConeF, _, _, _, hLocSignF, _⟩ := hSliceSpec f hf'.1 v hv_in_f
                have hDiffConeF : p_z - p_v ∈ arrEulerLocalCone planes v f := hConeF p_z hp_z_cl_f
                have hu_z_coneF : u_z ∈ arrEulerLocalCone planes v f := by
                  intro i hvi; obtain ⟨hc1, hc2⟩ := hDiffConeF i hvi
                  have hinv0 : 0 ≤ (inner ℝ ξ (p_z - p_v))⁻¹ := le_of_lt (inv_pos.mpr hd_z_pos)
                  exact ⟨fun ht2 => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hinv0 (hc1 ht2),
                         fun ht0 => by rw [inner_smul_right]; exact mul_nonneg hinv0 (hc2 ht0)⟩
                exact (hLocSignF u_z hu_z_coneF).2.2.1
              have hu_z_hull : u_z ∈ convexHull ℝ (w_ray '' {e | e ∈ E_v ∧ arrSignLe e f}) := by
                rw [← hSubFaceHull f hf'.1 hf'.2.2.1 hf'.2.2.2]; exact ⟨hu_z_sl, hu_z_sign_f⟩
              have hConvNonneg : Convex ℝ {u : R3 | 0 ≤ inner ℝ e_dir u} := by
                intro x₁ hx₁ x₂ hx₂ a b ha hb _
                change 0 ≤ inner ℝ e_dir (a • x₁ + b • x₂)
                rw [inner_add_right, inner_smul_right, inner_smul_right]
                exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
              have hSub : (w_ray '' {e | e ∈ E_v ∧ arrSignLe e f}) ⊆ {u : R3 | 0 ≤ inner ℝ e_dir u} := by
                rintro _ ⟨e, ⟨he_Ev, he_f⟩, rfl⟩; exact le_of_lt (hAllPos e he_Ev he_f)
              have hge0 : 0 ≤ inner ℝ e_dir u_z := (convexHull_min hSub hConvNonneg) hu_z_hull
              change 0 ≤ inner ℝ e_dir ((inner ℝ ξ (p_z - p_v))⁻¹ • (p_z - p_v)) at hge0
              rw [inner_smul_right] at hge0
              have hinv_pos : 0 < (inner ℝ ξ (p_z - p_v))⁻¹ := inv_pos.mpr hd_z_pos
              have hsub_ge0 : 0 ≤ inner ℝ e_dir (p_z - p_v) := by nlinarith
              rw [inner_sub_right] at hsub_ge0; dsimp only [h, p_z, p_v] at hsub_ge0 ⊢; linarith
        have hFaceEdges2 : ∀ f ∈ F_v, (E_v.filter (fun e => arrSignLe e f)).card = 2 := by
          intro f hf
          have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf
          have hSetEq : E_v.filter (fun e => arrSignLe e f) =
              @Finset.filter _ (fun e : ArrSign planes.length =>
                arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e f)
                (Classical.decPred _) (arrRealizable planes R_box) := by
            ext e; rw [Finset.mem_filter]; constructor
            · rintro ⟨he_Ev, he_f⟩
              have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_Ev
              exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, he'.2.2.1, he_f⟩
            · intro he
              have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
              exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨he'.1, he'.2.1, he'.2.2.1, hLe_trans e f τ₃ he'.2.2.2 hf'.2.2.2⟩, he'.2.2.2⟩
          rw [hSetEq]; exact hD02 v hv_filt.1 f hf'.1 hv_filt.2.1 hf'.2.1 hf'.2.2.1
        have hEdgeFaces2 : ∀ e ∈ E_v, (F_v.filter (fun f => arrSignLe e f)).card = 2 := by
          intro e he
          have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
          have hSetEq : F_v.filter (fun f => arrSignLe e f) =
              @Finset.filter _ (fun f : ArrSign planes.length =>
                arrRank planes f = 2 ∧ arrSignLe e f ∧ arrSignLe f τ₃)
                (Classical.decPred _) (arrRealizable planes R_box) := by
            ext f; rw [Finset.mem_filter]; constructor
            · rintro ⟨hf_Fv, he_f⟩
              have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_Fv
              exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf'.1, hf'.2.1, he_f, hf'.2.2.2⟩
            · intro hf
              have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf
              exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hf'.1, hf'.2.1, hLe_trans v e f he'.2.2.1 hf'.2.2.1, hf'.2.2.2⟩, hf'.2.2.1⟩
          rw [hSetEq]; exact hD13 e he'.1 τ₃ hτ₃ he'.2.1 hrk3 he'.2.2.2
        let upE_ray := E_v.filter (fun e => 0 < inner ℝ e_dir (w_ray e))
        have hBipEq : 2 * upE_ray.card =
            2 * (F_v.filter (fun f => ∀ e ∈ E_v, arrSignLe e f → 0 < inner ℝ e_dir (w_ray e))).card +
            (F_v.filter (fun f =>
              (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ e_dir (w_ray e))).card = 1)).card := by
          calc 2 * upE_ray.card
              = ∑ e ∈ upE_ray, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ e ∈ upE_ray, (F_v.filter (fun f => arrSignLe e f)).card :=
                Finset.sum_congr rfl fun e he => (hEdgeFaces2 e (Finset.mem_filter.mp he).1).symm
            _ = ∑ e ∈ upE_ray, ∑ f ∈ F_v, (if arrSignLe e f then 1 else 0) := by
                refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
            _ = ∑ f ∈ F_v, ∑ e ∈ upE_ray, (if arrSignLe e f then 1 else 0) := Finset.sum_comm
            _ = ∑ f ∈ F_v, (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ e_dir (w_ray e))).card := by
                refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e; simp only [upE_ray, Finset.mem_filter]; tauto
            _ = _ := hDoubleCountSplit F_v E_v (fun e => 0 < inner ℝ e_dir (w_ray e)) hFaceEdges2
        dsimp only; rw [hUpE_eq, hUpF_eq]
        refine ⟨?_, ?_⟩
        · rintro (hv_eq | hv_eq)
          · have hAllUp : ∀ e ∈ E_v, 0 < inner ℝ e_dir (w_ray e) := by
              intro e he
              have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
              exact (hEv_ray e he).2.mp ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hv_filt.1, hv_filt.2.1, he'.2.2.1⟩, fun z hz => by
                  rw [hv_eq]; refine hv_min_le z ?_
                  have hz' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz
                  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                    ⟨hz'.1, hz'.2.1, hLe_trans z e τ₃ hz'.2.2 he'.2.2.2⟩⟩
            have hCrossEmpty : F_v.filter (fun f =>
                (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ e_dir (w_ray e))).card = 1) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro f hf hcard1
              have hEq2 : E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ e_dir (w_ray e)) =
                  E_v.filter (fun e => arrSignLe e f) := by
                ext e; simp only [Finset.mem_filter]
                exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hAllUp e h.1⟩⟩
              rw [hEq2, hFaceEdges2 f hf] at hcard1; omega
            rw [hCrossEmpty, Finset.card_empty] at hBipEq; dsimp only [upE_ray] at hBipEq; omega
          · have hNoneUp : upE_ray = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro e he hpos
              have hmin := (hEv_ray e he).2.mpr hpos
              obtain ⟨_, _, w, hw_e, hw_ne, _⟩ := hEdgeRay e he
              have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
              have hw' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw_e
              have hw_V₀ : w ∈ V₀ :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                  ⟨hw'.1, hw'.2.1, hLe_trans w e τ₃ hw'.2.2 he'.2.2.2⟩
              have h1 : h v_max ≤ h w := hv_eq ▸ hmin.2 w hw_e
              have h2 := hv_max_ge w hw_V₀
              exact hw_ne (hh_inj w hw_V₀ v_max hv_max_mem (le_antisymm h2 h1) |>.trans hv_eq.symm)
            dsimp only [upE_ray] at hNoneUp hBipEq; rw [hNoneUp, Finset.card_empty] at hBipEq ⊢; omega
        · rintro ⟨hne_min, hne_max⟩
          have hProjVert : ∀ z ∈ V₀, z ≠ v →
              ∃ u_z ∈ arrEulerSlice planes v τ₃,
                ∃ c : ℝ, 0 < c ∧ inner ℝ e_dir u_z = c * (h z - h v) := by
            intro z hz hzv
            have hz' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz
            let p_z := arrBary planes R_box z
            have hp_z_rel : p_z ∈ arrRelInt planes R_box z := hBaryRel z hz'.1
            have hp_z_cl : p_z ∈ arrClosedFace planes R_box τ₃ := by
              refine ((hSubIff z hz'.1 τ₃ hτ₃).mpr hz'.2.2) ?_
              rw [hClosedChar z hz'.1 _ hp_z_rel.1, hp_z_rel.2]; exact hLe_refl z
            have hDiffCone : p_z - p_v ∈ arrEulerLocalCone planes v τ₃ := hConeInc p_z hp_z_cl
            have hd_z_pos : 0 < inner ℝ ξ (p_z - p_v) :=
              hXiPos _ hDiffCone (sub_ne_zero.mpr fun hEq => hzv (hBaryInj z hz v hv hEq))
            let u_z := (inner ℝ ξ (p_z - p_v))⁻¹ • (p_z - p_v)
            have hu_z_sl : u_z ∈ arrEulerSlice planes v τ₃ := by
              refine ⟨fun i hvi => ?_, ?_⟩
              · obtain ⟨hc1, hc2⟩ := hDiffCone i hvi
                have hinv0 : 0 ≤ (inner ℝ ξ (p_z - p_v))⁻¹ := le_of_lt (inv_pos.mpr hd_z_pos)
                exact ⟨fun ht2 => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hinv0 (hc1 ht2),
                       fun ht0 => by rw [inner_smul_right]; exact mul_nonneg hinv0 (hc2 ht0)⟩
              · dsimp only [u_z]; rw [inner_smul_right]; exact inv_mul_cancel₀ (ne_of_gt hd_z_pos)
            refine ⟨u_z, hu_z_sl, (inner ℝ ξ (p_z - p_v))⁻¹, inv_pos.mpr hd_z_pos, ?_⟩
            change inner ℝ e_dir ((inner ℝ ξ (p_z - p_v))⁻¹ • (p_z - p_v)) =
              (inner ℝ ξ (p_z - p_v))⁻¹ * (h z - h v)
            rw [inner_smul_right]; congr 1; rw [inner_sub_right]
          obtain ⟨u_neg, hu_neg_sl, c_neg, hc_neg_pos, hu_neg_eq⟩ := hProjVert v_min hv_min_mem hne_min.symm
          obtain ⟨u_pos, hu_pos_sl, c_pos, hc_pos_pos, hu_pos_eq⟩ := hProjVert v_max hv_max_mem hne_max.symm
          have hv_gt_min : h v_min < h v :=
            lt_of_le_of_ne (hv_min_le v hv) (fun hEq => hne_min (hh_inj v_min hv_min_mem v hv hEq).symm)
          have hv_lt_max : h v < h v_max :=
            lt_of_le_of_ne (hv_max_ge v hv) (fun hEq => hne_max (hh_inj v hv v_max hv_max_mem hEq))
          have hCross2 := hCrossFacesTwo v hv e_dir (fun e he => (hEv_ray e he).1)
            ⟨u_neg, hu_neg_sl, by rw [hu_neg_eq]; nlinarith⟩
            ⟨u_pos, hu_pos_sl, by rw [hu_pos_eq]; nlinarith⟩
          rw [hCross2] at hBipEq; dsimp only [upE_ray] at hBipEq; omega
      let contrib : ArrSign planes.length → ℤ := fun v =>
        1 - ((E₁.filter (fun e => isMinVert e v)).card : ℤ) +
          ((F₂.filter (fun f => isMinVert f v)).card : ℤ)
      have hTotalLHS : ∑ v ∈ V₀, contrib v = (V₀.card : ℤ) - (E₁.card : ℤ) + (F₂.card : ℤ) := by
        dsimp only [contrib]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.nsmul_eq_mul, mul_one,
          ← Nat.cast_sum, ← hE₁_sum, ← Nat.cast_sum, ← hF₂_sum]
      have hv_max_erase : v_max ∈ V₀.erase v_min := Finset.mem_erase.mpr ⟨hv_min_ne_max.symm, hv_max_mem⟩
      have hRestZero : ∀ v ∈ (V₀.erase v_min).erase v_max, contrib v = 0 := by
        intro v hv_er
        obtain ⟨hne_max, hv_er1⟩ := Finset.mem_erase.mp hv_er
        obtain ⟨hne_min, hv_V₀⟩ := Finset.mem_erase.mp hv_er1
        exact (hVertexContrib v hv_V₀).2 ⟨hne_min, hne_max⟩
      have hTotalRHS : ∑ v ∈ V₀, contrib v = 2 := by
        rw [← Finset.add_sum_erase V₀ contrib hv_min_mem,
            ← Finset.add_sum_erase (V₀.erase v_min) contrib hv_max_erase,
            Finset.sum_congr rfl hRestZero, Finset.sum_const_zero]
        have hc_min : contrib v_min = 1 := (hVertexContrib v_min hv_min_mem).1 (Or.inl rfl)
        have hc_max : contrib v_max = 1 := (hVertexContrib v_max hv_max_mem).1 (Or.inr rfl)
        rw [hc_min, hc_max]; norm_num
      linarith
    · intro v hv e₁ he₁_E₁ e₂ he₂_E₁ hv_e₁ hv_e₂
      obtain ⟨_, _, _, _, _, _, hEdgeRay, _, _⟩ := hSliceSpec τ₃ hτ₃ v hv
      let ξ := arrEulerSuppVec planes v τ₃
      let w_ray := arrEulerEdgeRayPt planes R_box v τ₃
      let E_v := @Finset.filter _
        (fun e : ArrSign planes.length => arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)
      let F_v := @Finset.filter _
        (fun f : ArrSign planes.length => arrRank planes f = 2 ∧ arrSignLe v f ∧ arrSignLe f τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)
      let stepV : ArrSign planes.length → ArrSign planes.length → Prop :=
        fun a b => a ∈ E₁ ∧ b ∈ E₁ ∧ arrSignLe v a ∧ arrSignLe v b ∧
          ∃ f ∈ F₂, arrSignLe a f ∧ arrSignLe b f
      have hv_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv
      have hStepVSymm : ∀ {a b}, stepV a b → stepV b a :=
        fun ⟨ha, hb, hva, hvb, f, hf, haf, hbf⟩ => ⟨hb, ha, hvb, hva, f, hf, hbf, haf⟩
      have hRtgVSymm : ∀ {a b}, Relation.ReflTransGen stepV a b → Relation.ReflTransGen stepV b a := by
        intro a b hab; induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih => exact Relation.ReflTransGen.head (hStepVSymm hbc) ih
      have hMemEvIff : ∀ e : ArrSign planes.length, e ∈ E_v ↔ e ∈ E₁ ∧ arrSignLe v e := by
        intro e; constructor
        · intro he
          have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
          exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, he'.2.2.2⟩, he'.2.2.1⟩
        · rintro ⟨he_E₁, hve⟩
          have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_E₁
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, hve, he'.2.2⟩
      have he₁_Ev : e₁ ∈ E_v := (hMemEvIff e₁).mpr ⟨he₁_E₁, hv_e₁⟩
      have he₂_Ev : e₂ ∈ E_v := (hMemEvIff e₂).mpr ⟨he₂_E₁, hv_e₂⟩
      have hEv_ne : E_v.Nonempty := ⟨e₁, he₁_Ev⟩
      have hRayInj : ∀ a ∈ E_v, ∀ b ∈ E_v, w_ray a = w_ray b → a = b := by
        intro a ha b hb hEq
        have hsa := (hEdgeRay a ha).2.1; have hsb := (hEdgeRay b hb).2.1
        dsimp only [w_ray] at hEq; rw [← hsa, hEq, hsb]
      let diffFnEv : ArrSign planes.length × ArrSign planes.length → R3 := fun p => w_ray p.1 - w_ray p.2
      let pairEv := (E_v ×ˢ E_v).filter (fun p => p.1 ≠ p.2)
      let diffEv := pairEv.image diffFnEv
      have hdsEv_ne0 : ∀ d ∈ diffEv, d ≠ 0 := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨p, hp_m, rfl⟩
        have hp_f := Finset.mem_filter.mp hp_m; have hp_p := Finset.mem_product.mp hp_f.1
        exact sub_ne_zero.mpr fun hEq => hp_f.2 (hRayInj p.1 hp_p.1 p.2 hp_p.2 hEq)
      obtain ⟨e_dir, he_dir⟩ := exists_nonzero_inner_finset diffEv hdsEv_ne0
      let h_til : ArrSign planes.length → ℝ := fun e => inner ℝ e_dir (w_ray e)
      have hh_til_inj : ∀ a ∈ E_v, ∀ b ∈ E_v, h_til a = h_til b → a = b := by
        intro a ha b hb hEq; by_contra hab
        have hp_m : (a, b) ∈ pairEv := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
        have hne := he_dir _ (Finset.mem_image_of_mem diffFnEv hp_m)
        dsimp only [diffFnEv] at hne; rw [real_inner_comm, inner_sub_right] at hne
        exact hne (sub_eq_zero.mpr hEq)
      have hFaceEdges2 : ∀ f ∈ F_v, (E_v.filter (fun e => arrSignLe e f)).card = 2 := by
        intro f hf
        have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf
        have hSetEq : E_v.filter (fun e => arrSignLe e f) =
            @Finset.filter _ (fun e : ArrSign planes.length =>
              arrRank planes e = 1 ∧ arrSignLe v e ∧ arrSignLe e f)
              (Classical.decPred _) (arrRealizable planes R_box) := by
          ext e; rw [Finset.mem_filter]; constructor
          · rintro ⟨he_Ev, he_f⟩
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he_Ev
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he'.1, he'.2.1, he'.2.2.1, he_f⟩
          · intro he
            have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
            exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨he'.1, he'.2.1, he'.2.2.1, hLe_trans e f τ₃ he'.2.2.2 hf'.2.2.2⟩, he'.2.2.2⟩
        rw [hSetEq]; exact hD02 v hv_filt.1 f hf'.1 hv_filt.2.1 hf'.2.1 hf'.2.2.1
      have hEdgeFaces2 : ∀ e ∈ E_v, (F_v.filter (fun f => arrSignLe e f)).card = 2 := by
        intro e he
        have he' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
        have hSetEq : F_v.filter (fun f => arrSignLe e f) =
            @Finset.filter _ (fun f : ArrSign planes.length =>
              arrRank planes f = 2 ∧ arrSignLe e f ∧ arrSignLe f τ₃)
              (Classical.decPred _) (arrRealizable planes R_box) := by
          ext f; rw [Finset.mem_filter]; constructor
          · rintro ⟨hf_Fv, he_f⟩
            have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_Fv
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf'.1, hf'.2.1, he_f, hf'.2.2.2⟩
          · intro hf
            have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf
            exact ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hf'.1, hf'.2.1, hLe_trans v e f he'.2.2.1 hf'.2.2.1, hf'.2.2.2⟩, hf'.2.2.1⟩
        rw [hSetEq]; exact hD13 e he'.1 τ₃ hτ₃ he'.2.1 hrk3 he'.2.2.2
      let comp : ArrSign planes.length → Finset (ArrSign planes.length) :=
        fun x₀ => E_v.filter (fun e => Relation.ReflTransGen stepV x₀ e)
      let compFaces : ArrSign planes.length → Finset (ArrSign planes.length) :=
        fun x₀ => F_v.filter (fun f => ∃ e ∈ comp x₀, arrSignLe e f)
      have hCompClosed : ∀ x₀ ∈ E_v, ∀ a ∈ comp x₀, ∀ b ∈ E_v, stepV a b → b ∈ comp x₀ :=
        fun _ _ _ ha _ hb hstep => Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp ha).2.tail hstep⟩
      have hCompFaceAbsorb : ∀ x₀ ∈ E_v, ∀ f ∈ compFaces x₀,
          ∀ b ∈ E_v, arrSignLe b f → b ∈ comp x₀ := by
        intro x₀ hx₀ f hf b hb hbf
        obtain ⟨hf_Fv, a, ha_comp, haf⟩ := Finset.mem_filter.mp hf
        have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_Fv
        have hf_F₂ : f ∈ F₂ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf'.1, hf'.2.1, hf'.2.2.2⟩
        have ha_E₁ := (hMemEvIff a).mp (Finset.mem_filter.mp ha_comp).1
        have hb_E₁ := (hMemEvIff b).mp hb
        exact hCompClosed x₀ hx₀ a ha_comp b hb ⟨ha_E₁.1, hb_E₁.1, ha_E₁.2, hb_E₁.2, f, hf_F₂, haf, hbf⟩
      have hCompCardGe2 : ∀ x₀ ∈ E_v, 2 ≤ (comp x₀).card := by
        intro x₀ hx₀
        have hx₀_comp : x₀ ∈ comp x₀ := Finset.mem_filter.mpr ⟨hx₀, Relation.ReflTransGen.refl⟩
        have hFpos : 0 < (F_v.filter (fun f => arrSignLe x₀ f)).card := by rw [hEdgeFaces2 x₀ hx₀]; omega
        obtain ⟨f, hf_mem⟩ := Finset.card_pos.mp hFpos
        obtain ⟨hf_Fv, hx₀_f⟩ := Finset.mem_filter.mp hf_mem
        have hf_compF : f ∈ compFaces x₀ := Finset.mem_filter.mpr ⟨hf_Fv, x₀, hx₀_comp, hx₀_f⟩
        have hSubComp : E_v.filter (fun e => arrSignLe e f) ⊆ comp x₀ := fun b hb =>
          hCompFaceAbsorb x₀ hx₀ f hf_compF b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
        calc 2 = (E_v.filter (fun e => arrSignLe e f)).card := (hFaceEdges2 f hf_Fv).symm
          _ ≤ (comp x₀).card := Finset.card_le_card hSubComp
      have hCompCrossGe2 : ∀ x₀ ∈ E_v, ∀ c : ℝ,
          (∀ e ∈ E_v, h_til e ≠ c) →
          (∃ a ∈ comp x₀, h_til a < c) →
          (∃ b ∈ comp x₀, c < h_til b) →
          let g_dir := e_dir - c • ξ
          let cross := F_v.filter (fun f =>
            (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e))).card = 1)
          2 ≤ (compFaces x₀ ∩ cross).card := by
        intro x₀ hx₀ c hc_avoid ⟨a_lo, ha_lo_comp, ha_lo_lt⟩ ⟨b_hi, hb_hi_comp, hb_hi_gt⟩ g_dir cross
        have hInnerShift : ∀ e ∈ E_v, inner ℝ g_dir (w_ray e) = h_til e - c := by
          intro e he; dsimp only [g_dir, h_til]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, (hEdgeRay e he).1.2, mul_one]
        have hPosShiftIff : ∀ e ∈ E_v, 0 < inner ℝ g_dir (w_ray e) ↔ c < h_til e := by
          intro e he; rw [hInnerShift e he]; exact sub_pos
        let X_gt := (comp x₀).filter (fun e => c < h_til e)
        have hFaceSubEdges : ∀ f ∈ compFaces x₀, (E_v.filter (fun e => arrSignLe e f)).card = 2 :=
          fun f hf => hFaceEdges2 f (Finset.mem_filter.mp hf).1
        have hEvenEq : 2 * X_gt.card =
            2 * ((compFaces x₀).filter (fun f => ∀ e ∈ E_v, arrSignLe e f → c < h_til e)).card +
            (compFaces x₀ ∩ cross).card := by
          have hColRew : ∀ f ∈ F_v,
              ∑ e ∈ X_gt, (if arrSignLe e f then 1 else 0) =
                if f ∈ compFaces x₀ then (E_v.filter (fun e => arrSignLe e f ∧ c < h_til e)).card else 0 := by
            intro f hf; rw [Finset.sum_boole, Nat.cast_id]
            by_cases hfc : f ∈ compFaces x₀
            · simp only [hfc, ↓reduceIte]; congr 1; ext e; simp only [X_gt, Finset.mem_filter]
              exact ⟨fun ⟨⟨he_c, hc_lt⟩, hef⟩ => ⟨(Finset.mem_filter.mp he_c).1, hef, hc_lt⟩,
                     fun ⟨he_Ev, hef, hc_lt⟩ => ⟨⟨hCompFaceAbsorb x₀ hx₀ f hfc e he_Ev hef, hc_lt⟩, hef⟩⟩
            · simp only [hfc, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun e he hef => hfc (Finset.mem_filter.mpr ⟨hf, e, (Finset.mem_filter.mp he).1, hef⟩)
          have hInterEq : (compFaces x₀).filter (fun f =>
              (E_v.filter (fun e => arrSignLe e f ∧ c < h_til e)).card = 1) =
              compFaces x₀ ∩ cross := by
            ext f; simp only [Finset.mem_filter, Finset.mem_inter, cross, compFaces]
            constructor
            · rintro ⟨⟨hf_Fv, hex⟩, h1⟩; refine ⟨⟨hf_Fv, hex⟩, hf_Fv, ?_⟩
              convert h1 using 2; ext e; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨h.1, h.2.1, (hPosShiftIff e h.1).mp h.2.2⟩,
                     fun h => ⟨h.1, h.2.1, (hPosShiftIff e h.1).mpr h.2.2⟩⟩
            · rintro ⟨⟨hf_Fv, hex⟩, _, h1⟩; refine ⟨⟨hf_Fv, hex⟩, ?_⟩
              convert h1 using 2; ext e; simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨h.1, h.2.1, (hPosShiftIff e h.1).mpr h.2.2⟩,
                     fun h => ⟨h.1, h.2.1, (hPosShiftIff e h.1).mp h.2.2⟩⟩
          calc 2 * X_gt.card
              = ∑ e ∈ X_gt, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ e ∈ X_gt, (F_v.filter (fun f => arrSignLe e f)).card :=
                Finset.sum_congr rfl fun e he =>
                  (hEdgeFaces2 e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).symm
            _ = ∑ e ∈ X_gt, ∑ f ∈ F_v, (if arrSignLe e f then 1 else 0) := by
                refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
            _ = ∑ f ∈ F_v, ∑ e ∈ X_gt, (if arrSignLe e f then 1 else 0) := Finset.sum_comm
            _ = ∑ f ∈ F_v, (if f ∈ compFaces x₀ then
                  (E_v.filter (fun e => arrSignLe e f ∧ c < h_til e)).card else 0) :=
                Finset.sum_congr rfl hColRew
            _ = ∑ f ∈ compFaces x₀, (E_v.filter (fun e => arrSignLe e f ∧ c < h_til e)).card := by
                rw [← Finset.sum_filter]; congr 1; ext f; simp only [compFaces, Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
            _ = _ := by
                rw [hDoubleCountSplit (compFaces x₀) E_v (fun e => c < h_til e) hFaceSubEdges, hInterEq]
        have hPathab : Relation.ReflTransGen stepV a_lo b_hi :=
          (hRtgVSymm (Finset.mem_filter.mp ha_lo_comp).2).trans (Finset.mem_filter.mp hb_hi_comp).2
        have hWalkCross : ∀ y : ArrSign planes.length,
            Relation.ReflTransGen stepV a_lo y →
            c < h_til y → (compFaces x₀ ∩ cross).Nonempty := by
          intro y hpath; induction hpath with
          | refl => intro hgt; exfalso; linarith
          | @tail b y hab hby ih =>
            intro hy_gt
            by_cases hb_gt : c < h_til b
            · exact ih hb_gt
            · have hb_Ev : b ∈ E_v := (hMemEvIff b).mpr ⟨hby.1, hby.2.2.1⟩
              have hy_Ev : y ∈ E_v := (hMemEvIff y).mpr ⟨hby.2.1, hby.2.2.2.1⟩
              have hb_comp : b ∈ comp x₀ :=
                Finset.mem_filter.mpr ⟨hb_Ev, (Finset.mem_filter.mp ha_lo_comp).2.trans hab⟩
              have hb_lt : h_til b < c := lt_of_le_of_ne (not_lt.mp hb_gt) (hc_avoid b hb_Ev)
              obtain ⟨_, _, hvb, _, f, hf_F₂, hbf, hyf⟩ := hby
              have hf' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_F₂
              have hf_Fv : f ∈ F_v :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                  ⟨hf'.1, hf'.2.1, hLe_trans v b f hvb hbf, hf'.2.2⟩
              have hf_compF : f ∈ compFaces x₀ := Finset.mem_filter.mpr ⟨hf_Fv, b, hb_comp, hbf⟩
              have hby_ne : b ≠ y := fun hEq => by rw [hEq] at hb_lt; linarith
              have hPairSub : ({b, y} : Finset _) ⊆ E_v.filter (fun e => arrSignLe e f) := by
                intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl; exacts [Finset.mem_filter.mpr ⟨hb_Ev, hbf⟩, Finset.mem_filter.mpr ⟨hy_Ev, hyf⟩]
              have hPairEq : E_v.filter (fun e => arrSignLe e f) = {b, y} :=
                (Finset.eq_of_subset_of_card_le hPairSub
                  (by rw [hFaceEdges2 f hf_Fv, Finset.card_pair hby_ne])).symm
              have hFiltY : E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) = {y} := by
                have h1 : E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) =
                    (E_v.filter (fun e => arrSignLe e f)).filter (fun e => 0 < inner ℝ g_dir (w_ray e)) := by
                  ext e; simp only [Finset.mem_filter]; tauto
                rw [h1, hPairEq]; ext e
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hpos⟩
                  · exfalso; have := (hPosShiftIff e hb_Ev).mp hpos; linarith
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, (hPosShiftIff e hy_Ev).mpr hy_gt⟩
              exact ⟨f, Finset.mem_inter.mpr ⟨hf_compF,
                Finset.mem_filter.mpr ⟨hf_Fv, by rw [hFiltY, Finset.card_singleton]⟩⟩⟩
        have hPosCard : 0 < (compFaces x₀ ∩ cross).card :=
          Finset.card_pos.mpr (hWalkCross b_hi hPathab hb_hi_gt)
        omega
      obtain ⟨e_min, he_min_Ev, he_min_le⟩ := Finset.exists_min_image E_v h_til hEv_ne
      have hAllInComp : E_v ⊆ comp e_min := by
        by_contra hNotSub
        have hB_ne : (E_v \ comp e_min).Nonempty := Finset.sdiff_nonempty.mpr hNotSub
        let A := comp e_min; let B := E_v \ A
        have he_min_A : e_min ∈ A := Finset.mem_filter.mpr ⟨he_min_Ev, Relation.ReflTransGen.refl⟩
        obtain ⟨a_max, ha_max_A, ha_max_ge⟩ := Finset.exists_max_image A h_til ⟨e_min, he_min_A⟩
        have ha_max_Ev : a_max ∈ E_v := (Finset.mem_filter.mp ha_max_A).1
        have he_min_lt_amax : h_til e_min < h_til a_max := by
          have hErPos : 0 < (A.erase e_min).card := by
            dsimp only [A] at he_min_A ⊢
            rw [Finset.card_erase_of_mem he_min_A]; have := hCompCardGe2 e_min he_min_Ev; omega
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp hErPos
          obtain ⟨ha'_ne, ha'_A⟩ := Finset.mem_erase.mp ha'
          have ha'_Ev : a' ∈ E_v := (Finset.mem_filter.mp ha'_A).1
          exact lt_of_lt_of_le
            (lt_of_le_of_ne (he_min_le a' ha'_Ev)
              (fun hEq => ha'_ne (hh_til_inj e_min he_min_Ev a' ha'_Ev hEq).symm))
            (ha_max_ge a' ha'_A)
        by_cases hSep : ∀ b ∈ B, h_til a_max < h_til b
        · obtain ⟨b_min, hb_min_B, hb_min_le⟩ := Finset.exists_min_image B h_til hB_ne
          have hb_min_Ev : b_min ∈ E_v := (Finset.mem_sdiff.mp hb_min_B).1
          have hgap : h_til a_max < h_til b_min := hSep b_min hb_min_B
          let c : ℝ := (h_til a_max + h_til b_min) / 2
          let g_dir := e_dir - c • ξ
          have hShift : ∀ e ∈ E_v, inner ℝ g_dir (w_ray e) = h_til e - c := by
            intro e he; dsimp only [g_dir, h_til]
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, (hEdgeRay e he).1.2, mul_one]
          have hAvoidC : ∀ e ∈ E_v, inner ℝ g_dir (w_ray e) ≠ 0 := by
            intro e he; rw [hShift e he]
            by_cases heA : e ∈ A
            · have hle := ha_max_ge e heA; dsimp [c]; linarith
            · have hge := hb_min_le e (Finset.mem_sdiff.mpr ⟨he, heA⟩); dsimp [c]; linarith
          have hCard2 := hCrossFacesTwo v hv g_dir hAvoidC
            ⟨w_ray e_min, (hEdgeRay e_min he_min_Ev).1, by rw [hShift e_min he_min_Ev]; dsimp [c]; linarith⟩
            ⟨w_ray b_min, (hEdgeRay b_min hb_min_Ev).1, by rw [hShift b_min hb_min_Ev]; dsimp [c]; linarith⟩
          obtain ⟨f, hf_cross⟩ := Finset.card_pos.mp (by rw [hCard2]; omega)
          obtain ⟨hf_Fv, hcard1⟩ := Finset.mem_filter.mp hf_cross
          obtain ⟨e_p, he_p_sing⟩ := Finset.card_eq_one.mp hcard1
          have he_p_mem : e_p ∈ E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) :=
            he_p_sing ▸ Finset.mem_singleton_self e_p
          obtain ⟨he_p_Ev, he_p_f, he_p_pos⟩ := Finset.mem_filter.mp he_p_mem
          have he_p_gt : c < h_til e_p := by rw [hShift e_p he_p_Ev] at he_p_pos; linarith
          have he_p_notA : e_p ∉ A := fun hm => by have := ha_max_ge e_p hm; dsimp [c] at he_p_gt; linarith
          have hEr1 : ((E_v.filter (fun e => arrSignLe e f)).erase e_p).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he_p_Ev, he_p_f⟩), hFaceEdges2 f hf_Fv]
          obtain ⟨e_n, he_n_sing⟩ := Finset.card_eq_one.mp hEr1
          have he_n_mem : e_n ∈ (E_v.filter (fun e => arrSignLe e f)).erase e_p :=
            he_n_sing ▸ Finset.mem_singleton_self e_n
          obtain ⟨he_n_ne_p, he_n_in⟩ := Finset.mem_erase.mp he_n_mem
          obtain ⟨he_n_Ev, he_n_f⟩ := Finset.mem_filter.mp he_n_in
          have he_n_not_pos : ¬ (0 < inner ℝ g_dir (w_ray e_n)) := fun hpos => by
            have hm : e_n ∈ E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e)) :=
              Finset.mem_filter.mpr ⟨he_n_Ev, he_n_f, hpos⟩
            rw [he_p_sing, Finset.mem_singleton] at hm; exact he_n_ne_p hm
          have he_n_le : h_til e_n ≤ c := by
            have := not_lt.mp he_n_not_pos; rw [hShift e_n he_n_Ev] at this; linarith
          have he_n_A : e_n ∈ A := by
            by_contra hnA
            have := hb_min_le e_n (Finset.mem_sdiff.mpr ⟨he_n_Ev, hnA⟩); dsimp [c] at he_n_le; linarith
          exact he_p_notA (hCompFaceAbsorb e_min he_min_Ev f
            (Finset.mem_filter.mpr ⟨hf_Fv, e_n, he_n_A, he_n_f⟩) e_p he_p_Ev he_p_f)
        · have hExB0 : ∃ b₀ ∈ B, h_til b₀ ≤ h_til a_max := by
            by_contra hnone; exact hSep fun b hb => lt_of_not_ge fun hle => hnone ⟨b, hb, hle⟩
          obtain ⟨b₀, hb₀_B, hb₀_le_amax⟩ := hExB0
          obtain ⟨hb₀_Ev, hb₀_notA⟩ := Finset.mem_sdiff.mp hb₀_B
          have hb₀_gt_min : h_til e_min < h_til b₀ :=
            lt_of_le_of_ne (he_min_le b₀ hb₀_Ev)
              (fun hEq => hb₀_notA ((hh_til_inj e_min he_min_Ev b₀ hb₀_Ev hEq).symm ▸ he_min_A))
          have hb₀_lt_max : h_til b₀ < h_til a_max :=
            lt_of_le_of_ne hb₀_le_amax
              (fun hEq => hb₀_notA ((hh_til_inj b₀ hb₀_Ev a_max ha_max_Ev hEq) ▸ ha_max_A))
          let B₀ := comp b₀
          have hb₀_B₀ : b₀ ∈ B₀ := Finset.mem_filter.mpr ⟨hb₀_Ev, Relation.ReflTransGen.refl⟩
          have hDisjAB₀ : Disjoint A B₀ := by
            rw [Finset.disjoint_left]; intro z hzA hzB₀
            exact hb₀_notA (Finset.mem_filter.mpr ⟨hb₀_Ev,
              (Finset.mem_filter.mp hzA).2.trans (hRtgVSymm (Finset.mem_filter.mp hzB₀).2)⟩)
          have hDisjFaces : Disjoint (compFaces e_min) (compFaces b₀) := by
            rw [Finset.disjoint_left]; intro f hfA hfB₀
            have hf_Fv : f ∈ F_v := (Finset.mem_filter.mp hfA).1
            obtain ⟨z, hz_Ef⟩ := Finset.card_pos.mp (by rw [hFaceEdges2 f hf_Fv]; omega)
            obtain ⟨hz_Ev, hzf⟩ := Finset.mem_filter.mp hz_Ef
            exact Finset.disjoint_left.mp hDisjAB₀
              (hCompFaceAbsorb e_min he_min_Ev f hfA z hz_Ev hzf)
              (hCompFaceAbsorb b₀ hb₀_Ev f hfB₀ z hz_Ev hzf)
          have hErB₀ : 0 < (B₀.erase b₀).card := by
            dsimp only [B₀] at hb₀_B₀ ⊢
            rw [Finset.card_erase_of_mem hb₀_B₀]; have := hCompCardGe2 b₀ hb₀_Ev; omega
          obtain ⟨b₁, hb₁_er⟩ := Finset.card_pos.mp hErB₀
          obtain ⟨hb₁_ne, hb₁_B₀⟩ := Finset.mem_erase.mp hb₁_er
          have hb₁_Ev : b₁ ∈ E_v := (Finset.mem_filter.mp hb₁_B₀).1
          have hb₁_ne_h : h_til b₁ ≠ h_til b₀ := fun hEq => hb₁_ne (hh_til_inj b₁ hb₁_Ev b₀ hb₀_Ev hEq)
          let b_lo := if h_til b₀ < h_til b₁ then b₀ else b₁
          let b_hi := if h_til b₀ < h_til b₁ then b₁ else b₀
          have hb_lo_B₀ : b_lo ∈ B₀ := by dsimp [b_lo]; split_ifs <;> assumption
          have hb_hi_B₀ : b_hi ∈ B₀ := by dsimp [b_hi]; split_ifs <;> assumption
          have hblo_lt_bhi : h_til b_lo < h_til b_hi := by
            dsimp only [b_lo, b_hi]; split_ifs with hlt
            · exact hlt
            · exact lt_of_le_of_ne (not_lt.mp hlt) hb₁_ne_h
          have hblo_lt_amax : h_til b_lo < h_til a_max := by dsimp only [b_lo]; split_ifs with hlt <;> linarith
          have hemin_lt_bhi : h_til e_min < h_til b_hi := by dsimp only [b_hi]; split_ifs with hlt <;> linarith
          let α := max (h_til e_min) (h_til b_lo)
          let β := min (h_til a_max) (h_til b_hi)
          have hα_lt_β : α < β := max_lt (lt_min he_min_lt_amax hemin_lt_bhi) (lt_min hblo_lt_amax hblo_lt_bhi)
          let midSet := E_v.filter (fun e => α < h_til e ∧ h_til e < β)
          have hExC : ∃ c : ℝ, α < c ∧ c < β ∧ ∀ e ∈ E_v, h_til e ≠ c := by
            by_cases hMidNe : midSet.Nonempty
            · obtain ⟨e_m, he_m_in, he_m_min⟩ := Finset.exists_min_image midSet h_til hMidNe
              obtain ⟨_, hα_em, hem_β⟩ := Finset.mem_filter.mp he_m_in
              refine ⟨(α + h_til e_m) / 2, by linarith, by linarith, fun e he hEq => ?_⟩
              have := he_m_min e (Finset.mem_filter.mpr ⟨he, by linarith, by linarith⟩); linarith
            · refine ⟨(α + β) / 2, by linarith, by linarith, fun e he hEq => ?_⟩
              exact hMidNe ⟨e, Finset.mem_filter.mpr ⟨he, by linarith, by linarith⟩⟩
          obtain ⟨c, hα_c, hc_β, hc_avoid⟩ := hExC
          have he_min_lt_c : h_til e_min < c := lt_of_le_of_lt (le_max_left _ _) hα_c
          have hb_lo_lt_c : h_til b_lo < c := lt_of_le_of_lt (le_max_right _ _) hα_c
          have hc_lt_amax : c < h_til a_max := lt_of_lt_of_le hc_β (min_le_left _ _)
          have hc_lt_bhi : c < h_til b_hi := lt_of_lt_of_le hc_β (min_le_right _ _)
          let g_dir := e_dir - c • ξ
          let cross := F_v.filter (fun f =>
            (E_v.filter (fun e => arrSignLe e f ∧ 0 < inner ℝ g_dir (w_ray e))).card = 1)
          have hShift : ∀ e ∈ E_v, inner ℝ g_dir (w_ray e) = h_til e - c := by
            intro e he; dsimp only [g_dir, h_til]
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, (hEdgeRay e he).1.2, mul_one]
          have hCrossCard2 : cross.card = 2 :=
            hCrossFacesTwo v hv g_dir
              (fun e he => by rw [hShift e he]; exact sub_ne_zero.mpr (hc_avoid e he))
              ⟨w_ray e_min, (hEdgeRay e_min he_min_Ev).1, by rw [hShift e_min he_min_Ev]; linarith⟩
              ⟨w_ray a_max, (hEdgeRay a_max ha_max_Ev).1, by rw [hShift a_max ha_max_Ev]; linarith⟩
          have hGe2_A : 2 ≤ (compFaces e_min ∩ cross).card :=
            hCompCrossGe2 e_min he_min_Ev c hc_avoid ⟨e_min, he_min_A, he_min_lt_c⟩ ⟨a_max, ha_max_A, hc_lt_amax⟩
          have hGe2_B₀ : 2 ≤ (compFaces b₀ ∩ cross).card :=
            hCompCrossGe2 b₀ hb₀_Ev c hc_avoid ⟨b_lo, hb_lo_B₀, hb_lo_lt_c⟩ ⟨b_hi, hb_hi_B₀, hc_lt_bhi⟩
          have hDisjInter : Disjoint (compFaces e_min ∩ cross) (compFaces b₀ ∩ cross) :=
            hDisjFaces.mono Finset.inter_subset_left Finset.inter_subset_left
          have hCardLe : ((compFaces e_min ∩ cross) ∪ (compFaces b₀ ∩ cross)).card ≤ cross.card :=
            Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          rw [Finset.card_union_of_disjoint hDisjInter, hCrossCard2] at hCardLe
          omega
      exact (hRtgVSymm (Finset.mem_filter.mp (hAllInComp he₁_Ev)).2).trans
        (Finset.mem_filter.mp (hAllInComp he₂_Ev)).2
  
  
  
  refine ⟨?_, ?_, hCentralEuler⟩
  · intro τ₃ hτ₃ hrk3
    have hZV := hZieglerAndVfig τ₃ hτ₃ hrk3
    exact ⟨hZV.1, hBalinskiAndPoly.1 τ₃ hτ₃, hZV.2⟩
  · intro τ₂ hτ₂ hrk2
    exact ⟨hBalinskiAndPoly.2 τ₂ hτ₂ hrk2, hBalinskiAndPoly.1 τ₂ hτ₂⟩


theorem pl_manifold_chamber_partition_and_local_chamber_conn : ∀ (M₀ : Set R3) (cells_M₀ : List PolyCell3) (R_box : ℝ) (N_grid : ℕ) (planes : List (R3 × ℝ)),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid →
      M₀ ⊆ openCube3 R_box →
      M₀.Nonempty →
      IsCompact M₀ →
      IsPolyCellPartition M₀ cells_M₀ →
      (∀ H ∈ cells_M₀, ∀ p ∈ H, p.1 ≠ 0 → p ∈ planes) →
      (∀ y ∈ M₀ \ interior M₀, ∀ ρ : ℝ, 0 < ρ →
        ∃ V : Set R3,
          IsOpen V ∧
          y ∈ V ∧
          V ⊆ Metric.ball y ρ ∧
          (V ∩ interior M₀).Nonempty ∧
          IsPreconnected (V ∩ interior M₀) ∧
          (V \ M₀).Nonempty ∧
          IsPreconnected (V \ M₀)) →
      (∀ (W : Set R3) (lines : List (R3 × R3)),
        IsOpen W →
        IsPreconnected W →
        IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2})) →
      ∃ chambers_in chambers_out : Finset (ArrSign planes.length),
        ArrManifoldChamberSplitSpec M₀ planes R_box chambers_in chambers_out :=
by
  intro M₀ cells_M₀ R_box N_grid planes hGrid hSpec2 hM₀_cube hM₀_ne hComp_M₀ hPart_M₀
    hCellsPlanes hLocalBdry hAvoidLines
  rcases hSpec2 with ⟨hLe_refl, hLe_trans, _hLe_antisymm, hPtReal, hClosedChar, hSubIff,
    hFaceProps, hRankStrict, hLocalSign, hBaryProps, hRank0, hRank3, hBaryOpenUp, _hDiam,
    _hCoatom0, hCoatomBetw, _hCard01, _hCard012, _hCard123, hCard23, hCombBundle⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube : IsOpen (openCube3 R_box) := by
    have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hOpenSubClosed : openCube3 R_box ⊆ closedCube3 R_box :=
    fun _ hx i => le_of_lt (hx i)
  have hRelSubClosedFace : ∀ {τ : ArrSign planes.length},
      τ ∈ arrRealizable planes R_box →
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ :=
    fun {τ} hτ _ hx => (hBaryProps τ hτ).2.2.2 ▸ subset_closure hx
  have hBaryMeet : ∀ {σ τ₃ : ArrSign planes.length} {U : Set R3},
      σ ∈ arrRealizable planes R_box →
      τ₃ ∈ arrRealizable planes R_box →
      arrSignLe σ τ₃ →
      IsOpen U →
      arrBary planes R_box σ ∈ U →
      (U ∩ arrRelInt planes R_box τ₃).Nonempty := by
    intro σ τ₃ U hσ hτ₃ hle hU hqU
    have hq_σ : arrBary planes R_box σ ∈ arrClosedFace planes R_box σ :=
      hRelSubClosedFace hσ (hBaryProps σ hσ).2.2.1
    have hq_τ₃ : arrBary planes R_box σ ∈ arrClosedFace planes R_box τ₃ :=
      ((hSubIff σ hσ τ₃ hτ₃).mpr hle) hq_σ
    rw [(hBaryProps τ₃ hτ₃).2.2.2] at hq_τ₃
    exact mem_closure_iff.mp hq_τ₃ U hU hqU

  
  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∀ (c : R3) (r : ℝ), 0 < r → ∃ w ∈ Metric.ball c r, ∀ p ∈ L, inner ℝ p.1 w ≠ p.2 := by
    intro L
    induction L with
    | nil =>
      intro _ c r hr
      exact ⟨c, Metric.mem_ball_self hr, fun _ hp => absurd hp List.not_mem_nil⟩
    | cons p rest ih =>
      intro hL c r hr
      have hp0 : p.1 ≠ 0 := hL p List.mem_cons_self
      have hp_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
      have hp_ne : ‖p.1‖ ≠ 0 := ne_of_gt hp_norm
      have hSubBall : ∃ (c' : R3) (r' : ℝ), 0 < r' ∧
          Metric.ball c' r' ⊆ Metric.ball c r ∧
          ∀ y ∈ Metric.ball c' r', inner ℝ p.1 y ≠ p.2 := by
        by_cases hpc : inner ℝ p.1 c = p.2
        · let t : ℝ := r / (2 * ‖p.1‖)
          let c' : R3 := c + t • p.1
          let r' : ℝ := r / 4
          have ht_pos : 0 < t := div_pos hr (by linarith)
          have hr'_pos : 0 < r' := by dsimp only [r']; linarith
          have ht_norm : t * ‖p.1‖ = r / 2 := by
            dsimp only [t]
            field_simp
          refine ⟨c', r', hr'_pos, ?_, ?_⟩
          · intro y hy
            have hdc : dist c' c = r / 2 := by
              rw [dist_eq_norm, show c' - c = t • p.1 by dsimp only [c']; abel,
                norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ht_norm]
            have hdyc' : dist y c' < r / 4 := Metric.mem_ball.mp hy
            rw [Metric.mem_ball]
            linarith [dist_triangle y c' c]
          · intro y hy
            have h_ic' : inner ℝ p.1 c' = p.2 + (r / 2) * ‖p.1‖ := by
              dsimp only [c']
              rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hpc]
              have hmul : t * ‖p.1‖ ^ 2 = (t * ‖p.1‖) * ‖p.1‖ := by ring
              rw [hmul, ht_norm]
            have h_ynorm : ‖y - c'‖ < r / 4 := by
              simpa only [dist_eq_norm] using Metric.mem_ball.mp hy
            have h_idiff : |inner ℝ p.1 y - inner ℝ p.1 c'| < ‖p.1‖ * (r / 4) := by
              calc |inner ℝ p.1 y - inner ℝ p.1 c'|
                  = |inner ℝ p.1 (y - c')| := by rw [inner_sub_right]
                _ ≤ ‖p.1‖ * ‖y - c'‖ := abs_real_inner_le_norm p.1 (y - c')
                _ < ‖p.1‖ * (r / 4) := mul_lt_mul_of_pos_left h_ynorm hp_norm
            have h_rpos : 0 < r * ‖p.1‖ := mul_pos hr hp_norm
            have h_gt : p.2 < inner ℝ p.1 y := by linarith [(abs_lt.mp h_idiff).1, h_ic']
            exact ne_of_gt h_gt
        · let δ : ℝ := |inner ℝ p.1 c - p.2|
          have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hpc)
          let r' : ℝ := min r (δ / (2 * ‖p.1‖))
          have hr'_pos : 0 < r' := lt_min hr (div_pos hδ_pos (by linarith))
          refine ⟨c, r', hr'_pos, Metric.ball_subset_ball (min_le_left _ _), ?_⟩
          intro y hy
          have hy_lt : ‖y - c‖ < δ / (2 * ‖p.1‖) :=
            lt_of_lt_of_le (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hy)
              (min_le_right _ _)
          have h_idiff : |inner ℝ p.1 y - inner ℝ p.1 c| < δ / 2 := by
            calc |inner ℝ p.1 y - inner ℝ p.1 c|
                = |inner ℝ p.1 (y - c)| := by rw [inner_sub_right]
              _ ≤ ‖p.1‖ * ‖y - c‖ := abs_real_inner_le_norm p.1 (y - c)
              _ < ‖p.1‖ * (δ / (2 * ‖p.1‖)) := mul_lt_mul_of_pos_left hy_lt hp_norm
              _ = δ / 2 := by field_simp
          intro heq
          have h_eq_δ : |inner ℝ p.1 y - inner ℝ p.1 c| = δ := by
            rw [heq, abs_sub_comm]
          linarith
      obtain ⟨c', r', hr'_pos, hBallSub, hpAvoid⟩ := hSubBall
      obtain ⟨w, hw_c', hw_rest⟩ :=
        ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) c' r' hr'_pos
      refine ⟨w, hBallSub hw_c', ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hpAvoid w hw_c'
      · exact hw_rest q hq_rest

  let chambers_box : Finset (ArrSign planes.length) :=
    @Finset.filter _ (fun τ : ArrSign planes.length => arrRank planes τ = 3)
      (Classical.decPred _) (arrRealizable planes R_box)
  have hMemCbox : ∀ {τ : ArrSign planes.length},
      τ ∈ chambers_box ↔ τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
    fun {_} => @Finset.mem_filter _ _ (Classical.decPred _) _ _

  have hAvoidToChamber : ∀ {w : R3}, w ∈ openCube3 R_box →
      (∀ p ∈ planes, inner ℝ p.1 w ≠ p.2) →
      arrPtSign planes w ∈ chambers_box ∧
        w ∈ arrRelInt planes R_box (arrPtSign planes w) := by
    intro w hw_open hw_av
    have hw_cl : w ∈ closedCube3 R_box := hOpenSubClosed hw_open
    obtain ⟨hτ_real, hw_rel⟩ := hPtReal w hw_cl
    have hNotOne : ∀ i : Fin planes.length, arrPtSign planes w i ≠ 1 := by
      intro i
      have hp_ne : inner ℝ (planes[i.val]'i.isLt).1 w ≠ (planes[i.val]'i.isLt).2 :=
        hw_av _ (List.getElem_mem _)
      dsimp only [arrPtSign]
      rw [if_neg hp_ne]
      split_ifs <;> decide
    have hDirTop : arrDirSubmod planes (arrPtSign planes w) = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      intro i hi
      exact absurd hi (hNotOne i)
    have hRk3 : arrRank planes (arrPtSign planes w) = 3 := by
      unfold arrRank
      rw [hDirTop, finrank_top, finrank_euclideanSpace_fin]
    exact ⟨hMemCbox.mpr ⟨hτ_real, hRk3⟩, hw_rel⟩

  
  let chambers_in : Finset (ArrSign planes.length) :=
    @Finset.filter _
      (fun τ : ArrSign planes.length => (arrRelInt planes R_box τ ∩ M₀).Nonempty)
      (Classical.decPred _) chambers_box
  let chambers_out : Finset (ArrSign planes.length) := chambers_box \ chambers_in
  have hMemCin : ∀ {τ : ArrSign planes.length},
      τ ∈ chambers_in ↔ τ ∈ chambers_box ∧ (arrRelInt planes R_box τ ∩ M₀).Nonempty :=
    fun {_} => @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hCin_sub : chambers_in ⊆ chambers_box :=
    @Finset.filter_subset _ _ (Classical.decPred _) chambers_box
  have hDisj_ch : Disjoint chambers_in chambers_out := Finset.disjoint_sdiff
  have hUnion_ch : chambers_in ∪ chambers_out = chambers_box :=
    Finset.union_sdiff_of_subset hCin_sub

  have hChIn_rk3 : ∀ τ ∈ chambers_in,
      τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
    fun _ hτ => hMemCbox.mp (hCin_sub hτ)
  have hChOut_rk3 : ∀ τ ∈ chambers_out,
      τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
    fun _ hτ => hMemCbox.mp ((Finset.mem_sdiff.mp hτ).1)

  have hInProps : ∀ τ ∈ chambers_in,
      arrClosedFace planes R_box τ ⊆ M₀ ∧
      arrClosedFace planes R_box τ ⊆ openCube3 R_box ∧
      arrRelInt planes R_box τ ⊆ interior M₀ := by
    intro τ hτ
    obtain ⟨hτ_box, ⟨x₀, hx₀_rel, hx₀_M₀⟩⟩ := hMemCin.mp hτ
    obtain ⟨hτ_real, hτ_rk3⟩ := hMemCbox.mp hτ_box
    have hx₀_cells : x₀ ∈ {x : R3 | ∃ H ∈ cells_M₀, x ∈ polyCellSet H} := by
      rwa [← hPart_M₀.2.2]
    rcases hx₀_cells with ⟨H, hH_mem, hx₀_H⟩
    have hSubH : arrClosedFace planes R_box τ ⊆ polyCellSet H := by
      intro y hy q hq
      by_cases hq0 : q.1 = 0
      · have hx₀_q : inner ℝ q.1 x₀ ≤ q.2 := hx₀_H q hq
        rw [hq0, inner_zero_left] at hx₀_q ⊢
        exact hx₀_q
      · have hq_pl : q ∈ planes := hCellsPlanes H hH_mem q hq hq0
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hq_pl
        let i : Fin planes.length := ⟨idx, hidx⟩
        have hpi : planes[i.val]'i.isLt = q := hget
        have hx₀_le : inner ℝ q.1 x₀ ≤ q.2 := hx₀_H q hq
        have hτ_not2 : τ i ≠ 2 := by
          intro hτ2
          have hsgn : arrPtSign planes x₀ i = 2 := by rw [hx₀_rel.2]; exact hτ2
          dsimp only [arrPtSign] at hsgn
          rw [hpi] at hsgn
          split_ifs at hsgn with hlt heq
          · exact absurd hsgn (by decide)
          · exact absurd hsgn (by decide)
          · rcases lt_or_eq_of_le hx₀_le with h1 | h2
            · exact hlt h1
            · exact heq h2
        have hy_le := (hy.2 i).1 hτ_not2
        rwa [hpi] at hy_le
    have hSubM₀ : arrClosedFace planes R_box τ ⊆ M₀ := by
      intro y hy
      rw [hPart_M₀.2.2]
      exact ⟨H, hH_mem, hSubH hy⟩
    have hSubCube : arrClosedFace planes R_box τ ⊆ openCube3 R_box :=
      Set.Subset.trans hSubM₀ hM₀_cube
    have hRelIntSub : arrRelInt planes R_box τ ⊆ interior M₀ :=
      interior_maximal (Set.Subset.trans (hRelSubClosedFace hτ_real) hSubM₀)
        (hRank3 τ hτ_real hτ_rk3).2.1
    exact ⟨hSubM₀, hSubCube, hRelIntSub⟩

  let U_in : Set R3 := ⋃ τ ∈ chambers_in, arrClosedFace planes R_box τ
  have hClosed_Uin : IsClosed U_in :=
    chambers_in.finite_toSet.isClosed_biUnion
      (fun τ hτ => (hFaceProps τ (hChIn_rk3 τ hτ).1).2.1.isClosed)
  have hIntM₀_sub_Uin : interior M₀ ⊆ U_in := by
    intro y hy
    rw [← hClosed_Uin.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨r₁, hr₁, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    let r₀ : ℝ := min r r₁
    have hr₀ : 0 < r₀ := lt_min hr hr₁
    obtain ⟨w, hw_ball, hw_av⟩ := hAvoidPlanes planes hGrid.2.2.1 y r₀ hr₀
    have hw_int : w ∈ interior M₀ :=
      hBall_int (Metric.ball_subset_ball (min_le_right _ _) hw_ball)
    have hw_M₀ : w ∈ M₀ := interior_subset hw_int
    obtain ⟨hτ_box, hw_rel⟩ := hAvoidToChamber (hM₀_cube hw_M₀) hw_av
    have hτ_in : arrPtSign planes w ∈ chambers_in :=
      hMemCin.mpr ⟨hτ_box, ⟨w, hw_rel, hw_M₀⟩⟩
    have hw_Uin : w ∈ U_in := by
      simp only [U_in, Set.mem_iUnion, exists_prop]
      exact ⟨arrPtSign planes w, hτ_in,
        hRelSubClosedFace (hMemCbox.mp hτ_box).1 hw_rel⟩
    have hdist : dist y w < r := by
      rw [dist_comm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_left _ _)
    exact ⟨w, hw_Uin, hdist⟩

  have hM₀_eq_Uin : M₀ = U_in := by
    refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun τ hτ => (hInProps τ hτ).1)
    intro x hx
    have hx_cells : x ∈ {z : R3 | ∃ H ∈ cells_M₀, z ∈ polyCellSet H} := by
      rwa [← hPart_M₀.2.2]
    rcases hx_cells with ⟨H, hH_mem, hxH⟩
    have hConvH : Convex ℝ (polyCellSet H) := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x₁ + b * inner ℝ p.1 x₂
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx₁ p hp) ha)
              (mul_le_mul_of_nonneg_left (hx₂ p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hSubH_M₀ : polyCellSet H ⊆ M₀ := by
      intro z hz
      rw [hPart_M₀.2.2]
      exact ⟨H, hH_mem, hz⟩
    have hIntH_sub : interior (polyCellSet H) ⊆ U_in :=
      Set.Subset.trans (interior_mono hSubH_M₀) hIntM₀_sub_Uin
    have hClosEq : closure (interior (polyCellSet H)) = closure (polyCellSet H) :=
      hConvH.closure_interior_eq_closure_of_nonempty_interior (hPart_M₀.1 H hH_mem)
    have hx_cl : x ∈ closure (interior (polyCellSet H)) := by
      rw [hClosEq]
      exact subset_closure hxH
    exact (closure_minimal hIntH_sub hClosed_Uin) hx_cl

  have hChIn_ne : chambers_in.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hM₀_ne
    rw [hM₀_eq_Uin] at hx₀
    simp only [U_in, Set.mem_iUnion, exists_prop] at hx₀
    rcases hx₀ with ⟨τ, hτ, _⟩
    exact ⟨τ, hτ⟩

  let U_out : Set R3 := ⋃ τ ∈ chambers_out, arrClosedFace planes R_box τ
  have hClosed_Uout : IsClosed U_out :=
    chambers_out.finite_toSet.isClosed_biUnion
      (fun τ hτ => (hFaceProps τ (hChOut_rk3 τ hτ).1).2.1.isClosed)
  have hExt_eq_Uout : closedCube3 R_box \ interior M₀ = U_out := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rcases hx with ⟨hx_cube, hx_nint⟩
      rw [← hClosed_Uout.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      have hFindSub : ∃ (c : R3) (r₂ : ℝ), 0 < r₂ ∧
          Metric.ball c r₂ ⊆ Metric.ball x δ ∧
          Metric.ball c r₂ ⊆ openCube3 R_box ∧
          (∀ y ∈ Metric.ball c r₂, y ∉ M₀) := by
        by_cases hxM : x ∈ M₀
        · obtain ⟨r_box, hr_box, hBall_box⟩ :=
            Metric.isOpen_iff.mp hOpenCube x (hM₀_cube hxM)
          let ρ : ℝ := min δ r_box
          have hρ : 0 < ρ := lt_min hδ hr_box
          have hExOut : ∃ c ∈ Metric.ball x ρ, c ∉ M₀ := by
            by_contra hAllIn
            have hSubM : Metric.ball x ρ ⊆ M₀ := by
              intro z hz
              by_contra hnz
              exact hAllIn ⟨z, hz, hnz⟩
            exact hx_nint (mem_interior.mpr
              ⟨Metric.ball x ρ, hSubM, Metric.isOpen_ball, Metric.mem_ball_self hρ⟩)
          obtain ⟨c, hc_ball, hc_nM⟩ := hExOut
          have hOpenDiff : IsOpen (Metric.ball x ρ \ M₀) :=
            Metric.isOpen_ball.sdiff hComp_M₀.isClosed
          obtain ⟨r₂, hr₂, hBall_r₂⟩ :=
            Metric.isOpen_iff.mp hOpenDiff c ⟨hc_ball, hc_nM⟩
          refine ⟨c, r₂, hr₂, ?_, ?_, ?_⟩
          · exact fun y hy =>
              Metric.ball_subset_ball (min_le_left _ _) (hBall_r₂ hy).1
          · exact fun y hy =>
              hBall_box (Metric.ball_subset_ball (min_le_right _ _) (hBall_r₂ hy).1)
          · exact fun y hy => (hBall_r₂ hy).2
        · obtain ⟨r_c, hr_c, hBall_c⟩ :=
            Metric.isOpen_iff.mp hComp_M₀.isClosed.isOpen_compl x hxM
          let r_t : ℝ := min δ r_c
          have hr_t : 0 < r_t := lt_min hδ hr_c
          have hnx1_pos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
          let t : ℝ := min (1 / 2 : ℝ) (r_t / (2 * (‖x‖ + 1)))
          have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_t (by linarith))
          have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
          have ht_le_div : t ≤ r_t / (2 * (‖x‖ + 1)) := min_le_right _ _
          have h1t_pos : 0 < 1 - t := by linarith
          let c : R3 := (1 - t) • x
          have hc_cube : c ∈ openCube3 R_box := by
            intro i
            have hci : c i = (1 - t) * x i := rfl
            rw [hci, abs_mul, abs_of_pos h1t_pos]
            have h1 : (1 - t) * |x i| ≤ (1 - t) * R_box :=
              mul_le_mul_of_nonneg_left (hx_cube i) (le_of_lt h1t_pos)
            have h2 : 0 < t * R_box := mul_pos ht_pos hGrid.1
            linarith
          have hc_ball : c ∈ Metric.ball x r_t := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : c - x = (-t) • x := by
              dsimp only [c]
              rw [sub_smul, one_smul, neg_smul]
              abel
            rw [hsub, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos ht_pos]
            have hle1 : t * ‖x‖ ≤ t * (‖x‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
            have hle2 : t * (‖x‖ + 1) ≤ (r_t / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
              mul_le_mul_of_nonneg_right ht_le_div (le_of_lt hnx1_pos)
            have heq : (r_t / (2 * (‖x‖ + 1))) * (‖x‖ + 1) = r_t / 2 := by
              have hne : ‖x‖ + 1 ≠ 0 := ne_of_gt hnx1_pos
              field_simp
            linarith
          obtain ⟨r₂, hr₂, hBall_r₂⟩ :=
            Metric.isOpen_iff.mp (hOpenCube.inter Metric.isOpen_ball) c ⟨hc_cube, hc_ball⟩
          refine ⟨c, r₂, hr₂, ?_, ?_, ?_⟩
          · exact fun y hy =>
              Metric.ball_subset_ball (min_le_left _ _) (hBall_r₂ hy).2
          · exact fun y hy => (hBall_r₂ hy).1
          · exact fun y hy =>
              hBall_c (Metric.ball_subset_ball (min_le_right _ _) (hBall_r₂ hy).2)
      obtain ⟨c, r₂, hr₂, hSub_δ, hSub_cube, hNotM⟩ := hFindSub
      obtain ⟨w, hw_r₂, hw_av⟩ := hAvoidPlanes planes hGrid.2.2.1 c r₂ hr₂
      obtain ⟨hτ_box, hw_rel⟩ := hAvoidToChamber (hSub_cube hw_r₂) hw_av
      have hw_face : w ∈ arrClosedFace planes R_box (arrPtSign planes w) :=
        hRelSubClosedFace (hMemCbox.mp hτ_box).1 hw_rel
      have hτ_not_in : arrPtSign planes w ∉ chambers_in := by
        intro h_in
        exact hNotM w hw_r₂ ((hInProps _ h_in).1 hw_face)
      have hτ_out : arrPtSign planes w ∈ chambers_out :=
        Finset.mem_sdiff.mpr ⟨hτ_box, hτ_not_in⟩
      have hw_Uout : w ∈ U_out := by
        simp only [U_out, Set.mem_iUnion, exists_prop]
        exact ⟨arrPtSign planes w, hτ_out, hw_face⟩
      have hdist : dist x w < δ := by
        rw [dist_comm]
        exact Metric.mem_ball.mp (hSub_δ hw_r₂)
      exact ⟨w, hw_Uout, hdist⟩
    · refine Set.iUnion₂_subset fun τ hτ y hy => ⟨hy.1, ?_⟩
      intro hy_int
      obtain ⟨hτ_box, hτ_not_in⟩ := Finset.mem_sdiff.mp hτ
      have hτ_real : τ ∈ arrRealizable planes R_box := (hMemCbox.mp hτ_box).1
      have hy_cl : y ∈ closure (arrRelInt planes R_box τ) := by
        rwa [← (hBaryProps τ hτ_real).2.2.2]
      obtain ⟨z, hz_int, hz_rel⟩ := mem_closure_iff.mp hy_cl (interior M₀) isOpen_interior hy_int
      exact hτ_not_in (hMemCin.mpr ⟨hτ_box, ⟨z, hz_rel, interior_subset hz_int⟩⟩)

  
  have hLineCover : ∀ σ ∈ arrRealizable planes R_box,
      arrRank planes σ ≤ 2 →
      arrBary planes R_box σ ∈ openCube3 R_box →
      ∃ (ε₀ : ℝ) (lines_σ : List (R3 × R3)),
        0 < ε₀ ∧
        Metric.ball (arrBary planes R_box σ) ε₀ ⊆ openCube3 R_box ∧
        (∀ y ∈ Metric.ball (arrBary planes R_box σ) ε₀, arrSignLe σ (arrPtSign planes y)) ∧
        (∀ y ∈ Metric.ball (arrBary planes R_box σ) ε₀ \
            {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2},
          2 ≤ arrRank planes (arrPtSign planes y)) ∧
        (∀ τ₃ ∈ arrRealizable planes R_box, arrRank planes τ₃ = 3 →
          Disjoint (arrRelInt planes R_box τ₃)
            {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2}) := by
    have hActEq : ∀ {μ : ArrSign planes.length} {x : R3} (i : Fin planes.length),
        x ∈ arrRelInt planes R_box μ → μ i = 1 →
        inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro μ x i hx hμ1
      have hsgn : arrPtSign planes x i = 1 := by rw [hx.2]; exact hμ1
      dsimp only [arrPtSign] at hsgn
      split_ifs at hsgn with hlt heq
      · exact absurd hsgn (by decide)
      · exact heq
      · exact absurd hsgn (by decide)
    have hDiffInDir : ∀ {μ₁ μ₂ : ArrSign planes.length} {x₁ x₂ : R3},
        arrSignLe μ₁ μ₂ →
        x₁ ∈ arrRelInt planes R_box μ₁ →
        x₂ ∈ arrRelInt planes R_box μ₂ →
        x₂ - x₁ ∈ arrDirSubmod planes μ₂ := by
      intro μ₁ μ₂ x₁ x₂ hle hx₁ hx₂ i hμ₂
      have hμ₁ : μ₁ i = 1 := by
        rcases hle i with heq | h1
        · rw [heq, hμ₂]
        · exact h1
      rw [inner_sub_right, hActEq i hx₂ hμ₂, hActEq i hx₁ hμ₁, sub_self]
    have hExistsOne : ∀ {μ : ArrSign planes.length},
        arrRank planes μ < 3 → ∃ i₀ : Fin planes.length, μ i₀ = 1 := by
      intro μ hlt3
      by_contra hNo
      push_neg at hNo
      have hTop : arrDirSubmod planes μ = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        intro i hi
        exact absurd hi (hNo i)
      have hRk3 : arrRank planes μ = 3 := by
        unfold arrRank
        rw [hTop, finrank_top, finrank_euclideanSpace_fin]
      omega
    have hCollinear1D : ∀ {W_sub : Submodule ℝ R3} {d v : R3},
        Module.finrank ℝ W_sub = 1 → d ∈ W_sub → d ≠ 0 → v ∈ W_sub →
        ∃ t : ℝ, v = t • d := by
      intro W_sub d v hfin hdW hd_ne hvW
      have hSpanLe : Submodule.span ℝ ({d} : Set R3) ≤ W_sub :=
        (Submodule.span_singleton_le_iff_mem d W_sub).mpr hdW
      have hFinSpan : Module.finrank ℝ (Submodule.span ℝ ({d} : Set R3)) = 1 :=
        finrank_span_singleton hd_ne
      have hEqSpan : Submodule.span ℝ ({d} : Set R3) = W_sub :=
        Submodule.eq_of_le_of_finrank_eq hSpanLe (hFinSpan.trans hfin.symm)
      have hvSpan : v ∈ Submodule.span ℝ ({d} : Set R3) := hEqSpan.symm ▸ hvW
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hvSpan
      exact ⟨t, ht.symm⟩
    have hLineNotRk3 : ∀ {q d : R3} (i₀ : Fin planes.length) (t : ℝ)
        {τ₃ : ArrSign planes.length},
        τ₃ ∈ arrRealizable planes R_box → arrRank planes τ₃ = 3 →
        inner ℝ (planes[i₀.val]'i₀.isLt).1 q = (planes[i₀.val]'i₀.isLt).2 →
        inner ℝ (planes[i₀.val]'i₀.isLt).1 d = 0 →
        q + t • d ∉ arrRelInt planes R_box τ₃ := by
      intro q d i₀ t τ₃ hτ₃ hτ₃_rk hq_eq hd_eq hx_rel
      have hx_eq : inner ℝ (planes[i₀.val]'i₀.isLt).1 (q + t • d) =
          (planes[i₀.val]'i₀.isLt).2 := by
        rw [inner_add_right, inner_smul_right, hq_eq, hd_eq, mul_zero, add_zero]
      have hsgn1 : arrPtSign planes (q + t • d) i₀ = 1 := by
        dsimp only [arrPtSign]
        rw [hx_eq, if_neg (lt_irrefl _), if_pos rfl]
      have hτ₃_1 : τ₃ i₀ = 1 := by rw [← hx_rel.2]; exact hsgn1
      exact (hRank3 τ₃ hτ₃ hτ₃_rk).1 i₀ hτ₃_1

    intro σ hσ hσ_rk hq_open
    let q : R3 := arrBary planes R_box σ
    have hq_rel : q ∈ arrRelInt planes R_box σ := (hBaryProps σ hσ).2.2.1
    obtain ⟨ε₁, hε₁, hε₁_sign, _⟩ := hLocalSign σ hσ q hq_rel
    obtain ⟨ε₂, hε₂, hε₂_cube⟩ := Metric.isOpen_iff.mp hOpenCube q hq_open
    let ε₀ : ℝ := min ε₁ ε₂
    have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
    have hB₀_cube : Metric.ball q ε₀ ⊆ openCube3 R_box :=
      Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) hε₂_cube
    have hB₀_le : ∀ y ∈ Metric.ball q ε₀, arrSignLe σ (arrPtSign planes y) :=
      fun y hy => hε₁_sign y
        ⟨Metric.ball_subset_ball (min_le_left _ _) hy, hOpenSubClosed (hB₀_cube hy)⟩

    by_cases hrk2 : arrRank planes σ = 2
    · refine ⟨ε₀, [], hε₀, hB₀_cube, hB₀_le, ?_, ?_⟩
      · intro y hy
        have hy_cl : y ∈ closedCube3 R_box := hOpenSubClosed (hB₀_cube hy.1)
        have hτ_real : arrPtSign planes y ∈ arrRealizable planes R_box := (hPtReal y hy_cl).1
        have hle : arrSignLe σ (arrPtSign planes y) := hB₀_le y hy.1
        by_cases hστ : σ = arrPtSign planes y
        · rw [← hστ]; omega
        · have hlt := hRankStrict σ hσ (arrPtSign planes y) hτ_real ⟨hle, hστ⟩
          omega
      · intro τ₃ _ _
        rw [Set.disjoint_left]
        rintro x _ ⟨l, hl, _⟩
        cases hl
    · by_cases hrk1 : arrRank planes σ = 1
      · obtain ⟨ν, hν_mem⟩ := (hBaryProps σ hσ).1
        obtain ⟨hν_real, hν_rk, hν_le_σ⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_mem
        let q_ν : R3 := arrBary planes R_box ν
        have hq_ν_rel : q_ν ∈ arrRelInt planes R_box ν := (hBaryProps ν hν_real).2.2.1
        let d₁ : R3 := q_ν - q
        have hd₁_ne : d₁ ≠ 0 := by
          intro hd0
          have hqeq : q_ν = q := sub_eq_zero.mp hd0
          have hνσ : ν = σ := by
            rw [← hq_ν_rel.2, hqeq, hq_rel.2]
          rw [hνσ] at hν_rk
          omega
        have hd₁_dir : d₁ ∈ arrDirSubmod planes σ := by
          have hsub : q - q_ν ∈ arrDirSubmod planes σ := hDiffInDir hν_le_σ hq_ν_rel hq_rel
          have hneg : -(q - q_ν) ∈ arrDirSubmod planes σ := Submodule.neg_mem _ hsub
          rwa [neg_sub] at hneg
        refine ⟨ε₀, [(q, d₁)], hε₀, hB₀_cube, hB₀_le, ?_, ?_⟩
        · intro y hy
          have hy_cl : y ∈ closedCube3 R_box := hOpenSubClosed (hB₀_cube hy.1)
          obtain ⟨hτ_real, hy_rel⟩ := hPtReal y hy_cl
          have hle : arrSignLe σ (arrPtSign planes y) := hB₀_le y hy.1
          by_contra hlt2
          have hστ : σ = arrPtSign planes y := by
            by_contra hne
            have hlt := hRankStrict σ hσ (arrPtSign planes y) hτ_real ⟨hle, hne⟩
            omega
          have hy_rel_σ : y ∈ arrRelInt planes R_box σ := hστ ▸ hy_rel
          have hy_dir : y - q ∈ arrDirSubmod planes σ :=
            hDiffInDir (hLe_refl σ) hq_rel hy_rel_σ
          obtain ⟨t, ht⟩ := hCollinear1D hrk1 hd₁_dir hd₁_ne hy_dir
          have hyeq : y = q + t • d₁ := by
            calc y = q + (y - q) := by abel
              _ = q + t • d₁ := by rw [ht]
          exact hy.2 ⟨(q, d₁), List.mem_singleton.mpr rfl, t, hyeq⟩
        · intro τ₃ hτ₃ hτ₃_rk
          obtain ⟨i₀, hi₀⟩ := hExistsOne (show arrRank planes σ < 3 by omega)
          rw [Set.disjoint_left]
          rintro x hx_rel ⟨l, hl, t, rfl⟩
          rw [List.mem_singleton] at hl
          rw [hl] at hx_rel
          exact hLineNotRk3 i₀ t hτ₃ hτ₃_rk (hActEq i₀ hq_rel hi₀) (hd₁_dir i₀ hi₀) hx_rel
      · have hrk0 : arrRank planes σ = 0 := by omega
        let E₁_σ : Finset (ArrSign planes.length) :=
          @Finset.filter _
            (fun τ₁ : ArrSign planes.length => arrRank planes τ₁ = 1 ∧ arrSignLe σ τ₁)
            (Classical.decPred _) (arrRealizable planes R_box)
        have hMemE1 : ∀ {τ₁ : ArrSign planes.length},
            τ₁ ∈ E₁_σ ↔ τ₁ ∈ arrRealizable planes R_box ∧
              (arrRank planes τ₁ = 1 ∧ arrSignLe σ τ₁) :=
          fun {_} => @Finset.mem_filter _ _ (Classical.decPred _) _ _
        let lines_σ : List (R3 × R3) :=
          E₁_σ.toList.map (fun τ₁ => (q, arrBary planes R_box τ₁ - q))
        have hE1_ne : E₁_σ.Nonempty := by
          let e₀ : R3 := arrAxisVec 0
          have he₀_ne : e₀ ≠ 0 := by
            intro h0
            have h00 : e₀ 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
            simp [e₀, arrAxisVec, BraidClosure.mkR3] at h00
          have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
          let t₀ : ℝ := (ε₀ / 2) / ‖e₀‖
          have ht₀_pos : 0 < t₀ := div_pos (by linarith) he₀_pos
          let z : R3 := q + t₀ • e₀
          have hz_ball : z ∈ Metric.ball q ε₀ := by
            rw [Metric.mem_ball, dist_eq_norm, show z - q = t₀ • e₀ by dsimp only [z]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
            have hmul : t₀ * ‖e₀‖ = ε₀ / 2 := div_mul_cancel₀ (ε₀ / 2) (ne_of_gt he₀_pos)
            linarith
          have hz_ne_q : z ≠ q := by
            intro hzeq
            have hsmul0 : t₀ • e₀ = 0 := by
              calc t₀ • e₀ = z - q := by dsimp only [z]; abel
                _ = 0 := by rw [hzeq, sub_self]
            exact smul_ne_zero (ne_of_gt ht₀_pos) he₀_ne hsmul0
          have hz_cl : z ∈ closedCube3 R_box := hOpenSubClosed (hB₀_cube hz_ball)
          obtain ⟨hτz_real, hz_rel⟩ := hPtReal z hz_cl
          have hσ_le_τz : arrSignLe σ (arrPtSign planes z) := hB₀_le z hz_ball
          have hσ_ne_τz : σ ≠ arrPtSign planes z := by
            intro heq
            have hz_σ : z ∈ arrRelInt planes R_box σ := heq.symm ▸ hz_rel
            rw [(hRank0 σ hσ hrk0).1, Set.mem_singleton_iff] at hz_σ
            exact hz_ne_q hz_σ
          have hσ_lt_τz : arrSignLt σ (arrPtSign planes z) := ⟨hσ_le_τz, hσ_ne_τz⟩
          have hrk_pos : 0 < arrRank planes (arrPtSign planes z) := by
            have hlt := hRankStrict σ hσ (arrPtSign planes z) hτz_real hσ_lt_τz
            omega
          have hrk_le3 : arrRank planes (arrPtSign planes z) ≤ 3 :=
            (hFaceProps (arrPtSign planes z) hτz_real).1
          by_cases h1 : arrRank planes (arrPtSign planes z) = 1
          · exact ⟨arrPtSign planes z, hMemE1.mpr ⟨hτz_real, h1, hσ_le_τz⟩⟩
          · by_cases h2 : arrRank planes (arrPtSign planes z) = 2
            · obtain ⟨τ₁, hτ₁_real, hσ_le_τ₁, _, hrk_τ₁⟩ :=
                hCoatomBetw σ hσ (arrPtSign planes z) hτz_real hσ_lt_τz (by omega)
              exact ⟨τ₁, hMemE1.mpr ⟨hτ₁_real, by omega, hσ_le_τ₁⟩⟩
            · have h3 : arrRank planes (arrPtSign planes z) = 3 := by omega
              obtain ⟨τ₂, hτ₂_real, hσ_le_τ₂, _, hrk_τ₂⟩ :=
                hCoatomBetw σ hσ (arrPtSign planes z) hτz_real hσ_lt_τz (by omega)
              have hrk_τ₂_eq : arrRank planes τ₂ = 2 := by omega
              have hσ_ne_τ₂ : σ ≠ τ₂ := by
                intro heq
                rw [heq] at hrk0
                omega
              obtain ⟨τ₁, hτ₁_real, hσ_le_τ₁, _, hrk_τ₁⟩ :=
                hCoatomBetw σ hσ τ₂ hτ₂_real ⟨hσ_le_τ₂, hσ_ne_τ₂⟩ (by omega)
              exact ⟨τ₁, hMemE1.mpr ⟨hτ₁_real, by omega, hσ_le_τ₁⟩⟩
        have hq_in_L : q ∈ {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2} := by
          obtain ⟨τ₁, hτ₁⟩ := hE1_ne
          refine ⟨(q, arrBary planes R_box τ₁ - q),
            List.mem_map.mpr ⟨τ₁, Finset.mem_toList.mpr hτ₁, rfl⟩, 0, ?_⟩
          simp
        refine ⟨ε₀, lines_σ, hε₀, hB₀_cube, hB₀_le, ?_, ?_⟩
        · intro y hy
          have hy_cl : y ∈ closedCube3 R_box := hOpenSubClosed (hB₀_cube hy.1)
          obtain ⟨hτ_real, hy_rel⟩ := hPtReal y hy_cl
          have hle : arrSignLe σ (arrPtSign planes y) := hB₀_le y hy.1
          by_contra hlt2
          by_cases hrkτ0 : arrRank planes (arrPtSign planes y) = 0
          · have hστ : σ = arrPtSign planes y := by
              by_contra hne
              have hlt := hRankStrict σ hσ (arrPtSign planes y) hτ_real ⟨hle, hne⟩
              omega
            have hy_rel_σ : y ∈ arrRelInt planes R_box σ := hστ.symm ▸ hy_rel
            rw [(hRank0 σ hσ hrk0).1, Set.mem_singleton_iff] at hy_rel_σ
            exact hy.2 (hy_rel_σ ▸ hq_in_L)
          · have hrkτ1 : arrRank planes (arrPtSign planes y) = 1 := by omega
            let τ := arrPtSign planes y
            have hτ_E1 : τ ∈ E₁_σ := hMemE1.mpr ⟨hτ_real, hrkτ1, hle⟩
            let q_τ : R3 := arrBary planes R_box τ
            have hq_τ_rel : q_τ ∈ arrRelInt planes R_box τ := (hBaryProps τ hτ_real).2.2.1
            let d_τ : R3 := q_τ - q
            have hd_τ_ne : d_τ ≠ 0 := by
              intro hd0
              have hqeq : q_τ = q := sub_eq_zero.mp hd0
              have hτσ : τ = σ := by
                rw [← hq_τ_rel.2, hqeq, hq_rel.2]
              change arrRank planes τ = 1 at hrkτ1
              rw [hτσ] at hrkτ1
              omega
            have hd_τ_dir : d_τ ∈ arrDirSubmod planes τ := hDiffInDir hle hq_rel hq_τ_rel
            have hy_dir : y - q ∈ arrDirSubmod planes τ := hDiffInDir hle hq_rel hy_rel
            obtain ⟨t, ht⟩ := hCollinear1D hrkτ1 hd_τ_dir hd_τ_ne hy_dir
            have hyeq : y = q + t • d_τ := by
              calc y = q + (y - q) := by abel
                _ = q + t • d_τ := by rw [ht]
            exact hy.2 ⟨(q, d_τ),
              List.mem_map.mpr ⟨τ, Finset.mem_toList.mpr hτ_E1, rfl⟩, t, hyeq⟩
        · intro τ₃ hτ₃ hτ₃_rk
          rw [Set.disjoint_left]
          rintro x hx_rel ⟨l, hl, t, rfl⟩
          rcases List.mem_map.mp hl with ⟨τ₁, hτ₁_list, rfl⟩
          obtain ⟨hτ₁_real, hτ₁_rk1, hσ_le_τ₁⟩ := hMemE1.mp (Finset.mem_toList.mp hτ₁_list)
          obtain ⟨i₀, hi₀⟩ := hExistsOne (show arrRank planes τ₁ < 3 by omega)
          have hσ_i₀ : σ i₀ = 1 := by
            rcases hσ_le_τ₁ i₀ with heq | h1
            · rw [heq, hi₀]
            · exact h1
          have hd_dir : arrBary planes R_box τ₁ - q ∈ arrDirSubmod planes τ₁ :=
            hDiffInDir hσ_le_τ₁ hq_rel (hBaryProps τ₁ hτ₁_real).2.2.1
          exact hLineNotRk3 i₀ t hτ₃ hτ₃_rk (hActEq i₀ hq_rel hσ_i₀) (hd_dir i₀ hi₀) hx_rel

  
  have hPuncturedConn : ∀ (σ : ArrSign planes.length) (W : Set R3)
      (lines_σ : List (R3 × R3)) (chSet : Finset (ArrSign planes.length)),
      σ ∈ arrRealizable planes R_box →
      arrBary planes R_box σ ∈ openCube3 R_box →
      IsOpen W →
      IsPreconnected W →
      W ⊆ openCube3 R_box →
      (∀ y ∈ W, arrSignLe σ (arrPtSign planes y)) →
      (∀ y ∈ W \ {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2},
        2 ≤ arrRank planes (arrPtSign planes y)) →
      (∀ τ₃ ∈ arrRealizable planes R_box, arrRank planes τ₃ = 3 →
        Disjoint (arrRelInt planes R_box τ₃)
          {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2}) →
      (∀ τ₃ ∈ chSet, τ₃ ∈ arrRealizable planes R_box ∧ arrRank planes τ₃ = 3) →
      (∀ τ₃ ∈ chSet, arrSignLe σ τ₃ → (W ∩ arrRelInt planes R_box τ₃).Nonempty) →
      (∀ y ∈ W \ {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2},
        ∀ τ₃ ∈ arrRealizable planes R_box, arrRank planes τ₃ = 3 →
          arrSignLe (arrPtSign planes y) τ₃ → τ₃ ∈ chSet) →
      IsChamberGraphConn planes R_box chSet σ := by
    intro σ W lines_σ chSet hσ hq_open hW_open hW_preconn hW_cube hW_le hW_rk2
      hDisj_L hCh_rk3 hMeet hClosedUp
    intro a ha_ch b hb_ch ha_le hb_le
    let adj : ArrSign planes.length → ArrSign planes.length → Prop := fun x y =>
      x ∈ chSet ∧ y ∈ chSet ∧
      ∃ τ₂ ∈ arrRealizable planes R_box,
        arrRank planes τ₂ = 2 ∧ arrSignLe σ τ₂ ∧ arrSignLe τ₂ x ∧ arrSignLe τ₂ y
    let C_σ : Finset (ArrSign planes.length) :=
      @Finset.filter _ (fun c : ArrSign planes.length => arrSignLe σ c)
        (Classical.decPred _) chSet
    let R_set : Finset (ArrSign planes.length) :=
      @Finset.filter _ (fun c : ArrSign planes.length => Relation.ReflTransGen adj a c)
        (Classical.decPred _) C_σ
    let U_set : Finset (ArrSign planes.length) := C_σ \ R_set
    have hMemCσ : ∀ {c : ArrSign planes.length}, c ∈ C_σ ↔ c ∈ chSet ∧ arrSignLe σ c :=
      fun {_} => @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hMemR : ∀ {c : ArrSign planes.length},
        c ∈ R_set ↔ c ∈ C_σ ∧ Relation.ReflTransGen adj a c :=
      fun {_} => @Finset.mem_filter _ _ (Classical.decPred _) _ _

    have ha_C : a ∈ C_σ := hMemCσ.mpr ⟨ha_ch, ha_le⟩
    have hb_C : b ∈ C_σ := hMemCσ.mpr ⟨hb_ch, hb_le⟩
    have ha_R : a ∈ R_set := hMemR.mpr ⟨ha_C, Relation.ReflTransGen.refl⟩

    let L_set : Set R3 := {x : R3 | ∃ l ∈ lines_σ, ∃ t : ℝ, x = l.1 + t • l.2}
    let W' : Set R3 := W \ L_set
    have hW'_preconn : IsPreconnected W' := hAvoidLines W lines_σ hW_open hW_preconn

    let F_R : Set R3 := ⋃ c ∈ R_set, arrClosedFace planes R_box c
    let F_U : Set R3 := ⋃ c ∈ U_set, arrClosedFace planes R_box c
    have hClosed_FR : IsClosed F_R :=
      R_set.finite_toSet.isClosed_biUnion
        (fun c hc => (hFaceProps c (hCh_rk3 c (hMemCσ.mp (hMemR.mp hc).1).1).1).2.1.isClosed)
    have hClosed_FU : IsClosed F_U :=
      U_set.finite_toSet.isClosed_biUnion
        (fun c hc => (hFaceProps c (hCh_rk3 c (hMemCσ.mp (Finset.mem_sdiff.mp hc).1).1).1).2.1.isClosed)

    have hDichotomy : ∀ y ∈ W', (y ∈ F_R ∧ y ∉ F_U) ∨ (y ∈ F_U ∧ y ∉ F_R) := by
      intro y hy
      have hy_cl : y ∈ closedCube3 R_box := hOpenSubClosed (hW_cube hy.1)
      let τ := arrPtSign planes y
      have hτ_real : τ ∈ arrRealizable planes R_box := (hPtReal y hy_cl).1
      have hσ_le_τ : arrSignLe σ τ := hW_le y hy.1
      have hrk_ge2 : 2 ≤ arrRank planes τ := hW_rk2 y hy
      have hrk_le3 : arrRank planes τ ≤ 3 := (hFaceProps τ hτ_real).1
      by_cases hτ3 : arrRank planes τ = 3
      · have hτ_ch : τ ∈ chSet := hClosedUp y hy τ hτ_real hτ3 (hLe_refl τ)
        have hτ_C : τ ∈ C_σ := hMemCσ.mpr ⟨hτ_ch, hσ_le_τ⟩
        have hy_face_τ : y ∈ arrClosedFace planes R_box τ :=
          (hClosedChar τ hτ_real y hy_cl).mpr (hLe_refl τ)
        have hUniqueC : ∀ {c : ArrSign planes.length}, c ∈ C_σ →
            y ∈ arrClosedFace planes R_box c → c = τ := by
          intro c hc hy_c
          obtain ⟨hc_real, hc_rk3⟩ := hCh_rk3 c (hMemCσ.mp hc).1
          have hτ_le_c : arrSignLe τ c := (hClosedChar c hc_real y hy_cl).mp hy_c
          by_contra hne
          have hlt := hRankStrict τ hτ_real c hc_real ⟨hτ_le_c, Ne.symm hne⟩
          omega
        by_cases hτR : τ ∈ R_set
        · refine Or.inl ⟨?_, ?_⟩
          · simp only [F_R, Set.mem_iUnion, exists_prop]
            exact ⟨τ, hτR, hy_face_τ⟩
          · simp only [F_U, Set.mem_iUnion, exists_prop]
            rintro ⟨c, hcU, hy_c⟩
            obtain ⟨hc_C, hc_nR⟩ := Finset.mem_sdiff.mp hcU
            exact hc_nR (hUniqueC hc_C hy_c ▸ hτR)
        · refine Or.inr ⟨?_, ?_⟩
          · simp only [F_U, Set.mem_iUnion, exists_prop]
            exact ⟨τ, Finset.mem_sdiff.mpr ⟨hτ_C, hτR⟩, hy_face_τ⟩
          · simp only [F_R, Set.mem_iUnion, exists_prop]
            rintro ⟨c, hcR, hy_c⟩
            exact hτR (hUniqueC (hMemR.mp hcR).1 hy_c ▸ hcR)
      · have hτ2 : arrRank planes τ = 2 := by omega
        have hqτ_open : arrBary planes R_box τ ∈ openCube3 R_box :=
          hBaryOpenUp σ hσ τ hτ_real hσ_le_τ hq_open
        let S_top := @Finset.filter _
          (fun τ₃ : ArrSign planes.length => arrRank planes τ₃ = 3 ∧ arrSignLe τ τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)
        have hCard2 : S_top.card = 2 := hCard23 τ hτ_real hτ2 hqτ_open
        obtain ⟨c₀, hc₀_S⟩ := Finset.card_pos.mp (show 0 < S_top.card by omega)
        obtain ⟨hc₀_real, hc₀_rk3, hτ_le_c₀⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc₀_S
        have hc₀_ch : c₀ ∈ chSet := hClosedUp y hy c₀ hc₀_real hc₀_rk3 hτ_le_c₀
        have hc₀_C : c₀ ∈ C_σ := hMemCσ.mpr ⟨hc₀_ch, hLe_trans σ τ c₀ hσ_le_τ hτ_le_c₀⟩
        have hy_c₀ : y ∈ arrClosedFace planes R_box c₀ :=
          (hClosedChar c₀ hc₀_real y hy_cl).mpr hτ_le_c₀
        by_cases hc₀R : c₀ ∈ R_set
        · refine Or.inl ⟨?_, ?_⟩
          · simp only [F_R, Set.mem_iUnion, exists_prop]
            exact ⟨c₀, hc₀R, hy_c₀⟩
          · simp only [F_U, Set.mem_iUnion, exists_prop]
            rintro ⟨c, hcU, hy_c⟩
            obtain ⟨hc_C, hc_nR⟩ := Finset.mem_sdiff.mp hcU
            have hc_ch : c ∈ chSet := (hMemCσ.mp hc_C).1
            have hc_real : c ∈ arrRealizable planes R_box := (hCh_rk3 c hc_ch).1
            have hτ_le_c : arrSignLe τ c := (hClosedChar c hc_real y hy_cl).mp hy_c
            have hadj : adj c₀ c :=
              ⟨hc₀_ch, hc_ch, τ, hτ_real, hτ2, hσ_le_τ, hτ_le_c₀, hτ_le_c⟩
            exact hc_nR (hMemR.mpr ⟨hc_C,
              Relation.ReflTransGen.tail (hMemR.mp hc₀R).2 hadj⟩)
        · refine Or.inr ⟨?_, ?_⟩
          · simp only [F_U, Set.mem_iUnion, exists_prop]
            exact ⟨c₀, Finset.mem_sdiff.mpr ⟨hc₀_C, hc₀R⟩, hy_c₀⟩
          · simp only [F_R, Set.mem_iUnion, exists_prop]
            rintro ⟨c, hcR, hy_c⟩
            obtain ⟨hc_C, hReach_c⟩ := hMemR.mp hcR
            have hc_ch : c ∈ chSet := (hMemCσ.mp hc_C).1
            have hc_real : c ∈ arrRealizable planes R_box := (hCh_rk3 c hc_ch).1
            have hτ_le_c : arrSignLe τ c := (hClosedChar c hc_real y hy_cl).mp hy_c
            have hadj : adj c c₀ :=
              ⟨hc_ch, hc₀_ch, τ, hτ_real, hτ2, hσ_le_τ, hτ_le_c, hτ_le_c₀⟩
            exact hc₀R (hMemR.mpr ⟨hc₀_C,
              Relation.ReflTransGen.tail hReach_c hadj⟩)

    have hW'_union : W' ⊆ F_R ∪ F_U := by
      intro y hy
      rcases hDichotomy y hy with ⟨hR, _⟩ | ⟨hU, _⟩
      · exact Or.inl hR
      · exact Or.inr hU
    have hW'_disj : W' ∩ (F_R ∩ F_U) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro y ⟨hyW', hyR, hyU⟩
      rcases hDichotomy y hyW' with ⟨_, hnU⟩ | ⟨_, hnR⟩
      · exact hnU hyU
      · exact hnR hyR
    have hSubOr : W' ⊆ F_R ∨ W' ⊆ F_U :=
      isPreconnected_iff_subset_of_disjoint_closed.mp hW'_preconn
        F_R F_U hClosed_FR hClosed_FU hW'_union hW'_disj

    obtain ⟨z_a, hza_W, hza_rel⟩ := hMeet a ha_ch ha_le
    obtain ⟨ha_real, ha_rk3⟩ := hCh_rk3 a ha_ch
    have hza_W' : z_a ∈ W' :=
      ⟨hza_W, Set.disjoint_left.mp (hDisj_L a ha_real ha_rk3) hza_rel⟩
    have hza_FR : z_a ∈ F_R := by
      simp only [F_R, Set.mem_iUnion, exists_prop]
      exact ⟨a, ha_R, hRelSubClosedFace ha_real hza_rel⟩
    have hW'_sub_FR : W' ⊆ F_R := by
      rcases hSubOr with hFR | hFU
      · exact hFR
      · exfalso
        have hmem_empty : z_a ∈ W' ∩ (F_R ∩ F_U) := ⟨hza_W', hza_FR, hFU hza_W'⟩
        rw [hW'_disj] at hmem_empty
        exact hmem_empty

    obtain ⟨z_b, hzb_W, hzb_rel⟩ := hMeet b hb_ch hb_le
    obtain ⟨hb_real, hb_rk3⟩ := hCh_rk3 b hb_ch
    have hzb_W' : z_b ∈ W' :=
      ⟨hzb_W, Set.disjoint_left.mp (hDisj_L b hb_real hb_rk3) hzb_rel⟩
    have hzb_FR : z_b ∈ F_R := hW'_sub_FR hzb_W'
    simp only [F_R, Set.mem_iUnion, exists_prop] at hzb_FR
    rcases hzb_FR with ⟨c, hcR, hzb_c⟩
    obtain ⟨hc_real, hc_rk3⟩ := hCh_rk3 c (hMemCσ.mp (hMemR.mp hcR).1).1
    have hb_le_c : arrSignLe b c := by
      have h1 := (hClosedChar c hc_real z_b hzb_rel.1).mp hzb_c
      rwa [hzb_rel.2] at h1
    have hbc_eq : b = c := by
      by_contra hne
      have hlt := hRankStrict b hb_real c hc_real ⟨hb_le_c, hne⟩
      omega
    exact (hMemR.mp (hbc_eq ▸ hcR)).2

  
  refine ⟨chambers_in, chambers_out, hChIn_ne, hDisj_ch, hUnion_ch, hM₀_eq_Uin, hExt_eq_Uout,
    fun τ hτ => (hInProps τ hτ).2.1, ?_, ?_⟩
  · 
    intro σ hσ hσ_rk hq_open
    let q : R3 := arrBary planes R_box σ
    have hq_cl : q ∈ closedCube3 R_box := hOpenSubClosed hq_open
    have hq_rel : q ∈ arrRelInt planes R_box σ := (hBaryProps σ hσ).2.2.1
    refine ⟨?_, ?_⟩
    · by_cases hq_int : q ∈ interior M₀
      · have hq_Uin : q ∈ U_in := hIntM₀_sub_Uin hq_int
        simp only [U_in, Set.mem_iUnion, exists_prop] at hq_Uin
        rcases hq_Uin with ⟨τ₃, hτ₃_in, hq_face⟩
        have hτ₃_box : τ₃ ∈ chambers_box := hCin_sub hτ₃_in
        have hle := (hClosedChar τ₃ (hMemCbox.mp hτ₃_box).1 q hq_cl).mp hq_face
        rw [hq_rel.2] at hle
        exact ⟨τ₃, hτ₃_box, hle⟩
      · have hq_Uout : q ∈ U_out := by
          rw [← hExt_eq_Uout]
          exact ⟨hq_cl, hq_int⟩
        simp only [U_out, Set.mem_iUnion, exists_prop] at hq_Uout
        rcases hq_Uout with ⟨τ₃, hτ₃_out, hq_face⟩
        have hτ₃_box : τ₃ ∈ chambers_box := (Finset.mem_sdiff.mp hτ₃_out).1
        have hle := (hClosedChar τ₃ (hMemCbox.mp hτ₃_box).1 q hq_cl).mp hq_face
        rw [hq_rel.2] at hle
        exact ⟨τ₃, hτ₃_box, hle⟩
    · obtain ⟨ε₀, lines_σ, hε₀, hB₀_cube, hB₀_le, hB₀_rk2, hDisj_L⟩ :=
        hLineCover σ hσ hσ_rk hq_open
      exact hPuncturedConn σ (Metric.ball q ε₀) lines_σ chambers_box
        hσ hq_open Metric.isOpen_ball (convex_ball q ε₀).isPreconnected
        hB₀_cube hB₀_le hB₀_rk2 hDisj_L
        (fun _ hτ₃ => hMemCbox.mp hτ₃)
        (fun τ₃ hτ₃ hle => hBaryMeet hσ (hMemCbox.mp hτ₃).1 hle
          Metric.isOpen_ball (Metric.mem_ball_self hε₀))
        (fun _ _ τ₃ hτ₃_real hτ₃_rk3 _ => hMemCbox.mpr ⟨hτ₃_real, hτ₃_rk3⟩)
  · 
    intro σ hσ_act hσ_rk
    obtain ⟨hσ_real, ⟨τ_in₀, hτ_in₀, hσ_le_in₀⟩⟩ :=
      ((hCombBundle chambers_in hChIn_ne hChIn_rk3).1 σ).mp hσ_act
    let q : R3 := arrBary planes R_box σ
    have hq_rel : q ∈ arrRelInt planes R_box σ := (hBaryProps σ hσ_real).2.2.1
    have hq_open : q ∈ openCube3 R_box := by
      have hq_face_σ : q ∈ arrClosedFace planes R_box σ := hRelSubClosedFace hσ_real hq_rel
      have hq_face_in₀ : q ∈ arrClosedFace planes R_box τ_in₀ :=
        ((hSubIff σ hσ_real τ_in₀ (hChIn_rk3 τ_in₀ hτ_in₀).1).mpr hσ_le_in₀) hq_face_σ
      exact (hInProps τ_in₀ hτ_in₀).2.1 hq_face_in₀
    refine ⟨?_, ?_⟩
    · 
      intro hq_int τ₃ hτ₃_box hle
      obtain ⟨z, hz_int, hz_rel⟩ :=
        hBaryMeet hσ_real (hMemCbox.mp hτ₃_box).1 hle isOpen_interior hq_int
      exact hMemCin.mpr ⟨hτ₃_box, ⟨z, hz_rel, interior_subset hz_int⟩⟩
    · 
      intro hq_bdry
      have hq_cl : q ∈ closedCube3 R_box := hOpenSubClosed hq_open
      have hExOut : ∃ τ₃ ∈ chambers_out, arrSignLe σ τ₃ := by
        have hq_Uout : q ∈ U_out := by
          rw [← hExt_eq_Uout]
          exact ⟨hq_cl, hq_bdry.2⟩
        simp only [U_out, Set.mem_iUnion, exists_prop] at hq_Uout
        rcases hq_Uout with ⟨τ₃, hτ₃_out, hq_face⟩
        have hle := (hClosedChar τ₃ (hChOut_rk3 τ₃ hτ₃_out).1 q hq_cl).mp hq_face
        rw [hq_rel.2] at hle
        exact ⟨τ₃, hτ₃_out, hle⟩
      refine ⟨⟨τ_in₀, hτ_in₀, hσ_le_in₀⟩, hExOut, ?_⟩
      intro _hσ_rk1
      obtain ⟨ε₀, lines_σ, hε₀, hB₀_cube, hB₀_le, hB₀_rk2, hDisj_L⟩ :=
        hLineCover σ hσ_real hσ_rk hq_open
      obtain ⟨V, hV_open, hq_V, hV_ball, _, hPre_in, _, hPre_out⟩ :=
        hLocalBdry q hq_bdry ε₀ hε₀
      refine ⟨?_, ?_⟩
      · 
        refine hPuncturedConn σ (V ∩ interior M₀) lines_σ chambers_in
          hσ_real hq_open (hV_open.inter isOpen_interior) hPre_in
          (fun y hy => hB₀_cube (hV_ball hy.1))
          (fun y hy => hB₀_le y (hV_ball hy.1))
          (fun y hy => hB₀_rk2 y ⟨hV_ball hy.1.1, hy.2⟩)
          hDisj_L hChIn_rk3 ?_ ?_
        · intro τ₃ hτ₃ hle
          obtain ⟨z, hz_V, hz_rel⟩ :=
            hBaryMeet hσ_real (hChIn_rk3 τ₃ hτ₃).1 hle hV_open hq_V
          exact ⟨z, ⟨hz_V, (hInProps τ₃ hτ₃).2.2 hz_rel⟩, hz_rel⟩
        · intro y hy τ₃ hτ₃_real hτ₃_rk3 hle
          have hy_cl : y ∈ closedCube3 R_box := hOpenSubClosed (hB₀_cube (hV_ball hy.1.1))
          have hy_face : y ∈ arrClosedFace planes R_box τ₃ :=
            (hClosedChar τ₃ hτ₃_real y hy_cl).mpr hle
          rw [(hBaryProps τ₃ hτ₃_real).2.2.2] at hy_face
          obtain ⟨z, hz_int, hz_rel⟩ :=
            mem_closure_iff.mp hy_face (interior M₀) isOpen_interior hy.1.2
          exact hMemCin.mpr ⟨hMemCbox.mpr ⟨hτ₃_real, hτ₃_rk3⟩,
            ⟨z, hz_rel, interior_subset hz_int⟩⟩
      · 
        refine hPuncturedConn σ (V \ M₀) lines_σ chambers_out
          hσ_real hq_open (hV_open.sdiff hComp_M₀.isClosed) hPre_out
          (fun y hy => hB₀_cube (hV_ball hy.1))
          (fun y hy => hB₀_le y (hV_ball hy.1))
          (fun y hy => hB₀_rk2 y ⟨hV_ball hy.1.1, hy.2⟩)
          hDisj_L hChOut_rk3 ?_ ?_
        · intro τ₃ hτ₃ hle
          obtain ⟨z, hz_V, hz_rel⟩ :=
            hBaryMeet hσ_real (hChOut_rk3 τ₃ hτ₃).1 hle hV_open hq_V
          obtain ⟨hτ₃_box, hτ₃_not_in⟩ := Finset.mem_sdiff.mp hτ₃
          have hz_nM : z ∉ M₀ :=
            fun hzM => hτ₃_not_in (hMemCin.mpr ⟨hτ₃_box, ⟨z, hz_rel, hzM⟩⟩)
          exact ⟨z, ⟨hz_V, hz_nM⟩, hz_rel⟩
        · intro y hy τ₃ hτ₃_real hτ₃_rk3 hle
          have hy_cl : y ∈ closedCube3 R_box := hOpenSubClosed (hB₀_cube (hV_ball hy.1.1))
          have hy_face : y ∈ arrClosedFace planes R_box τ₃ :=
            (hClosedChar τ₃ hτ₃_real y hy_cl).mpr hle
          have hτ₃_not_in : τ₃ ∉ chambers_in :=
            fun h_in => hy.1.2 ((hInProps τ₃ h_in).1 hy_face)
          exact Finset.mem_sdiff.mpr ⟨hMemCbox.mpr ⟨hτ₃_real, hτ₃_rk3⟩, hτ₃_not_in⟩

