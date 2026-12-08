import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part133

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epzlo_surf2_subdiv_conn_and_counts : ∀ (n m : ℕ) (tris₀ : List (Finset (Fin n))) (C_ann : Finset (Fin n))
      (N₂ : ℕ) (supp : Fin N₂ → Finset (Fin C_ann.card))
      (F_of : Finset (Fin n) → ℕ)
      (lkTris : List (Finset (Fin m)))
      (liftV : Fin n → Fin m),
      (∀ u : Fin N₂, 1 ≤ (supp u).card ∧ (supp u).card ≤ 3) →
      (∀ i : Fin C_ann.card,
        (Finset.univ.filter (fun u : Fin N₂ => supp u = {i})).card = 1) →
      (let vAnn : Fin C_ann.card → Fin n := fun i => (C_ann.equivFin.symm i).1
       let E_C : Finset (Finset (Fin n)) := (surf2Edges n tris₀).filter (fun e => e ⊆ C_ann)
       let E_C_bdry : Finset (Finset (Fin n)) :=
         (surf2BdryEdges n tris₀).filter (fun e => e ⊆ C_ann)
       let w_tri : Finset (Fin n) → ℕ := fun g =>
         (Finset.univ.filter (fun u : Fin N₂ =>
           (supp u).card = 3 ∧ (supp u).image vAnn = g)).card
       let w_edge : Finset (Fin n) → ℕ := fun e =>
         (Finset.univ.filter (fun u : Fin N₂ => (supp u).image vAnn = e)).card
       let U_in : Finset (Fin N₂) :=
         Finset.univ.filter (fun u : Fin N₂ => ∃ g ∈ tris₀, (supp u).image vAnn ⊆ g)
       (∀ g ∈ tris₀,
         F_of g = 1 + 2 * w_tri g + ∑ e ∈ E_C, if e ⊆ g then w_edge e else 0) →
       (∀ g ∈ tris₀, ∀ z₁ ∈ g, ∀ z₂ ∈ g,
         liftV z₁ ∈ surf2Verts m lkTris ∧
         Relation.ReflTransGen (fun a b => ∃ g' ∈ lkTris, a ∈ g' ∧ b ∈ g')
           (liftV z₁) (liftV z₂)) →
       (∀ q ∈ surf2Verts m lkTris, ∃ z ∈ surf2Verts n tris₀,
         Relation.ReflTransGen (fun a b => ∃ g' ∈ lkTris, a ∈ g' ∧ b ∈ g')
           q (liftV z)) →
       (IsSimpleGraphConn (surf2Verts n tris₀) tris₀ →
         IsSimpleGraphConn (surf2Verts m lkTris) lkTris) ∧
       (IsClosedCombSurf2 n tris₀ →
         ((surf2Verts n tris₀).card : ℤ) - ((surf2Edges n tris₀).card : ℤ) +
           (tris₀.length : ℤ) = 2 →
         (tris₀.map F_of).sum + 4 = 2 * (((surf2Verts n tris₀) \ C_ann).card + U_in.card)) ∧
       (IsCombDisk2 n tris₀ →
         (tris₀.map F_of).sum + ((surf2BdryEdges n tris₀).card + ∑ e ∈ E_C_bdry, w_edge e) + 2 =
           2 * (((surf2Verts n tris₀) \ C_ann).card + U_in.card))) :=
by
  intro n m tris₀ C_ann N₂ supp F_of lkTris liftV hSupp_card hSupp_sing
    vAnn E_C E_C_bdry w_tri w_edge U_in hF_of hLift_step hReach_base
  have hConn_part :
      IsSimpleGraphConn (surf2Verts n tris₀) tris₀ →
        IsSimpleGraphConn (surf2Verts m lkTris) lkTris := by
    let R₀ : Fin n → Fin n → Prop := fun a b => ∃ g ∈ tris₀, a ∈ g ∧ b ∈ g
    let R' : Fin m → Fin m → Prop := fun a b => ∃ g' ∈ lkTris, a ∈ g' ∧ b ∈ g'
    have hSymm_R' : ∀ {x y : Fin m},
        Relation.ReflTransGen R' x y → Relation.ReflTransGen R' y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨g', hg', hb, hc⟩
        exact Relation.ReflTransGen.head ⟨g', hg', hc, hb⟩ ih
    have hLift_walk : ∀ {z₁ z₂ : Fin n},
        Relation.ReflTransGen R₀ z₁ z₂ → Relation.ReflTransGen R' (liftV z₁) (liftV z₂) := by
      intro z₁ z₂ hRel
      induction hRel using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hstep _ ih =>
        rcases hstep with ⟨g, hg, ha, hb⟩
        exact ((hLift_step g hg a ha b hb).2).trans ih
    intro hConn₀
    refine ⟨?_, ?_⟩
    · obtain ⟨z₀, hz₀⟩ := hConn₀.1
      rcases Finset.mem_filter.mp hz₀ with ⟨_, g₀, hg₀, hz₀_g₀⟩
      exact ⟨liftV z₀, (hLift_step g₀ hg₀ z₀ hz₀_g₀ z₀ hz₀_g₀).1⟩
    · intro q₁ hq₁ q₂ hq₂
      obtain ⟨z₁, hz₁, hq₁_z₁⟩ := hReach_base q₁ hq₁
      obtain ⟨z₂, hz₂, hq₂_z₂⟩ := hReach_base q₂ hq₂
      exact (hq₁_z₁.trans (hLift_walk (hConn₀.2 z₁ hz₁ z₂ hz₂))).trans (hSymm_R' hq₂_z₂)
  have hvAnn_inj : Function.Injective vAnn := by
    intro i j hij
    exact C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hVert_master :
      (∀ g ∈ tris₀, g.card = 3) →
        ((surf2Verts n tris₀) \ C_ann).card + U_in.card =
          (surf2Verts n tris₀).card +
            (∑ g ∈ tris₀.toFinset, w_tri g) +
            (∑ e ∈ E_C, w_edge e) := by
    intro hCard3
    let U₁ : Finset (Fin N₂) := U_in.filter (fun u => (supp u).card = 1)
    let U₂ : Finset (Fin N₂) := U_in.filter (fun u => (supp u).card = 2)
    let U₃ : Finset (Fin N₂) := U_in.filter (fun u => (supp u).card = 3)
    have hU_union : U_in = (U₁ ∪ U₂) ∪ U₃ := by
      ext u
      simp only [U₁, U₂, U₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have h13 := hSupp_card u
        have hcases : (supp u).card = 1 ∨ (supp u).card = 2 ∨ (supp u).card = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hu, h1⟩)
        · exact Or.inl (Or.inr ⟨hu, h2⟩)
        · exact Or.inr ⟨hu, h3⟩
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    have hDisj12 : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      omega
    have hDisj12_3 : Disjoint (U₁ ∪ U₂) U₃ := by
      rw [Finset.disjoint_left]
      intro u hu12 hu3
      have h3 := (Finset.mem_filter.mp hu3).2
      rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · have h1 := (Finset.mem_filter.mp hu1).2; omega
      · have h2 := (Finset.mem_filter.mp hu2).2; omega
    have hU_card : U_in.card = U₁.card + U₂.card + U₃.card := by
      rw [hU_union, Finset.card_union_of_disjoint hDisj12_3, Finset.card_union_of_disjoint hDisj12]
    let I_V : Finset (Fin C_ann.card) :=
      Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ surf2Verts n tris₀)
    let fib₁ : Fin C_ann.card → Finset (Fin N₂) :=
      fun i => Finset.univ.filter (fun u : Fin N₂ => supp u = {i})
    have hU₁_eq : U₁ = I_V.biUnion fib₁ := by
      ext u
      simp only [U₁, U_in, I_V, fib₁, surf2Verts, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨g, hg, hsub⟩, hu1⟩
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hu1
        have hvi_in : vAnn i ∈ g := by
          apply hsub
          rw [hi_eq, Finset.image_singleton]
          exact Finset.mem_singleton_self _
        exact ⟨i, ⟨g, hg, hvi_in⟩, hi_eq⟩
      · rintro ⟨i, ⟨g, hg, hvi_in⟩, hi_eq⟩
        refine ⟨⟨g, hg, ?_⟩, by rw [hi_eq, Finset.card_singleton]⟩
        rw [hi_eq, Finset.image_singleton, Finset.singleton_subset_iff]
        exact hvi_in
    have hDisj_fib₁ : (I_V : Set (Fin C_ann.card)).PairwiseDisjoint fib₁ := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro u hui huj
      have hi := (Finset.mem_filter.mp hui).2
      have hj := (Finset.mem_filter.mp huj).2
      exact hij (Finset.singleton_injective (hi.symm.trans hj))
    have hU₁_card_IV : U₁.card = I_V.card := by
      rw [hU₁_eq, Finset.card_biUnion hDisj_fib₁]
      have hones : ∀ i ∈ I_V, (fib₁ i).card = 1 := fun i _ => hSupp_sing i
      rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one]
    have hIV_img : I_V.image vAnn = (surf2Verts n tris₀) ∩ C_ann := by
      ext z
      simp only [I_V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨i, hi_V, rfl⟩
        exact ⟨hi_V, hvAnn_mem i⟩
      · rintro ⟨hz_V, hz_C⟩
        refine ⟨C_ann.equivFin ⟨z, hz_C⟩, ?_, ?_⟩
        · change (C_ann.equivFin.symm (C_ann.equivFin ⟨z, hz_C⟩)).1 ∈ surf2Verts n tris₀
          rw [C_ann.equivFin.symm_apply_apply]
          exact hz_V
        · change (C_ann.equivFin.symm (C_ann.equivFin ⟨z, hz_C⟩)).1 = z
          rw [C_ann.equivFin.symm_apply_apply]
    have hU₁_sdiff : ((surf2Verts n tris₀) \ C_ann).card + U₁.card = (surf2Verts n tris₀).card := by
      rw [hU₁_card_IV, ← Finset.card_image_of_injective I_V hvAnn_inj, hIV_img]
      exact Finset.card_sdiff_add_card_inter (surf2Verts n tris₀) C_ann
    let fib₂ : Finset (Fin n) → Finset (Fin N₂) :=
      fun e => Finset.univ.filter (fun u : Fin N₂ => (supp u).image vAnn = e)
    have hU₂_eq : U₂ = E_C.biUnion fib₂ := by
      ext u
      simp only [U₂, U_in, E_C, surf2Edges, fib₂, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨g, hg, hsub⟩, hu2⟩
        refine ⟨(supp u).image vAnn, ⟨⟨?_, g, hg, hsub⟩, ?_⟩, rfl⟩
        · rw [Finset.card_image_of_injective _ hvAnn_inj, hu2]
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          exact hvAnn_mem i
      · rintro ⟨e, ⟨⟨he_card, g, hg, he_sub⟩, _⟩, hu_img⟩
        refine ⟨⟨g, hg, hu_img ▸ he_sub⟩, ?_⟩
        have hcard_eq : ((supp u).image vAnn).card = e.card := hu_img ▸ rfl
        rwa [Finset.card_image_of_injective _ hvAnn_inj, he_card] at hcard_eq
    have hDisj_fib₂ : (E_C : Set (Finset (Fin n))).PairwiseDisjoint fib₂ := by
      intro e₁ _ e₂ _ he12
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      exact he12 (h1.symm.trans h2)
    have hU₂_card : U₂.card = ∑ e ∈ E_C, w_edge e := by
      rw [hU₂_eq, Finset.card_biUnion hDisj_fib₂]
    let fib₃ : Finset (Fin n) → Finset (Fin N₂) :=
      fun g => Finset.univ.filter (fun u : Fin N₂ =>
        (supp u).card = 3 ∧ (supp u).image vAnn = g)
    have hU₃_eq : U₃ = tris₀.toFinset.biUnion fib₃ := by
      ext u
      simp only [U₃, U_in, fib₃, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨g, hg, hsub⟩, hu3⟩
        have himg_card : ((supp u).image vAnn).card = 3 := by
          rw [Finset.card_image_of_injective _ hvAnn_inj, hu3]
        have hg_card : g.card = 3 := hCard3 g hg
        have himg_eq : (supp u).image vAnn = g :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact ⟨g, hg, hu3, himg_eq⟩
      · rintro ⟨g, hg, hu3, himg_eq⟩
        exact ⟨⟨g, hg, himg_eq ▸ Finset.Subset.rfl⟩, hu3⟩
    have hDisj_fib₃ : (tris₀.toFinset : Set (Finset (Fin n))).PairwiseDisjoint fib₃ := by
      intro g₁ _ g₂ _ hg12
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2.2
      have h2 := (Finset.mem_filter.mp hu2).2.2
      exact hg12 (h1.symm.trans h2)
    have hU₃_card : U₃.card = ∑ g ∈ tris₀.toFinset, w_tri g := by
      rw [hU₃_eq, Finset.card_biUnion hDisj_fib₃]
    rw [hU_card, hU₂_card, hU₃_card]
    omega
  let mult : Finset (Fin n) → ℕ :=
    fun e => (tris₀.filter (fun g => decide (e ⊆ g))).length
  have hFace_and_inc :
      tris₀.Nodup → (∀ g ∈ tris₀, g.card = 3) →
        (tris₀.map F_of).sum =
          tris₀.length + 2 * (∑ g ∈ tris₀.toFinset, w_tri g) +
            (∑ e ∈ E_C, mult e * w_edge e) ∧
        (∑ e ∈ surf2Edges n tris₀, mult e) = 3 * tris₀.length := by
    intro hNodup hCard3
    have hMult_card : ∀ e : Finset (Fin n),
        (tris₀.toFinset.filter (fun g => e ⊆ g)).card = mult e := by
      intro e
      have hEq : tris₀.toFinset.filter (fun g => e ⊆ g) =
          (tris₀.filter (fun g => decide (e ⊆ g))).toFinset := by
        ext g
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [hEq, List.toFinset_card_of_nodup (hNodup.filter _)]
    have hFace_sum :
        (tris₀.map F_of).sum =
          tris₀.length + 2 * (∑ g ∈ tris₀.toFinset, w_tri g) +
            (∑ e ∈ E_C, mult e * w_edge e) := by
      rw [← List.sum_toFinset F_of hNodup]
      have hCongr : ∑ g ∈ tris₀.toFinset, F_of g =
          ∑ g ∈ tris₀.toFinset,
            (1 + 2 * w_tri g + ∑ e ∈ E_C, if e ⊆ g then w_edge e else 0) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        exact hF_of g (List.mem_toFinset.mp hg)
      rw [hCongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ _g ∈ tris₀.toFinset, (1 : ℕ)) = tris₀.length := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hNodup]
      have h2 : (∑ g ∈ tris₀.toFinset, 2 * w_tri g) = 2 * ∑ g ∈ tris₀.toFinset, w_tri g := by
        rw [← Finset.mul_sum]
      have h3 : (∑ g ∈ tris₀.toFinset, ∑ e ∈ E_C, if e ⊆ g then w_edge e else 0) =
          ∑ e ∈ E_C, mult e * w_edge e := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hMult_card e]
      rw [h1, h2, h3]
    have hInc : (∑ e ∈ surf2Edges n tris₀, mult e) = 3 * tris₀.length := by
      let S_inc : ℕ :=
        ∑ g ∈ tris₀.toFinset, ∑ e ∈ surf2Edges n tris₀, if e ⊆ g then (1 : ℕ) else 0
      have hRow : S_inc = 3 * tris₀.length := by
        dsimp only [S_inc]
        have hEach : ∀ g ∈ tris₀.toFinset,
            (∑ e ∈ surf2Edges n tris₀, if e ⊆ g then (1 : ℕ) else 0) = 3 := by
          intro g hg_fin
          have hg : g ∈ tris₀ := List.mem_toFinset.mp hg_fin
          rw [← Finset.card_filter]
          have hFilt : (surf2Edges n tris₀).filter (fun e => e ⊆ g) = g.powersetCard 2 := by
            ext e
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨hc, _⟩, hsub⟩ => ⟨hsub, hc⟩,
              fun ⟨hsub, hc⟩ => ⟨⟨hc, g, hg, hsub⟩, hsub⟩⟩
          rw [hFilt, Finset.card_powersetCard, hCard3 g hg]
          decide
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hNodup, Nat.mul_comm]
      have hCol : S_inc = ∑ e ∈ surf2Edges n tris₀, mult e := by
        dsimp only [S_inc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.card_filter, hMult_card e]
      omega
    exact ⟨hFace_sum, hInc⟩
  have hSph_part :
      IsClosedCombSurf2 n tris₀ →
        ((surf2Verts n tris₀).card : ℤ) - ((surf2Edges n tris₀).card : ℤ) +
          (tris₀.length : ℤ) = 2 →
        (tris₀.map F_of).sum + 4 = 2 * (((surf2Verts n tris₀) \ C_ann).card + U_in.card) := by
    intro hClosed hEuler2
    rcases hClosed with ⟨_, hNodup, hCard3, hMult2, _⟩
    have hV := hVert_master hCard3
    obtain ⟨hF, hInc⟩ := hFace_and_inc hNodup hCard3
    have hInc2 : (∑ e ∈ surf2Edges n tris₀, mult e) = 2 * (surf2Edges n tris₀).card := by
      have hAll2 : ∀ e ∈ surf2Edges n tris₀, mult e = 2 := hMult2
      rw [Finset.sum_congr rfl hAll2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hBase : tris₀.length + 4 = 2 * (surf2Verts n tris₀).card := by
      omega
    have hEC_mult : (∑ e ∈ E_C, mult e * w_edge e) = 2 * ∑ e ∈ E_C, w_edge e := by
      have hEach : ∀ e ∈ E_C, mult e * w_edge e = 2 * w_edge e := by
        intro e he
        dsimp only [mult]
        rw [hMult2 e (Finset.mem_filter.mp he).1]
      rw [Finset.sum_congr rfl hEach, ← Finset.mul_sum]
    omega
  have hDisk_part :
      IsCombDisk2 n tris₀ →
        (tris₀.map F_of).sum + ((surf2BdryEdges n tris₀).card + ∑ e ∈ E_C_bdry, w_edge e) + 2 =
          2 * (((surf2Verts n tris₀) \ C_ann).card + U_in.card) := by
    intro hDisk
    rcases hDisk with ⟨_, hNodup, hCard3, hMult12, _, _, _, _, hEuler1⟩
    have hV := hVert_master hCard3
    obtain ⟨hF, hInc⟩ := hFace_and_inc hNodup hCard3
    have hBdry_card : (surf2BdryEdges n tris₀).card =
        ∑ e ∈ surf2Edges n tris₀, if mult e = 1 then (1 : ℕ) else 0 := by
      unfold surf2BdryEdges
      exact Finset.card_filter (fun e => mult e = 1) (surf2Edges n tris₀)
    have hInc_bdry :
        (∑ e ∈ surf2Edges n tris₀, mult e) + (surf2BdryEdges n tris₀).card =
          2 * (surf2Edges n tris₀).card := by
      rw [hBdry_card, ← Finset.sum_add_distrib]
      have hEach : ∀ e ∈ surf2Edges n tris₀,
          mult e + (if mult e = 1 then 1 else 0) = 2 := by
        intro e he
        dsimp only [mult]
        rcases hMult12 e he with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hBase : tris₀.length + (surf2BdryEdges n tris₀).card + 2 =
        2 * (surf2Verts n tris₀).card := by
      omega
    have hEC_bdry_eq : E_C_bdry = E_C.filter (fun e => mult e = 1) := by
      ext e
      simp only [E_C_bdry, E_C, surf2BdryEdges, mult, Finset.mem_filter]
      exact ⟨fun ⟨⟨he, hm⟩, hc⟩ => ⟨⟨he, hc⟩, hm⟩,
        fun ⟨⟨he, hc⟩, hm⟩ => ⟨⟨he, hm⟩, hc⟩⟩
    have hEC_bdry_sum :
        (∑ e ∈ E_C_bdry, w_edge e) = ∑ e ∈ E_C, if mult e = 1 then w_edge e else 0 := by
      rw [hEC_bdry_eq]
      exact Finset.sum_filter (p := fun e => mult e = 1) (f := w_edge) (s := E_C)
    have hEC_bal :
        (∑ e ∈ E_C, mult e * w_edge e) + (∑ e ∈ E_C_bdry, w_edge e) =
          2 * ∑ e ∈ E_C, w_edge e := by
      rw [hEC_bdry_sum, ← Finset.sum_add_distrib]
      have hEach : ∀ e ∈ E_C,
          mult e * w_edge e + (if mult e = 1 then w_edge e else 0) = 2 * w_edge e := by
        intro e he
        dsimp only [mult]
        rcases hMult12 e (Finset.mem_filter.mp he).1 with h1 | h2
        · simp [h1]; omega
        · simp [h2]
      rw [Finset.sum_congr rfl hEach, ← Finset.mul_sum]
    omega
  exact ⟨hConn_part, hSph_part, hDisk_part⟩


theorem cut2epzlo_bdry_edges_conn_and_card : ∀ (K₁ : ZHCombMan3)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)),
      IsFC1CombMan3 K₁ →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (∀ i : Fin C_ann.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single i 1) →
      (let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
       let supp : Fin N₂ → Finset (Fin C_ann.card) := fun u =>
         @Finset.filter (Fin C_ann.card) (fun i => 0 < ι_surf (Pi.single u 1) i)
           (Classical.decPred _) Finset.univ
       (∀ u : Fin N₂, 1 ≤ (supp u).card ∧
         ∀ A : Finset (Fin C_ann.card),
           ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card A ↔ supp u ⊆ A) →
       (∀ a b : Fin C_ann.card, a < b →
         (∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
         let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
         2 ≤ ch.length ∧
         ch.Nodup ∧
         (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
         (∀ hL : ch.length - 1 < ch.length,
           ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
         (∀ u : Fin N₂, supp u ⊆ {a, b} ↔ u ∈ ch) ∧
         (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 = ch.length) →
       let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ x : {w : Fin K₁.n // w ∉ C_ann},
         let v : Fin K'.n := fc1tpzEmbOut C_ann N₂ x
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         let lkK₁_w := (K₁.tets.filter (fun t₁ => decide (x.1 ∈ zhTetFinset t₁))).map
           (fun t₁ => zhTetFinset t₁ \ {x.1})
         let E_C_bdry := (surf2BdryEdges K₁.n lkK₁_w).filter (fun e => e ⊆ C_ann)
         let w_edge : Finset (Fin K₁.n) → ℕ := fun e =>
           (Finset.univ.filter (fun u : Fin N₂ => (supp u).image vAnn = e)).card
         (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v ∈ f') →
         (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
           ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
             Relation.ReflTransGen
               (fun a b => ∃ e ∈ surf2BdryEdges K'.n lkTris, a ∈ e ∧ b ∈ e) q₁ q₂) ∧
         (surf2BdryEdges K'.n lkTris).card =
           (surf2BdryEdges K₁.n lkK₁_w).card + ∑ e ∈ E_C_bdry, w_edge e) :=
by
  intro K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf hCombK₁ hBase hCorner
    vAnn supp hSupp hCh K' x v lkTris lkK₁_w E_C_bdry w_edge hBdry'
  
  have hLkBdryIff : ∀ (M : ZHCombMan3) (u₀ : Fin M.n) (e : Finset (Fin M.n)),
      let lk := (M.tets.filter (fun t => decide (u₀ ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {u₀})
      e ∈ surf2BdryEdges M.n lk ↔ (e.card = 2 ∧ u₀ ∉ e ∧ M.isBdryFace (insert u₀ e)) := by
    intro M u₀ e lk
    have hMultEq : u₀ ∉ e →
        (lk.filter (fun g => decide (e ⊆ g))).length =
          (M.tets.filter (fun t => decide (insert u₀ e ⊆ zhTetFinset t))).length := by
      intro hu₀_not
      have hList : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
          (((L.filter (fun t => decide (u₀ ∈ zhTetFinset t))).map
              (fun t => zhTetFinset t \ {u₀})).filter (fun g => decide (e ⊆ g))).length =
            (L.filter (fun t => decide (insert u₀ e ⊆ zhTetFinset t))).length := by
        intro L
        induction L with
        | nil => rfl
        | cons t tl ih =>
          have hSubIff : (u₀ ∈ zhTetFinset t ∧ e ⊆ zhTetFinset t \ {u₀}) ↔
              insert u₀ e ⊆ zhTetFinset t := by
            constructor
            · rintro ⟨hu₀_t, he_t⟩ z hz
              rcases Finset.mem_insert.mp hz with rfl | hz_e
              · exact hu₀_t
              · exact Finset.sdiff_subset (he_t hz_e)
            · intro hins
              refine ⟨hins (Finset.mem_insert_self u₀ e),
                fun z hz => Finset.mem_sdiff.mpr ⟨hins (Finset.mem_insert_of_mem hz), ?_⟩⟩
              intro hz_u0
              rw [Finset.mem_singleton.mp hz_u0] at hz
              exact hu₀_not hz
          by_cases hu₀_t : u₀ ∈ zhTetFinset t
          · have hd1 : decide (u₀ ∈ zhTetFinset t) = true := decide_eq_true hu₀_t
            by_cases he_t : e ⊆ zhTetFinset t \ {u₀}
            · have hd2 : decide (e ⊆ zhTetFinset t \ {u₀}) = true := decide_eq_true he_t
              have hd3 : decide (insert u₀ e ⊆ zhTetFinset t) = true :=
                decide_eq_true (hSubIff.mp ⟨hu₀_t, he_t⟩)
              simp only [List.filter_cons, hd1, ↓reduceIte, List.map_cons, hd2, hd3,
                List.length_cons, ih]
            · have hd2 : decide (e ⊆ zhTetFinset t \ {u₀}) = false := decide_eq_false he_t
              have hd3 : decide (insert u₀ e ⊆ zhTetFinset t) = false :=
                decide_eq_false (fun h => he_t (hSubIff.mpr h).2)
              simp only [List.filter_cons, hd1, ↓reduceIte, List.map_cons, hd2, hd3,
                Bool.false_eq_true, ih]
          · have hd1 : decide (u₀ ∈ zhTetFinset t) = false := decide_eq_false hu₀_t
            have hd3 : decide (insert u₀ e ⊆ zhTetFinset t) = false :=
              decide_eq_false (fun h => hu₀_t (hSubIff.mpr h).1)
            simp only [List.filter_cons, hd1, hd3, Bool.false_eq_true, ↓reduceIte, ih]
      exact hList M.tets
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he_edge, hmult1⟩
      rcases Finset.mem_filter.mp he_edge with ⟨_, he_card, g₀, hg₀_lk, he_sub⟩
      rcases List.mem_map.mp hg₀_lk with ⟨t₀, _, rfl⟩
      have hu₀_not : u₀ ∉ e := by
        intro hu₀_e
        exact (Finset.mem_sdiff.mp (he_sub hu₀_e)).2 (Finset.mem_singleton_self u₀)
      have hcard3 : (insert u₀ e).card = 3 := by
        rw [Finset.card_insert_of_notMem hu₀_not, he_card]
      have hlen1 : (M.tets.filter (fun t => decide (insert u₀ e ⊆ zhTetFinset t))).length = 1 := by
        rw [← hMultEq hu₀_not, hmult1]
      exact ⟨he_card, hu₀_not, ⟨hcard3, hlen1⟩⟩
    · rintro ⟨he_card, hu₀_not, ⟨_, hlen1⟩⟩
      have hmult1 : (lk.filter (fun g => decide (e ⊆ g))).length = 1 := by
        rw [hMultEq hu₀_not, hlen1]
      have hpos : 0 < (lk.filter (fun g => decide (e ⊆ g))).length := by omega
      obtain ⟨g₀, hg₀_filt⟩ := List.exists_mem_of_length_pos hpos
      rcases List.mem_filter.mp hg₀_filt with ⟨hg₀_lk, he_b⟩
      have he_sub : e ⊆ g₀ := of_decide_eq_true he_b
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, g₀, hg₀_lk, he_sub⟩, hmult1⟩

  
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_inj : Function.Injective vAnn := by
    intro i₁ i₂ hEq
    exact C_ann.equivFin.symm.injective (Subtype.ext hEq)
  have hemb_lt : ∀ y : {w : Fin K₁.n // w ∉ C_ann}, (emb_out y).val < fc1tpzNOut C_ann :=
    fun y => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ u : Fin N₂, fc1tpzNOut C_ann ≤ (vMap u).val := by
    intro u
    change fc1tpzNOut C_ann ≤ (Fin.natAdd (fc1tpzNOut C_ann) u).val
    rw [Fin.val_natAdd]
    omega
  have hemb_ne_vMap : ∀ (y : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂), emb_out y ≠ vMap u := by
    intro y u hEq
    have h1 := hemb_lt y
    have h2 := hvMap_ge u
    rw [hEq] at h1
    omega
  have hemb_inj : Function.Injective emb_out := by
    intro y₁ y₂ hEq
    have hfin : (fc1tpzOutFinset C_ann).equivFin
        ⟨y₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₁.1, y₁.2⟩⟩ =
      (fc1tpzOutFinset C_ann).equivFin
        ⟨y₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂.1, y₂.2⟩⟩ :=
      Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
    have hsub := (fc1tpzOutFinset C_ann).equivFin.injective hfin
    exact Subtype.ext (congrArg (fun z : ↥(fc1tpzOutFinset C_ann) => z.1) hsub)
  have hvMap_inj : Function.Injective vMap := by
    intro u₁ u₂ hEq
    have hval : (Fin.natAdd (fc1tpzNOut C_ann) u₁).val =
        (Fin.natAdd (fc1tpzNOut C_ann) u₂).val := congrArg Fin.val hEq
    rw [Fin.val_natAdd, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)

  let cornerOf : Fin C_ann.card → Fin N₂ := fun i => Classical.choose (hCorner i).exists
  have hCorner_spec : ∀ i : Fin C_ann.card, ι_surf (Pi.single (cornerOf i) 1) = Pi.single i 1 :=
    fun i => Classical.choose_spec (hCorner i).exists
  have hCorner_uniq : ∀ (i : Fin C_ann.card) (u : Fin N₂),
      ι_surf (Pi.single u 1) = Pi.single i 1 → u = cornerOf i :=
    fun i u hu => (hCorner i).unique hu (hCorner_spec i)
  have hCorner_inj : Function.Injective cornerOf := by
    intro i₁ i₂ hEq
    by_contra hne
    have h1 := hCorner_spec i₁
    rw [hEq, hCorner_spec i₂] at h1
    have h2 := congrFun h1 i₁
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
    norm_num at h2
  have hSupp_corner : ∀ i : Fin C_ann.card, supp (cornerOf i) = {i} := by
    intro i
    ext j
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hCorner_spec i,
      Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      norm_num
    · rw [Pi.single_eq_of_ne hji]
      exact ⟨fun hlt => absurd hlt (lt_irrefl 0), fun hEq => absurd hEq hji⟩
  have hSupp_sub_sing : ∀ (i : Fin C_ann.card) (u : Fin N₂), supp u ⊆ {i} → u = cornerOf i := by
    intro i u hsub
    have hp_mem : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {i} :=
      ((hSupp u).2 {i}).mpr hsub
    rcases hp_mem with ⟨_, hsum1, hzero⟩
    have hpi : ι_surf (Pi.single u 1) i = 1 := by
      have hsingle : (∑ j : Fin C_ann.card, ι_surf (Pi.single u 1) j) =
          ι_surf (Pi.single u 1) i :=
        Finset.sum_eq_single i
          (fun j _ hji => hzero j (fun hm => hji (Finset.mem_singleton.mp hm)))
          (fun hni => absurd (Finset.mem_univ i) hni)
      linarith
    have hp_eq : ι_surf (Pi.single u 1) = Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji
        rw [Pi.single_eq_same]
        exact hpi
      · rw [Pi.single_eq_of_ne hji]
        exact hzero j (fun hm => hji (Finset.mem_singleton.mp hm))
    exact hCorner_uniq i u hp_eq

  let mapV : Fin K₁.n → Fin K'.n := fun z =>
    if hz : z ∈ C_ann then vMap (cornerOf (C_ann.equivFin ⟨z, hz⟩)) else emb_out ⟨z, hz⟩
  have hmapV_out : ∀ (z : Fin K₁.n) (hz : z ∉ C_ann), mapV z = emb_out ⟨z, hz⟩ :=
    fun z hz => dif_neg hz
  have hmapV_x : mapV x.1 = v := dif_neg x.2
  have hmapV_in : ∀ i : Fin C_ann.card, mapV (vAnn i) = vMap (cornerOf i) := by
    intro i
    dsimp only [mapV]
    rw [dif_pos (hvAnn_mem i)]
    congr 2
    have hsub : (⟨vAnn i, hvAnn_mem i⟩ : ↥C_ann) = C_ann.equivFin.symm i := Subtype.ext rfl
    rw [hsub, C_ann.equivFin.apply_symm_apply]
  have hmapV_inj : Function.Injective mapV := by
    intro z₁ z₂ hEq
    dsimp only [mapV] at hEq
    by_cases hz₁ : z₁ ∈ C_ann
    · rw [dif_pos hz₁] at hEq
      by_cases hz₂ : z₂ ∈ C_ann
      · rw [dif_pos hz₂] at hEq
        have hc := C_ann.equivFin.injective (hCorner_inj (hvMap_inj hEq))
        exact congrArg Subtype.val hc
      · rw [dif_neg hz₂] at hEq
        exact absurd hEq.symm (hemb_ne_vMap ⟨z₂, hz₂⟩ _)
    · rw [dif_neg hz₁] at hEq
      by_cases hz₂ : z₂ ∈ C_ann
      · rw [dif_pos hz₂] at hEq
        exact absurd hEq (hemb_ne_vMap ⟨z₁, hz₁⟩ _)
      · rw [dif_neg hz₂] at hEq
        exact congrArg Subtype.val (hemb_inj hEq)

  let suppK₁ : Fin K'.n → Finset (Fin K₁.n) :=
    @Fin.addCases (fc1tpzOutFinset C_ann).card N₂ (fun _ => Finset (Fin K₁.n))
      (fun j => {((fc1tpzOutFinset C_ann).equivFin.symm j).1})
      (fun u => (supp u).image vAnn)
  have hSuppK₁_emb : ∀ y : {w : Fin K₁.n // w ∉ C_ann}, suppK₁ (emb_out y) = {y.1} := by
    intro y
    change @Fin.addCases (fc1tpzOutFinset C_ann).card N₂ (fun _ => Finset (Fin K₁.n))
      (fun j => {((fc1tpzOutFinset C_ann).equivFin.symm j).1})
      (fun u => (supp u).image vAnn)
      (Fin.castAdd N₂ ((fc1tpzOutFinset C_ann).equivFin
        ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩)) = {y.1}
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
  have hSuppK₁_vMap : ∀ u : Fin N₂, suppK₁ (vMap u) = (supp u).image vAnn := by
    intro u
    change @Fin.addCases (fc1tpzOutFinset C_ann).card N₂ (fun _ => Finset (Fin K₁.n))
      (fun j => {((fc1tpzOutFinset C_ann).equivFin.symm j).1})
      (fun u => (supp u).image vAnn)
      (Fin.natAdd (fc1tpzOutFinset C_ann).card u) = (supp u).image vAnn
    rw [Fin.addCases_right]
  have hSuppK₁_mapV : ∀ z : Fin K₁.n, suppK₁ (mapV z) = {z} := by
    intro z
    by_cases hz : z ∈ C_ann
    · dsimp only [mapV]
      rw [dif_pos hz, hSuppK₁_vMap, hSupp_corner, Finset.image_singleton]
      congr 1
      change (C_ann.equivFin.symm (C_ann.equivFin ⟨z, hz⟩)).1 = z
      rw [Equiv.symm_apply_apply]
    · dsimp only [mapV]
      rw [dif_neg hz, hSuppK₁_emb]
  have hBiUnion_mapV : ∀ s : Finset (Fin K₁.n), (s.image mapV).biUnion suppK₁ = s := by
    intro s
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy_s, rfl⟩, hz_mem⟩
      rw [hSuppK₁_mapV y, Finset.mem_singleton] at hz_mem
      exact hz_mem ▸ hy_s
    · intro hz_s
      refine ⟨mapV z, ⟨z, hz_s, rfl⟩, ?_⟩
      rw [hSuppK₁_mapV z]
      exact Finset.mem_singleton_self z

  
  let B₀ : Finset (Finset (Fin K₁.n)) := surf2BdryEdges K₁.n lkK₁_w
  let B' : Finset (Finset (Fin K'.n)) := surf2BdryEdges K'.n lkTris
  have hB'_iff : ∀ e' : Finset (Fin K'.n),
      e' ∈ B' ↔
        (∃ e₁ ∈ B₀, ¬ (e₁ ⊆ C_ann) ∧ e' = e₁.image mapV) ∨
        (∃ a b : Fin C_ann.card,
          a < b ∧
          ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ∈ B₀ ∧
          ∃ (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
            let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
            e' = {vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}) := by
    intro e'
    constructor
    · intro he'
      rcases (hLkBdryIff K' v e').mp he' with ⟨he'_card, hv_not, hf'_bdry⟩
      have hB01_helper : ∀ (f₁ : Finset (Fin K₁.n)) (w_oth : Fin K₁.n),
          K₁.isBdryFace f₁ →
          insert v e' = f₁.image mapV →
          w_oth ∈ f₁ \ {x.1} →
          w_oth ∉ C_ann →
          ∃ e₁ ∈ B₀, ¬ (e₁ ⊆ C_ann) ∧ e' = e₁.image mapV := by
        intro f₁ w_oth hf₁_bdry hImgEq hw_oth_mem hw_oth_out
        have hv_in_img : mapV x.1 ∈ f₁.image mapV := by
          rw [hmapV_x, ← hImgEq]
          exact Finset.mem_insert_self v e'
        rcases Finset.mem_image.mp hv_in_img with ⟨z₀, hz₀_f₁, hz₀_eq⟩
        have hx_f₁ : x.1 ∈ f₁ := hmapV_inj hz₀_eq ▸ hz₀_f₁
        let e₁ : Finset (Fin K₁.n) := f₁ \ {x.1}
        have hx_not_e₁ : x.1 ∉ e₁ := by
          intro hx_in
          exact (Finset.mem_sdiff.mp hx_in).2 (Finset.mem_singleton_self x.1)
        have hins_e₁ : insert x.1 e₁ = f₁ := by
          dsimp only [e₁]
          rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hx_f₁]
        have he₁_card : e₁.card = 2 := by
          have hc3 : f₁.card = 3 := hf₁_bdry.1
          rw [← hins_e₁, Finset.card_insert_of_notMem hx_not_e₁] at hc3
          omega
        have he₁_B₀ : e₁ ∈ B₀ :=
          (hLkBdryIff K₁ x.1 e₁).mpr ⟨he₁_card, hx_not_e₁, hins_e₁.symm ▸ hf₁_bdry⟩
        have hnot_sub : ¬ (e₁ ⊆ C_ann) := fun hsub => hw_oth_out (hsub hw_oth_mem)
        have he'_img : e₁.image mapV = e' := by
          ext q
          constructor
          · intro hq
            rcases Finset.mem_image.mp hq with ⟨z, hz_e₁, rfl⟩
            rcases Finset.mem_sdiff.mp hz_e₁ with ⟨hz_f₁, hz_nex⟩
            have hmem : mapV z ∈ insert v e' := by
              rw [hImgEq]
              exact Finset.mem_image_of_mem mapV hz_f₁
            rcases Finset.mem_insert.mp hmem with hzv | hze'
            · exfalso
              rw [← hmapV_x] at hzv
              exact hz_nex (Finset.mem_singleton.mpr (hmapV_inj hzv))
            · exact hze'
          · intro hq
            have hmem : q ∈ f₁.image mapV := by
              rw [← hImgEq]
              exact Finset.mem_insert_of_mem hq
            rcases Finset.mem_image.mp hmem with ⟨z, hz_f₁, rfl⟩
            refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz_f₁, ?_⟩, rfl⟩
            intro hzx
            rw [Finset.mem_singleton.mp hzx, hmapV_x] at hq
            exact hv_not hq
        exact ⟨e₁, he₁_B₀, hnot_sub, he'_img.symm⟩
      rcases (hBase.2.2.2.2.2.2.1 (insert v e')).mp hf'_bdry with
        ⟨f₁, hf_disj, hf₁_bdry, hf'_eq⟩ |
        ⟨w₀, w₁, hw₀, hw₁, a, u, hw_ne, hf₁_bdry, hu_iot, hf'_eq⟩ |
        ⟨w₀, hw₀, a, b, k, hk, hab, hf₁_bdry, hf'_eq⟩
      · 
        have hImgEq : insert v e' = f₁.image mapV := by
          rw [hf'_eq]
          ext q
          constructor
          · intro hq
            rcases Finset.mem_image.mp hq with ⟨⟨z, hz_f₁⟩, _, rfl⟩
            exact Finset.mem_image.mpr ⟨z, hz_f₁, hmapV_out z (hf_disj z hz_f₁)⟩
          · intro hq
            rcases Finset.mem_image.mp hq with ⟨z, hz_f₁, rfl⟩
            exact Finset.mem_image.mpr
              ⟨⟨z, hz_f₁⟩, Finset.mem_attach _ _, (hmapV_out z (hf_disj z hz_f₁)).symm⟩
        have hne_sd : (f₁ \ {x.1}).Nonempty := by
          refine Finset.sdiff_nonempty.mpr ?_
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [hf₁_bdry.1, Finset.card_singleton] at hle
          omega
        obtain ⟨w_oth, hw_oth_mem⟩ := hne_sd
        exact Or.inl (hB01_helper f₁ w_oth hf₁_bdry hImgEq hw_oth_mem
          (hf_disj w_oth (Finset.sdiff_subset hw_oth_mem)))
      · 
        have hu_eq : u = cornerOf a := hCorner_uniq a u hu_iot
        let f₁ : Finset (Fin K₁.n) := {w₀, w₁, vAnn a}
        have hImgEq : insert v e' = f₁.image mapV := by
          rw [hf'_eq, hu_eq]
          dsimp only [f₁]
          rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
            hmapV_out w₀ hw₀, hmapV_out w₁ hw₁, hmapV_in a]
          rfl
        by_cases hxw₀ : x.1 = w₀
        · have hw₁_mem : w₁ ∈ f₁ \ {x.1} := by
            refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self w₁ _)
            · intro hmem
              exact hw_ne (hxw₀.symm.trans (Finset.mem_singleton.mp hmem).symm)
          exact Or.inl (hB01_helper f₁ w₁ hf₁_bdry hImgEq hw₁_mem hw₁)
        · have hw₀_mem : w₀ ∈ f₁ \ {x.1} := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self w₀ _, ?_⟩
            intro hmem
            exact hxw₀ (Finset.mem_singleton.mp hmem).symm
          exact Or.inl (hB01_helper f₁ w₀ hf₁_bdry hImgEq hw₀_mem hw₀)
      · 
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        have hf'_eq' : insert v e' = {emb_out ⟨w₀, hw₀⟩, vMap u₀, vMap u₁} := hf'_eq
        have hv_in_rhs : v ∈ ({emb_out ⟨w₀, hw₀⟩, vMap u₀, vMap u₁} : Finset (Fin K'.n)) := by
          rw [← hf'_eq']
          exact Finset.mem_insert_self v e'
        have hv_eq_w₀ : v = emb_out ⟨w₀, hw₀⟩ := by
          rcases Finset.mem_insert.mp hv_in_rhs with h_eq | h_rest
          · exact h_eq
          · rcases Finset.mem_insert.mp h_rest with h_u0 | h_u1
            · exact absurd h_u0 (hemb_ne_vMap x u₀)
            · exact absurd (Finset.mem_singleton.mp h_u1) (hemb_ne_vMap x u₁)
        have hx_w₀ : x.1 = w₀ := congrArg Subtype.val (hemb_inj hv_eq_w₀)
        have hv_not_seg : v ∉ ({vMap u₀, vMap u₁} : Finset (Fin K'.n)) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with h_u0 | h_u1
          · exact hemb_ne_vMap x u₀ h_u0
          · exact hemb_ne_vMap x u₁ (Finset.mem_singleton.mp h_u1)
        have he'_eq : e' = {vMap u₀, vMap u₁} := by
          have hins_eq : insert v e' = insert v {vMap u₀, vMap u₁} := by
            rw [hf'_eq', ← hv_eq_w₀]
          have her := congrArg (fun s => Finset.erase s v) hins_eq
          rwa [Finset.erase_insert hv_not, Finset.erase_insert hv_not_seg] at her
        have hvab_card : ({vAnn a, vAnn b} : Finset (Fin K₁.n)).card = 2 :=
          Finset.card_pair (fun hEq => (ne_of_lt hab) (hvAnn_inj hEq))
        have hx_not_vab : x.1 ∉ ({vAnn a, vAnn b} : Finset (Fin K₁.n)) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with ha | hb
          · exact x.2 (ha ▸ hvAnn_mem a)
          · exact x.2 ((Finset.mem_singleton.mp hb) ▸ hvAnn_mem b)
        have hvab_B₀ : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ∈ B₀ := by
          refine (hLkBdryIff K₁ x.1 {vAnn a, vAnn b}).mpr ⟨hvab_card, hx_not_vab, ?_⟩
          rw [hx_w₀]
          exact hf₁_bdry
        exact Or.inr ⟨a, b, hab, hvab_B₀, k, hk, he'_eq⟩
    · rintro (⟨e₁, he₁_B₀, hnot_sub, rfl⟩ | ⟨a, b, hab, hvab_B₀, k, hk, rfl⟩)
      · 
        rcases (hLkBdryIff K₁ x.1 e₁).mp he₁_B₀ with ⟨he₁_card, hx_not_e₁, hf₁_bdry⟩
        have he'_card : (e₁.image mapV).card = 2 := by
          rw [Finset.card_image_of_injective e₁ hmapV_inj, he₁_card]
        have hv_not_e' : v ∉ e₁.image mapV := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨z, hz_e₁, hz_eq⟩
          rw [← hmapV_x] at hz_eq
          exact hx_not_e₁ (hmapV_inj hz_eq ▸ hz_e₁)
        have hins_img : insert v (e₁.image mapV) = (insert x.1 e₁).image mapV := by
          rw [← hmapV_x, Finset.image_insert]
        rcases Finset.card_eq_two.mp he₁_card with ⟨p, q, _, he₁_pq⟩
        have hf'_bdry : K'.isBdryFace (insert v (e₁.image mapV)) := by
          by_cases hp : p ∈ C_ann
          · by_cases hq : q ∈ C_ann
            · exfalso
              apply hnot_sub
              intro z hz
              rw [he₁_pq] at hz
              rcases Finset.mem_insert.mp hz with rfl | hzq
              · exact hp
              · rw [Finset.mem_singleton.mp hzq]
                exact hq
            · 
              let a₀ := C_ann.equivFin ⟨p, hp⟩
              have hvAnn_p : vAnn a₀ = p := by
                dsimp only [vAnn, a₀]
                rw [Equiv.symm_apply_apply]
              have hx_ne_q : x.1 ≠ q := by
                intro hEq
                apply hx_not_e₁
                rw [hEq, he₁_pq]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
              have hf₁_eq : insert x.1 e₁ = {x.1, q, vAnn a₀} := by
                rw [he₁_pq, Finset.pair_comm p q, hvAnn_p]
              refine (hBase.2.2.2.2.2.2.1 _).mpr
                (Or.inr (Or.inl ⟨x.1, q, x.2, hq, a₀, cornerOf a₀, hx_ne_q,
                  hf₁_eq ▸ hf₁_bdry, hCorner_spec a₀, ?_⟩))
              rw [hins_img, hf₁_eq, Finset.image_insert, Finset.image_insert,
                Finset.image_singleton, hmapV_out x.1 x.2, hmapV_out q hq, hmapV_in a₀]
              rfl
          · by_cases hq : q ∈ C_ann
            · 
              let a₀ := C_ann.equivFin ⟨q, hq⟩
              have hvAnn_q : vAnn a₀ = q := by
                dsimp only [vAnn, a₀]
                rw [Equiv.symm_apply_apply]
              have hx_ne_p : x.1 ≠ p := by
                intro hEq
                apply hx_not_e₁
                rw [hEq, he₁_pq]
                exact Finset.mem_insert_self p {q}
              have hf₁_eq : insert x.1 e₁ = {x.1, p, vAnn a₀} := by
                rw [he₁_pq, hvAnn_q]
              refine (hBase.2.2.2.2.2.2.1 _).mpr
                (Or.inr (Or.inl ⟨x.1, p, x.2, hp, a₀, cornerOf a₀, hx_ne_p,
                  hf₁_eq ▸ hf₁_bdry, hCorner_spec a₀, ?_⟩))
              rw [hins_img, hf₁_eq, Finset.image_insert, Finset.image_insert,
                Finset.image_singleton, hmapV_out x.1 x.2, hmapV_out p hp, hmapV_in a₀]
              rfl
            · 
              let f₁ := insert x.1 e₁
              have hf_disj : ∀ z ∈ f₁, z ∉ C_ann := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hze
                · exact x.2
                · rw [he₁_pq] at hze
                  rcases Finset.mem_insert.mp hze with rfl | hzq
                  · exact hp
                  · rw [Finset.mem_singleton.mp hzq]
                    exact hq
              refine (hBase.2.2.2.2.2.2.1 _).mpr (Or.inl ⟨f₁, hf_disj, hf₁_bdry, ?_⟩)
              rw [hins_img]
              ext r
              constructor
              · intro hr
                rcases Finset.mem_image.mp hr with ⟨z, hz_f₁, rfl⟩
                exact Finset.mem_image.mpr
                  ⟨⟨z, hz_f₁⟩, Finset.mem_attach _ _, (hmapV_out z (hf_disj z hz_f₁)).symm⟩
              · intro hr
                rcases Finset.mem_image.mp hr with ⟨⟨z, hz_f₁⟩, _, rfl⟩
                exact Finset.mem_image.mpr ⟨z, hz_f₁, hmapV_out z (hf_disj z hz_f₁)⟩
        exact (hLkBdryIff K' v (e₁.image mapV)).mpr ⟨he'_card, hv_not_e', hf'_bdry⟩
      · 
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        let e' : Finset (Fin K'.n) := {vMap u₀, vMap u₁}
        rcases (hLkBdryIff K₁ x.1 {vAnn a, vAnn b}).mp hvab_B₀ with ⟨_, _, hf₁_bdry⟩
        have hv_not_e' : v ∉ e' := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with h_u0 | h_u1
          · exact hemb_ne_vMap x u₀ h_u0
          · exact hemb_ne_vMap x u₁ (Finset.mem_singleton.mp h_u1)
        have hf'_bdry : K'.isBdryFace (insert v e') :=
          (hBase.2.2.2.2.2.2.1 (insert v e')).mpr
            (Or.inr (Or.inr ⟨x.1, x.2, a, b, k, hk, hab, hf₁_bdry, rfl⟩))
        have he'_card : e'.card = 2 := by
          have hc3 : (insert v e').card = 3 := hf'_bdry.1
          rw [Finset.card_insert_of_notMem hv_not_e'] at hc3
          omega
        exact (hLkBdryIff K' v e').mpr ⟨he'_card, hv_not_e', hf'_bdry⟩

  
  let R₀ : Fin K₁.n → Fin K₁.n → Prop := fun a b => ∃ e₁ ∈ B₀, a ∈ e₁ ∧ b ∈ e₁
  let R' : Fin K'.n → Fin K'.n → Prop := fun a b => ∃ e' ∈ B', a ∈ e' ∧ b ∈ e'
  have hSymmR' : ∀ {p q : Fin K'.n}, Relation.ReflTransGen R' p q → Relation.ReflTransGen R' q p := by
    intro p q hRel
    induction hRel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head c d hcd _ ih =>
      rcases hcd with ⟨e', he', hc, hd⟩
      exact Relation.ReflTransGen.tail ih ⟨e', he', hd, hc⟩

  let I_of : Finset (Fin K₁.n) → Finset (Fin C_ann.card) := fun e₁ =>
    Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ e₁)
  let E_seg_of : Fin C_ann.card → Fin C_ann.card → Finset (Finset (Fin K'.n)) := fun a b =>
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    (Finset.univ : Finset (Fin (ch.length - 1))).image (fun k =>
      ({vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
        vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} : Finset (Fin K'.n)))
  let B_fiber : Finset (Fin K₁.n) → Finset (Finset (Fin K'.n)) := fun e₁ =>
    if h : e₁ ⊆ C_ann ∧ (I_of e₁).Nonempty then
      E_seg_of ((I_of e₁).min' h.2) ((I_of e₁).max' h.2)
    else
      {e₁.image mapV}

  have hE_seg_mem : ∀ (a b : Fin C_ann.card) (e' : Finset (Fin K'.n)),
      e' ∈ E_seg_of a b ↔
        ∃ (k : ℕ) (hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a b).length),
          let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
          e' = {vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)} := by
    intro a b e'
    dsimp only [E_seg_of]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, Nat.add_lt_of_lt_sub k.isLt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, by omega⟩, rfl⟩

  have hB_fiber_ab : ∀ a b : Fin C_ann.card, a < b →
      B_fiber ({vAnn a, vAnn b} : Finset (Fin K₁.n)) = E_seg_of a b := by
    intro a b hab
    have hI_ab : I_of ({vAnn a, vAnn b} : Finset (Fin K₁.n)) = {a, b} := by
      ext i
      simp only [I_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hvAnn_inj.eq_iff]
    have hsub_ab : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzb
      · exact hvAnn_mem a
      · rw [Finset.mem_singleton.mp hzb]
        exact hvAnn_mem b
    have hne_ab : (I_of ({vAnn a, vAnn b} : Finset (Fin K₁.n))).Nonempty := by
      rw [hI_ab]
      exact ⟨a, Finset.mem_insert_self a {b}⟩
    dsimp only [B_fiber]
    rw [dif_pos ⟨hsub_ab, hne_ab⟩]
    have hmin : (I_of ({vAnn a, vAnn b} : Finset (Fin K₁.n))).min' hne_ab = a := by
      apply le_antisymm
      · exact Finset.min'_le _ a (by rw [hI_ab]; exact Finset.mem_insert_self a {b})
      · refine Finset.le_min' _ _ _ (fun j hj => ?_)
        rw [hI_ab] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hj']
          exact le_of_lt hab
    have hmax : (I_of ({vAnn a, vAnn b} : Finset (Fin K₁.n))).max' hne_ab = b := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ (fun j hj => ?_)
        rw [hI_ab] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact le_of_lt hab
        · rw [Finset.mem_singleton.mp hj']
      · exact Finset.le_max' _ b (by rw [hI_ab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [hmin, hmax]

  have hB₀_sub_pair : ∀ e₁ ∈ B₀, e₁ ⊆ C_ann →
      ∃ a b : Fin C_ann.card,
        a < b ∧
        e₁ = {vAnn a, vAnn b} ∧
        ∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
    intro e₁ he₁_B₀ he₁_sub
    rcases Finset.mem_filter.mp he₁_B₀ with ⟨he₁_edge, _⟩
    rcases Finset.mem_filter.mp he₁_edge with ⟨_, he₁_card, g, hg_lk1, he₁_g⟩
    rcases List.mem_map.mp hg_lk1 with ⟨t₁, ht₁_filt, rfl⟩
    rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_mem, _⟩
    have he₁_tet : e₁ ⊆ zhTetFinset t₁ := he₁_g.trans Finset.sdiff_subset
    rcases Finset.card_eq_two.mp he₁_card with ⟨z₁, z₂, hz_ne, he₁_z⟩
    have hz₁_c : z₁ ∈ C_ann := he₁_sub (he₁_z ▸ Finset.mem_insert_self z₁ {z₂})
    have hz₂_c : z₂ ∈ C_ann :=
      he₁_sub (he₁_z ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
    let i₁ := C_ann.equivFin ⟨z₁, hz₁_c⟩
    let i₂ := C_ann.equivFin ⟨z₂, hz₂_c⟩
    have hv₁ : vAnn i₁ = z₁ := by
      dsimp only [vAnn, i₁]
      rw [Equiv.symm_apply_apply]
    have hv₂ : vAnn i₂ = z₂ := by
      dsimp only [vAnn, i₂]
      rw [Equiv.symm_apply_apply]
    have hi_ne : i₁ ≠ i₂ := fun hEq => hz_ne (hv₁ ▸ hv₂ ▸ congrArg vAnn hEq)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have heq : e₁ = {vAnn i₁, vAnn i₂} := by rw [he₁_z, hv₁, hv₂]
      exact ⟨i₁, i₂, hlt, heq, t₁, ht₁_mem, heq ▸ he₁_tet⟩
    · have heq : e₁ = {vAnn i₂, vAnn i₁} := by rw [he₁_z, Finset.pair_comm z₁ z₂, hv₁, hv₂]
      exact ⟨i₂, i₁, hgt, heq, t₁, ht₁_mem, heq ▸ he₁_tet⟩

  
  have hUnion : ∀ e' : Finset (Fin K'.n), e' ∈ B' ↔ ∃ e₁ ∈ B₀, e' ∈ B_fiber e₁ := by
    intro e'
    rw [hB'_iff e']
    constructor
    · rintro (⟨e₁, he₁_B₀, hnot_sub, rfl⟩ | ⟨a, b, hab, hvab_B₀, k, hk, he'_eq⟩)
      · refine ⟨e₁, he₁_B₀, ?_⟩
        dsimp only [B_fiber]
        rw [dif_neg (fun h => hnot_sub h.1)]
        exact Finset.mem_singleton_self _
      · refine ⟨{vAnn a, vAnn b}, hvab_B₀, ?_⟩
        rw [hB_fiber_ab a b hab, hE_seg_mem a b e']
        exact ⟨k, hk, he'_eq⟩
    · rintro ⟨e₁, he₁_B₀, he'_fib⟩
      by_cases hsub : e₁ ⊆ C_ann
      · obtain ⟨a, b, hab, he₁_ab, _⟩ := hB₀_sub_pair e₁ he₁_B₀ hsub
        rw [he₁_ab, hB_fiber_ab a b hab, hE_seg_mem a b e'] at he'_fib
        rcases he'_fib with ⟨k, hk, he'_eq⟩
        exact Or.inr ⟨a, b, hab, he₁_ab ▸ he₁_B₀, k, hk, he'_eq⟩
      · dsimp only [B_fiber] at he'_fib
        rw [dif_neg (fun h => hsub h.1), Finset.mem_singleton] at he'_fib
        exact Or.inl ⟨e₁, he₁_B₀, hsub, he'_fib⟩

  have hFib : ∀ e₁ ∈ B₀,
      (∀ e' ∈ B_fiber e₁, e'.biUnion suppK₁ = e₁) ∧
      (B_fiber e₁).card = 1 + (if e₁ ⊆ C_ann then w_edge e₁ else 0) ∧
      (∀ z₁ ∈ e₁, ∀ z₂ ∈ e₁, Relation.ReflTransGen R' (mapV z₁) (mapV z₂)) ∧
      (∀ e' ∈ B_fiber e₁, ∀ q ∈ e', ∃ z ∈ e₁, Relation.ReflTransGen R' q (mapV z)) := by
    intro e₁ he₁_B₀
    have hFibSubB' : B_fiber e₁ ⊆ B' :=
      fun e' he' => (hUnion e').mpr ⟨e₁, he₁_B₀, he'⟩
    by_cases hsub : e₁ ⊆ C_ann
    · 
      obtain ⟨a, b, hab, he₁_ab, hex⟩ := hB₀_sub_pair e₁ he₁_B₀ hsub
      obtain ⟨hch_len2, hch_nodup, hch_0, hch_L, hch_mem, hch_card⟩ := hCh a b hab hex
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      have hch_len2' : 2 ≤ ch.length := hch_len2
      have hFib_eq : B_fiber e₁ = E_seg_of a b := by
        rw [he₁_ab, hB_fiber_ab a b hab]
      have hSeg_sub_B' : E_seg_of a b ⊆ B' := hFib_eq ▸ hFibSubB'
      
      have hInv_seg : ∀ e' ∈ B_fiber e₁, e'.biUnion suppK₁ = e₁ := by
        rw [hFib_eq]
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨k, _, rfl⟩
        let hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
        let hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        let u₀ := ch[k.val]'hk0
        let u₁ := ch[k.val + 1]'hk1
        have hu_ne : u₀ ≠ u₁ := by
          intro hEq
          have hk_eq := hch_nodup.getElem_inj_iff.mp hEq
          omega
        have hu₀_sub : supp u₀ ⊆ {a, b} := (hch_mem u₀).mpr (List.getElem_mem hk0)
        have hu₁_sub : supp u₁ ⊆ {a, b} := (hch_mem u₁).mpr (List.getElem_mem hk1)
        have hS_sub : supp u₀ ∪ supp u₁ ⊆ {a, b} := Finset.union_subset hu₀_sub hu₁_sub
        have hS_le2 : (supp u₀ ∪ supp u₁).card ≤ 2 := by
          have hle := Finset.card_le_card hS_sub
          rw [Finset.card_pair (ne_of_lt hab)] at hle
          exact hle
        have hS_ge1 : 1 ≤ (supp u₀ ∪ supp u₁).card :=
          le_trans (hSupp u₀).1 (Finset.card_le_card Finset.subset_union_left)
        have hS_ne1 : (supp u₀ ∪ supp u₁).card ≠ 1 := by
          intro hc1
          rcases Finset.card_eq_one.mp hc1 with ⟨i₀, hS_i₀⟩
          have h0_i₀ : u₀ = cornerOf i₀ :=
            hSupp_sub_sing i₀ u₀ (hS_i₀ ▸ Finset.subset_union_left)
          have h1_i₀ : u₁ = cornerOf i₀ :=
            hSupp_sub_sing i₀ u₁ (hS_i₀ ▸ Finset.subset_union_right)
          exact hu_ne (h0_i₀.trans h1_i₀.symm)
        have hS_eq : supp u₀ ∪ supp u₁ = {a, b} :=
          Finset.eq_of_subset_of_card_le hS_sub (by rw [Finset.card_pair (ne_of_lt hab)]; omega)
        have hBiEq : ({vMap u₀, vMap u₁} : Finset (Fin K'.n)).biUnion suppK₁ =
            suppK₁ (vMap u₀) ∪ suppK₁ (vMap u₁) := by
          ext z
          rw [Finset.mem_biUnion, Finset.mem_union]
          constructor
          · rintro ⟨q, hq, hz⟩
            rcases Finset.mem_insert.mp hq with hq0 | hq1
            · rw [hq0] at hz
              exact Or.inl hz
            · rw [Finset.mem_singleton.mp hq1] at hz
              exact Or.inr hz
          · rintro (hz | hz)
            · exact ⟨vMap u₀, Finset.mem_insert_self _ _, hz⟩
            · exact ⟨vMap u₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hz⟩
        rw [hBiEq, hSuppK₁_vMap u₀, hSuppK₁_vMap u₁, ← Finset.image_union, hS_eq,
          Finset.image_insert, Finset.image_singleton, he₁_ab]
      
      have hCard_seg : (B_fiber e₁).card = 1 + (if e₁ ⊆ C_ann then w_edge e₁ else 0) := by
        rw [hFib_eq, if_pos hsub]
        have hSeg_inj : Function.Injective (fun k : Fin (ch.length - 1) =>
            ({vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
              vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))} : Finset (Fin K'.n))) := by
          intro k₁ k₂ hEq
          have hp_img :
              (({ch[k₁.val]'(Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)),
                 ch[k₁.val + 1]'(Nat.add_lt_of_lt_sub k₁.isLt)} : Finset (Fin N₂)).image vMap) =
              (({ch[k₂.val]'(Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)),
                 ch[k₂.val + 1]'(Nat.add_lt_of_lt_sub k₂.isLt)} : Finset (Fin N₂)).image vMap) := by
            simpa only [Finset.image_insert, Finset.image_singleton] using hEq
          have hp_eq := Finset.image_injective hvMap_inj hp_img
          have hnot_lt : ∀ (i j : Fin (ch.length - 1)),
              ({ch[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
                ch[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)} : Finset (Fin N₂)) =
              {ch[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
               ch[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} →
              ¬ (i.val < j.val) := by
            intro i j hij hlt
            have hmem : ch[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ∈
                ({ch[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)),
                  ch[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)} : Finset (Fin N₂)) := by
              rw [← hij]
              exact Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have hi_eq := hch_nodup.getElem_inj_iff.mp h1
              omega
            · have hi_eq := hch_nodup.getElem_inj_iff.mp (Finset.mem_singleton.mp h2)
              omega
          have hnl1 := hnot_lt k₁ k₂ hp_eq
          have hnl2 := hnot_lt k₂ k₁ hp_eq.symm
          exact Fin.ext (by omega)
        have hE_card : (E_seg_of a b).card = ch.length - 1 := by
          dsimp only [E_seg_of]
          rw [Finset.card_image_of_injective _ hSeg_inj, Finset.card_univ, Fintype.card_fin]
        have hw_eq : w_edge e₁ =
            (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card := by
          dsimp only [w_edge]
          rw [he₁_ab]
          have himg_ab : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) =
              ({a, b} : Finset (Fin C_ann.card)).image vAnn := by
            rw [Finset.image_insert, Finset.image_singleton]
          rw [himg_ab]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => Finset.image_injective hvAnn_inj h, fun h => h ▸ rfl⟩
        rw [hE_card, hw_eq]
        change ch.length - 1 = 1 + (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card
        have hch_card' : (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 = ch.length :=
          hch_card
        omega
      
      have h0 : 0 < ch.length := by omega
      have hL : ch.length - 1 < ch.length := by omega
      have hch0_eq : vMap (ch[0]'h0) = mapV (vAnn a) := by
        rw [hmapV_in a, hCorner_uniq a (ch[0]'h0) (hch_0 h0)]
      have hchL_eq : vMap (ch[ch.length - 1]'hL) = mapV (vAnn b) := by
        rw [hmapV_in b, hCorner_uniq b (ch[ch.length - 1]'hL) (hch_L hL)]
      have hWalk_ch : ∀ (r : ℕ) (hr : r < ch.length),
          Relation.ReflTransGen R' (mapV (vAnn a)) (vMap (ch[r]'hr)) := by
        intro r
        induction r with
        | zero =>
          intro hr
          rw [← hch0_eq]
        | succ d ih =>
          intro hd1
          have hd : d < ch.length := Nat.lt_of_succ_lt hd1
          let k_d : Fin (ch.length - 1) := ⟨d, by omega⟩
          have hseg_mem : ({vMap (ch[d]'hd), vMap (ch[d + 1]'hd1)} : Finset (Fin K'.n)) ∈ B' := by
            apply hSeg_sub_B'
            exact Finset.mem_image.mpr ⟨k_d, Finset.mem_univ k_d, rfl⟩
          have hstep : R' (vMap (ch[d]'hd)) (vMap (ch[d + 1]'hd1)) :=
            ⟨{vMap (ch[d]'hd), vMap (ch[d + 1]'hd1)}, hseg_mem,
              Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          exact Relation.ReflTransGen.tail (ih hd) hstep
      have hWalk_ab : Relation.ReflTransGen R' (mapV (vAnn a)) (mapV (vAnn b)) := by
        rw [← hchL_eq]
        exact hWalk_ch (ch.length - 1) hL
      have hEnds_seg : ∀ z₁ ∈ e₁, ∀ z₂ ∈ e₁,
          Relation.ReflTransGen R' (mapV z₁) (mapV z₂) := by
        rw [he₁_ab]
        intro z₁ hz₁ z₂ hz₂
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁_b
        · rcases Finset.mem_insert.mp hz₂ with rfl | hz₂_b
          · exact Relation.ReflTransGen.refl
          · rw [Finset.mem_singleton.mp hz₂_b]
            exact hWalk_ab
        · rw [Finset.mem_singleton.mp hz₁_b]
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂_b
          · exact hSymmR' hWalk_ab
          · rw [Finset.mem_singleton.mp hz₂_b]
      have hReach_seg : ∀ e' ∈ B_fiber e₁, ∀ q ∈ e',
          ∃ z ∈ e₁, Relation.ReflTransGen R' q (mapV z) := by
        rw [hFib_eq]
        intro e' he' q hq
        have hva_in : vAnn a ∈ e₁ := he₁_ab ▸ Finset.mem_insert_self (vAnn a) {vAnn b}
        rcases Finset.mem_image.mp he' with ⟨k, _, rfl⟩
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · exact ⟨vAnn a, hva_in,
            hSymmR' (hWalk_ch k.val (Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)))⟩
        · rw [Finset.mem_singleton.mp hq1]
          exact ⟨vAnn a, hva_in,
            hSymmR' (hWalk_ch (k.val + 1) (Nat.add_lt_of_lt_sub k.isLt))⟩
      exact ⟨hInv_seg, hCard_seg, hEnds_seg, hReach_seg⟩
    · 
      have hFib_eq : B_fiber e₁ = {e₁.image mapV} :=
        dif_neg (fun h => hsub h.1)
      have he'_B' : e₁.image mapV ∈ B' :=
        hFibSubB' (hFib_eq ▸ Finset.mem_singleton_self _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hFib_eq]
        intro e' he'
        rw [Finset.mem_singleton.mp he']
        exact hBiUnion_mapV e₁
      · rw [hFib_eq, if_neg hsub, Finset.card_singleton]
      · intro z₁ hz₁ z₂ hz₂
        exact Relation.ReflTransGen.single
          ⟨e₁.image mapV, he'_B',
            Finset.mem_image_of_mem mapV hz₁,
            Finset.mem_image_of_mem mapV hz₂⟩
      · rw [hFib_eq]
        intro e' he' q hq
        rw [Finset.mem_singleton.mp he'] at hq
        rcases Finset.mem_image.mp hq with ⟨z, hz_e₁, rfl⟩
        exact ⟨z, hz_e₁, Relation.ReflTransGen.refl⟩

  
  have hBdry₁ : ∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ x.1 ∈ f₁ :=
    (hBase.2.2.2.2.2.2.2.2.1 x).mp hBdry'
  have hDisk₁ : IsCombDisk2 K₁.n lkK₁_w :=
    ((hCombK₁.2.2.2.2.2.2 x.1).2 hBdry₁).1
  have hConn₀ : ∀ z₁ : Fin K₁.n, (∃ e₁ ∈ B₀, z₁ ∈ e₁) →
      ∀ z₂ : Fin K₁.n, (∃ e₁ ∈ B₀, z₂ ∈ e₁) →
        Relation.ReflTransGen R₀ z₁ z₂ :=
    hDisk₁.2.2.2.2.2.2.2.1

  have hLiftWalk : ∀ {z₁ z₂ : Fin K₁.n},
      Relation.ReflTransGen R₀ z₁ z₂ →
      Relation.ReflTransGen R' (mapV z₁) (mapV z₂) := by
    intro z₁ z₂ hRel
    induction hRel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head c d hcd _ ih =>
      rcases hcd with ⟨e₁, he₁, hc, hd⟩
      exact ((hFib e₁ he₁).2.2.1 c hc d hd).trans ih

  refine ⟨?_, ?_⟩
  · 
    intro q₁ ⟨e'₁, he'₁, hq₁⟩ q₂ ⟨e'₂, he'₂, hq₂⟩
    obtain ⟨e₁, he₁_B₀, he'₁_fib⟩ := (hUnion e'₁).mp he'₁
    obtain ⟨e₂, he₂_B₀, he'₂_fib⟩ := (hUnion e'₂).mp he'₂
    obtain ⟨z₁, hz₁_e₁, hq₁_z₁⟩ := (hFib e₁ he₁_B₀).2.2.2 e'₁ he'₁_fib q₁ hq₁
    obtain ⟨z₂, hz₂_e₂, hq₂_z₂⟩ := (hFib e₂ he₂_B₀).2.2.2 e'₂ he'₂_fib q₂ hq₂
    have hWalk_base : Relation.ReflTransGen R₀ z₁ z₂ :=
      hConn₀ z₁ ⟨e₁, he₁_B₀, hz₁_e₁⟩ z₂ ⟨e₂, he₂_B₀, hz₂_e₂⟩
    exact (hq₁_z₁.trans (hLiftWalk hWalk_base)).trans (hSymmR' hq₂_z₂)
  · 
    have hDisj : (↑B₀ : Set (Finset (Fin K₁.n))).PairwiseDisjoint B_fiber := by
      intro e₁ he₁ e₂ he₂ hne
      refine Finset.disjoint_left.mpr (fun e' he'₁ he'₂ => ?_)
      apply hne
      rw [← (hFib e₁ he₁).1 e' he'₁, (hFib e₂ he₂).1 e' he'₂]
    have hB'_eq : B' = B₀.biUnion B_fiber := by
      ext e'
      rw [Finset.mem_biUnion]
      exact hUnion e'
    calc B'.card
        = (B₀.biUnion B_fiber).card := by rw [hB'_eq]
      _ = ∑ e₁ ∈ B₀, (B_fiber e₁).card := Finset.card_biUnion hDisj
      _ = ∑ e₁ ∈ B₀, (1 + if e₁ ⊆ C_ann then w_edge e₁ else 0) :=
            Finset.sum_congr rfl (fun e₁ he₁ => (hFib e₁ he₁).2.1)
      _ = (∑ _e₁ ∈ B₀, 1) + ∑ e₁ ∈ B₀, (if e₁ ⊆ C_ann then w_edge e₁ else 0) :=
            Finset.sum_add_distrib
      _ = B₀.card + ∑ e ∈ E_C_bdry, w_edge e := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter]


theorem cut2epzl_outside_vert_links : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ x : {w : Fin K₁.n // w ∉ C_ann},
         let v : Fin K'.n := fc1tpzEmbOut C_ann N₂ x
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
         ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v ∉ f') →
           lkTris.length + 4 = 2 * (surf2Verts K'.n lkTris).card) ∧
         ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v ∈ f') →
           (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
             ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
               Relation.ReflTransGen
                 (fun a b => ∃ e ∈ surf2BdryEdges K'.n lkTris, a ∈ e ∧ b ∈ e) q₁ q₂) ∧
           lkTris.length + (surf2BdryEdges K'.n lkTris).card + 2 =
             2 * (surf2Verts K'.n lkTris).card)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch _hCarr hBase K' x v lkTris
  obtain ⟨hSlice, _, _, hCann_sub, hOriAnn, hF_ann_iff,
    _, _, _, _, _, _, _, _, _, hSurfTwoSided, _, hTetInterCann, _⟩ := hPrep
  obtain ⟨_, _, _, _, _, hCombK₁,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNotSubX₀, hEdgeFullX₀, _⟩ := hSlice
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let emb_out : {z : Fin K₁.n // z ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let supp : Fin N₂ → Finset (Fin C_ann.card) := fun u =>
    @Finset.filter (Fin C_ann.card) (fun i => 0 < ι_surf (Pi.single u 1) i)
      (Classical.decPred _) Finset.univ
  have hvAnn_inj : Function.Injective vAnn := by
    intro i j hij
    exact C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hemb_inj : Function.Injective emb_out := by
    intro y₁ y₂ hEq
    have hEq' : (fc1tpzOutFinset C_ann).equivFin
        ⟨y₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₁.1, y₁.2⟩⟩ =
      (fc1tpzOutFinset C_ann).equivFin
        ⟨y₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂.1, y₂.2⟩⟩ :=
      Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
    have hSub := (fc1tpzOutFinset C_ann).equivFin.injective hEq'
    have hVal : y₁.1 = y₂.1 := congrArg (fun u : ↥(fc1tpzOutFinset C_ann) => u.1) hSub
    exact Subtype.ext hVal
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hTet : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 ∧ ¬ (zhTetFinset t₁ ⊆ C_ann) :=
    fun t₁ ht₁ => ⟨hCombK₁.2.2.1 t₁ ht₁, fun hsub => hNotSubX₀ t₁ ht₁ (hsub.trans hCann_sub)⟩
  have hFace : ∀ s : Finset (Fin C_ann.card), s.card = 3 →
      (∃ t₁ ∈ K₁.tets, s.image vAnn ⊆ zhTetFinset t₁) →
      ∃ σ ∈ tris_ann, dTriFinset σ = s := by
    intro s hs_card hex
    let f : Finset (Fin K₁.n) := s.image vAnn
    have hf_card : f.card = 3 := by
      dsimp only [f]
      rw [Finset.card_image_of_injective s hvAnn_inj, hs_card]
    have hf_Cann : f ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact hvAnn_mem i
    have hf_surf : f ∈ fc1SurfTris K₁ X₀_1 := by
      unfold fc1SurfTris
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
      exact ⟨⟨hf_Cann.trans hCann_sub, hf_card⟩, hex⟩
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f₀ => decide (f₀ ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_Cann⟩
    obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    refine ⟨σ, hσ_mem, ?_⟩
    have hImgEq : (dTriFinset σ).image vAnn = s.image vAnn := by
      have hd : (dTriFinset σ).image vAnn = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
        simp [dTriFinset]
      rw [hd]
      exact hf_eq.symm
    exact Finset.image_injective hvAnn_inj hImgEq
  have hEdge : ∀ a b : Fin C_ann.card, a ≠ b →
      (∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) := by
    intro a b hab hex
    let e : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he_card : e.card = 2 := Finset.card_pair (fun h => hab (hvAnn_inj h))
    have he_Cann : e ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvAnn_mem a
      · rw [Finset.mem_singleton.mp hz']
        exact hvAnn_mem b
    have he_surf : e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeFullX₀ e he_card (he_Cann.trans hCann_sub) hex
    rcases Finset.mem_filter.mp he_surf with ⟨_, _, f, hf_surf, he_sub_f⟩
    have hf_sub_X0 : f ⊆ X₀_1 := by
      have hf_mem := (List.mem_filter.mp hf_surf).1
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hf_mem
      exact hf_mem.1
    obtain ⟨t_neg, ht_neg, hf_sub_tneg, _⟩ := (hSurfTwoSided f hf_surf).2.1
    have hne_inter : (zhTetFinset t_neg ∩ C_ann).Nonempty :=
      ⟨vAnn a, Finset.mem_inter.mpr
        ⟨hf_sub_tneg (he_sub_f (Finset.mem_insert_self _ _)), hvAnn_mem a⟩⟩
    have hInterEq := hTetInterCann t_neg ht_neg hne_inter
    have hf_Cann : f ⊆ C_ann := by
      intro z hz
      have hz_in : z ∈ zhTetFinset t_neg ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf_sub_tneg hz, hf_sub_X0 hz⟩
      rw [hInterEq] at hz_in
      exact (Finset.mem_inter.mp hz_in).2
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f₀ => decide (f₀ ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_Cann⟩
    obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    have ha_f : vAnn a ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      hf_eq ▸ he_sub_f (Finset.mem_insert_self _ _)
    have hb_f : vAnn b ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      hf_eq ▸ he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha_tri : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
      rcases Finset.mem_insert.mp ha_f with h1 | h23
      · exact Or.inl (hvAnn_inj h1)
      · rcases Finset.mem_insert.mp h23 with h2 | h3
        · exact Or.inr (Or.inl (hvAnn_inj h2))
        · exact Or.inr (Or.inr (hvAnn_inj (Finset.mem_singleton.mp h3)))
    have hb_tri : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
      rcases Finset.mem_insert.mp hb_f with h1 | h23
      · exact Or.inl (hvAnn_inj h1)
      · rcases Finset.mem_insert.mp h23 with h2 | h3
        · exact Or.inr (Or.inl (hvAnn_inj h2))
        · exact Or.inr (Or.inr (hvAnn_inj (Finset.mem_singleton.mp h3)))
    unfold combDirEdges
    rcases ha_tri with rfl | rfl | rfl <;> rcases hb_tri with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact absurd rfl hab
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact absurd rfl hab
  obtain ⟨hS3_supp, hS3_sing, hS3_ch, hS3_patch⟩ :=
    cut2epzlo_patch_disk_face_count tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hOriAnn hRef hPatch
  have hS4 := fun t₁ ht₁ =>
    cut2epzlo_star_local_link_decomp K₁ C_ann tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hOriAnn hRef hPatch hTet hEdge hFace x t₁ ht₁
  let w : Fin K₁.n := x.1
  let T_w := K₁.tets.filter (fun t₁ => decide (w ∈ zhTetFinset t₁))
  let lkK₁_w := T_w.map (fun t₁ => zhTetFinset t₁ \ {w})
  let em_v := fun t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n =>
    ((cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁).filter
      (fun t' => decide (v ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v})
  have hlkTris_eq : lkTris = T_w.flatMap em_v := by
    have hRaw : lkTris = K₁.tets.flatMap em_v := by
      dsimp only [lkTris, K', cut2epzMan, em_v]
      rw [List.filter_flatMap, List.map_flatMap]
    rw [hRaw]
    have hDrop : ∀ l : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        (∀ t₁ ∈ l, w ∉ zhTetFinset t₁ → em_v t₁ = []) →
        l.flatMap em_v = (l.filter (fun t₁ => decide (w ∈ zhTetFinset t₁))).flatMap em_v := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons t₁ tl ih =>
        intro hZero
        have htl := ih (fun t₂ ht₂ => hZero t₂ (List.mem_cons_of_mem t₁ ht₂))
        by_cases hw_in : w ∈ zhTetFinset t₁
        · have hdec : decide (w ∈ zhTetFinset t₁) = true := decide_eq_true hw_in
          simp only [List.filter_cons, hdec, ↓reduceIte, List.flatMap_cons, htl]
        · have hEmpty : em_v t₁ = [] := hZero t₁ List.mem_cons_self hw_in
          have hdec : decide (w ∈ zhTetFinset t₁) = false := decide_eq_false hw_in
          simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
            hEmpty, List.nil_append, htl]
    exact hDrop K₁.tets (fun t₁ ht₁ hnot => (hS4 t₁ ht₁).1 hnot)
  let U_in : Finset (Fin N₂) :=
    Finset.univ.filter (fun u : Fin N₂ => ∃ g ∈ lkK₁_w, (supp u).image vAnn ⊆ g)
  have hSupp_sub_iff : ∀ (u : Fin N₂) (g : Finset (Fin K₁.n)),
      supp u ⊆ Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ g) ↔
        (supp u).image vAnn ⊆ g := by
    intro u g
    constructor
    · intro hsub z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (hsub hi)).2
    · intro hsub i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hsub (Finset.mem_image_of_mem vAnn hi)⟩
  have hVerts_card :
      (surf2Verts K'.n lkTris).card =
        ((surf2Verts K₁.n lkK₁_w) \ C_ann).card + U_in.card := by
    have hSplit := Finset.card_filter_add_card_filter_not
      (s := surf2Verts K'.n lkTris) (p := fun q : Fin K'.n => q.val < fc1tpzNOut C_ann)
    rw [← hSplit]
    have hOut_eq :
        (surf2Verts K'.n lkTris).filter (fun q : Fin K'.n => q.val < fc1tpzNOut C_ann) =
          ((surf2Verts K₁.n lkK₁_w) \ C_ann).attach.image
            (fun z => emb_out ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hq_vert, hq_lt⟩
        let j : Fin (fc1tpzNOut C_ann) := ⟨q.val, hq_lt⟩
        let y_sub := (fc1tpzOutFinset C_ann).equivFin.symm j
        have hy_not : y_sub.1 ∉ C_ann := (Finset.mem_sdiff.mp y_sub.2).2
        let y : {z : Fin K₁.n // z ∉ C_ann} := ⟨y_sub.1, hy_not⟩
        have hemb_y : emb_out y = q := by
          have hj_eq : emb_out y = Fin.castAdd N₂ j := by
            dsimp only [emb_out, fc1tpzEmbOut, y]
            congr 1
            have hy_eq : (⟨y_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y_sub.1, hy_not⟩⟩ :
                ↥(fc1tpzOutFinset C_ann)) = y_sub := Subtype.ext rfl
            rw [hy_eq]
            exact (fc1tpzOutFinset C_ann).equivFin.apply_symm_apply j
          rw [hj_eq]
          exact Fin.ext rfl
        rcases Finset.mem_filter.mp hq_vert with ⟨_, g', hg'_lk, hq_g'⟩
        rw [hlkTris_eq, List.mem_flatMap] at hg'_lk
        rcases hg'_lk with ⟨t₁, ht₁_Tw, hg'_em⟩
        rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
        have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
        rw [← hemb_y] at hq_g'
        have hy_g : y.1 ∈ zhTetFinset t₁ \ {w} :=
          ((hS4 t₁ ht₁_mem).2 hw_in).1 y |>.mp ⟨g', hg'_em, hq_g'⟩
        have hy_vert : y.1 ∈ surf2Verts K₁.n lkK₁_w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, zhTetFinset t₁ \ {w},
            List.mem_map.mpr ⟨t₁, ht₁_Tw, rfl⟩, hy_g⟩
        exact ⟨y.1, Finset.mem_sdiff.mpr ⟨hy_vert, hy_not⟩, hemb_y⟩
      · rintro ⟨z, hz_sd, rfl⟩
        rcases Finset.mem_sdiff.mp hz_sd with ⟨hz_vert, hz_not⟩
        rcases Finset.mem_filter.mp hz_vert with ⟨_, g, hg_lk1, hz_g⟩
        rcases List.mem_map.mp hg_lk1 with ⟨t₁, ht₁_Tw, rfl⟩
        rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
        have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
        obtain ⟨g', hg'_em, hz_g'⟩ :=
          (((hS4 t₁ ht₁_mem).2 hw_in).1 ⟨z, hz_not⟩).mpr hz_g
        let g'₀ : Finset (Fin K'.n) := g'
        have hg'_lk : g'₀ ∈ lkTris := by
          rw [hlkTris_eq]
          exact List.mem_flatMap.mpr ⟨t₁, ht₁_Tw, hg'_em⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g'₀, hg'_lk, hz_g'⟩,
          Fin.castAdd_lt N₂ _⟩
    have hIn_eq :
        (surf2Verts K'.n lkTris).filter (fun q : Fin K'.n => ¬ q.val < fc1tpzNOut C_ann) =
          U_in.image vMap := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hq_vert, hq_ge⟩
        have hq_lt : q.val < fc1tpzNOut C_ann + N₂ := q.isLt
        let u : Fin N₂ := ⟨q.val - fc1tpzNOut C_ann, by omega⟩
        have hvMap_u : vMap u = q := by
          apply Fin.ext
          change fc1tpzNOut C_ann + (q.val - fc1tpzNOut C_ann) = q.val
          omega
        rcases Finset.mem_filter.mp hq_vert with ⟨_, g', hg'_lk, hq_g'⟩
        rw [hlkTris_eq, List.mem_flatMap] at hg'_lk
        rcases hg'_lk with ⟨t₁, ht₁_Tw, hg'_em⟩
        rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
        have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
        rw [← hvMap_u] at hq_g'
        have hsupp_sub := (((hS4 t₁ ht₁_mem).2 hw_in).2.1 u).mp ⟨g', hg'_em, hq_g'⟩
        have himg_sub := (hSupp_sub_iff u (zhTetFinset t₁ \ {w})).mp hsupp_sub
        have hu_Uin : u ∈ U_in :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, zhTetFinset t₁ \ {w},
            List.mem_map.mpr ⟨t₁, ht₁_Tw, rfl⟩, himg_sub⟩
        exact ⟨u, hu_Uin, hvMap_u⟩
      · rintro ⟨u, hu_Uin, rfl⟩
        rcases Finset.mem_filter.mp hu_Uin with ⟨_, g, hg_lk1, himg_sub⟩
        rcases List.mem_map.mp hg_lk1 with ⟨t₁, ht₁_Tw, rfl⟩
        rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
        have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
        have hsupp_sub := (hSupp_sub_iff u (zhTetFinset t₁ \ {w})).mpr himg_sub
        obtain ⟨g', hg'_em, hu_g'⟩ :=
          (((hS4 t₁ ht₁_mem).2 hw_in).2.1 u).mpr hsupp_sub
        let g'₀ : Finset (Fin K'.n) := g'
        have hg'_lk : g'₀ ∈ lkTris := by
          rw [hlkTris_eq]
          exact List.mem_flatMap.mpr ⟨t₁, ht₁_Tw, hg'_em⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g'₀, hg'_lk, hu_g'⟩, ?_⟩
        dsimp only [vMap, fc1tpzVMap]
        rw [Fin.val_natAdd]
        omega
    rw [hOut_eq, hIn_eq]
    have hInj_att : Function.Injective
        (fun z : ↥((surf2Verts K₁.n lkK₁_w) \ C_ann) =>
          emb_out ⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩) := by
      intro z₁ z₂ hEq
      have hSub := hemb_inj hEq
      have hVal : z₁.1 = z₂.1 := congrArg (fun u : {z : Fin K₁.n // z ∉ C_ann} => u.1) hSub
      exact Subtype.ext hVal
    rw [Finset.card_image_of_injective _ hInj_att, Finset.card_attach,
      Finset.card_image_of_injective U_in hvMap_inj]
  let E_C : Finset (Finset (Fin K₁.n)) := (surf2Edges K₁.n lkK₁_w).filter (fun e => e ⊆ C_ann)
  let E_C_bdry : Finset (Finset (Fin K₁.n)) :=
    (surf2BdryEdges K₁.n lkK₁_w).filter (fun e => e ⊆ C_ann)
  let w_tri : Finset (Fin K₁.n) → ℕ := fun g =>
    (Finset.univ.filter (fun u : Fin N₂ =>
      (supp u).card = 3 ∧ (supp u).image vAnn = g)).card
  let w_edge : Finset (Fin K₁.n) → ℕ := fun e =>
    (Finset.univ.filter (fun u : Fin N₂ => (supp u).image vAnn = e)).card
  let F_of : Finset (Fin K₁.n) → ℕ := fun g =>
    1 + 2 * w_tri g + ∑ e ∈ E_C, if e ⊆ g then w_edge e else 0
  have hw_edge_img : ∀ s : Finset (Fin C_ann.card),
      w_edge (s.image vAnn) = (Finset.univ.filter (fun u : Fin N₂ => supp u = s)).card := by
    intro s
    dsimp only [w_edge]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Finset.image_injective hvAnn_inj h, fun h => h ▸ rfl⟩
  have hlkTris_len : lkTris.length = (lkK₁_w.map F_of).sum := by
    rw [hlkTris_eq, List.length_flatMap]
    dsimp only [lkK₁_w]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t₁ ht₁_Tw => ?_
    simp only [Function.comp_apply]
    rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
    have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
    let g := zhTetFinset t₁ \ {w}
    have hg_lk1 : g ∈ lkK₁_w := List.mem_map.mpr ⟨t₁, ht₁_Tw, rfl⟩
    have hg_card : g.card = 3 := by
      dsimp only [g]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hw_in),
        (hTet t₁ ht₁_mem).1, Finset.card_singleton]
    let I_g := Finset.univ.filter (fun i : Fin C_ann.card => vAnn i ∈ g)
    have hIg_img : I_g.image vAnn = g ∩ C_ann := by
      ext z
      simp only [I_g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨i, hi_g, rfl⟩
        exact ⟨hi_g, hvAnn_mem i⟩
      · rintro ⟨hz_g, hz_c⟩
        refine ⟨C_ann.equivFin ⟨z, hz_c⟩, ?_, ?_⟩
        · change (C_ann.equivFin.symm (C_ann.equivFin ⟨z, hz_c⟩)).1 ∈ g
          rw [C_ann.equivFin.symm_apply_apply]
          exact hz_g
        · change (C_ann.equivFin.symm (C_ann.equivFin ⟨z, hz_c⟩)).1 = z
          rw [C_ann.equivFin.symm_apply_apply]
    have hIg_card_le : I_g.card ≤ 3 := by
      have h1 : I_g.card = (I_g.image vAnn).card :=
        (Finset.card_image_of_injective I_g hvAnn_inj).symm
      have h2 : (g ∩ C_ann).card ≤ g.card := Finset.card_le_card Finset.inter_subset_left
      rw [h1, hIg_img]
      omega
    have hFiltEC : E_C.filter (fun e => e ⊆ g) = (I_g.image vAnn).powersetCard 2 := by
      rw [hIg_img]
      ext e
      simp only [E_C, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_inter_iff]
      constructor
      · rintro ⟨⟨⟨he_card, _⟩, he_c⟩, he_g⟩
        exact ⟨⟨he_g, he_c⟩, he_card⟩
      · rintro ⟨⟨he_g, he_c⟩, he_card⟩
        exact ⟨⟨⟨he_card, g, hg_lk1, he_g⟩, he_c⟩, he_g⟩
    have hSumEC : (∑ e ∈ E_C, if e ⊆ g then w_edge e else 0) =
        ∑ e ∈ (I_g.image vAnn).powersetCard 2, w_edge e := by
      rw [← Finset.sum_filter, hFiltEC]
    obtain ⟨hLen_le1, hLen_eq2, hLen_eq3⟩ := ((hS4 t₁ ht₁_mem).2 hw_in).2.2.2
    change (em_v t₁).length = F_of g
    dsimp only [F_of]
    rw [hSumEC]
    by_cases hle1 : I_g.card ≤ 1
    · have hem1 : (em_v t₁).length = 1 := hLen_le1 hle1
      have hwtri0 : w_tri g = 0 := by
        dsimp only [w_tri]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _
        rintro ⟨hu3, hu_eq⟩
        have hu_sub : supp u ⊆ I_g := (hSupp_sub_iff u g).mpr (hu_eq ▸ Finset.Subset.rfl)
        have hle := Finset.card_le_card hu_sub
        omega
      have hpow0 : (I_g.image vAnn).powersetCard 2 = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_powersetCard,
          Finset.card_image_of_injective I_g hvAnn_inj]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hem1, hwtri0, hpow0, Finset.sum_empty]
      omega
    · by_cases heq2 : I_g.card = 2
      · have hne : I_g.Nonempty := Finset.card_pos.mp (by omega)
        let a := I_g.min' hne
        let b := I_g.max' hne
        have hab_pair : a < b ∧ I_g = {a, b} := by
          rcases Finset.card_eq_two.mp heq2 with ⟨x₁, x₂, hx_ne, hIg_x⟩
          have hx₁_in : x₁ ∈ I_g := hIg_x ▸ Finset.mem_insert_self x₁ {x₂}
          have hx₂_in : x₂ ∈ I_g :=
            hIg_x ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
          have ha_le1 : a ≤ x₁ := Finset.min'_le I_g x₁ hx₁_in
          have ha_le2 : a ≤ x₂ := Finset.min'_le I_g x₂ hx₂_in
          have hb_ge1 : x₁ ≤ b := Finset.le_max' I_g x₁ hx₁_in
          have hb_ge2 : x₂ ≤ b := Finset.le_max' I_g x₂ hx₂_in
          have hab : a < b := by
            rcases lt_or_gt_of_ne hx_ne with hlt | hgt
            · exact lt_of_le_of_lt ha_le1 (lt_of_lt_of_le hlt hb_ge2)
            · exact lt_of_le_of_lt ha_le2 (lt_of_lt_of_le hgt hb_ge1)
          have hsub : ({a, b} : Finset (Fin C_ann.card)) ⊆ I_g := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Finset.min'_mem I_g hne
            · rw [Finset.mem_singleton.mp hi']
              exact Finset.max'_mem I_g hne
          have hpair_eq : I_g = {a, b} :=
            (Finset.eq_of_subset_of_card_le hsub
              (by rw [heq2, Finset.card_pair (ne_of_lt hab)])).symm
          exact ⟨hab, hpair_eq⟩
        obtain ⟨hab, hIg_pair⟩ := hab_pair
        have hem2 : (em_v t₁).length = (cut2epzChCan tris_ann tris₂ ι_surf a b).length - 1 :=
          hLen_eq2 hne heq2
        have hvab_sub : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          have heq_img : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) = I_g.image vAnn := by
            rw [hIg_pair]; simp
          rw [heq_img, hIg_img]
          exact Finset.inter_subset_left.trans Finset.sdiff_subset
        have hch_card :
            (Finset.univ.filter (fun u : Fin N₂ => supp u = {a, b})).card + 2 =
              (cut2epzChCan tris_ann tris₂ ι_surf a b).length :=
          (hS3_ch a b (hEdge a b (ne_of_lt hab) ⟨t₁, ht₁_mem, hvab_sub⟩)).2.2.2.2.2
        have hwtri0 : w_tri g = 0 := by
          dsimp only [w_tri]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _
          rintro ⟨hu3, hu_eq⟩
          have hu_sub : supp u ⊆ I_g := (hSupp_sub_iff u g).mpr (hu_eq ▸ Finset.Subset.rfl)
          have hle := Finset.card_le_card hu_sub
          omega
        have hpow1 : (I_g.image vAnn).powersetCard 2 = {I_g.image vAnn} := by
          have hcard_img : (I_g.image vAnn).card = 2 := by
            rw [Finset.card_image_of_injective I_g hvAnn_inj, heq2]
          have hsub : ({I_g.image vAnn} : Finset (Finset (Fin K₁.n))) ⊆
              (I_g.image vAnn).powersetCard 2 := by
            rw [Finset.singleton_subset_iff, Finset.mem_powersetCard]
            exact ⟨Finset.Subset.rfl, hcard_img⟩
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_powersetCard, hcard_img, Finset.card_singleton]; decide)).symm
        rw [hem2, hwtri0, hpow1, Finset.sum_singleton, hw_edge_img, hIg_pair]
        omega
      · have heq3 : I_g.card = 3 := by omega
        obtain ⟨σ, hσ_mem, hdTri_eq, hem3⟩ := hLen_eq3 heq3
        have hdTri_eq' : dTriFinset σ = I_g := hdTri_eq
        have hem3' : (em_v t₁).length = (cut2epPatchTris σ tris₂ ι_surf).length := hem3
        have hPatch_len :
            (cut2epPatchTris σ tris₂ ι_surf).length =
              1 + 2 * (Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)).card +
                ∑ e₀ ∈ (dTriFinset σ).powersetCard 2,
                  (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card :=
          (hS3_patch σ hσ_mem).2
        have hImgEqG : I_g.image vAnn = g := by
          apply Finset.eq_of_subset_of_card_le
          · rw [hIg_img]
            exact Finset.inter_subset_left
          · rw [hg_card, Finset.card_image_of_injective I_g hvAnn_inj, heq3]
        have hwtri_eq :
            w_tri g = (Finset.univ.filter (fun u : Fin N₂ => supp u = dTriFinset σ)).card := by
          dsimp only [w_tri]
          rw [hdTri_eq', ← hImgEqG]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, hEq⟩
            exact Finset.image_injective hvAnn_inj hEq
          · intro hEq
            exact ⟨hEq ▸ heq3, hEq ▸ rfl⟩
        have hPowEq : (I_g.image vAnn).powersetCard 2 =
            (I_g.powersetCard 2).image (fun e₀ => e₀.image vAnn) := by
          ext e
          simp only [Finset.mem_powersetCard, Finset.mem_image]
          constructor
          · rintro ⟨he_sub, he_card⟩
            let e₀ := I_g.filter (fun i => vAnn i ∈ e)
            have he₀_img : e₀.image vAnn = e := by
              ext z
              simp only [e₀, Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨i, ⟨_, hi_e⟩, rfl⟩
                exact hi_e
              · intro hz_e
                rcases Finset.mem_image.mp (he_sub hz_e) with ⟨i, hi_Ig, rfl⟩
                exact ⟨i, ⟨hi_Ig, hz_e⟩, rfl⟩
            have he₀_card : e₀.card = 2 := by
              rw [← Finset.card_image_of_injective e₀ hvAnn_inj, he₀_img, he_card]
            exact ⟨e₀, ⟨Finset.filter_subset _ _, he₀_card⟩, he₀_img⟩
          · rintro ⟨e₀, ⟨he₀_sub, he₀_card⟩, rfl⟩
            exact ⟨Finset.image_subset_image he₀_sub,
              by rw [Finset.card_image_of_injective e₀ hvAnn_inj, he₀_card]⟩
        have hSumPow : (∑ e ∈ (I_g.image vAnn).powersetCard 2, w_edge e) =
            ∑ e₀ ∈ (dTriFinset σ).powersetCard 2,
              (Finset.univ.filter (fun u : Fin N₂ => supp u = e₀)).card := by
          rw [hPowEq, Finset.sum_image (fun a _ b _ h => Finset.image_injective hvAnn_inj h),
            ← hdTri_eq']
          refine Finset.sum_congr rfl fun e₀ _ => hw_edge_img e₀
        rw [hem3', hPatch_len, hwtri_eq, hSumPow]
  let cornerOf : Fin C_ann.card → Fin N₂ :=
    fun i => (Finset.card_eq_one.mp (hS3_sing i)).choose
  have hSupp_corner : ∀ i : Fin C_ann.card, supp (cornerOf i) = {i} := by
    intro i
    have hmem : cornerOf i ∈ Finset.univ.filter (fun u : Fin N₂ => supp u = {i}) := by
      rw [(Finset.card_eq_one.mp (hS3_sing i)).choose_spec]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  let liftV : Fin K₁.n → Fin K'.n := fun z =>
    if hz : z ∈ C_ann then vMap (cornerOf (C_ann.equivFin ⟨z, hz⟩)) else emb_out ⟨z, hz⟩
  have hLift_in_em : ∀ t₁ ∈ T_w, ∀ z ∈ zhTetFinset t₁ \ {w},
      ∃ g' ∈ em_v t₁, liftV z ∈ g' := by
    intro t₁ ht₁_Tw z hz_g
    rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
    have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
    dsimp only [liftV]
    by_cases hz_c : z ∈ C_ann
    · rw [dif_pos hz_c]
      let i := C_ann.equivFin ⟨z, hz_c⟩
      have hvAnn_i : vAnn i = z := by
        dsimp only [vAnn, i]
        rw [C_ann.equivFin.symm_apply_apply]
      have hsub : supp (cornerOf i) ⊆
          Finset.univ.filter (fun j : Fin C_ann.card => vAnn j ∈ zhTetFinset t₁ \ {w}) := by
        rw [hSupp_corner i, Finset.singleton_subset_iff, Finset.mem_filter]
        exact ⟨Finset.mem_univ i, hvAnn_i.symm ▸ hz_g⟩
      exact (((hS4 t₁ ht₁_mem).2 hw_in).2.1 (cornerOf i)).mpr hsub
    · rw [dif_neg hz_c]
      exact (((hS4 t₁ ht₁_mem).2 hw_in).1 ⟨z, hz_c⟩).mpr hz_g
  have hMono_em : ∀ t₁ ∈ T_w, ∀ q₁ q₂ : Fin K'.n,
      Relation.ReflTransGen (fun a b => ∃ g' ∈ em_v t₁, a ∈ g' ∧ b ∈ g') q₁ q₂ →
      Relation.ReflTransGen (fun a b => ∃ g' ∈ lkTris, a ∈ g' ∧ b ∈ g') q₁ q₂ := by
    intro t₁ ht₁_Tw q₁ q₂ hRel
    induction hRel using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a q_mid hstep _ ih =>
      rcases hstep with ⟨g', hg'_em, ha, hmid⟩
      have hg'_lk : g' ∈ lkTris := by
        rw [hlkTris_eq, List.mem_flatMap]
        exact ⟨t₁, ht₁_Tw, hg'_em⟩
      exact Relation.ReflTransGen.head ⟨g', hg'_lk, ha, hmid⟩ ih
  have hLift_step : ∀ g ∈ lkK₁_w, ∀ z₁ ∈ g, ∀ z₂ ∈ g,
      liftV z₁ ∈ surf2Verts K'.n lkTris ∧
      Relation.ReflTransGen (fun a b => ∃ g' ∈ lkTris, a ∈ g' ∧ b ∈ g')
        (liftV z₁) (liftV z₂) := by
    intro g hg_lk1 z₁ hz₁ z₂ hz₂
    rcases List.mem_map.mp hg_lk1 with ⟨t₁, ht₁_Tw, rfl⟩
    rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
    have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
    obtain ⟨g'₁, hg'₁, hz₁_in⟩ := hLift_in_em t₁ ht₁_Tw z₁ hz₁
    obtain ⟨g'₂, hg'₂, hz₂_in⟩ := hLift_in_em t₁ ht₁_Tw z₂ hz₂
    have hg'₁_lk : g'₁ ∈ lkTris := by
      rw [hlkTris_eq, List.mem_flatMap]
      exact ⟨t₁, ht₁_Tw, hg'₁⟩
    have hConn_loc :
        Relation.ReflTransGen (fun a b => ∃ g' ∈ em_v t₁, a ∈ g' ∧ b ∈ g')
          (liftV z₁) (liftV z₂) :=
      (((hS4 t₁ ht₁_mem).2 hw_in).2.2.1 (liftV z₁) (liftV z₂))
        ⟨g'₁, hg'₁, hz₁_in⟩ ⟨g'₂, hg'₂, hz₂_in⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g'₁, hg'₁_lk, hz₁_in⟩,
      hMono_em t₁ ht₁_Tw (liftV z₁) (liftV z₂) hConn_loc⟩
  have hReach_base : ∀ q ∈ surf2Verts K'.n lkTris, ∃ z ∈ surf2Verts K₁.n lkK₁_w,
      Relation.ReflTransGen (fun a b => ∃ g' ∈ lkTris, a ∈ g' ∧ b ∈ g') q (liftV z) := by
    intro q hq_vert
    rcases Finset.mem_filter.mp hq_vert with ⟨_, g', hg'_lk, hq_g'⟩
    rw [hlkTris_eq, List.mem_flatMap] at hg'_lk
    rcases hg'_lk with ⟨t₁, ht₁_Tw, hg'_em⟩
    rcases List.mem_filter.mp ht₁_Tw with ⟨ht₁_mem, hw_b⟩
    have hw_in : w ∈ zhTetFinset t₁ := of_decide_eq_true hw_b
    have hg_pos : 0 < (zhTetFinset t₁ \ {w}).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hw_in),
        (hTet t₁ ht₁_mem).1, Finset.card_singleton]
      omega
    obtain ⟨z, hz_g⟩ := Finset.card_pos.mp hg_pos
    obtain ⟨g'₂, hg'₂, hz_in⟩ := hLift_in_em t₁ ht₁_Tw z hz_g
    have hz_vert : z ∈ surf2Verts K₁.n lkK₁_w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, zhTetFinset t₁ \ {w},
        List.mem_map.mpr ⟨t₁, ht₁_Tw, rfl⟩, hz_g⟩
    have hConn_loc :
        Relation.ReflTransGen (fun a b => ∃ g' ∈ em_v t₁, a ∈ g' ∧ b ∈ g') q (liftV z) :=
      (((hS4 t₁ ht₁_mem).2 hw_in).2.2.1 q (liftV z)) ⟨g', hg'_em, hq_g'⟩ ⟨g'₂, hg'₂, hz_in⟩
    exact ⟨z, hz_vert, hMono_em t₁ ht₁_Tw q (liftV z) hConn_loc⟩
  obtain ⟨hS5_conn, hS5_sph, hS5_disk⟩ :=
    cut2epzlo_surf2_subdiv_conn_and_counts K₁.n K'.n lkK₁_w C_ann N₂ supp F_of lkTris liftV
      (fun u => ⟨(hS3_supp u).1, (hS3_supp u).2.1⟩)
      hS3_sing
      (fun _ _ => rfl)
      hLift_step
      hReach_base
  have hConn_K' : IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris := by
    by_cases hBdry₁ : ∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ w ∈ f₁
    · exact hS5_conn ((hCombK₁.2.2.2.2.2.2 w).2 hBdry₁).1.2.2.2.2.2.1
    · have hInt₁ : ∀ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ → w ∉ f₁ :=
        fun f₁ hf₁ hw₁ => hBdry₁ ⟨f₁, hf₁, hw₁⟩
      exact hS5_conn ((hCombK₁.2.2.2.2.2.2 w).1 hInt₁).2.1
  refine ⟨hConn_K', ?_, ?_⟩
  · intro hInt'
    have hInt₁ : ∀ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ → w ∉ f₁ := by
      intro f₁ hf₁ hw₁
      obtain ⟨f', hf', hv'⟩ := (hBase.2.2.2.2.2.2.2.2.1 x).mpr ⟨f₁, hf₁, hw₁⟩
      exact hInt' f' hf' hv'
    obtain ⟨hClosed₁, _, hEuler₁⟩ := (hCombK₁.2.2.2.2.2.2 w).1 hInt₁
    rw [hlkTris_len, hVerts_card]
    exact hS5_sph hClosed₁ hEuler₁
  · intro hBdry'
    have hBdry₁ : ∃ f₁ : Finset (Fin K₁.n), K₁.isBdryFace f₁ ∧ w ∈ f₁ :=
      (hBase.2.2.2.2.2.2.2.2.1 x).mp hBdry'
    obtain ⟨hDisk₁, _, _⟩ := (hCombK₁.2.2.2.2.2.2 w).2 hBdry₁
    obtain ⟨hWalk_bdry, hBdry_card⟩ :=
      cut2epzlo_bdry_edges_conn_and_card K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf
        hCombK₁ hBase hRef.2.2.2.1
        (fun u => ⟨(hS3_supp u).1, (hS3_supp u).2.2⟩)
        (fun a b hab hex => hS3_ch a b (hEdge a b (ne_of_lt hab) hex))
        x hBdry'
    refine ⟨hWalk_bdry, ?_⟩
    rw [hlkTris_len, hBdry_card, hVerts_card]
    exact hS5_disk hDisk₁


theorem cut2epzli_ann_ring_and_trichotomy : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
       ∀ u : Fin N₂, u ∉ cyc₂_m → u ∉ cyc₂_p →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         let V_lk := surf2Verts K'.n lkTris
         let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
         ((∃ σ ∈ tris_ann, ∀ i ∈ dTriFinset σ, 0 < ι_surf (Pi.single u 1) i) ∨
          (∃ a b : Fin C_ann.card,
            a < b ∧
            (a, b) ∈ combDirEdges tris_ann ∧
            (b, a) ∈ combDirEdges tris_ann ∧
            (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b →
              ¬ (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ f_b)) ∧
            0 < ι_surf (Pi.single u 1) a ∧
            0 < ι_surf (Pi.single u 1) b ∧
            ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) ∨
          (∃ a : Fin C_ann.card,
            a ∉ cyc_m ∧
            a ∉ cyc_p ∧
            (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn a ∉ f_b) ∧
            ι_surf (Pi.single u 1) = Pi.single a 1)) ∧
         (V_lk ∩ C'₂).Nonempty ∧
         (V_lk ∩ C'₂).card = d₂ ∧
         (∀ q₁ ∈ V_lk ∩ C'₂, ∀ q₂ ∈ V_lk ∩ C'₂,
           Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q₁ q₂)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hBase
    K' C'₂ vAnn u hu_m hu_p v lkTris V_lk d₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let F_ann : List (Finset (Fin K₁.n)) :=
    (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  let F₁_std : List (Finset (Fin C_ann.card)) := tris_ann.map dTriFinset
  let F₂_std : List (Finset (Fin N₂)) := tris₂.map dTriFinset
  let bdryDir₁ : List (Fin C_ann.card × Fin C_ann.card) :=
    cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap
  
  rcases hPrep with ⟨hProper, h_pr1, h_pr2, hC_sub_X0, hOriAnn, hFann_iff, hCycm_T, hCycp_T,
    h_pr3, h_pr4, h_pr5, h_pr6, h_pr7, h_pr8, h_pr9, hSurfTets, h_pr10, hIsoC, h_pr11⟩
  clear h_pr1 h_pr2 h_pr3 h_pr4 h_pr5 h_pr6 h_pr7 h_pr8 h_pr9 h_pr10 h_pr11
  rcases hProper with ⟨h_pp1, h_pp2, h_pp3, h_pp4, h_pp5, hFC1_K1, h_pp6, h_pp7, h_pp8,
    h_pp9, h_pp10, h_pp11, h_pp12, h_pp13, h_pp14, hBdryCar_K1,
    h_pp15, h_pp16, h_pp17, h_pp18, h_pp19, h_pp20, h_pp21, h_pp22, h_pp23, h_pp24,
    h_pp25, h_pp26, h_pp27, h_pp28, h_pp29, h_pp30, hNoAllX0, hEdgeX0, h_pp31, hBdryEdgeX0, h_pp32⟩
  clear h_pp1 h_pp2 h_pp3 h_pp4 h_pp5 h_pp6 h_pp7 h_pp8 h_pp9 h_pp10 h_pp11 h_pp12 h_pp13
    h_pp14 h_pp15 h_pp16 h_pp17 h_pp18 h_pp19 h_pp20 h_pp21 h_pp22 h_pp23 h_pp24 h_pp25
    h_pp26 h_pp27 h_pp28 h_pp29 h_pp30 h_pp31 h_pp32
  have hTetCard4_K1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K1.2.2.1
  clear hFC1_K1
  rcases hRef with ⟨hOriAnn₂, h_rf1, h_rf2, hUniqVert, hTriSub, hChains, h_rf3⟩
  clear h_rf1 h_rf2 h_rf3
  rcases hPatch with ⟨hPatchPart, h_pt1, hPatchRev, h_pt2⟩
  clear h_pt1 h_pt2
  rcases hBase with ⟨h_bs1, h_bs2, h_bs3, h_bs4, h_bs5, h_bs6, hBdryIff_K', h_bs8, h_bs9, hBdryVert_K'⟩
  clear h_bs1 h_bs2 h_bs3 h_bs4 h_bs5 h_bs6 h_bs8 h_bs9
  rcases hOriAnn with ⟨h_oa1, h_oa2, hF₁_nodup, hTri₁_ndeg, h_oa3, h_oa4, h_oa5, h_oa6,
    h_oa7, h_oa8, h_oa9, h_oa10, h_oa11, hDirFlip₁, hBdryEdges₁, h_oa12, h_oa13⟩
  clear h_oa1 h_oa2 h_oa3 h_oa4 h_oa5 h_oa6 h_oa7 h_oa8 h_oa9 h_oa10 h_oa11 h_oa12 h_oa13
  rcases hOriAnn₂ with ⟨h_ob1, h_ob2, hF₂_nodup, hTri₂_ndeg, hSurfVerts₂, h_ob3, h_ob4, h_ob5,
    h_ob6, h_ob7, h_ob8, h_ob9, h_ob10, h_ob11, h_ob12, hVertLinks₂, h_ob13⟩
  clear h_ob1 h_ob2 h_ob3 h_ob4 h_ob5 h_ob6 h_ob7 h_ob8 h_ob9 h_ob10 h_ob11 h_ob12 h_ob13
  
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann := fun i => (C_ann.equivFin.symm i).2
  have hInj_vAnn : Function.Injective vAnn := by
    intro i j hij
    exact C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hEquiv_vAnn : ∀ (x : Fin K₁.n) (hx : x ∈ C_ann), vAnn (C_ann.equivFin ⟨x, hx⟩) = x := by
    intro x hx
    dsimp only [vAnn]
    simp
  have hInj_vMap : Function.Injective vMap := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [vMap, fc1tpzVMap] at hval
    rw [Fin.val_natAdd, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)
  have hDisj_out_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u' : Fin N₂),
      emb_out x ≠ vMap u' := by
    intro x u' heq
    have hval : (emb_out x).val = (vMap u').val := congrArg Fin.val heq
    have h1 : (emb_out x).val < (fc1tpzOutFinset C_ann).card :=
      ((fc1tpzOutFinset C_ann).equivFin
        ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩).isLt
    have h2 : (vMap u').val = (fc1tpzOutFinset C_ann).card + u'.val := rfl
    omega
  have hTriCard : ∀ {m : ℕ} (τ : CombTri m),
      τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 → (dTriFinset τ).card = 3 := by
    intro m τ ⟨h12, h23, h31⟩
    exact Finset.card_eq_three.mpr ⟨τ.1, τ.2.1, τ.2.2, h12, h31.symm, h23, rfl⟩
  have hNoAllC_bdry : ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → ¬ (f_b ⊆ C_ann) := by
    intro f_b hf_b hsubC
    have hf_card : f_b.card = 3 := hf_b.1
    have hf_len := hf_b.2
    obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_length_pos (by omega : 0 <
      (K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length)
    have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_filt).1
    have hf_sub_t₁ : f_b ⊆ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_filt).2
    have hf_surf : f_b ∈ fc1SurfTris K₁ X₀_1 := by
      refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨t₁, ht₁_mem, hf_sub_t₁⟩⟩
      exact Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hsubC.trans hC_sub_X0, hf_card⟩)
    exact (hSurfTets f_b hf_surf).1 hf_b
  have hUndirToDir : ∀ {m : ℕ} (tris : List (CombTri m)) (x y : Fin m), x ≠ y →
      (∃ τ ∈ tris, ({x, y} : Finset (Fin m)) ⊆ dTriFinset τ) →
      ((x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris) := by
    intro m tris x y hxy ⟨τ, hτ, hsub⟩
    have hx : x ∈ dTriFinset τ := hsub (Finset.mem_insert_self x {y})
    have hy : y ∈ dTriFinset τ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    · exact absurd rfl hxy
    · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
    · exact absurd rfl hxy
  have hCoarseEdge : ∀ a b : Fin C_ann.card, a ≠ b →
      (∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) := by
    intro a b hab ht_ex
    let e_K : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he_card : e_K.card = 2 := Finset.card_pair (hInj_vAnn.ne hab)
    have he_subC : e_K ⊆ C_ann := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hvAnn_mem a
      · rw [Finset.mem_singleton.mp hw']; exact hvAnn_mem b
    have he_surf : e_K ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeX0 e_K he_card (he_subC.trans hC_sub_X0) ht_ex
    obtain ⟨_, ⟨f, hf_surf, he_sub_f⟩⟩ := (Finset.mem_filter.mp he_surf).2
    have hf_sub_X0 : f ⊆ X₀_1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_surf).1)).1
    obtain ⟨t₂, ht₂, hf_sub_t₂⟩ := of_decide_eq_true (List.mem_filter.mp hf_surf).2
    have hva_in_f : vAnn a ∈ f := he_sub_f (Finset.mem_insert_self _ _)
    have ht₂_ne : (zhTetFinset t₂ ∩ C_ann).Nonempty :=
      ⟨vAnn a, Finset.mem_inter.mpr ⟨hf_sub_t₂ hva_in_f, hvAnn_mem a⟩⟩
    have hf_subC : f ⊆ C_ann := by
      intro w hw
      have hw_inter : w ∈ zhTetFinset t₂ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hf_sub_t₂ hw, hf_sub_X0 hw⟩
      rw [hIsoC t₂ ht₂ ht₂_ne] at hw_inter
      exact (Finset.mem_inter.mp hw_inter).2
    have hf_Fann : f ∈ F_ann := List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_subC⟩
    obtain ⟨σ, hσ, hf_eq⟩ := (hFann_iff f).mp hf_Fann
    have hf_img : f = (dTriFinset σ).image vAnn := by
      rw [hf_eq]; ext w; simp [dTriFinset, vAnn]
    have he_img : e_K = ({a, b} : Finset (Fin C_ann.card)).image vAnn := by
      ext w; simp [e_K]
    rw [he_img, hf_img] at he_sub_f
    exact hUndirToDir tris_ann a b hab ⟨σ, hσ, (Finset.image_subset_image_iff hInj_vAnn).mp he_sub_f⟩
  have hChSpec : ∀ (a b : Fin C_ann.card),
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      ∀ (ch : List (Fin N₂)), ch = cut2epzChCan tris_ann tris₂ ι_surf a b →
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) ∧
      (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u' ∈ ch) := by
    intro a b hab ch hch_def
    obtain ⟨ch₀, h1, h2, h3, h4, h5, h6, h7⟩ := hChains a b hab
    have h_cls : (letI := Classical.propDecidable
        ∃ ch' : List (Fin N₂),
          2 ≤ ch'.length ∧
          ch'.Nodup ∧
          (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single a 1) ∧
          (∀ hL : ch'.length - 1 < ch'.length,
            ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single b 1) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
            let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch'[k + 1]'hk
            ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
            ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u' : Fin N₂,
            ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u' ∈ ch') ∧
          (∀ e ∈ surf2Edges N₂ F₂_std,
            (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
            ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
              e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk})) := by
      refine ⟨ch₀, h1, h2, ?_, ?_, ?_, ?_, ?_⟩
      · convert h3
      · convert h4
      · intro k hk
        dsimp only
        convert h5 k hk
      · convert h6
      · convert h7
    have hchoose_eq : cut2epzChCan tris_ann tris₂ ι_surf a b = Classical.choose h_cls := by
      unfold cut2epzChCan
      exact dif_pos h_cls
    have hch_eq : ch = Classical.choose h_cls := hch_def.trans hchoose_eq
    subst hch_eq
    have hspec := Classical.choose_spec h_cls
    refine ⟨hspec.1, hspec.2.1, ?_, ?_, ?_, ?_⟩
    · convert hspec.2.2.1
    · convert hspec.2.2.2.1
    · intro k hk
      convert hspec.2.2.2.2.1 k hk
    · convert hspec.2.2.2.2.2.1
  
  let lkE₂ : List (Finset (Fin N₂)) :=
    (F₂_std.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
  let lkV₂ : Finset (Fin N₂) := Finset.univ.filter (fun z : Fin N₂ => ∃ s ∈ lkE₂, z ∈ s)
  have hlk₂_all := hVertLinks₂ u
  have hlkV₂_conn : IsSimpleGraphConn lkV₂ lkE₂ := hlk₂_all.1
  have hlkV₂_ne : lkV₂.Nonempty := hlkV₂_conn.1
  have hlkV₂_path : ∀ z₁ ∈ lkV₂, ∀ z₂ ∈ lkV₂,
      Relation.ReflTransGen (fun x y => ∃ s ∈ lkE₂, x ∈ s ∧ y ∈ s) z₁ z₂ := hlkV₂_conn.2
  have hlk₂_deg2 : ∀ z ∈ lkV₂, (lkE₂.filter (fun s => decide (z ∈ s))).length = 2 :=
    hlk₂_all.2.2 ⟨hu_m, hu_p⟩
  have hlkE₂_len : lkE₂.length = d₂ := by
    dsimp only [lkE₂, F₂_std, d₂]
    rw [List.length_map, List.filter_map]
    simp only [Function.comp_def, List.length_map]
  have hlkE₂_nodup : lkE₂.Nodup := by
    refine (hF₂_nodup.filter _).map_on ?_
    intro f₁ hf₁ f₂ hf₂ heq
    have hu₁ : {u} ⊆ f₁ :=
      Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp hf₁).2)
    have hu₂ : {u} ⊆ f₂ :=
      Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp hf₂).2)
    calc f₁ = (f₁ \ {u}) ∪ {u} := (Finset.sdiff_union_of_subset hu₁).symm
      _ = (f₂ \ {u}) ∪ {u} := by rw [heq]
      _ = f₂ := Finset.sdiff_union_of_subset hu₂
  have hlkE₂_card_sub : ∀ s ∈ lkE₂, s.card = 2 ∧ s ⊆ lkV₂ := by
    intro s hs
    obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs
    have hf_mem : f ∈ F₂_std := (List.mem_filter.mp hf_filt).1
    have hu_f : u ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf_mem
    have hcard3 : (dTriFinset τ).card = 3 := hTriCard τ (hTri₂_ndeg τ hτ)
    constructor
    · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_f),
        hcard3, Finset.card_singleton]
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, dTriFinset τ \ {u}, hs, hz⟩
  have hlkV₂_card : lkV₂.card = d₂ := by
    let T_inc : ℕ := ∑ s ∈ lkE₂.toFinset, ∑ z ∈ lkV₂, (if z ∈ s then (1 : ℕ) else 0)
    have hT_row : T_inc = 2 * d₂ := by
      dsimp only [T_inc]
      have hEach : ∀ s ∈ lkE₂.toFinset,
          (∑ z ∈ lkV₂, (if z ∈ s then (1 : ℕ) else 0)) = 2 := by
        intro s hs_tf
        obtain ⟨hs_card, hs_sub⟩ := hlkE₂_card_sub s (List.mem_toFinset.mp hs_tf)
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : lkV₂.filter (fun z => z ∈ s) = s := by
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hz => ⟨hs_sub hz, hz⟩⟩
        rw [hFiltEq, hs_card]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hlkE₂_nodup, hlkE₂_len, mul_comm]
    have hT_col : T_inc = 2 * lkV₂.card := by
      dsimp only [T_inc]
      rw [Finset.sum_comm]
      have hEachZ : ∀ z ∈ lkV₂,
          (∑ s ∈ lkE₂.toFinset, (if z ∈ s then (1 : ℕ) else 0)) = 2 := by
        intro z hz
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : lkE₂.toFinset.filter (fun s => z ∈ s) =
            (lkE₂.filter (fun s => decide (z ∈ s))).toFinset := by
          ext s
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hFiltEq, List.toFinset_card_of_nodup (hlkE₂_nodup.filter _), hlk₂_deg2 z hz]
      rw [Finset.sum_congr rfl hEachZ, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  
  have hStepLift : ∀ s ∈ lkE₂, ∃ g ∈ lkTris, s.image vMap ⊆ g := by
    intro s hs
    obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs
    have hf_mem : f ∈ F₂_std := (List.mem_filter.mp hf_filt).1
    have hu_τ : u ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf_mem
    obtain ⟨σ, ⟨hσ, hτ_patch⟩, _⟩ := hPatchPart τ hτ
    let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    have hf_σ_Fann : f_σ ∈ F_ann := (hFann_iff f_σ).mpr ⟨σ, hσ, rfl⟩
    have hf_σ_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf_σ_Fann).1
    have hf_σ_subC : f_σ ⊆ C_ann := of_decide_eq_true (List.mem_filter.mp hf_σ_Fann).2
    have hf_σ_img : f_σ = (dTriFinset σ).image vAnn := by
      ext x; simp [f_σ, dTriFinset]
    have hf_σ_card : f_σ.card = 3 := by
      rw [hf_σ_img, Finset.card_image_of_injective _ hInj_vAnn]
      exact hTriCard σ (hTri₁_ndeg σ hσ)
    obtain ⟨t_pos, ht_pos, hf_sub_tpos, _⟩ := (hSurfTets f_σ hf_σ_surf).2.2
    have htpos_card : (zhTetFinset t_pos).card = 4 := hTetCard4_K1 t_pos ht_pos
    have hf_sub_inter : f_σ ⊆ zhTetFinset t_pos ∩ C_ann :=
      Finset.subset_inter hf_sub_tpos hf_σ_subC
    have hinter_le4 : (zhTetFinset t_pos ∩ C_ann).card ≤ 4 :=
      htpos_card ▸ Finset.card_le_card Finset.inter_subset_left
    have hinter_ge3 : 3 ≤ (zhTetFinset t_pos ∩ C_ann).card :=
      hf_σ_card ▸ Finset.card_le_card hf_sub_inter
    have hinter_ne4 : (zhTetFinset t_pos ∩ C_ann).card ≠ 4 := by
      intro hc4
      have heq : zhTetFinset t_pos ∩ C_ann = zhTetFinset t_pos :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub_C : zhTetFinset t_pos ⊆ C_ann := by
        rw [← heq]; exact Finset.inter_subset_right
      exact hNoAllX0 t_pos ht_pos (hsub_C.trans hC_sub_X0)
    have hinter_card : (zhTetFinset t_pos ∩ C_ann).card = 3 := by omega
    have hinter_eq : zhTetFinset t_pos ∩ C_ann = f_σ :=
      (Finset.eq_of_subset_of_card_le hf_sub_inter (by omega)).symm
    have hout_card : (zhTetFinset t_pos \ C_ann).card = 1 := by
      have hcs := Finset.card_sdiff_add_card_inter (zhTetFinset t_pos) C_ann
      omega
    
    let tSet := zhTetFinset t_pos
    let inC : List (Fin C_ann.card) :=
      (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ tSet) (Classical.propDecidable _))
    let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
      (List.finRange K₁.n).filterMap (fun w =>
        @dite _ (w ∈ tSet ∧ w ∉ C_ann) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
    have hinC_nodup : inC.Nodup := (List.nodup_finRange _).filter _
    have hinC_len : inC.length = 3 := by
      rw [← List.toFinset_card_of_nodup hinC_nodup]
      have hbij : inC.toFinset = (tSet ∩ C_ann).attach.image (fun x =>
          C_ann.equivFin ⟨x.1, (Finset.mem_inter.mp x.2).2⟩) := by
        ext i
        simp only [inC, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hi
          refine ⟨(C_ann.equivFin.symm i).1, Finset.mem_inter.mpr ⟨hi, (C_ann.equivFin.symm i).2⟩, ?_⟩
          simp
        · rintro ⟨x, hx, rfl⟩
          simpa using (Finset.mem_inter.mp hx).1
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, hinter_card]
      · intro x y hxy
        exact Subtype.ext (Subtype.mk.inj (C_ann.equivFin.injective hxy))
    have houtC_nodup : outC.Nodup := by
      refine (List.nodup_finRange K₁.n).filterMap ?_
      intro a b x ha hb
      split_ifs at ha with ha'
      · split_ifs at hb with hb'
        · cases ha; cases hb; rfl
        · simp at hb
      · simp at ha
    have houtC_len : outC.length = 1 := by
      rw [← List.toFinset_card_of_nodup houtC_nodup]
      obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hout_card
      have hmem0 : w₀ ∈ tSet ∧ w₀ ∉ C_ann := by
        have : w₀ ∈ tSet \ C_ann := by rw [hw₀]; exact Finset.mem_singleton_self w₀
        exact Finset.mem_sdiff.mp this
      have htf : outC.toFinset = {⟨w₀, hmem0.2⟩} := by
        ext x
        simp only [outC, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha⟩
          split_ifs at ha with ha'
          cases ha
          have ha_mem : a ∈ tSet \ C_ann := Finset.mem_sdiff.mpr ha'
          rw [hw₀, Finset.mem_singleton] at ha_mem
          subst ha_mem; rfl
        · rintro rfl
          exact ⟨w₀, by simp [hmem0]⟩
      rw [htf, Finset.card_singleton]
    rcases inC_eq : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;>
      try (rw [inC_eq] at hinC_len; simp at hinC_len)
    rcases outC_eq : outC with _ | ⟨w, _ | _⟩ <;>
      try (rw [outC_eq] at houtC_len; simp at houtC_len)
    let pred_σ : CombTri C_ann.card → Bool :=
      letI := Classical.propDecidable
      fun σ' => decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
    have hpred_iff : ∀ σ' : CombTri C_ann.card, pred_σ σ' = true ↔
        (∀ j : Fin C_ann.card,
          (j = σ'.1 ∨ j = σ'.2.1 ∨ j = σ'.2.2) ↔ (j = i₀ ∨ j = i₁ ∨ j = i₂)) := by
      intro σ'
      have hstd : pred_σ σ' =
          decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card))) := by
        dsimp only [pred_σ]
        convert rfl
      rw [hstd, decide_eq_true_eq, Finset.ext_iff]
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
    have hmem_inC : ∀ j : Fin C_ann.card,
        (j = i₀ ∨ j = i₁ ∨ j = i₂) ↔ (j = σ.1 ∨ j = σ.2.1 ∨ j = σ.2.2) := by
      intro j
      have hj1 : j ∈ inC ↔ vAnn j ∈ tSet := by simp [inC, vAnn]
      have hj2 : vAnn j ∈ tSet ↔ vAnn j ∈ tSet ∩ C_ann :=
        ⟨fun h => Finset.mem_inter.mpr ⟨h, hvAnn_mem j⟩, fun h => (Finset.mem_inter.mp h).1⟩
      rw [inC_eq] at hj1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj1
      rw [hj1, hj2, hinter_eq]
      simp only [f_σ, Finset.mem_insert, Finset.mem_singleton, hInj_vAnn.eq_iff]
    have hpσ : pred_σ σ = true := (hpred_iff σ).mpr (fun j => (hmem_inC j).symm)
    have hfind_σ : tris_ann.find? pred_σ = some σ := by
      cases hfind : tris_ann.find? pred_σ with
      | none =>
        exact absurd hpσ ((List.find?_eq_none.mp hfind) σ hσ)
      | some σ' =>
        have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hfind
        have hpσ' : pred_σ σ' = true := List.find?_some hfind
        have hset_eq : dTriFinset σ' = dTriFinset σ := by
          ext j
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
          exact ((hpred_iff σ').mp hpσ' j).trans (hmem_inC j)
        have hInjOn := (List.nodup_map_iff_inj_on (hF₁_nodup.of_map dTriFinset)).mp hF₁_nodup
        rw [hInjOn σ' hσ'_mem σ hσ hset_eq]
    let posOri := zhTetHasOrientedFace t_pos (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
    let t'_τ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
      if posOri then (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      else (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
    have ht'_emit : t'_τ ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t_pos := by
      dsimp only [cut2epzEmitTet]
      have hinC_def : (List.finRange C_ann.card).filter (fun i =>
          @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t_pos) (Classical.propDecidable _)) = inC := rfl
      have houtC_def : (List.finRange K₁.n).filterMap (fun w =>
          @dite _ (w ∈ zhTetFinset t_pos ∧ w ∉ C_ann) (Classical.propDecidable _)
            (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = outC := rfl
      rw [hinC_def, houtC_def, inC_eq, outC_eq]
      dsimp only
      have hpred_def : (letI := Classical.propDecidable
          fun σ' : CombTri C_ann.card =>
            decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) = pred_σ := rfl
      rw [hpred_def, hfind_σ]
      dsimp only
      refine List.mem_map.mpr ⟨τ, hτ_patch, ?_⟩
      dsimp only [t'_τ, posOri, vAnn, emb_out, vMap]
      by_cases hp : zhTetHasOrientedFace t_pos (C_ann.equivFin.symm σ.1).1
          (C_ann.equivFin.symm σ.2.1).1 (C_ann.equivFin.symm σ.2.2).1 = true
      · rw [if_pos hp, if_pos hp]; exact rfl
      · rw [if_neg hp, if_neg hp]; exact rfl
    have ht'_K' : t'_τ ∈ K'.tets := List.mem_flatMap.mpr ⟨t_pos, ht_pos, ht'_emit⟩
    have hτ_in_tet : ∀ z ∈ dTriFinset τ, vMap z ∈ zhTetFinset t'_τ := by
      intro z hz
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      dsimp only [t'_τ]
      split_ifs <;> rcases hz with rfl | rfl | rfl <;>
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have hv_in_tet : v ∈ zhTetFinset t'_τ := hτ_in_tet u hu_τ
    refine ⟨zhTetFinset t'_τ \ {v}, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨t'_τ, List.mem_filter.mpr ⟨ht'_K', decide_eq_true hv_in_tet⟩, rfl⟩
    · intro q hq
      obtain ⟨z, hz_s, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hz_τ, hz_ne⟩ := Finset.mem_sdiff.mp hz_s
      exact Finset.mem_sdiff.mpr ⟨hτ_in_tet z hz_τ,
        Finset.notMem_singleton.mpr (hInj_vMap.ne (Finset.notMem_singleton.mp hz_ne))⟩
  have hEqSet : V_lk ∩ C'₂ = lkV₂.image vMap := by
    ext q
    constructor
    · intro hq
      obtain ⟨hq_Vlk, hq_C2⟩ := Finset.mem_inter.mp hq
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq_C2
      change vMap z ∈ (lkV₂.image vMap)
      obtain ⟨_, ⟨g, hg_lk, hz_g⟩⟩ := Finset.mem_filter.mp hq_Vlk
      obtain ⟨t', ht'_filt, rfl⟩ := List.mem_map.mp hg_lk
      have ht'_K' : t' ∈ K'.tets := (List.mem_filter.mp ht'_filt).1
      have hv_t' : vMap u ∈ zhTetFinset t' := of_decide_eq_true (List.mem_filter.mp ht'_filt).2
      obtain ⟨hz_t', hz_ne_v⟩ := Finset.mem_sdiff.mp hz_g
      have hzu_ne : z ≠ u := fun h => Finset.notMem_singleton.mp hz_ne_v (congrArg vMap h)
      obtain ⟨t₁, ht₁, ht'_emit⟩ := List.mem_flatMap.mp ht'_K'
      
      suffices h_ex_tri : ∃ τ ∈ tris₂, u ∈ dTriFinset τ ∧ z ∈ dTriFinset τ by
        obtain ⟨τ, hτ, hu_τ, hz_τ⟩ := h_ex_tri
        refine Finset.mem_image_of_mem vMap (Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          dTriFinset τ \ {u}, ?_, ?_⟩)
        · exact List.mem_map.mpr ⟨dTriFinset τ,
            List.mem_filter.mpr ⟨List.mem_map_of_mem hτ, decide_eq_true hu_τ⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hz_τ, Finset.notMem_singleton.mpr hzu_ne⟩
      
      let t'₀ : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) := t'
      have ht'₀_emit : t'₀ ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ := ht'_emit
      have hv_t'₀ : fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t'₀ := hv_t'
      have hz_t'₀ : fc1tpzVMap C_ann N₂ z ∈ zhTetFinset t'₀ := hz_t'
      let tSet := zhTetFinset t₁
      let inC : List (Fin C_ann.card) :=
        (List.finRange C_ann.card).filter (fun i =>
          @decide ((C_ann.equivFin.symm i).1 ∈ tSet) (Classical.propDecidable _))
      let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
        (List.finRange K₁.n).filterMap (fun w =>
          @dite _ (w ∈ tSet ∧ w ∉ C_ann) (Classical.propDecidable _)
            (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
      dsimp only [cut2epzEmitTet] at ht'₀_emit
      have hinC_def : (List.finRange C_ann.card).filter (fun i =>
          @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) = inC := rfl
      have houtC_def : (List.finRange K₁.n).filterMap (fun w =>
          @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
            (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = outC := rfl
      rw [hinC_def, houtC_def] at ht'₀_emit
      have hinC_lt : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      have hTwoVMap_inC : ∀ (q₀ q₁ q₂ q₃ : Fin (fc1tpzNOut C_ann + N₂)),
          fc1tpzMapVOpt C_ann N₂ ι_surf t₁.1 = some q₀ →
          fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.1 = some q₁ →
          fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.1 = some q₂ →
          fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.2 = some q₃ →
          t'₀ = (q₀, q₁, q₂, q₃) →
          ∃ i_u ∈ inC, ∃ i_z ∈ inC, i_u ≠ i_z := by
        intro q₀ q₁ q₂ q₃ h0 h1 h2 h3 hm
        have hOpt_inC : ∀ x ∈ tSet, ∀ u' : Fin N₂,
            fc1tpzMapVOpt C_ann N₂ ι_surf x = some (fc1tpzVMap C_ann N₂ u') →
            ∃ hx : x ∈ C_ann, C_ann.equivFin ⟨x, hx⟩ ∈ inC := by
          intro x hx_t u' hopt
          unfold fc1tpzMapVOpt at hopt
          split_ifs at hopt with hxC
          · refine ⟨hxC, ?_⟩
            simp only [inC, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            simpa using hx_t
          · exfalso
            exact hDisj_out_vMap ⟨x, hxC⟩ u' (Option.some.inj hopt)
        subst hm
        have hpre : ∀ q' ∈ zhTetFinset (q₀, q₁, q₂, q₃),
            ∃ x ∈ tSet, fc1tpzMapVOpt C_ann N₂ ι_surf x = some q' := by
          intro q' hq'
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl | rfl | rfl
          · exact ⟨t₁.1, by simp [tSet, zhTetFinset], h0⟩
          · exact ⟨t₁.2.1, by simp [tSet, zhTetFinset], h1⟩
          · exact ⟨t₁.2.2.1, by simp [tSet, zhTetFinset], h2⟩
          · exact ⟨t₁.2.2.2, by simp [tSet, zhTetFinset], h3⟩
        obtain ⟨x_u, hxu_t, hxu_opt⟩ := hpre (fc1tpzVMap C_ann N₂ u) hv_t'₀
        obtain ⟨x_z, hxz_t, hxz_opt⟩ := hpre (fc1tpzVMap C_ann N₂ z) hz_t'₀
        obtain ⟨hxu_C, hiu_inC⟩ := hOpt_inC x_u hxu_t u hxu_opt
        obtain ⟨hxz_C, hiz_inC⟩ := hOpt_inC x_z hxz_t z hxz_opt
        refine ⟨C_ann.equivFin ⟨x_u, hxu_C⟩, hiu_inC, C_ann.equivFin ⟨x_z, hxz_C⟩, hiz_inC, ?_⟩
        intro heq
        have hx_eq : x_u = x_z := Subtype.mk.inj (C_ann.equivFin.injective heq)
        rw [hx_eq, hxz_opt] at hxu_opt
        exact hzu_ne (hInj_vMap (Option.some.inj hxu_opt))
      rcases inC_eq : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
      · 
        rcases outC_eq : outC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
          rw [inC_eq, outC_eq] at ht'₀_emit <;> try (cases (show t'₀ ∈ [] from ht'₀_emit))
        dsimp only at ht'₀_emit
        rcases h0 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.1 with _ | q₀ <;>
          rcases h1 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.1 with _ | q₁ <;>
          rcases h2 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.1 with _ | q₂ <;>
          rcases h3 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.2 with _ | q₃ <;>
          rw [h0, h1, h2, h3] at ht'₀_emit <;> try (cases (show t'₀ ∈ [] from ht'₀_emit))
        dsimp only at ht'₀_emit
        obtain ⟨i_u, hi_u, _⟩ := hTwoVMap_inC q₀ q₁ q₂ q₃ h0 h1 h2 h3
          (List.mem_singleton.mp ht'₀_emit)
        rw [inC_eq] at hi_u; simp at hi_u
      · 
        rcases outC_eq : outC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;>
          rw [inC_eq, outC_eq] at ht'₀_emit <;> try (cases (show t'₀ ∈ [] from ht'₀_emit))
        dsimp only at ht'₀_emit
        rcases h0 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.1 with _ | q₀ <;>
          rcases h1 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.1 with _ | q₁ <;>
          rcases h2 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.1 with _ | q₂ <;>
          rcases h3 : fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.2 with _ | q₃ <;>
          rw [h0, h1, h2, h3] at ht'₀_emit <;> try (cases (show t'₀ ∈ [] from ht'₀_emit))
        dsimp only at ht'₀_emit
        obtain ⟨i_u, hi_u, i_z, hi_z, hne_iz⟩ := hTwoVMap_inC q₀ q₁ q₂ q₃ h0 h1 h2 h3
          (List.mem_singleton.mp ht'₀_emit)
        rw [inC_eq, List.mem_singleton] at hi_u hi_z
        exact absurd (hi_u.trans hi_z.symm) hne_iz
      · 
        rcases outC_eq : outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
          rw [inC_eq, outC_eq] at ht'₀_emit <;> try (cases (show t'₀ ∈ [] from ht'₀_emit))
        dsimp only at ht'₀_emit
        have hlt : i₀ < i₁ := by
          rw [inC_eq] at hinC_lt
          exact (List.pairwise_cons.mp hinC_lt).1 i₁ (List.mem_singleton.mpr rfl)
        have hi₀_t₁ : vAnn i₀ ∈ tSet := by
          have : i₀ ∈ inC := by rw [inC_eq]; simp
          simpa [inC, vAnn] using this
        have hi₁_t₁ : vAnn i₁ ∈ tSet := by
          have : i₁ ∈ inC := by rw [inC_eq]; simp
          simpa [inC, vAnn] using this
        have hab_sub_t₁ : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi₀_t₁
          · rw [Finset.mem_singleton.mp hx']; exact hi₁_t₁
        have hab_dir : (i₀, i₁) ∈ combDirEdges tris_ann ∨ (i₁, i₀) ∈ combDirEdges tris_ann :=
          hCoarseEdge i₀ i₁ (ne_of_lt hlt) ⟨t₁, ht₁, hab_sub_t₁⟩
        let ch := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁
        obtain ⟨k, _, ht'_eq⟩ := List.mem_map.mp ht'₀_emit
        rw [← ht'_eq] at hv_t'₀ hz_t'₀
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t'₀ hz_t'₀
        let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
        let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
        have hu_01 : u = u₀ ∨ u = u₁ := by
          rcases hv_t'₀ with h | h | h | h
          · exact absurd h.symm (hDisj_out_vMap _ u)
          · exact absurd h.symm (hDisj_out_vMap _ u)
          · exact Or.inl (hInj_vMap h)
          · exact Or.inr (hInj_vMap h)
        have hz_01 : z = u₀ ∨ z = u₁ := by
          rcases hz_t'₀ with h | h | h | h
          · exact absurd h.symm (hDisj_out_vMap _ z)
          · exact absurd h.symm (hDisj_out_vMap _ z)
          · exact Or.inl (hInj_vMap h)
          · exact Or.inr (hInj_vMap h)
        suffices h_step : (u₀, u₁) ∈ combDirEdges tris₂ ∨ (u₁, u₀) ∈ combDirEdges tris₂ by
          rcases h_step with hdir | hdir <;>
            (obtain ⟨τ, hτ, hmem⟩ := List.mem_flatMap.mp hdir;
             simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem;
             refine ⟨τ, hτ, ?_, ?_⟩;
             · rcases hu_01 with hu_eq | hu_eq <;>
                 rcases hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
                 simp [dTriFinset, hu_eq, hA, hB]
             · rcases hz_01 with hz_eq | hz_eq <;>
                 rcases hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
                 simp [dTriFinset, hz_eq, hA, hB])
        obtain ⟨hch_len, hch_nodup, _, _, hch_step, hch_iff⟩ := hChSpec i₀ i₁ hab_dir ch rfl
        rcases hab_dir with hab_fwd | hba_fwd
        · exact Or.inl ((hch_step k.val (Nat.add_lt_of_lt_sub k.isLt)).2 hab_fwd)
        · let ch_ba := cut2epzChCan tris_ann tris₂ ι_surf i₁ i₀
          obtain ⟨hba_len, hba_nodup, _, _, hba_step, hba_iff⟩ :=
            hChSpec i₁ i₀ (Or.inl hba_fwd) ch_ba rfl
          have hrev : ch_ba = ch.reverse :=
            (hPatchRev i₀ i₁ (Or.inr hba_fwd) ch hch_len hch_nodup hch_step hch_iff).1
              ch_ba hba_len hba_nodup (fun m hm => (hba_step m hm).1) hba_iff
          let r : ℕ := ch.length - 2 - k.val
          have hk_lt : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
          have hr_lt : r + 1 < ch_ba.length := by
            rw [hrev, List.length_reverse]; omega
          have hdir_ba : (ch_ba[r]'(Nat.lt_of_succ_lt hr_lt), ch_ba[r + 1]'hr_lt) ∈
              combDirEdges tris₂ := (hba_step r hr_lt).2 hba_fwd
          have hr0_eq : ch_ba[r]'(Nat.lt_of_succ_lt hr_lt) = u₁ := by
            have h1 : some (ch_ba[r]'(Nat.lt_of_succ_lt hr_lt)) = ch_ba[r]? :=
              (List.getElem?_eq_getElem _).symm
            have h2 : ch_ba[r]? = (ch.reverse)[r]? := congrArg (·[r]?) hrev
            have h3 : (ch.reverse)[r]? = some u₁ := by
              rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
                List.getElem_reverse]
              congr 2; omega
            exact Option.some.inj ((h1.trans h2).trans h3)
          have hr1_eq : ch_ba[r + 1]'hr_lt = u₀ := by
            have h1 : some (ch_ba[r + 1]'hr_lt) = ch_ba[r + 1]? :=
              (List.getElem?_eq_getElem _).symm
            have h2 : ch_ba[r + 1]? = (ch.reverse)[r + 1]? := congrArg (·[r + 1]?) hrev
            have h3 : (ch.reverse)[r + 1]? = some u₀ := by
              rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
                List.getElem_reverse]
              congr 2; omega
            exact Option.some.inj ((h1.trans h2).trans h3)
          rw [hr0_eq, hr1_eq] at hdir_ba
          exact Or.inr hdir_ba
      · 
        rcases outC_eq : outC with _ | ⟨w, _ | _⟩ <;>
          rw [inC_eq, outC_eq] at ht'₀_emit <;> try (cases (show t'₀ ∈ [] from ht'₀_emit))
        dsimp only at ht'₀_emit
        let pred_σ : CombTri C_ann.card → Bool :=
          letI := Classical.propDecidable
          fun σ' => decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
        have hpred_def : (letI := Classical.propDecidable
            fun σ' : CombTri C_ann.card =>
              decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) = pred_σ := rfl
        rw [hpred_def] at ht'₀_emit
        cases hfind : tris_ann.find? pred_σ with
        | none => rw [hfind] at ht'₀_emit; simp at ht'₀_emit
        | some σ =>
          rw [hfind] at ht'₀_emit
          obtain ⟨τ, hτ_patch, ht'_eq⟩ := List.mem_map.mp ht'₀_emit
          have hτ_mem : τ ∈ tris₂ := by
            unfold cut2epPatchTris at hτ_patch
            exact (List.mem_filter.mp hτ_patch).1
          rw [← ht'_eq] at hv_t'₀ hz_t'₀
          refine ⟨τ, hτ_mem, ?_, ?_⟩
          · split_ifs at hv_t'₀ <;>
              (simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t'₀;
               rcases hv_t'₀ with h | h | h | h;
               · exact absurd h.symm (hDisj_out_vMap w u)
               · simp [dTriFinset, hInj_vMap h]
               · simp [dTriFinset, hInj_vMap h]
               · simp [dTriFinset, hInj_vMap h])
          · split_ifs at hz_t'₀ <;>
              (simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz_t'₀;
               rcases hz_t'₀ with h | h | h | h;
               · exact absurd h.symm (hDisj_out_vMap w z)
               · simp [dTriFinset, hInj_vMap h]
               · simp [dTriFinset, hInj_vMap h]
               · simp [dTriFinset, hInj_vMap h])
      · 
        rw [inC_eq] at ht'₀_emit; dsimp only at ht'₀_emit; simp at ht'₀_emit
    · intro hq
      obtain ⟨z, hz_lkV₂, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨_, ⟨s, hs_lkE₂, hz_s⟩⟩ := Finset.mem_filter.mp hz_lkV₂
      obtain ⟨g, hg_lkTris, hs_sub_g⟩ := hStepLift s hs_lkE₂
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem vMap (Finset.mem_univ z)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lkTris,
        hs_sub_g (Finset.mem_image_of_mem vMap hz_s)⟩
  
  have hNotBdry_u : ¬ ∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ vMap u ∈ f' := by
    intro hex
    rcases (hBdryVert_K' u).mp hex with hm | hp
    · exact hu_m hm
    · exact hu_p hp
  let p : Fin C_ann.card → ℝ := ι_surf (Pi.single u 1)
  have hu_surfV₂ : u ∈ surf2Verts N₂ F₂_std := by
    rw [hSurfVerts₂]; exact Finset.mem_univ u
  obtain ⟨_, ⟨f₂, hf₂_mem, hu_f₂⟩⟩ := Finset.mem_filter.mp hu_surfV₂
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hf₂_mem
  obtain ⟨σ₀, hσ₀, hτ₀_car, _⟩ := hTriSub τ₀ hτ₀
  obtain ⟨hp_nonneg, hp_sum, hp_supp⟩ := hτ₀_car u hu_f₂
  let i₀ : Fin C_ann.card := σ₀.1
  let i₁ : Fin C_ann.card := σ₀.2.1
  let i₂ : Fin C_ann.card := σ₀.2.2
  obtain ⟨hi01, hi12, hi20⟩ := hTri₁_ndeg σ₀ hσ₀
  have hp_sum3 : p i₀ + p i₁ + p i₂ = 1 := by
    have hsum_eq : (∑ j ∈ dTriFinset σ₀, p j) = ∑ j : Fin C_ann.card, p j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp_supp j hj)
    rw [hp_sum] at hsum_eq
    change (∑ j ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)), p j) = 1 at hsum_eq
    rw [Finset.sum_insert (by simp [i₀, i₁, i₂, hi01, hi20.symm]),
      Finset.sum_insert (by simp [i₁, i₂, hi12]), Finset.sum_singleton, ← add_assoc] at hsum_eq
    exact hsum_eq
  
  have hBranch2_of_dir : ∀ (x y : Fin C_ann.card),
      x ≠ y → (x, y) ∈ combDirEdges tris_ann →
      0 < p x → 0 < p y → (∀ j : Fin C_ann.card, j ≠ x → j ≠ y → p j = 0) →
      ∃ a b : Fin C_ann.card,
        a < b ∧
        (a, b) ∈ combDirEdges tris_ann ∧
        (b, a) ∈ combDirEdges tris_ann ∧
        (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b →
          ¬ (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ f_b)) ∧
        0 < p a ∧
        0 < p b ∧
        p ∈ zhSimplexCarrier C_ann.card {a, b} := by
    intro x y hxy_ne hxy_dir hpx hpy hp_zero_xy
    have hOrder : ∃ a b : Fin C_ann.card, a < b ∧
        ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
        0 < p a ∧ 0 < p b ∧
        p ∈ zhSimplexCarrier C_ann.card {a, b} := by
      rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
      · refine ⟨x, y, hlt, Or.inl hxy_dir, hpx, hpy, hp_nonneg, hp_sum, ?_⟩
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hp_zero_xy j hj.1 hj.2
      · refine ⟨y, x, hgt, Or.inr hxy_dir, hpy, hpx, hp_nonneg, hp_sum, ?_⟩
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hp_zero_xy j hj.2 hj.1
    obtain ⟨a, b, hab_lt, hab_dir_or, hpa, hpb, hp_car_ab⟩ := hOrder
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hNoBdryFace_ab : ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b →
        ¬ (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ f_b) := by
      intro f_b hf_b hab_sub_fb
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      obtain ⟨hch_len, _, _, hch_last, _, hch_iff⟩ := hChSpec a b hab_dir_or ch rfl
      have hu_ch : u ∈ ch := (hch_iff u).mp hp_car_ab
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := List.mem_iff_getElem.mp hu_ch
      have hk₀_succ : k₀ + 1 < ch.length := by
        by_contra hnot
        have hk₀_last : k₀ = ch.length - 1 := by omega
        have hp_last : p = Pi.single b 1 := by
          dsimp only [p]
          rw [← hk₀_eq]
          have hidx : ch[k₀]'hk₀ = ch[ch.length - 1]'(by omega) := by congr 1
          rw [hidx]
          exact hch_last (by omega)
        have hpa_zero : p a = 0 := by
          rw [hp_last, Pi.single_eq_of_ne hab_ne]
        linarith
      have hab_card : ({vAnn a, vAnn b} : Finset (Fin K₁.n)).card = 2 :=
        Finset.card_pair (hInj_vAnn.ne hab_ne)
      have hsdiff_card : (f_b \ {vAnn a, vAnn b}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hab_sub_fb, hf_b.1, hab_card]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hfb_eq : f_b = {w, vAnn a, vAnn b} := by
        have hu_eq := (Finset.sdiff_union_of_subset hab_sub_fb).symm
        rw [hw_eq] at hu_eq
        rw [hu_eq]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have hw_notC : w ∉ C_ann := by
        intro hwC
        apply hNoAllC_bdry f_b hf_b
        rw [hfb_eq]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hwC
        · exact hvAnn_mem a
        · exact hvAnn_mem b
      let f' : Finset (Fin K'.n) :=
        {emb_out ⟨w, hw_notC⟩, vMap (ch[k₀]'(Nat.lt_of_succ_lt hk₀_succ)), vMap (ch[k₀ + 1]'hk₀_succ)}
      have hf'_bdry : K'.isBdryFace f' :=
        (hBdryIff_K' f').mpr (Or.inr (Or.inr ⟨w, hw_notC, a, b, k₀, hk₀_succ,
          hab_lt, hfb_eq ▸ hf_b, rfl⟩))
      have hvu_f' : vMap u ∈ f' := by
        dsimp only [f']
        have hidx : ch[k₀]'(Nat.lt_of_succ_lt hk₀_succ) = u := hk₀_eq
        rw [hidx]
        simp
      exact hNotBdry_u ⟨f', hf'_bdry, hvu_f'⟩
    
    let e_K : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he_card : e_K.card = 2 := Finset.card_pair (hInj_vAnn.ne hab_ne)
    have he_subC : e_K ⊆ C_ann := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvAnn_mem a
      · rw [Finset.mem_singleton.mp hz']; exact hvAnn_mem b
    have he_not_bdryK : e_K ∉ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀_1) := by
      intro hbdry
      obtain ⟨f_b, hf_b, hsub⟩ :=
        (hBdryEdgeX0 e_K he_card (he_subC.trans hC_sub_X0)).mpr hbdry
      exact hNoBdryFace_ab f_b hf_b hsub
    have hab_not_bdry1 : ({a, b} : Finset (Fin C_ann.card)) ∉ surf2BdryEdges C_ann.card F₁_std := by
      intro hab_bdry
      have hlen1 : (F₁_std.filter (fun g => decide (({a, b} : Finset _) ⊆ g))).length = 1 :=
        (Finset.mem_filter.mp hab_bdry).2
      let L_K := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (e_K ⊆ f))
      let L_1 := F₁_std.filter (fun g => decide (({a, b} : Finset _) ⊆ g))
      have hLK_nodup : L_K.Nodup := by
        dsimp only [L_K, fc1SurfTris]
        exact (((X₀_1.powersetCard 3).nodup_toList).filter _).filter _
      have hL1_nodup : L_1.Nodup := hF₁_nodup.filter _
      have htf_eq : L_K.toFinset = L_1.toFinset.image (fun g => g.image vAnn) := by
        ext f
        simp only [L_K, L_1, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image]
        constructor
        · rintro ⟨hf_surf, he_sub_f⟩
          have hf_sub_X0 : f ⊆ X₀_1 :=
            (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_surf).1)).1
          obtain ⟨t₂, ht₂, hf_sub_t₂⟩ := of_decide_eq_true (List.mem_filter.mp hf_surf).2
          have hva_in_f : vAnn a ∈ f := he_sub_f (Finset.mem_insert_self _ _)
          have ht₂_ne : (zhTetFinset t₂ ∩ C_ann).Nonempty :=
            ⟨vAnn a, Finset.mem_inter.mpr ⟨hf_sub_t₂ hva_in_f, hvAnn_mem a⟩⟩
          have hf_subC : f ⊆ C_ann := by
            intro z hz
            have hz_inter : z ∈ zhTetFinset t₂ ∩ X₀_1 :=
              Finset.mem_inter.mpr ⟨hf_sub_t₂ hz, hf_sub_X0 hz⟩
            rw [hIsoC t₂ ht₂ ht₂_ne] at hz_inter
            exact (Finset.mem_inter.mp hz_inter).2
          obtain ⟨σ, hσ, hf_eq⟩ :=
            (hFann_iff f).mp (List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_subC⟩)
          have hf_img : f = (dTriFinset σ).image vAnn := by
            rw [hf_eq]; ext z; simp [dTriFinset, vAnn]
          have he_img : e_K = ({a, b} : Finset _).image vAnn := by ext z; simp [e_K]
          rw [he_img, hf_img] at he_sub_f
          refine ⟨dTriFinset σ, ⟨List.mem_map_of_mem hσ,
            (Finset.image_subset_image_iff hInj_vAnn).mp he_sub_f⟩, hf_img.symm⟩
        · rintro ⟨g, ⟨hg_F1, hab_sub_g⟩, rfl⟩
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hg_F1
          have hf_img : (dTriFinset σ).image vAnn = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
            ext z; simp [dTriFinset]
          have hf_Fann : (dTriFinset σ).image vAnn ∈ F_ann :=
            (hFann_iff _).mpr ⟨σ, hσ, hf_img⟩
          have he_sub : e_K ⊆ (dTriFinset σ).image vAnn := by
            have he_img : e_K = ({a, b} : Finset _).image vAnn := by ext z; simp [e_K]
            rw [he_img]
            exact Finset.image_subset_image hab_sub_g
          exact ⟨(List.mem_filter.mp hf_Fann).1, he_sub⟩
      have hLK_len : L_K.length = 1 := by
        rw [← List.toFinset_card_of_nodup hLK_nodup, htf_eq,
          Finset.card_image_of_injective _ (Finset.image_injective hInj_vAnn),
          List.toFinset_card_of_nodup hL1_nodup, hlen1]
      obtain ⟨f₀, hf₀_LK⟩ := List.exists_mem_of_length_pos (by omega : 0 < L_K.length)
      have hf₀_surf : f₀ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf₀_LK).1
      have he_sub_f₀ : e_K ⊆ f₀ := of_decide_eq_true (List.mem_filter.mp hf₀_LK).2
      have he_in_edges : e_K ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, f₀, hf₀_surf, he_sub_f₀⟩
      exact he_not_bdryK (Finset.mem_filter.mpr ⟨he_in_edges, hLK_len⟩)
    have hab_not_dirB : (a, b) ∉ bdryDir₁ :=
      fun hd => hab_not_bdry1 ((hBdryEdges₁ {a, b}).mpr ⟨(a, b), hd, rfl⟩)
    have hba_not_dirB : (b, a) ∉ bdryDir₁ :=
      fun hd => hab_not_bdry1 ((hBdryEdges₁ {a, b}).mpr ⟨(b, a), hd, Finset.pair_comm a b⟩)
    have hBothDir : (a, b) ∈ combDirEdges tris_ann ∧ (b, a) ∈ combDirEdges tris_ann := by
      rcases hab_dir_or with h1 | h2
      · exact ⟨h1, (hDirFlip₁ (a, b) h1).mpr hab_not_dirB⟩
      · exact ⟨(hDirFlip₁ (b, a) h2).mpr hba_not_dirB, h2⟩
    exact ⟨a, b, hab_lt, hBothDir.1, hBothDir.2, hNoBdryFace_ab, hpa, hpb, hp_car_ab⟩
  
  have hBranch3_of_vert : ∀ (a : Fin C_ann.card),
      0 < p a → (∀ j : Fin C_ann.card, j ≠ a → p j = 0) →
      ∃ a' : Fin C_ann.card,
        a' ∉ cyc_m ∧
        a' ∉ cyc_p ∧
        (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn a' ∉ f_b) ∧
        p = Pi.single a' 1 := by
    intro a hpa hp_zero_a
    have hpa_eq1 : p a = 1 := by
      have hs := Fintype.sum_eq_single a hp_zero_a
      rw [hp_sum] at hs
      exact hs.symm
    have hp_single : p = Pi.single a 1 := by
      ext j
      by_cases hja : j = a
      · subst hja; rw [Pi.single_eq_same]; exact hpa_eq1
      · rw [Pi.single_eq_of_ne hja]; exact hp_zero_a j hja
    have hNoBdryVert_a : ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn a ∉ f_b := by
      intro f_b hf_b ha_fb
      have hsdiff_card : (f_b \ {vAnn a}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha_fb),
          hf_b.1, Finset.card_singleton]
      obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Finset.card_eq_two.mp hsdiff_card
      have hx_ne_va : x ≠ vAnn a := by
        have hx_mem : x ∈ f_b \ {vAnn a} := by rw [hxy_eq]; exact Finset.mem_insert_self x {y}
        exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_mem).2
      have hy_ne_va : y ≠ vAnn a := by
        have hy_mem : y ∈ f_b \ {vAnn a} := by
          rw [hxy_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hy_mem).2
      have hfb_eq : f_b = {x, y, vAnn a} := by
        have hu_eq := (Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr ha_fb)).symm
        rw [hxy_eq] at hu_eq
        rw [hu_eq]
        ext q
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
          fun h => h.elim (Or.inl ∘ Or.inl) (fun h1 => h1.elim (Or.inl ∘ Or.inr) Or.inr)⟩
      have hf_len := hf_b.2
      obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_length_pos (by omega : 0 <
        (K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length)
      have ht₁ : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_filt).1
      have hfb_sub_t₁ : f_b ⊆ zhTetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_filt).2
      have hMixed_contra : ∀ (w z : Fin K₁.n),
          w ∉ C_ann → z ∈ C_ann → z ≠ vAnn a → f_b = {w, z, vAnn a} → False := by
        intro w z hwC hzC hz_ne_va hfb_wz
        let b : Fin C_ann.card := C_ann.equivFin ⟨z, hzC⟩
        have hvb_eq : vAnn b = z := hEquiv_vAnn z hzC
        have hab_ne : a ≠ b := fun h => hz_ne_va (hvb_eq ▸ congrArg vAnn h.symm)
        have hab_sub_t₁ : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          intro q hq
          apply hfb_sub_t₁
          rw [hfb_wz]
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [Finset.mem_singleton.mp hq', hvb_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hab_dir : (a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann :=
          hCoarseEdge a b hab_ne ⟨t₁, ht₁, hab_sub_t₁⟩
        rcases lt_or_gt_of_ne hab_ne with hab_lt | hba_lt
        · let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
          obtain ⟨hch_len, _, hch_first, _, _, _⟩ := hChSpec a b hab_dir ch rfl
          have hu_eq_ch0 : u = ch[0]'(by omega) :=
            (hUniqVert a).unique hp_single (hch_first (by omega))
          have hfb_ab : K₁.isBdryFace {w, vAnn a, vAnn b} := by
            have hset : ({w, vAnn a, vAnn b} : Finset (Fin K₁.n)) = f_b := by
              rw [hfb_wz, hvb_eq]
              exact congrArg (insert w) (Finset.pair_comm (vAnn a) z)
            exact hset ▸ hf_b
          have hk0 : 0 + 1 < ch.length := by omega
          let f' : Finset (Fin K'.n) :=
            {emb_out ⟨w, hwC⟩, vMap (ch[0]'(Nat.lt_of_succ_lt hk0)), vMap (ch[0 + 1]'hk0)}
          have hf'_bdry : K'.isBdryFace f' :=
            (hBdryIff_K' f').mpr (Or.inr (Or.inr ⟨w, hwC, a, b, 0, hk0, hab_lt, hfb_ab, rfl⟩))
          have hvu_f' : vMap u ∈ f' := by
            dsimp only [f']
            rw [← hu_eq_ch0]; simp
          exact hNotBdry_u ⟨f', hf'_bdry, hvu_f'⟩
        · let ch := cut2epzChCan tris_ann tris₂ ι_surf b a
          obtain ⟨hch_len, _, _, hch_last, _, _⟩ := hChSpec b a hab_dir.symm ch rfl
          have hu_eq_chL : u = ch[ch.length - 1]'(by omega) :=
            (hUniqVert a).unique hp_single (hch_last (by omega))
          have hfb_ba : K₁.isBdryFace {w, vAnn b, vAnn a} := by
            have hset : ({w, vAnn b, vAnn a} : Finset (Fin K₁.n)) = f_b := by
              rw [hfb_wz, hvb_eq]
            exact hset ▸ hf_b
          let k : ℕ := ch.length - 2
          have hk : k + 1 < ch.length := by omega
          let f' : Finset (Fin K'.n) :=
            {emb_out ⟨w, hwC⟩, vMap (ch[k]'(Nat.lt_of_succ_lt hk)), vMap (ch[k + 1]'hk)}
          have hf'_bdry : K'.isBdryFace f' :=
            (hBdryIff_K' f').mpr (Or.inr (Or.inr ⟨w, hwC, b, a, k, hk, hba_lt, hfb_ba, rfl⟩))
          have hvu_f' : vMap u ∈ f' := by
            dsimp only [f']
            have hidx : ch[k + 1]'hk = u := by
              rw [hu_eq_chL]; congr 1; omega
            rw [hidx]; simp
          exact hNotBdry_u ⟨f', hf'_bdry, hvu_f'⟩
      by_cases hxC : x ∈ C_ann <;> by_cases hyC : y ∈ C_ann
      · 
        apply hNoAllC_bdry f_b hf_b
        rw [hfb_eq]
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hxC
        · exact hyC
        · exact hvAnn_mem a
      · 
        exact hMixed_contra y x hyC hxC hx_ne_va (hfb_eq.trans (Finset.insert_comm x y {vAnn a}))
      · 
        exact hMixed_contra x y hxC hyC hy_ne_va hfb_eq
      · 
        let f' : Finset (Fin K'.n) := {emb_out ⟨x, hxC⟩, emb_out ⟨y, hyC⟩, vMap u}
        have hf'_bdry : K'.isBdryFace f' :=
          (hBdryIff_K' f').mpr (Or.inr (Or.inl ⟨x, y, hxC, hyC, a, u,
            hxy_ne, hfb_eq ▸ hf_b, hp_single, rfl⟩))
        exact hNotBdry_u ⟨f', hf'_bdry, by simp [f']⟩
    have ha_not_bdryCar : Pi.single (vAnn a) (1 : ℝ) ∉ K₁.bdryCarrier := by
      rintro ⟨f_b, hf_b, hcar⟩
      apply hNoBdryVert_a f_b hf_b
      by_contra hnot
      have hzero := hcar.2.2 (vAnn a) hnot
      rw [Pi.single_eq_same] at hzero
      norm_num at hzero
    have ha_not_m : a ∉ cyc_m := by
      intro hm
      apply ha_not_bdryCar
      rw [hBdryCar_K1]
      exact Or.inl (Or.inl (hCycm_T a hm))
    have ha_not_p : a ∉ cyc_p := by
      intro hp
      apply ha_not_bdryCar
      rw [hBdryCar_K1]
      exact Or.inl (Or.inr (hCycp_T a hp))
    exact ⟨a, ha_not_m, ha_not_p, hNoBdryVert_a, hp_single⟩
  
  have hTrichotomy :
      ((∃ σ ∈ tris_ann, ∀ i ∈ dTriFinset σ, 0 < p i) ∨
       (∃ a b : Fin C_ann.card,
         a < b ∧
         (a, b) ∈ combDirEdges tris_ann ∧
         (b, a) ∈ combDirEdges tris_ann ∧
         (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b →
           ¬ (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ f_b)) ∧
         0 < p a ∧
         0 < p b ∧
         p ∈ zhSimplexCarrier C_ann.card {a, b}) ∨
       (∃ a : Fin C_ann.card,
         a ∉ cyc_m ∧
         a ∉ cyc_p ∧
         (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn a ∉ f_b) ∧
         p = Pi.single a 1)) := by
    have hp_out : ∀ j : Fin C_ann.card, j ≠ i₀ → j ≠ i₁ → j ≠ i₂ → p j = 0 := by
      intro j hj0 hj1 hj2
      apply hp_supp j
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hj0, hj1, hj2⟩
    rcases lt_or_eq_of_le (hp_nonneg i₀) with h0_pos | h0_zero <;>
      rcases lt_or_eq_of_le (hp_nonneg i₁) with h1_pos | h1_zero <;>
      rcases lt_or_eq_of_le (hp_nonneg i₂) with h2_pos | h2_zero
    · 
      refine Or.inl ⟨σ₀, hσ₀, fun j hj => ?_⟩
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact h0_pos
      · exact h1_pos
      · exact h2_pos
    · 
      refine Or.inr (Or.inl (hBranch2_of_dir i₀ i₁ hi01
        (List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp [i₀, i₁]⟩) h0_pos h1_pos ?_))
      intro j hj0 hj1
      by_cases hj2 : j = i₂
      · subst hj2; exact h2_zero.symm
      · exact hp_out j hj0 hj1 hj2
    · 
      refine Or.inr (Or.inl (hBranch2_of_dir i₂ i₀ hi20
        (List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp [i₂, i₀]⟩) h2_pos h0_pos ?_))
      intro j hj2 hj0
      by_cases hj1 : j = i₁
      · subst hj1; exact h1_zero.symm
      · exact hp_out j hj0 hj1 hj2
    · 
      refine Or.inr (Or.inr (hBranch3_of_vert i₀ h0_pos ?_))
      intro j hj0
      by_cases hj1 : j = i₁
      · subst hj1; exact h1_zero.symm
      · by_cases hj2 : j = i₂
        · subst hj2; exact h2_zero.symm
        · exact hp_out j hj0 hj1 hj2
    · 
      refine Or.inr (Or.inl (hBranch2_of_dir i₁ i₂ hi12
        (List.mem_flatMap.mpr ⟨σ₀, hσ₀, by simp [i₁, i₂]⟩) h1_pos h2_pos ?_))
      intro j hj1 hj2
      by_cases hj0 : j = i₀
      · subst hj0; exact h0_zero.symm
      · exact hp_out j hj0 hj1 hj2
    · 
      refine Or.inr (Or.inr (hBranch3_of_vert i₁ h1_pos ?_))
      intro j hj1
      by_cases hj0 : j = i₀
      · subst hj0; exact h0_zero.symm
      · by_cases hj2 : j = i₂
        · subst hj2; exact h2_zero.symm
        · exact hp_out j hj0 hj1 hj2
    · 
      refine Or.inr (Or.inr (hBranch3_of_vert i₂ h2_pos ?_))
      intro j hj2
      by_cases hj0 : j = i₀
      · subst hj0; exact h0_zero.symm
      · by_cases hj1 : j = i₁
        · subst hj1; exact h1_zero.symm
        · exact hp_out j hj0 hj1 hj2
    · 
      linarith
  
  refine ⟨hTrichotomy, ?_, ?_, ?_⟩
  · rw [hEqSet]
    exact hlkV₂_ne.image vMap
  · rw [hEqSet, Finset.card_image_of_injective _ hInj_vMap, hlkV₂_card]
  · intro q₁ hq₁ q₂ hq₂
    rw [hEqSet] at hq₁ hq₂
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hq₂
    clear hq₁ hq₂
    have hpath := hlkV₂_path z₁ hz₁ z₂ hz₂
    clear hz₁ hz₂
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      obtain ⟨s, hs, ha, hb⟩ := hab
      obtain ⟨g, hg, hsub⟩ := hStepLift s hs
      exact ih.tail ⟨g, hg, hsub (Finset.mem_image_of_mem vMap ha),
        hsub (Finset.mem_image_of_mem vMap hb)⟩


theorem cut2epzli_patch_int_outside_and_facets : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       ∀ (u : Fin N₂) (σ : CombTri C_ann.card),
         σ ∈ tris_ann →
         (∀ i ∈ dTriFinset σ, 0 < ι_surf (Pi.single u 1) i) →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         let V_lk := surf2Verts K'.n lkTris
         let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
         lkTris.length = 2 * d₂ ∧
         (V_lk \ C'₂).card = 2 ∧
         (∀ q ∈ V_lk \ C'₂, ∃ q' ∈ V_lk ∩ C'₂, ∃ g ∈ lkTris, q ∈ g ∧ q' ∈ g)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef _hPatch hCarr hBase
  dsimp only [cut2epzMan]
  intro u σ hσ hσ_pos
  let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  let vMap : Fin N₂ → Fin (fc1tpzNOut C_ann + N₂) := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin (fc1tpzNOut C_ann + N₂) := fc1tpzEmbOut C_ann N₂
  let C'₂ : Finset (Fin (fc1tpzNOut C_ann + N₂)) := Finset.univ.image vMap
  let v : Fin (fc1tpzNOut C_ann + N₂) := vMap u
  let lkTris := ((K₁.tets.flatMap emit).filter (fun t' => decide (v ∈ zhTetFinset t'))).map
    (fun t' => zhTetFinset t' \ {v})
  let V_lk := surf2Verts (fc1tpzNOut C_ann + N₂) lkTris
  let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
  change lkTris.length = 2 * d₂ ∧ (V_lk \ C'₂).card = 2 ∧
    (∀ q ∈ V_lk \ C'₂, ∃ q' ∈ V_lk ∩ C'₂, ∃ g ∈ lkTris, q ∈ g ∧ q' ∈ g)
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
  let P_σ : List (CombTri N₂) := cut2epPatchTris σ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf

  
  rcases hPrep with ⟨hSlice, _, _, hCann_sub, hOriAnn₁, hF_ann_iff,
    _, _, _, _, _, _, _, hh1_X₀, _, hTwoSided_X₀, _⟩
  rcases hSlice with ⟨_, _, _, _, _, hFC1_K₁, _⟩
  rcases hFC1_K₁ with ⟨_, hNodup_K₁, hCard4_K₁, _, hFaceMult_K₁, _⟩
  have hNodup_ann₁ : (tris_ann.map dTriFinset).Nodup := hOriAnn₁.2.2.1
  have hDist_ann₁ : ∀ τ ∈ tris_ann, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hOriAnn₁.2.2.2.1
  have hOriAnn₂ := hRef.1
  have hDist_ann₂ : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hOriAnn₂.2.2.2.1
  have hVerts_ann₂ : surf2Verts N₂ (tris₂.map dTriFinset) = Finset.univ :=
    hOriAnn₂.2.2.2.2.1
  have hNodup_K' : ((K₁.tets.flatMap emit).map zhTetFinset).Nodup := hBase.2.1

  
  have hEmb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (z : Fin N₂), emb_out x ≠ vMap z := by
    intro x z hEq
    have h1 : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have h2 : (vMap z).val = fc1tpzNOut C_ann + z.val := Fin.val_natAdd (fc1tpzNOut C_ann) z
    have hval : (emb_out x).val = (vMap z).val := congrArg Fin.val hEq
    omega

  have hEmb_notMem_C2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩
    exact hEmb_ne_vMap x z hz.symm

  have hvMap_inj : Function.Injective vMap := by
    intro z₁ z₂ hEq
    have hval : (vMap z₁).val = (vMap z₂).val := congrArg Fin.val hEq
    simp only [vMap, fc1tpzVMap, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)

  have hEmb_inj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)

  have hvAnn_inj : Function.Injective vAnn := by
    intro i₁ i₂ hEq
    exact C_ann.equivFin.symm.injective (Subtype.ext hEq)

  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2

  have hCard3_dTri : ∀ τ ∈ tris_ann, (dTriFinset τ).card = 3 := by
    intro τ hτ
    rcases hDist_ann₁ τ hτ with ⟨h12, h23, h31⟩
    have h13 : τ.1 ≠ τ.2.2 := h31.symm
    have hn1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin C_ann.card)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact h12 h
      · exact h13 (Finset.mem_singleton.mp h)
    dsimp only [dTriFinset]
    rw [Finset.card_insert_of_notMem hn1, Finset.card_pair h23]

  
  have hu_surf2 : u ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
    rw [hVerts_ann₂]
    exact Finset.mem_univ u
  rcases Finset.mem_filter.mp hu_surf2 with ⟨_, f₀, hf₀_mem, hu_f₀⟩
  rcases List.mem_map.mp hf₀_mem with ⟨τ₀, hτ₀_mem, rfl⟩
  let z₀ : Fin N₂ := if u = τ₀.1 then τ₀.2.1 else τ₀.1
  have hz₀_props : z₀ ∈ dTriFinset τ₀ ∧ z₀ ≠ u := by
    rcases hDist_ann₂ τ₀ hτ₀_mem with ⟨h12, _, _⟩
    dsimp only [z₀, dTriFinset]
    split_ifs with hu1
    · refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
      intro hEq
      exact h12 (hu1.symm.trans hEq.symm)
    · exact ⟨Finset.mem_insert_self _ _, fun hEq => hu1 hEq.symm⟩
  rcases hz₀_props with ⟨hz₀_τ₀, hz₀_ne⟩

  have hSingle_propDec : ∀ w : Fin N₂,
      (letI := Classical.propDecidable; (Pi.single w (1 : ℝ) : Fin N₂ → ℝ)) = Pi.single w 1 := by
    intro w
    ext j
    unfold Pi.single Function.update
    by_cases hj : j = w <;> simp only [hj, ↓reduceDIte]

  have hAllInP : ∀ τ ∈ tris₂, u ∈ dTriFinset τ → τ ∈ P_σ := by
    intro τ hτ hu_τ
    obtain ⟨σ', hσ'_mem, hτ_in_σ', _⟩ := hRef.2.2.2.2.1 τ hτ
    have hp_in_σ' : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ') :=
      hτ_in_σ' u hu_τ
    have hdTri_eq : dTriFinset σ = dTriFinset σ' := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro i hi
        by_contra hni
        have hzero : ι_surf (Pi.single u 1) i = 0 := hp_in_σ'.2.2 i hni
        have hpos : 0 < ι_surf (Pi.single u 1) i := hσ_pos i hi
        linarith
      · rw [hCard3_dTri σ hσ, hCard3_dTri σ' hσ'_mem]
    dsimp only [P_σ, cut2epPatchTris]
    refine List.mem_filter.mpr ⟨hτ, ?_⟩
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    intro u' hu'
    rw [hSingle_propDec u', hdTri_eq]
    exact hτ_in_σ' u' hu'

  have hτ₀_P : τ₀ ∈ P_σ := hAllInP τ₀ hτ₀_mem hu_f₀
  have hP_len : (P_σ.filter (fun τ => decide (u ∈ dTriFinset τ))).length = d₂ := by
    dsimp only [P_σ, cut2epPatchTris, d₂]
    rw [List.filter_filter]
    congr 1
    refine List.filter_congr ?_
    intro τ hτ
    by_cases hu_τ : u ∈ dTriFinset τ
    · have hmem : τ ∈ cut2epPatchTris σ tris₂ ι_surf := hAllInP τ hτ hu_τ
      have hq := (List.mem_filter.mp hmem).2
      rw [decide_eq_true hu_τ, hq]
      rfl
    · rw [decide_eq_false hu_τ]
      rfl

  
  have hf_σ_eq_img : f_σ = (dTriFinset σ).image vAnn := by
    dsimp only [f_σ, dTriFinset]
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have hf_σ_card3 : f_σ.card = 3 := by
    rw [hf_σ_eq_img, Finset.card_image_of_injective _ hvAnn_inj, hCard3_dTri σ hσ]
  have hf_σ_sub_C : f_σ ⊆ C_ann := by
    rw [hf_σ_eq_img]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hvAnn_mem i

  have hf_σ_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 :=
    (List.mem_filter.mp ((hF_ann_iff f_σ).mpr ⟨σ, hσ, rfl⟩)).1
  obtain ⟨_, ⟨t_neg, ht_neg, hf_neg, hh1_neg⟩, ⟨t_pos, ht_pos, hf_pos, hh1_pos⟩⟩ :=
    hTwoSided_X₀ f_σ hf_σ_surf

  have hTet_split : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t₁ ∈ K₁.tets → f_σ ⊆ zhTetFinset t₁ →
      ∃ w : Fin K₁.n, zhTetFinset t₁ \ f_σ = {w} ∧ zhTetFinset t₁ = insert w f_σ := by
    intro t₁ ht₁ hf_t₁
    have hcard_sd : (zhTetFinset t₁ \ f_σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf_t₁, hCard4_K₁ t₁ ht₁, hf_σ_card3]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sd
    refine ⟨w, hw_eq, ?_⟩
    have hunion := Finset.sdiff_union_of_subset hf_t₁
    rw [hw_eq, Finset.singleton_union] at hunion
    exact hunion.symm

  obtain ⟨w_p, hwp_sd, htp_ins⟩ := hTet_split t_pos ht_pos hf_pos
  obtain ⟨w_n, hwn_sd, htn_ins⟩ := hTet_split t_neg ht_neg hf_neg
  have hwp_gt : c₁ < h_1 w_p :=
    hh1_pos w_p (hwp_sd ▸ Finset.mem_singleton_self w_p)
  have hwn_lt : h_1 w_n < c₁ :=
    hh1_neg w_n (hwn_sd ▸ Finset.mem_singleton_self w_n)
  have hwp_notC : w_p ∉ C_ann := by
    intro hmem
    have heq : h_1 w_p = c₁ := hh1_X₀ w_p (hCann_sub hmem)
    linarith
  have hwn_notC : w_n ∉ C_ann := by
    intro hmem
    have heq : h_1 w_n = c₁ := hh1_X₀ w_n (hCann_sub hmem)
    linarith

  let w_pos : {w : Fin K₁.n // w ∉ C_ann} := ⟨w_p, hwp_notC⟩
  let w_neg : {w : Fin K₁.n // w ∉ C_ann} := ⟨w_n, hwn_notC⟩
  have hwpn_ne : w_p ≠ w_n := by
    intro hEq
    rw [hEq] at hwp_gt
    linarith
  have hw_ne : w_pos ≠ w_neg := fun hEq => hwpn_ne (congrArg Subtype.val hEq)
  have ht_ne : t_pos ≠ t_neg := by
    intro hEq
    have hsd : ({w_p} : Finset (Fin K₁.n)) = {w_n} := by
      rw [← hwp_sd, ← hwn_sd, hEq]
    exact hwpn_ne (Finset.singleton_injective hsd)

  have hInter_and_sdiff : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (w : Fin K₁.n),
      zhTetFinset t₁ = insert w f_σ → w ∉ C_ann →
      zhTetFinset t₁ ∩ C_ann = f_σ ∧ zhTetFinset t₁ \ C_ann = {w} := by
    intro t₁ w hins hw_notC
    constructor
    · ext x
      rw [hins, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx_f, hx_C⟩
        · exact absurd hx_C hw_notC
        · exact hx_f
      · intro hx_f
        exact ⟨Or.inr hx_f, hf_σ_sub_C hx_f⟩
    · ext x
      rw [hins, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx_f, hx_notC⟩
        · rfl
        · exact absurd (hf_σ_sub_C hx_f) hx_notC
      · rintro rfl
        exact ⟨Or.inl rfl, hw_notC⟩

  obtain ⟨hpos_in, hpos_out⟩ := hInter_and_sdiff t_pos w_p htp_ins hwp_notC
  obtain ⟨hneg_in, hneg_out⟩ := hInter_and_sdiff t_neg w_n htn_ins hwn_notC

  have hK₁_tets_nodup : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K₁
  let T_σ := K₁.tets.filter (fun t₁ => decide (f_σ ⊆ zhTetFinset t₁))
  have hT_σ_eq : T_σ.toFinset = {t_pos, t_neg} := by
    have hT_nodup : T_σ.Nodup := hK₁_tets_nodup.filter _
    have hT_le2 : T_σ.toFinset.card ≤ 2 := by
      rw [List.toFinset_card_of_nodup hT_nodup]
      dsimp only [T_σ]
      rcases hFaceMult_K₁ f_σ hf_σ_card3 ⟨t_pos, ht_pos, hf_pos⟩ with h1 | h2 <;> omega
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rw [List.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩
      · rw [Finset.mem_singleton.mp hx']
        exact List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩
    · rwa [Finset.card_pair ht_ne]

  
  have hK'_tets_nodup : (K₁.tets.flatMap emit).Nodup :=
    List.Nodup.of_map zhTetFinset hNodup_K'
  have hPairDisj : K₁.tets.Pairwise (Function.onFun List.Disjoint emit) :=
    (List.nodup_flatMap.mp hK'_tets_nodup).2

  have hUniqueParent : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      ∀ t' ∈ emit t₁, t' ∈ emit t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ t' ht'1 ht'2
    rcases List.mem_iff_getElem.mp ht₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp ht₂ with ⟨i₂, hi₂, rfl⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      exact (List.pairwise_iff_getElem.mp hPairDisj i₁ i₂ hi₁ hi₂ hlt) ht'1 ht'2
    · rfl
    · exfalso
      exact (List.pairwise_iff_getElem.mp hPairDisj i₂ i₁ hi₂ hi₁ hgt) ht'2 ht'1

  have hPi_v_apply : ∀ i : Fin C_ann.card,
      (π (Pi.single v 1)) (vAnn i) = ι_surf (Pi.single u 1) i := by
    intro i
    have h1 : π (Pi.single v 1) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
      dsimp only [π, fc1tpzPi]
      rw [Fintype.linearCombination_apply_single, one_smul]
      change fc1tpzVertVec C_ann N₂ ι_surf (Fin.natAdd (fc1tpzNOut C_ann) u) = _
      dsimp only [fc1tpzVertVec]
      exact Fin.addCases_right u
    rw [h1]
    change (∑ j : Fin C_ann.card,
        (ι_surf (Pi.single u 1) j) • Pi.single (vAnn j) (1 : ℝ)) (vAnn i) = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hji
      have hne_v : vAnn i ≠ vAnn j := fun hEq => hji (hvAnn_inj hEq.symm)
      rw [Pi.single_eq_of_ne hne_v, mul_zero]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs

  have hOther_empty : ∀ t₁ ∈ K₁.tets, t₁ ≠ t_pos → t₁ ≠ t_neg →
      ∀ t' ∈ emit t₁, v ∉ zhTetFinset t' := by
    intro t₁ ht₁ hne_pos hne_neg t' ht' hv_t'
    have ht'_K' : t' ∈ (cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf).tets :=
      List.mem_flatMap.mpr ⟨t₁, ht₁, ht'⟩
    obtain ⟨t₂, ht₂, ht'_2, _, _, hSubCarr⟩ := hCarr.2.2.2 t' ht'_K'
    dsimp only [cut2epzMan] at hSubCarr
    have ht2_eq : t₂ = t₁ := hUniqueParent t₂ ht₂ t₁ ht₁ t' ht'_2 ht'
    rw [ht2_eq] at hSubCarr
    have hv_carr : (Pi.single v (1 : ℝ) : Fin (fc1tpzNOut C_ann + N₂) → ℝ) ∈
        zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t') := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = v
        · rw [hj, Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hj]
      · rw [Finset.sum_eq_single v]
        · rw [Pi.single_eq_same]
        · intro j _ hjv; rw [Pi.single_eq_of_ne hjv]
        · intro hv_abs; exact absurd (Finset.mem_univ v) hv_abs
      · intro j hj_not
        have hjv : j ≠ v := fun hEq => hj_not (hEq ▸ hv_t')
        rw [Pi.single_eq_of_ne hjv]
    have hpi_carr : π (Pi.single v 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      hSubCarr ⟨Pi.single v 1, hv_carr, rfl⟩
    have hf_sub : f_σ ⊆ zhTetFinset t₁ := by
      rw [hf_σ_eq_img]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi_σ, rfl⟩
      by_contra hni
      have hzero : (π (Pi.single v 1)) (vAnn i) = 0 := hpi_carr.2.2 (vAnn i) hni
      rw [hPi_v_apply i] at hzero
      linarith [hσ_pos i hi_σ]
    have ht₁_in_T : t₁ ∈ T_σ.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁, decide_eq_true hf_sub⟩)
    rw [hT_σ_eq] at ht₁_in_T
    rcases Finset.mem_insert.mp ht₁_in_T with rfl | h2
    · exact hne_pos rfl
    · exact hne_neg (Finset.mem_singleton.mp h2)

  
  have hTriple_propDec : ∀ a b c : Fin C_ann.card,
      (letI := Classical.propDecidable; ({a, b, c} : Finset (Fin C_ann.card))) = {a, b, c} := by
    intro a b c
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]

  have hC3_emit : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (w : {x : Fin K₁.n // x ∉ C_ann}),
      zhTetFinset t₁ ∩ C_ann = f_σ →
      zhTetFinset t₁ \ C_ann = {w.1} →
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = d₂ ∧
      (∀ t' ∈ emit t₁, ∀ q ∈ zhTetFinset t', q ∉ C'₂ → q = emb_out w) ∧
      (∃ t' ∈ emit t₁, v ∈ zhTetFinset t' ∧
        emb_out w ∈ zhTetFinset t' \ {v} ∧ vMap z₀ ∈ zhTetFinset t' \ {v}) := by
    intro t₁ w ht_in ht_out
    let inC : List (Fin C_ann.card) :=
      letI := Classical.propDecidable
      (List.finRange C_ann.card).filter (fun i =>
        decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))
    let outC : List {x : Fin K₁.n // x ∉ C_ann} :=
      letI := Classical.propDecidable
      (List.finRange K₁.n).filterMap (fun x =>
        if hx : x ∈ zhTetFinset t₁ ∧ x ∉ C_ann then some ⟨x, hx.2⟩ else none)

    have hinC_nodup : inC.Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ i ∈ dTriFinset σ := by
      intro i
      dsimp only [inC]
      rw [List.mem_filter]
      simp only [List.mem_finRange, true_and, decide_eq_true_eq]
      have hi_inter : vAnn i ∈ zhTetFinset t₁ ↔ vAnn i ∈ zhTetFinset t₁ ∩ C_ann :=
        ⟨fun h => Finset.mem_inter.mpr ⟨h, hvAnn_mem i⟩, fun h => (Finset.mem_inter.mp h).1⟩
      rw [hi_inter, ht_in, hf_σ_eq_img]
      exact ⟨fun h => by rcases Finset.mem_image.mp h with ⟨j, hj, hj_eq⟩; rwa [← hvAnn_inj hj_eq],
        fun h => Finset.mem_image_of_mem vAnn h⟩
    have hinC_toFinset : inC.toFinset = dTriFinset σ := by
      ext i
      rw [List.mem_toFinset, hinC_mem]
    have hinC_len : inC.length = 3 := by
      rw [← List.toFinset_card_of_nodup hinC_nodup, hinC_toFinset, hCard3_dTri σ hσ]
    have hinC_triple : ∃ i₀ i₁ i₂ : Fin C_ann.card,
        inC = [i₀, i₁, i₂] ∧ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) = dTriFinset σ := by
      rcases h_eq : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
      · simp [h_eq] at hinC_len
      · simp [h_eq] at hinC_len
      · simp [h_eq] at hinC_len
      · refine ⟨i₀, i₁, i₂, rfl, ?_⟩
        rw [← hinC_toFinset, h_eq]
        ext x
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton]
      · simp [h_eq] at hinC_len
    obtain ⟨i₀, i₁, i₂, hinC_eq, hi_set⟩ := hinC_triple

    have houtC_nodup : outC.Nodup := by
      refine (List.nodup_finRange K₁.n).filterMap ?_
      intro a a' b ha ha'
      simp only [Option.mem_def] at ha ha'
      split_ifs at ha with h1
      split_ifs at ha' with h2
      have hb1 : a = b.1 := congrArg Subtype.val (Option.some.inj ha)
      have hb2 : a' = b.1 := congrArg Subtype.val (Option.some.inj ha')
      exact hb1.trans hb2.symm
    have houtC_mem : ∀ y : {x : Fin K₁.n // x ∉ C_ann}, y ∈ outC ↔ y = w := by
      intro y
      dsimp only [outC]
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨x, _, hx_eq⟩
        split_ifs at hx_eq with hx_cond
        have hy_eq : (⟨x, hx_cond.2⟩ : {z : Fin K₁.n // z ∉ C_ann}) = y := Option.some.inj hx_eq
        have hx_w : x ∈ ({w.1} : Finset (Fin K₁.n)) := by
          rw [← ht_out]
          exact Finset.mem_sdiff.mpr hx_cond
        exact hy_eq.symm.trans (Subtype.ext (Finset.mem_singleton.mp hx_w))
      · rintro rfl
        have hy_sdiff : y.1 ∈ zhTetFinset t₁ \ C_ann := by
          rw [ht_out]
          exact Finset.mem_singleton_self y.1
        have hy_cond : y.1 ∈ zhTetFinset t₁ ∧ y.1 ∉ C_ann := Finset.mem_sdiff.mp hy_sdiff
        refine ⟨y.1, List.mem_finRange y.1, ?_⟩
        split_ifs
        exact congrArg some (Subtype.ext rfl)
    have houtC_eq : outC = [w] := by
      have hw_in : w ∈ outC := (houtC_mem w).mpr rfl
      rcases h_eq : outC with _ | ⟨y₀, _ | ⟨y₁, tl⟩⟩
      · rw [h_eq] at hw_in; cases hw_in
      · have hy₀ : y₀ = w := (houtC_mem y₀).mp (h_eq ▸ List.mem_singleton_self y₀)
        rw [hy₀]
      · exfalso
        rw [h_eq] at houtC_nodup
        have hy₀ : y₀ = w := (houtC_mem y₀).mp (h_eq ▸ List.mem_cons_self)
        have hy₁ : y₁ = w := (houtC_mem y₁).mp (h_eq ▸ List.mem_cons_of_mem y₀ List.mem_cons_self)
        rw [hy₀, hy₁] at houtC_nodup
        exact (List.nodup_cons.mp houtC_nodup).1 List.mem_cons_self

    let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
    let f_emit : CombTri N₂ →
        Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) := fun τ =>
      if posOri then
        (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      else
        (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)

    have hEmit_eq : emit t₁ = P_σ.map f_emit := by
      dsimp only [emit, inC, outC] at hinC_eq houtC_eq ⊢
      unfold cut2epzEmitTet
      dsimp only
      rw [hinC_eq, houtC_eq]
      dsimp only
      let p_find : CombTri C_ann.card → Bool := fun σ' =>
        letI := Classical.propDecidable
        decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
      have hp_find_iff : ∀ σ' : CombTri C_ann.card,
          p_find σ' = true ↔ dTriFinset σ' = dTriFinset σ := by
        intro σ'
        dsimp only [p_find]
        rw [@decide_eq_true_eq _ (Classical.propDecidable _), hTriple_propDec, hi_set]
      rcases hFind : tris_ann.find? p_find with _ | σ_found
      · exfalso
        exact (List.find?_eq_none.mp hFind) σ hσ ((hp_find_iff σ).mpr rfl)
      · have hσ_f_mem : σ_found ∈ tris_ann := List.mem_of_find?_eq_some hFind
        have hσ_f_set : dTriFinset σ_found = dTriFinset σ :=
          (hp_find_iff σ_found).mp (List.find?_some hFind)
        have hann_nodup : tris_ann.Nodup := List.Nodup.of_map dTriFinset hNodup_ann₁
        have hσ_eq : σ_found = σ :=
          (List.nodup_map_iff_inj_on hann_nodup).mp hNodup_ann₁ σ_found hσ_f_mem σ hσ hσ_f_set
        rw [hσ_eq]
        dsimp only [P_σ, f_emit, posOri, vAnn, emb_out, vMap]
        congr 1
        funext τ
        by_cases hOri : zhTetHasOrientedFace t₁ (C_ann.equivFin.symm σ.1).1
            (C_ann.equivFin.symm σ.2.1).1 (C_ann.equivFin.symm σ.2.2).1 = true
        · simp only [hOri, ↓reduceIte]
        · simp only [hOri]

    have hFinset : ∀ τ : CombTri N₂,
        zhTetFinset (f_emit τ) = insert (emb_out w) ((dTriFinset τ).image vMap) := by
      intro τ
      ext q
      dsimp only [f_emit, dTriFinset]
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      cases posOri
      · dsimp only [zhTetFinset]
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
      · dsimp only [zhTetFinset]
        simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]

    have hv_iff : ∀ τ : CombTri N₂, v ∈ zhTetFinset (f_emit τ) ↔ u ∈ dTriFinset τ := by
      intro τ
      rw [hFinset τ, Finset.mem_insert]
      constructor
      · rintro (h_eq | h_img)
        · exact absurd h_eq.symm (hEmb_ne_vMap w u)
        · rcases Finset.mem_image.mp h_img with ⟨z, hz, hz_eq⟩
          rwa [← hvMap_inj hz_eq]
      · intro hu_τ
        exact Or.inr (Finset.mem_image_of_mem vMap hu_τ)

    refine ⟨?_, ?_, ?_⟩
    · rw [hEmit_eq, List.filter_map, List.length_map, ← hP_len]
      congr 1
      refine List.filter_congr ?_
      intro τ _
      rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact hv_iff τ
    · intro t' ht' q hq_t' hq_notC
      rw [hEmit_eq] at ht'
      rcases List.mem_map.mp ht' with ⟨τ, _, rfl⟩
      rw [hFinset τ, Finset.mem_insert] at hq_t'
      rcases hq_t' with rfl | hq_img
      · rfl
      · exfalso
        rcases Finset.mem_image.mp hq_img with ⟨z, _, rfl⟩
        exact hq_notC (Finset.mem_image_of_mem vMap (Finset.mem_univ z))
    · refine ⟨f_emit τ₀, ?_, (hv_iff τ₀).mpr hu_f₀, ?_, ?_⟩
      · rw [hEmit_eq]
        exact List.mem_map_of_mem hτ₀_P
      · rw [Finset.mem_sdiff, hFinset τ₀, Finset.mem_singleton]
        exact ⟨Finset.mem_insert_self _ _, hEmb_ne_vMap w u⟩
      · rw [Finset.mem_sdiff, hFinset τ₀, Finset.mem_singleton]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem vMap hz₀_τ₀), ?_⟩
        intro hEq
        exact hz₀_ne (hvMap_inj hEq)

  
  obtain ⟨hlen_pos, hout_pos, ⟨t'_pos, ht'_pos, hv_pos, hq_pos_g, hz₀_pos_g⟩⟩ :=
    hC3_emit t_pos w_pos hpos_in hpos_out
  obtain ⟨hlen_neg, hout_neg, ⟨t'_neg, ht'_neg, hv_neg, hq_neg_g, hz₀_neg_g⟩⟩ :=
    hC3_emit t_neg w_neg hneg_in hneg_out

  
  have hConj1 : lkTris.length = 2 * d₂ := by
    dsimp only [lkTris]
    rw [List.length_map, List.filter_flatMap, List.length_flatMap,
      ← List.sum_toFinset _ hK₁_tets_nodup]
    have hSub_pair : ({t_pos, t_neg} : Finset _) ⊆ K₁.tets.toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ht_pos
      · rw [Finset.mem_singleton.mp hx']; exact ht_neg
    have hZero_other : ∀ x ∈ K₁.tets.toFinset, x ∉ ({t_pos, t_neg} : Finset _) →
        ((emit x).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 0 := by
      intro x hx_tf hx_not
      have hx_mem : x ∈ K₁.tets := List.mem_toFinset.mp hx_tf
      have hx_ne_pos : x ≠ t_pos := by
        rintro rfl; exact hx_not (Finset.mem_insert_self x {t_neg})
      have hx_ne_neg : x ≠ t_neg := by
        rintro rfl; exact hx_not (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      have hnil : (emit x).filter (fun t' => decide (v ∈ zhTetFinset t')) = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro t' ht'
        rw [decide_eq_true_eq]
        exact hOther_empty x hx_mem hx_ne_pos hx_ne_neg t' ht'
      rw [hnil]
      rfl
    rw [← Finset.sum_subset hSub_pair hZero_other, Finset.sum_pair ht_ne, hlen_pos, hlen_neg]
    omega

  let q_pos := emb_out w_pos
  let q_neg := emb_out w_neg
  let q'₀ := vMap z₀
  let g_pos := zhTetFinset t'_pos \ {v}
  let g_neg := zhTetFinset t'_neg \ {v}

  have hg_pos_mem : g_pos ∈ lkTris := by
    refine List.mem_map.mpr ⟨t'_pos, List.mem_filter.mpr ⟨?_, decide_eq_true hv_pos⟩, rfl⟩
    exact List.mem_flatMap.mpr ⟨t_pos, ht_pos, ht'_pos⟩
  have hg_neg_mem : g_neg ∈ lkTris := by
    refine List.mem_map.mpr ⟨t'_neg, List.mem_filter.mpr ⟨?_, decide_eq_true hv_neg⟩, rfl⟩
    exact List.mem_flatMap.mpr ⟨t_neg, ht_neg, ht'_neg⟩

  have hq'₀_inter : q'₀ ∈ V_lk ∩ C'₂ := by
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem vMap (Finset.mem_univ z₀)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q'₀, g_pos, hg_pos_mem, hz₀_pos_g⟩

  have hOutSet_eq : V_lk \ C'₂ = {q_pos, q_neg} := by
    ext q
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq_V, hq_notC⟩
      rcases Finset.mem_filter.mp hq_V with ⟨_, g, hg_mem, hq_g⟩
      rcases List.mem_map.mp hg_mem with ⟨t', ht'_filt, rfl⟩
      rcases List.mem_filter.mp ht'_filt with ⟨ht'_K', hv_b⟩
      have hv_t' : v ∈ zhTetFinset t' := of_decide_eq_true hv_b
      have hq_t' : q ∈ zhTetFinset t' := (Finset.mem_sdiff.mp hq_g).1
      rcases List.mem_flatMap.mp ht'_K' with ⟨t₁, ht₁, ht'_emit⟩
      by_cases ht1_pos : t₁ = t_pos
      · rw [ht1_pos] at ht'_emit
        exact Or.inl (hout_pos t' ht'_emit q hq_t' hq_notC)
      · by_cases ht1_neg : t₁ = t_neg
        · rw [ht1_neg] at ht'_emit
          exact Or.inr (hout_neg t' ht'_emit q hq_t' hq_notC)
        · exfalso
          exact hOther_empty t₁ ht₁ ht1_pos ht1_neg t' ht'_emit hv_t'
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q_pos, g_pos, hg_pos_mem, hq_pos_g⟩,
          hEmb_notMem_C2 w_pos⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q_neg, g_neg, hg_neg_mem, hq_neg_g⟩,
          hEmb_notMem_C2 w_neg⟩

  have hq_ne : q_pos ≠ q_neg := fun hEq => hw_ne (hEmb_inj hEq)
  have hConj2 : (V_lk \ C'₂).card = 2 := by
    rw [hOutSet_eq, Finset.card_pair hq_ne]

  refine ⟨hConj1, hConj2, ?_⟩
  intro q hq
  have hq_pair : q ∈ ({q_pos, q_neg} : Finset _) := (Finset.ext_iff.mp hOutSet_eq q).mp hq
  rcases Finset.mem_insert.mp hq_pair with rfl | hq'
  · exact ⟨q'₀, hq'₀_inter, g_pos, hg_pos_mem, hq_pos_g, hz₀_pos_g⟩
  · rw [Finset.mem_singleton.mp hq']
    exact ⟨q'₀, hq'₀_inter, g_neg, hg_neg_mem, hq_neg_g, hz₀_neg_g⟩


theorem cut2epzli_chain_int_outside_and_facets : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
       ∀ (u : Fin N₂) (a b : Fin C_ann.card),
         a < b →
         (a, b) ∈ combDirEdges tris_ann →
         (b, a) ∈ combDirEdges tris_ann →
         (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b →
           ¬ (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ f_b)) →
         0 < ι_surf (Pi.single u 1) a →
         0 < ι_surf (Pi.single u 1) b →
         ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         let V_lk := surf2Verts K'.n lkTris
         let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
         ∃ m_E : ℕ,
           4 ≤ m_E ∧
           lkTris.length = 2 * d₂ + 2 * (m_E - 4) ∧
           (V_lk \ C'₂).card = m_E - 2 ∧
           (∀ q ∈ V_lk \ C'₂, ∃ q' ∈ V_lk ∩ C'₂, ∃ g ∈ lkTris, q ∈ g ∧ q' ∈ g)) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
    K' C'₂ vAnn u a b hab hdir_ab hdir_ba hno_bdry hpos_a hpos_b hcarr_ab
    v lkTris V_lk d₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let π := fc1tpzPi C_ann N₂ ι_surf
  let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  let va : Fin K₁.n := vAnn a
  let vb : Fin K₁.n := vAnn b
  let T_ab := K₁.tets.filter (fun t₁ => decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))
  let m_E : ℕ := T_ab.length
  
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_inj : Function.Injective vAnn :=
    fun _ _ hij => C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hva_mem : va ∈ C_ann := hvAnn_mem a
  have hvb_mem : vb ∈ C_ann := hvAnn_mem b
  have hvab_ne : va ≠ vb := fun h => hab.ne (hvAnn_inj h)
  have hvMap_inj : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hemb_inj : Function.Injective emb_out := by
    intro x y hxy
    have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hxy
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    injection h2 with hval
    exact Subtype.ext hval
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (z : Fin N₂), emb_out x ≠ vMap z := by
    intro x z h
    have hlt : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have hge : (vMap z).val = fc1tpzNOut C_ann + z.val := Fin.val_natAdd (fc1tpzNOut C_ann) z
    rw [h] at hlt
    omega
  have hemb_not_C2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩
    exact hemb_ne_vMap x z hz.symm
  
  have hSlice := hPrep.1
  have hCann_sub : C_ann ⊆ X₀_1 := hPrep.2.2.2.1
  have hOriAnn : IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p := hPrep.2.2.2.2.1
  have hFann_iff : ∀ f : Finset (Fin K₁.n),
      f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) ↔
        ∃ τ ∈ tris_ann, f = {vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2} :=
    hPrep.2.2.2.2.2.1
  have hTwoSided : ∀ f ∈ fc1SurfTris K₁ X₀_1,
      ¬ K₁.isBdryFace f ∧
      (∃ t_neg ∈ K₁.tets, f ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ f, h_1 w < c₁) ∧
      (∃ t_pos ∈ K₁.tets, f ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ f, c₁ < h_1 w) :=
    hPrep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCombK₁ : IsFC1CombMan3 K₁ := hSlice.2.2.2.2.2.1
  have hNotSub : ∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀_1) := by
    rcases hSlice with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS, -⟩
    exact hNS
  have hNodupMapK₁ : (K₁.tets.map zhTetFinset).Nodup := hCombK₁.2.1
  have hNodupK₁ : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodupMapK₁
  have hCard4K₁ : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hCombK₁.2.2.1
  have hFaceMultK₁ := hCombK₁.2.2.2.2.1
  have hVertLkK₁ := hCombK₁.2.2.2.2.2.2
  have hF1_nodup : (tris_ann.map dTriFinset).Nodup := hOriAnn.2.2.1
  have hTris1_nodup : tris_ann.Nodup := List.Nodup.of_map dTriFinset hF1_nodup
  have hTri1_dist : ∀ τ ∈ tris_ann, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hOriAnn.2.2.2.1
  have hDir1_nodup : (combDirEdges tris_ann).Nodup :=
    hOriAnn.2.2.2.2.2.2.2.2.2.2.2.1
  have hF2_nodup : (tris₂.map dTriFinset).Nodup := hRef.1.2.2.1
  have hTris2_nodup : tris₂.Nodup := List.Nodup.of_map dTriFinset hF2_nodup
  have hRefCh := hRef.2.2.2.2.2.1
  
  
  
  have hdecN₂ : (fun x y : Fin N₂ => Classical.propDecidable (x = y)) = instDecidableEqFin N₂ :=
    Subsingleton.elim _ _
  have hdecC : (fun x y : Fin C_ann.card => Classical.propDecidable (x = y)) =
      instDecidableEqFin C_ann.card :=
    Subsingleton.elim _ _
  have hSingN₂ : ∀ z : Fin N₂,
      @Pi.single (Fin N₂) (fun _ => ℝ) _ (fun x y => Classical.propDecidable (x = y)) z 1 =
        Pi.single z 1 := fun z => by rw [hdecN₂]
  have hSingC : ∀ c : Fin C_ann.card,
      @Pi.single (Fin C_ann.card) (fun _ => ℝ) _ (fun x y => Classical.propDecidable (x = y)) c 1 =
        Pi.single c 1 := fun c => by rw [hdecC]
  have hPairC : ∀ x y : Fin C_ann.card,
      @insert (Fin C_ann.card) (Finset (Fin C_ann.card))
        (@Finset.instInsert _ (fun p q => Classical.propDecidable (p = q))) x {y} = {x, y} :=
    fun x y => by rw [hdecC]
  have hChCanSpec : ∀ (x y : Fin C_ann.card),
      (x, y) ∈ combDirEdges tris_ann ∨ (y, x) ∈ combDirEdges tris_ann →
      let ch' := cut2epzChCan tris_ann tris₂ ι_surf x y
      2 ≤ ch'.length ∧
      ch'.Nodup ∧
      (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single x 1) ∧
      (∀ hL : ch'.length - 1 < ch'.length,
        ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single y 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
        let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch'[k + 1]'hk
        ι_surf (Pi.single u₀ 1) y < ι_surf (Pi.single u₁ 1) y ∧
        ((x, y) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ zhSimplexCarrier C_ann.card {x, y} ↔ z ∈ ch') := by
    intro x y hdir ch'
    have hex := hRefCh x y hdir
    dsimp only [ch', cut2epzChCan]
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := Classical.choose_spec h
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
      · intro h0; rw [← hSingN₂, ← hSingC]; exact h3 h0
      · intro hL; rw [← hSingN₂, ← hSingC]; exact h4 hL
      · intro k hk; rw [← hSingN₂, ← hSingN₂]; exact h5 k hk
      · intro z; rw [← hSingN₂, ← hPairC]; exact h6 z
    · exfalso
      apply h
      rw [hdecN₂, hdecC]
      exact hex
  let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
  obtain ⟨hch_len2, hch_nodup, hch_0, hch_L, hch_step, hch_mem⟩ :=
    hChCanSpec a b (Or.inl hdir_ab)
  have hu_in_ch : u ∈ ch := (hch_mem u).mp hcarr_ab
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp hu_in_ch
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0_z : k₀ = 0 := by omega
    subst hk0_z
    have heq0 := hch_0 hk₀_lt
    rw [hk₀_eq] at heq0
    have hval := congrFun heq0 b
    rw [Pi.single_eq_of_ne hab.ne'] at hval
    linarith
  have hk₀ : k₀ + 1 < ch.length := by
    by_contra hlast
    have hk0_L : k₀ = ch.length - 1 := by omega
    have hL_lt : ch.length - 1 < ch.length := by omega
    have heqL := hch_L hL_lt
    have hu_L : ch[ch.length - 1]'hL_lt = u := by simpa [hk0_L] using hk₀_eq
    rw [hu_L] at heqL
    have hval := congrFun heqL a
    rw [Pi.single_eq_of_ne hab.ne] at hval
    linarith
  let u_next : Fin N₂ := ch[k₀ + 1]'hk₀
  have hunext_ne : u_next ≠ u := by
    intro heq
    have hidx : k₀ + 1 = k₀ :=
      (hch_nodup.getElem_inj_iff (hi := hk₀) (hj := hk₀_lt)).mp (heq.trans hk₀_eq.symm)
    omega
  have hChFilt2 : ((List.finRange (ch.length - 1)).filter (fun k =>
      decide (u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ∨
              u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))).length = 2 := by
    let L' := ch.length - 1
    let i_prev : Fin L' := ⟨k₀ - 1, by dsimp [L']; omega⟩
    let i_cur : Fin L' := ⟨k₀, by dsimp [L']; omega⟩
    have hi_ne : i_prev ≠ i_cur := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i_prev, i_cur] at hv
      omega
    let fl := (List.finRange L').filter (fun k : Fin L' =>
      decide (u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ∨
              u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
    have hfl_nodup : fl.Nodup := (List.nodup_finRange L').filter _
    have hfl_finset : fl.toFinset = {i_prev, i_cur} := by
      ext k
      simp only [fl, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hor
        rcases hor with h1 | h2
        · have hk_eq : k₀ = k.val :=
            (hch_nodup.getElem_inj_iff).mp (hk₀_eq.trans h1)
          right; exact Fin.ext (by dsimp [i_cur]; omega)
        · have hk_eq : k₀ = k.val + 1 :=
            (hch_nodup.getElem_inj_iff).mp (hk₀_eq.trans h2)
          left; exact Fin.ext (by dsimp [i_prev]; omega)
      · intro hor
        rcases hor with rfl | rfl
        · right
          have hidx : i_prev.val + 1 = k₀ := by dsimp [i_prev]; omega
          simpa [hidx] using hk₀_eq.symm
        · left
          exact hk₀_eq.symm
    change fl.length = 2
    rw [← List.toFinset_card_of_nodup hfl_nodup, hfl_finset, Finset.card_pair hi_ne]
  
  let dir_of : CombTri C_ann.card → List (Fin C_ann.card × Fin C_ann.card) :=
    fun σ => [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)]
  have hDir_third : ∀ {σ : CombTri C_ann.card} {x y : Fin C_ann.card},
      σ ∈ tris_ann → (x, y) ∈ dir_of σ →
      ∃ c_v : Fin C_ann.card,
        dTriFinset σ = {x, y, c_v} ∧ c_v ∉ ({x, y} : Finset (Fin C_ann.card)) := by
    intro σ x y hσ hxy
    have hdist := hTri1_dist σ hσ
    simp only [dir_of, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨σ.2.2, rfl, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdist.2.2, hdist.2.1.symm⟩
    · refine ⟨σ.1, ?_, ?_⟩
      · ext z; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdist.1, hdist.2.2.symm⟩
    · refine ⟨σ.2.1, ?_, ?_⟩
      · ext z; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hdist.2.1, hdist.1.symm⟩
  obtain ⟨σ₁, hσ₁_mem, hσ₁_dir⟩ : ∃ σ₁ ∈ tris_ann, (a, b) ∈ dir_of σ₁ :=
    List.mem_flatMap.mp hdir_ab
  obtain ⟨σ₂, hσ₂_mem, hσ₂_dir⟩ : ∃ σ₂ ∈ tris_ann, (b, a) ∈ dir_of σ₂ :=
    List.mem_flatMap.mp hdir_ba
  obtain ⟨c₁_v, hσ₁_set, hc₁_not⟩ := hDir_third hσ₁_mem hσ₁_dir
  obtain ⟨c₂_v, hσ₂_set_ba, hc₂_not_ba⟩ := hDir_third hσ₂_mem hσ₂_dir
  have hσ₂_set : dTriFinset σ₂ = {a, b, c₂_v} := by
    rw [hσ₂_set_ba]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hc₂_not : c₂_v ∉ ({a, b} : Finset (Fin C_ann.card)) := by
    intro hm
    apply hc₂_not_ba
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hm
  have hσ₁_ne_σ₂ : σ₁ ≠ σ₂ := by
    intro hEq
    subst hEq
    have hdist := hTri1_dist σ₁ hσ₁_mem
    have hne1 : σ₁.1.val ≠ σ₁.2.1.val := fun h => hdist.1 (Fin.ext h)
    have hne2 : σ₁.2.1.val ≠ σ₁.2.2.val := fun h => hdist.2.1 (Fin.ext h)
    have hne3 : σ₁.2.2.val ≠ σ₁.1.val := fun h => hdist.2.2 (Fin.ext h)
    have h1 := hσ₁_dir
    have h2 := hσ₂_dir
    simp only [dir_of, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
      rcases h2 with ⟨hb2, ha2⟩ | ⟨hb2, ha2⟩ | ⟨hb2, ha2⟩ <;>
      (have := congrArg Fin.val (ha1.symm.trans ha2);
       have := congrArg Fin.val (hb1.symm.trans hb2);
       omega)
  have hc₁_ne_c₂ : c₁_v ≠ c₂_v := by
    intro hEq
    have hset_eq : dTriFinset σ₁ = dTriFinset σ₂ := by rw [hσ₁_set, hσ₂_set, hEq]
    exact hσ₁_ne_σ₂
      ((List.nodup_map_iff_inj_on hTris1_nodup).mp hF1_nodup σ₁ hσ₁_mem σ₂ hσ₂_mem hset_eq)
  have hDir_unique : ∀ {σ σ' : CombTri C_ann.card} {e : Fin C_ann.card × Fin C_ann.card},
      σ ∈ tris_ann → σ' ∈ tris_ann → e ∈ dir_of σ → e ∈ dir_of σ' → σ = σ' := by
    intro σ σ' e hσ hσ' he he'
    have hpw := (List.nodup_flatMap.mp hDir1_nodup).2
    rcases List.mem_iff_getElem.mp hσ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hσ' with ⟨j, hj, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt) he he'
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt) he' he
  have hσ_only : ∀ σ ∈ tris_ann,
      ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ → σ = σ₁ ∨ σ = σ₂ := by
    intro σ hσ hsub
    have ha_in : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
      simpa [dTriFinset] using hsub (Finset.mem_insert_self a {b})
    have hb_in : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
      simpa [dTriFinset] using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hdir_or : (a, b) ∈ dir_of σ ∨ (b, a) ∈ dir_of σ := by
      rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with h | h | h
      · exact absurd h.symm hab.ne
      · left; simp [dir_of, h]
      · right; simp [dir_of, h]
      · right; simp [dir_of, h]
      · exact absurd h.symm hab.ne
      · left; simp [dir_of, h]
      · left; simp [dir_of, h]
      · right; simp [dir_of, h]
      · exact absurd h.symm hab.ne
    rcases hdir_or with hab_in | hba_in
    · exact Or.inl (hDir_unique hσ hσ₁_mem hab_in hσ₁_dir)
    · exact Or.inr (hDir_unique hσ hσ₂_mem hba_in hσ₂_dir)
  
  let P₁_u := (cut2epPatchTris σ₁ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))
  let P₂_u := (cut2epPatchTris σ₂ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))
  let U_all := tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))
  have hDegSplit : P₁_u.length + P₂_u.length = d₂ := by
    have hP1_nodup : P₁_u.Nodup := (hTris2_nodup.filter _).filter _
    have hP2_nodup : P₂_u.Nodup := (hTris2_nodup.filter _).filter _
    have hU_nodup : U_all.Nodup := hTris2_nodup.filter _
    have hDisjP : Disjoint P₁_u.toFinset P₂_u.toFinset := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have hm1 : τ ∈ cut2epPatchTris σ₁ tris₂ ι_surf :=
        (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
      have hm2 : τ ∈ cut2epPatchTris σ₂ tris₂ ι_surf :=
        (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
      have hτ_mem : τ ∈ tris₂ := (List.mem_filter.mp hm1).1
      obtain ⟨σ₀, _, huniq⟩ := hPatch.1 τ hτ_mem
      have heq1 : σ₁ = σ₀ := huniq σ₁ ⟨hσ₁_mem, hm1⟩
      have heq2 : σ₂ = σ₀ := huniq σ₂ ⟨hσ₂_mem, hm2⟩
      exact hσ₁_ne_σ₂ (heq1.trans heq2.symm)
    have hUnionP : U_all.toFinset = P₁_u.toFinset ∪ P₂_u.toFinset := by
      ext τ
      simp only [U_all, P₁_u, P₂_u, List.mem_toFinset, Finset.mem_union,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hτ, hu_τ⟩
        obtain ⟨σ, ⟨hσ, hm_patch⟩, _⟩ := hPatch.1 τ hτ
        have hm_p := (List.mem_filter.mp hm_patch).2
        rw [hdecN₂] at hm_p
        have hcarr_σ : ∀ z ∈ dTriFinset τ,
            ι_surf (Pi.single z 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) :=
          @of_decide_eq_true _ (Classical.propDecidable _) hm_p
        have hu_carr := hcarr_σ u hu_τ
        have ha_in_σ : a ∈ dTriFinset σ := by
          by_contra ha_not
          have hz := hu_carr.2.2 a ha_not
          linarith
        have hb_in_σ : b ∈ dTriFinset σ := by
          by_contra hb_not
          have hz := hu_carr.2.2 b hb_not
          linarith
        have hab_sub : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_b
          · exact ha_in_σ
          · rw [Finset.mem_singleton.mp hx_b]; exact hb_in_σ
        rcases hσ_only σ hσ hab_sub with rfl | rfl
        · exact Or.inl ⟨hm_patch, hu_τ⟩
        · exact Or.inr ⟨hm_patch, hu_τ⟩
      · rintro (⟨hm1, hu_τ⟩ | ⟨hm2, hu_τ⟩)
        · exact ⟨(List.mem_filter.mp hm1).1, hu_τ⟩
        · exact ⟨(List.mem_filter.mp hm2).1, hu_τ⟩
    change P₁_u.length + P₂_u.length = U_all.length
    rw [← List.toFinset_card_of_nodup hP1_nodup,
        ← List.toFinset_card_of_nodup hP2_nodup,
        ← List.toFinset_card_of_nodup hU_nodup,
        hUnionP, Finset.card_union_of_disjoint hDisjP]
  
  obtain ⟨τ₁, ⟨hτ₁_mem, hτ₁_sub_raw, _⟩, _⟩ :=
    ((hPatch.2.2.1 a b (Or.inl hdir_ab) ch hch_len2 hch_nodup hch_step hch_mem).2
      hdir_ab σ₁ hσ₁_mem hσ₁_dir).1 k₀ hk₀
  have hτ₁_sub : ({u, u_next} : Finset (Fin N₂)) ⊆ dTriFinset τ₁ := by
    simpa only [hk₀_eq, u_next] using hτ₁_sub_raw
  let ch_ba := cut2epzChCan tris_ann tris₂ ι_surf b a
  obtain ⟨hba_len2, hba_nodup, _, _, hba_step, hba_mem⟩ :=
    hChCanSpec b a (Or.inl hdir_ba)
  have hba_rev : ch_ba = ch.reverse :=
    (hPatch.2.2.1 a b (Or.inl hdir_ab) ch hch_len2 hch_nodup hch_step hch_mem).1
      ch_ba hba_len2 hba_nodup (fun k hk => (hba_step k hk).1) hba_mem
  let k_rev : ℕ := ch.length - 2 - k₀
  have hk_rev : k_rev + 1 < ch_ba.length := by
    rw [hba_rev, List.length_reverse]; dsimp [k_rev]; omega
  obtain ⟨τ₂, ⟨hτ₂_mem, hτ₂_sub_raw, _⟩, _⟩ :=
    ((hPatch.2.2.1 b a (Or.inl hdir_ba) ch_ba hba_len2 hba_nodup hba_step hba_mem).2
      hdir_ba σ₂ hσ₂_mem hσ₂_dir).1 k_rev hk_rev
  have hba_k0 : ch_ba[k_rev]'(Nat.lt_of_succ_lt hk_rev) = u_next := by
    have hrev_lt : k_rev < ch.reverse.length := by rw [List.length_reverse]; dsimp [k_rev]; omega
    calc ch_ba[k_rev]'(Nat.lt_of_succ_lt hk_rev)
        = ch.reverse[k_rev]'hrev_lt := by simp only [hba_rev]
      _ = ch[ch.length - 1 - k_rev]'(by omega) := List.getElem_reverse hrev_lt
      _ = u_next := by dsimp [u_next, k_rev]; congr 1; omega
  have hba_k1 : ch_ba[k_rev + 1]'hk_rev = u := by
    have hrev_lt : k_rev + 1 < ch.reverse.length := by
      rw [List.length_reverse]; dsimp [k_rev]; omega
    calc ch_ba[k_rev + 1]'hk_rev
        = ch.reverse[k_rev + 1]'hrev_lt := by simp only [hba_rev]
      _ = ch[ch.length - 1 - (k_rev + 1)]'(by omega) := List.getElem_reverse hrev_lt
      _ = ch[k₀]'hk₀_lt := by dsimp [k_rev]; congr 1; omega
      _ = u := hk₀_eq
  have hτ₂_sub : ({u, u_next} : Finset (Fin N₂)) ⊆ dTriFinset τ₂ := by
    rw [hba_k0, hba_k1] at hτ₂_sub_raw
    rwa [Finset.pair_comm] at hτ₂_sub_raw
  
  
  
  let f₁ : Finset (Fin K₁.n) := {vAnn σ₁.1, vAnn σ₁.2.1, vAnn σ₁.2.2}
  let f₂ : Finset (Fin K₁.n) := {vAnn σ₂.1, vAnn σ₂.2.1, vAnn σ₂.2.2}
  have hf₁_img : f₁ = (dTriFinset σ₁).image vAnn := by
    ext x; simp [f₁, dTriFinset]
  have hf₂_img : f₂ = (dTriFinset σ₂).image vAnn := by
    ext x; simp [f₂, dTriFinset]
  have hf₁_eq : f₁ = {va, vb, vAnn c₁_v} := by
    rw [hf₁_img, hσ₁_set]; simp [va, vb]
  have hf₂_eq : f₂ = {va, vb, vAnn c₂_v} := by
    rw [hf₂_img, hσ₂_set]; simp [va, vb]
  have hf₁_Fann : f₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
    (hFann_iff f₁).mpr ⟨σ₁, hσ₁_mem, rfl⟩
  have hf₂_Fann : f₂ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
    (hFann_iff f₂).mpr ⟨σ₂, hσ₂_mem, rfl⟩
  have hf₁_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf₁_Fann).1
  have hf₂_surf : f₂ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf₂_Fann).1
  have hf₁_subC : f₁ ⊆ C_ann := of_decide_eq_true (List.mem_filter.mp hf₁_Fann).2
  have hf₂_subC : f₂ ⊆ C_ann := of_decide_eq_true (List.mem_filter.mp hf₂_Fann).2
  have hd1_card : (dTriFinset σ₁).card = 3 := by
    have hd := hTri1_dist σ₁ hσ₁_mem
    dsimp [dTriFinset]
    rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.2.symm]),
        Finset.card_pair hd.2.1]
  have hd2_card : (dTriFinset σ₂).card = 3 := by
    have hd := hTri1_dist σ₂ hσ₂_mem
    dsimp [dTriFinset]
    rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.2.symm]),
        Finset.card_pair hd.2.1]
  have hf₁_card : f₁.card = 3 := by
    rw [hf₁_img, Finset.card_image_of_injective _ hvAnn_inj, hd1_card]
  have hf₂_card : f₂.card = 3 := by
    rw [hf₂_img, Finset.card_image_of_injective _ hvAnn_inj, hd2_card]
  have hf₁_ne_f₂ : f₁ ≠ f₂ := by
    intro hEq
    have hm : vAnn c₁_v ∈ f₂ := by rw [← hEq, hf₁_eq]; simp
    rw [hf₂_eq] at hm
    simp only [va, vb, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact hc₁_not (by simp [hvAnn_inj h1])
    · exact hc₁_not (by simp [hvAnn_inj h2])
    · exact hc₁_ne_c₂ (hvAnn_inj h3)
  have hTetInterLe3 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
    intro t₁ ht₁
    have hle4 : (zhTetFinset t₁ ∩ C_ann).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hCard4K₁ t₁ ht₁)
    by_contra hgt
    have heq4 : (zhTetFinset t₁ ∩ C_ann).card = 4 := by omega
    have hEq : zhTetFinset t₁ ∩ C_ann = zhTetFinset t₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard4K₁ t₁ ht₁, heq4])
    have hsubC : zhTetFinset t₁ ⊆ C_ann := by
      rw [← hEq]; exact Finset.inter_subset_right
    exact hNotSub t₁ ht₁ (hsubC.trans hCann_sub)
  have hFaceFiberCard2 : ∀ f : Finset (Fin K₁.n),
      f ∈ fc1SurfTris K₁ X₀_1 → f ⊆ C_ann → f.card = 3 →
      (K₁.tets.toFinset.filter (fun t₁ => zhTetFinset t₁ ∩ C_ann = f)).card = 2 := by
    intro f hf_surf hf_subC hf_card
    obtain ⟨_, ⟨t_neg, ht_neg, hf_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hf_pos, hgt_pos⟩⟩ :=
      hTwoSided f hf_surf
    have hsdiff_card : (zhTetFinset t_neg \ f).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hf_neg
      rw [hCard4K₁ t_neg ht_neg, hf_card] at this
      omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ f).card)
    have ht_ne : t_neg ≠ t_pos := by
      intro hEq
      subst hEq
      linarith [hlt_neg w₀ hw₀, hgt_pos w₀ hw₀]
    have hIff : ∀ t₁ ∈ K₁.tets, zhTetFinset t₁ ∩ C_ann = f ↔ f ⊆ zhTetFinset t₁ := by
      intro t₁ ht₁
      constructor
      · intro hEq; rw [← hEq]; exact Finset.inter_subset_left
      · intro hsub
        have hsubI : f ⊆ zhTetFinset t₁ ∩ C_ann := Finset.subset_inter hsub hf_subC
        exact (Finset.eq_of_subset_of_card_le hsubI
          ((hTetInterLe3 t₁ ht₁).trans_eq hf_card.symm)).symm
    let lf := K₁.tets.filter (fun t₁ => decide (f ⊆ zhTetFinset t₁))
    have hlf_nodup : lf.Nodup := hNodupK₁.filter _
    have hlf_set : K₁.tets.toFinset.filter (fun t₁ => zhTetFinset t₁ ∩ C_ann = f) = lf.toFinset := by
      ext t₁
      simp only [lf, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨ht₁, hEq⟩ => ⟨ht₁, (hIff t₁ ht₁).mp hEq⟩,
             fun ⟨ht₁, hsub⟩ => ⟨ht₁, (hIff t₁ ht₁).mpr hsub⟩⟩
    have hpair_sub : ({t_neg, t_pos} : Finset _) ⊆ lf.toFinset := by
      intro t₁ ht₁
      simp only [lf, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rcases Finset.mem_insert.mp ht₁ with rfl | ht₁'
      · exact ⟨ht_neg, hf_neg⟩
      · rw [Finset.mem_singleton.mp ht₁']; exact ⟨ht_pos, hf_pos⟩
    have hge2 : 2 ≤ lf.length := by
      rw [← List.toFinset_card_of_nodup hlf_nodup]
      exact (Finset.card_pair ht_ne).symm.trans_le (Finset.card_le_card hpair_sub)
    have hmult := hFaceMultK₁ f hf_card ⟨t_neg, ht_neg, hf_neg⟩
    change lf.length = 1 ∨ lf.length = 2 at hmult
    have hlen2 : lf.length = 2 := by omega
    rw [hlf_set, List.toFinset_card_of_nodup hlf_nodup, hlen2]
  let T_c2 := T_ab.toFinset.filter (fun t₁ => zhTetFinset t₁ ∩ C_ann = {va, vb})
  let T_f₁ := K₁.tets.toFinset.filter (fun t₁ => zhTetFinset t₁ ∩ C_ann = f₁)
  let T_f₂ := K₁.tets.toFinset.filter (fun t₁ => zhTetFinset t₁ ∩ C_ann = f₂)
  have hTf₁_card : T_f₁.card = 2 := hFaceFiberCard2 f₁ hf₁_surf hf₁_subC hf₁_card
  have hTf₂_card : T_f₂.card = 2 := hFaceFiberCard2 f₂ hf₂_surf hf₂_subC hf₂_card
  have hTab_nodup : T_ab.Nodup := hNodupK₁.filter _
  have hTab_card : T_ab.toFinset.card = m_E := List.toFinset_card_of_nodup hTab_nodup
  have hTab_cases : ∀ t₁ ∈ T_ab.toFinset,
      zhTetFinset t₁ ∩ C_ann = {va, vb} ∨
      zhTetFinset t₁ ∩ C_ann = f₁ ∨
      zhTetFinset t₁ ∩ C_ann = f₂ := by
    intro t₁ ht₁
    have ht₁_mem : t₁ ∈ K₁.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
    have hab_sub : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).2
    let I := zhTetFinset t₁ ∩ C_ann
    have hab_I : ({va, vb} : Finset (Fin K₁.n)) ⊆ I := by
      refine Finset.subset_inter hab_sub ?_
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact hva_mem
      · rw [Finset.mem_singleton.mp hxb]; exact hvb_mem
    have hpair_card : ({va, vb} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hvab_ne
    have hge2 : 2 ≤ I.card := hpair_card ▸ Finset.card_le_card hab_I
    have hle3 : I.card ≤ 3 := hTetInterLe3 t₁ ht₁_mem
    have hcard_or : I.card = 2 ∨ I.card = 3 := by omega
    rcases hcard_or with hc2 | hc3
    · left
      exact (Finset.eq_of_subset_of_card_le hab_I (by rw [hc2, hpair_card])).symm
    · right
      have hI_pow : I ∈ X₀_1.powersetCard 3 :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right.trans hCann_sub, hc3⟩
      have hI_surf : I ∈ fc1SurfTris K₁ X₀_1 := by
        simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
        exact ⟨hI_pow, t₁, ht₁_mem, Finset.inter_subset_left⟩
      have hI_Fann : I ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
        List.mem_filter.mpr ⟨hI_surf, decide_eq_true Finset.inter_subset_right⟩
      obtain ⟨σ, hσ_mem, hI_eq⟩ := (hFann_iff I).mp hI_Fann
      have hI_img : I = (dTriFinset σ).image vAnn := by
        rw [hI_eq]; ext x; simp [dTriFinset]
      have hab_σ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ := by
        intro x hx
        have hvx : vAnn x ∈ I := by
          apply hab_I
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · exact Finset.mem_insert_self va {vb}
          · rw [Finset.mem_singleton.mp hxb]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)
        rw [hI_img] at hvx
        rcases Finset.mem_image.mp hvx with ⟨y, hy, hyx⟩
        rwa [← hvAnn_inj hyx]
      rcases hσ_only σ hσ_mem hab_σ with rfl | rfl
      · exact Or.inl hI_eq
      · exact Or.inr hI_eq
  have hPair_ne_f1 : ({va, vb} : Finset (Fin K₁.n)) ≠ f₁ := by
    intro hEq
    have := congrArg Finset.card hEq
    rw [Finset.card_pair hvab_ne, hf₁_card] at this
    omega
  have hPair_ne_f2 : ({va, vb} : Finset (Fin K₁.n)) ≠ f₂ := by
    intro hEq
    have := congrArg Finset.card hEq
    rw [Finset.card_pair hvab_ne, hf₂_card] at this
    omega
  have hDisj_f1_f2 : Disjoint T_f₁ T_f₂ := by
    rw [Finset.disjoint_left]
    intro t₁ h1 h2
    exact hf₁_ne_f₂ ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hDisj_c2_f12 : Disjoint T_c2 (T_f₁ ∪ T_f₂) := by
    rw [Finset.disjoint_left]
    intro t₁ hc h12
    have hEq_c := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hPair_ne_f1 (hEq_c.symm.trans (Finset.mem_filter.mp h1).2)
    · exact hPair_ne_f2 (hEq_c.symm.trans (Finset.mem_filter.mp h2).2)
  have hTab_part : T_ab.toFinset = T_c2 ∪ (T_f₁ ∪ T_f₂) := by
    ext t₁
    simp only [T_c2, T_f₁, T_f₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht₁
      have ht_all : t₁ ∈ K₁.tets.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
      rcases hTab_cases t₁ ht₁ with h0 | h1 | h2
      · exact Or.inl ⟨ht₁, h0⟩
      · exact Or.inr (Or.inl ⟨ht_all, h1⟩)
      · exact Or.inr (Or.inr ⟨ht_all, h2⟩)
    · rintro (⟨ht₁, _⟩ | ⟨ht_all, h1⟩ | ⟨ht_all, h2⟩)
      · exact ht₁
      · simp only [T_ab, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        refine ⟨List.mem_toFinset.mp ht_all, ?_⟩
        intro x hx
        have hx_f1 : x ∈ f₁ := by
          rw [hf₁_eq]
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · simp
          · rw [Finset.mem_singleton.mp hxb]; simp
        rw [← h1] at hx_f1
        exact (Finset.mem_inter.mp hx_f1).1
      · simp only [T_ab, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        refine ⟨List.mem_toFinset.mp ht_all, ?_⟩
        intro x hx
        have hx_f2 : x ∈ f₂ := by
          rw [hf₂_eq]
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · simp
          · rw [Finset.mem_singleton.mp hxb]; simp
        rw [← h2] at hx_f2
        exact (Finset.mem_inter.mp hx_f2).1
  have hmE_eq : m_E = T_c2.card + 4 := by
    have hc := congrArg Finset.card hTab_part
    rw [hTab_card, Finset.card_union_of_disjoint hDisj_c2_f12,
        Finset.card_union_of_disjoint hDisj_f1_f2, hTf₁_card, hTf₂_card] at hc
    omega
  have hm4 : 4 ≤ m_E := by omega
  have hTc2_card : T_c2.card = m_E - 4 := by omega
  
  let lkK₁_va := (K₁.tets.filter (fun t₁ => decide (va ∈ zhTetFinset t₁))).map
    (fun t₁ => zhTetFinset t₁ \ {va})
  let lkK₁_ab := T_ab.map (fun t₁ => zhTetFinset t₁ \ {va, vb})
  let VK₁_ab := Finset.univ.filter (fun z : Fin K₁.n => ∃ s ∈ lkK₁_ab, z ∈ s)
  have hLk_eq : (lkK₁_va.filter (fun g => decide (vb ∈ g))).map (fun g => g \ {vb}) = lkK₁_ab := by
    dsimp only [lkK₁_va, lkK₁_ab, T_ab]
    rw [List.filter_map, List.map_map, List.filter_filter]
    dsimp only [Function.comp_def]
    have hfilt_eq : K₁.tets.filter (fun t₁ =>
        (decide (vb ∈ zhTetFinset t₁ \ {va}) && decide (va ∈ zhTetFinset t₁))) =
      K₁.tets.filter (fun t₁ => decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁)) := by
      refine List.filter_congr ?_
      intro t₁ _
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_iff, Finset.mem_sdiff, Finset.mem_singleton,
        hvab_ne.symm, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hvb_in, hva_in⟩ x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact hva_in
        · rwa [Finset.mem_singleton.mp hxb]
      · intro hsub
        exact ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)),
               hsub (Finset.mem_insert_self va {vb})⟩
    rw [hfilt_eq]
    refine List.map_congr_left ?_
    intro t₁ _
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hvb_in_lkva : vb ∈ surf2Verts K₁.n lkK₁_va := by
    have hpos : 0 < T_ab.length := by change 0 < m_E; omega
    let t₀_ab := T_ab[0]'hpos
    have ht₀_mem : t₀_ab ∈ T_ab := List.getElem_mem hpos
    have ht₀_K1 : t₀_ab ∈ K₁.tets := (List.mem_filter.mp ht₀_mem).1
    have hsub₀ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₀_ab :=
      of_decide_eq_true (List.mem_filter.mp ht₀_mem).2
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨zhTetFinset t₀_ab \ {va}, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨t₀_ab, List.mem_filter.mpr
        ⟨ht₀_K1, decide_eq_true (hsub₀ (Finset.mem_insert_self va {vb}))⟩, rfl⟩
    · exact Finset.mem_sdiff.mpr
        ⟨hsub₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)),
         fun hm => hvab_ne.symm (Finset.mem_singleton.mp hm)⟩
  have h2Reg : ∀ z ∈ VK₁_ab, (lkK₁_ab.filter (fun s => decide (z ∈ s))).length = 2 := by
    have hLk_raw := hLk_eq
    dsimp only [lkK₁_va] at hLk_raw
    by_cases hva_bdry : ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ va ∈ f_b
    · obtain ⟨hDisk, hBdryIff, _⟩ := (hVertLkK₁ va).2 hva_bdry
      have hvb_not_bdry : ¬ ∃ e ∈ surf2BdryEdges K₁.n lkK₁_va, vb ∈ e := by
        rintro ⟨e, he_bdry, hvb_e⟩
        obtain ⟨_, _, hfb⟩ := (hBdryIff e).mp he_bdry
        apply hno_bdry (insert va e) hfb
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact Finset.mem_insert_self va e
        · rw [Finset.mem_singleton.mp hxb]
          exact Finset.mem_insert_of_mem hvb_e
      have hreg_raw := (hDisk.2.2.2.2.1 vb hvb_in_lkva).2.2 hvb_not_bdry
      rw [hLk_raw] at hreg_raw
      exact hreg_raw
    · have hva_int : ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → va ∉ f_b :=
        fun f_b hfb hva_in => hva_bdry ⟨f_b, hfb, hva_in⟩
      obtain ⟨hClosed, _, _⟩ := (hVertLkK₁ va).1 hva_int
      have hreg_raw := (hClosed.2.2.2.2 vb hvb_in_lkva).2
      rw [hLk_raw] at hreg_raw
      exact hreg_raw
  have hLkAb_nodup : lkK₁_ab.Nodup := by
    refine List.Nodup.map_on ?_ hTab_nodup
    intro t₁ ht₁ t₂ ht₂ hEq_s
    have ht₁_K1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁).1
    have ht₂_K1 : t₂ ∈ K₁.tets := (List.mem_filter.mp ht₂).1
    have hsub₁ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ :=
      of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hsub₂ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₂ :=
      of_decide_eq_true (List.mem_filter.mp ht₂).2
    have hTetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
      rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, hEq_s]
    exact (List.nodup_map_iff_inj_on hNodupK₁).mp hNodupMapK₁ t₁ ht₁_K1 t₂ ht₂_K1 hTetEq
  have hVK₁_card : VK₁_ab.card = m_E := by
    have hLkSet_card : lkK₁_ab.toFinset.card = m_E := by
      rw [List.toFinset_card_of_nodup hLkAb_nodup]
      exact List.length_map _
    have hRow : ∀ s ∈ lkK₁_ab.toFinset,
        (∑ z ∈ VK₁_ab, if z ∈ s then (1 : ℕ) else 0) = 2 := by
      intro s hs
      rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t₁, ht₁, rfl⟩
      have ht₁_K1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁).1
      have hsub₁ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ :=
        of_decide_eq_true (List.mem_filter.mp ht₁).2
      have hs_card : (zhTetFinset t₁ \ {va, vb}).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hsub₁
        rw [hCard4K₁ t₁ ht₁_K1, Finset.card_pair hvab_ne] at this
        omega
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt_s : VK₁_ab.filter (fun z => z ∈ zhTetFinset t₁ \ {va, vb}) =
          zhTetFinset t₁ \ {va, vb} := by
        ext z
        simp only [VK₁_ab, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hz => ⟨⟨zhTetFinset t₁ \ {va, vb},
          List.mem_toFinset.mp hs, hz⟩, hz⟩⟩
      rw [hfilt_s, hs_card]
    have hCol : ∀ z ∈ VK₁_ab,
        (∑ s ∈ lkK₁_ab.toFinset, if z ∈ s then (1 : ℕ) else 0) = 2 := by
      intro z hz
      rw [Finset.sum_boole, Nat.cast_id]
      let fz := lkK₁_ab.filter (fun s => decide (z ∈ s))
      have hfz_nodup : fz.Nodup := hLkAb_nodup.filter _
      have hfz_set : lkK₁_ab.toFinset.filter (fun s => z ∈ s) = fz.toFinset := by
        ext s
        simp only [fz, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [hfz_set, List.toFinset_card_of_nodup hfz_nodup]
      exact h2Reg z hz
    have hSum1 : (∑ s ∈ lkK₁_ab.toFinset, ∑ z ∈ VK₁_ab, if z ∈ s then (1 : ℕ) else 0) =
        m_E * 2 := by
      rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul, hLkSet_card]
    have hSum2 : (∑ z ∈ VK₁_ab, ∑ s ∈ lkK₁_ab.toFinset, if z ∈ s then (1 : ℕ) else 0) =
        VK₁_ab.card * 2 := by
      rw [Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_comm] at hSum1
    omega
  have hVK₁_inter : VK₁_ab ∩ C_ann = {vAnn c₁_v, vAnn c₂_v} := by
    ext z
    simp only [VK₁_ab, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨s, hs, hz_s⟩, hz_C⟩
      rcases List.mem_map.mp hs with ⟨t₁, ht₁, rfl⟩
      have hz_tet : z ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hz_s).1
      have hz_not_ab : z ∉ ({va, vb} : Finset (Fin K₁.n)) := (Finset.mem_sdiff.mp hz_s).2
      have hz_I : z ∈ zhTetFinset t₁ ∩ C_ann := Finset.mem_inter.mpr ⟨hz_tet, hz_C⟩
      rcases hTab_cases t₁ (List.mem_toFinset.mpr ht₁) with h0 | h1 | h2
      · rw [h0] at hz_I; exact absurd hz_I hz_not_ab
      · rw [h1, hf₁_eq] at hz_I
        rcases Finset.mem_insert.mp hz_I with rfl | hz'
        · exact absurd (Finset.mem_insert_self va {vb}) hz_not_ab
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)) hz_not_ab
          · exact Or.inl (Finset.mem_singleton.mp hz'')
      · rw [h2, hf₂_eq] at hz_I
        rcases Finset.mem_insert.mp hz_I with rfl | hz'
        · exact absurd (Finset.mem_insert_self va {vb}) hz_not_ab
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self vb)) hz_not_ab
          · exact Or.inr (Finset.mem_singleton.mp hz'')
    · rintro (rfl | rfl)
      · obtain ⟨t₁, ht₁_f1⟩ := Finset.card_pos.mp (by rw [hTf₁_card]; omega)
        have ht₁_Tab : t₁ ∈ T_ab.toFinset := by
          rw [hTab_part]; exact Finset.mem_union_right _ (Finset.mem_union_left _ ht₁_f1)
        have hI1 : zhTetFinset t₁ ∩ C_ann = f₁ := (Finset.mem_filter.mp ht₁_f1).2
        have hc1_in_f1 : vAnn c₁_v ∈ f₁ := by rw [hf₁_eq]; simp
        rw [← hI1] at hc1_in_f1
        have hc1_not_ab : vAnn c₁_v ∉ ({va, vb} : Finset (Fin K₁.n)) := by
          intro hm
          apply hc₁_not
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact Finset.mem_insert.mpr (Or.inl (hvAnn_inj h1))
          · rw [Finset.mem_singleton] at h2
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hvAnn_inj h2))
        exact ⟨⟨zhTetFinset t₁ \ {va, vb}, List.mem_map.mpr ⟨t₁, List.mem_toFinset.mp ht₁_Tab, rfl⟩,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hc1_in_f1).1, hc1_not_ab⟩⟩,
          hvAnn_mem c₁_v⟩
      · obtain ⟨t₁, ht₁_f2⟩ := Finset.card_pos.mp (by rw [hTf₂_card]; omega)
        have ht₁_Tab : t₁ ∈ T_ab.toFinset := by
          rw [hTab_part]; exact Finset.mem_union_right _ (Finset.mem_union_right _ ht₁_f2)
        have hI2 : zhTetFinset t₁ ∩ C_ann = f₂ := (Finset.mem_filter.mp ht₁_f2).2
        have hc2_in_f2 : vAnn c₂_v ∈ f₂ := by rw [hf₂_eq]; simp
        rw [← hI2] at hc2_in_f2
        have hc2_not_ab : vAnn c₂_v ∉ ({va, vb} : Finset (Fin K₁.n)) := by
          intro hm
          apply hc₂_not
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact Finset.mem_insert.mpr (Or.inl (hvAnn_inj h1))
          · rw [Finset.mem_singleton] at h2
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hvAnn_inj h2))
        exact ⟨⟨zhTetFinset t₁ \ {va, vb}, List.mem_map.mpr ⟨t₁, List.mem_toFinset.mp ht₁_Tab, rfl⟩,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hc2_in_f2).1, hc2_not_ab⟩⟩,
          hvAnn_mem c₂_v⟩
  let W_out : Finset (Fin K₁.n) := (T_ab.toFinset.biUnion zhTetFinset) \ C_ann
  have hW_out_eq : W_out = VK₁_ab \ C_ann := by
    ext w
    simp only [W_out, VK₁_ab, lkK₁_ab, Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
    constructor
    · rintro ⟨⟨t₁, ht₁, hw_tet⟩, hw_notC⟩
      have hw_not_ab : w ∉ ({va, vb} : Finset (Fin K₁.n)) := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hwb
        · exact hw_notC hva_mem
        · rw [Finset.mem_singleton.mp hwb] at hw_notC; exact hw_notC hvb_mem
      exact ⟨⟨zhTetFinset t₁ \ {va, vb}, ⟨t₁, ht₁, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hw_tet, hw_not_ab⟩⟩, hw_notC⟩
    · rintro ⟨⟨s, ⟨t₁, ht₁, rfl⟩, hw_s⟩, hw_notC⟩
      exact ⟨⟨t₁, ht₁, (Finset.mem_sdiff.mp hw_s).1⟩, hw_notC⟩
  have hW_out_card : W_out.card = m_E - 2 := by
    rw [hW_out_eq]
    have hpart := Finset.card_sdiff_add_card_inter VK₁_ab C_ann
    have hc_ne : vAnn c₁_v ≠ vAnn c₂_v := fun h => hc₁_ne_c₂ (hvAnn_inj h)
    rw [hVK₁_card, hVK₁_inter, Finset.card_pair hc_ne] at hpart
    omega
  
  
  
  have hK'_nodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hBase.2.1
  have hParentUnique : ∀ {t₁ t₁' : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t₁ ∈ K₁.tets → t₁' ∈ K₁.tets → t' ∈ emit t₁ → t' ∈ emit t₁' → t₁' = t₁ := by
    intro t₁ t₁' t' ht₁ ht₁' hm₁ hm₁'
    have hpw := (List.nodup_flatMap.mp hK'_nodup).2
    rcases List.mem_iff_getElem.mp ht₁ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp ht₁' with ⟨j, hj, rfl⟩
    by_contra hne
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt) hm₁ hm₁'
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt) hm₁' hm₁
  have hEmitCarr : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t₁ ∈ K₁.tets → t' ∈ emit t₁ →
      zhTetFinset t' \ C'₂ =
        (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ∧
      π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
    intro t₁ t' ht₁ ht'_emit
    have ht'_K' : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
    obtain ⟨t₁', ht₁', ht'_emit', _, hOut_eq, hPi_sub⟩ := hCarr.2.2.2 t' ht'_K'
    have hEq := hParentUnique ht₁ ht₁' ht'_emit ht'_emit'
    subst hEq
    exact ⟨hOut_eq, hPi_sub⟩
  have hPi_v_eval : ∀ i : Fin C_ann.card,
      (π (Pi.single v 1)) (vAnn i) = ι_surf (Pi.single u 1) i := by
    intro i
    change (Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf)
      (Pi.single (Fin.natAdd (fc1tpzNOut C_ann) u) (1 : ℝ))) (vAnn i) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec]
    rw [Fin.addCases_right]
    dsimp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, smul_eq_mul, vAnn, Pi.single_eq_same, mul_one]
    · intro j _ hji
      have hvne : vAnn i ≠ (C_ann.equivFin.symm j).1 := fun h => hji (hvAnn_inj h).symm
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hvne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hOffStarVanish : ∀ t₁ ∈ K₁.tets,
      ¬ (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      (emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t')) = [] := by
    intro t₁ ht₁ hnot_sub
    apply List.filter_eq_nil_iff.mpr
    intro t' ht'_emit
    simp only [decide_eq_true_eq]
    intro hv_in
    obtain ⟨_, hPi_sub⟩ := hEmitCarr ht₁ ht'_emit
    have hv_carr : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
      refine ⟨fun i => by by_cases h : i = v <;> simp [h], by simp, ?_⟩
      intro i hi
      have hiv : i ≠ v := fun h => hi (h ▸ hv_in)
      exact Pi.single_eq_of_ne (M := fun _ : Fin K'.n => ℝ) hiv (1 : ℝ)
    have hπ_carr : π (Pi.single v 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      hPi_sub ⟨Pi.single v 1, hv_carr, rfl⟩
    apply hnot_sub
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · by_contra hva_not
      have hz := hπ_carr.2.2 va hva_not
      rw [hPi_v_eval a] at hz
      linarith
    · rw [Finset.mem_singleton.mp hxb]
      by_contra hvb_not
      have hz := hπ_carr.2.2 vb hvb_not
      rw [hPi_v_eval b] at hz
      linarith
  
  let inC_of := fun t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n =>
    letI := Classical.propDecidable
    (List.finRange C_ann.card).filter (fun i =>
      decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))
  let outC_of := fun t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n =>
    letI := Classical.propDecidable
    (List.finRange K₁.n).filterMap (fun w : Fin K₁.n =>
      if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then
        some (⟨w, hw.2⟩ : {w : Fin K₁.n // w ∉ C_ann})
      else none)
  have houtC_props : ∀ t₁ ∈ K₁.tets,
      (outC_of t₁).Nodup ∧
      (outC_of t₁).length = (zhTetFinset t₁ \ C_ann).card ∧
      ∀ (w : Fin K₁.n) (hw : w ∉ C_ann), w ∈ zhTetFinset t₁ → ⟨w, hw⟩ ∈ outC_of t₁ := by
    intro t₁ _
    have hnodup : (outC_of t₁).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
      intro w₁ w₂ x hx₁ hx₂
      split_ifs at hx₁ with h1
      · split_ifs at hx₂ with h2
        · have hv1 : w₁ = x.1 := congrArg Subtype.val (Option.some.inj hx₁)
          have hv2 : w₂ = x.1 := congrArg Subtype.val (Option.some.inj hx₂)
          exact hv1.trans hv2.symm
        · cases hx₂
      · cases hx₁
    have hmem_iff : ∀ (w : Fin K₁.n) (hw : w ∉ C_ann),
        (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC_of t₁ ↔ w ∈ zhTetFinset t₁ := by
      intro w hw
      dsimp only [outC_of]
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w', _, hw'_eq⟩
        split_ifs at hw'_eq with hw'
        have heq : w' = w := congrArg Subtype.val (Option.some.inj hw'_eq)
        exact heq ▸ hw'.1
      · intro hw_in
        refine ⟨w, List.mem_finRange w, ?_⟩
        split_ifs with h
        · rfl
        · exact absurd ⟨hw_in, hw⟩ h
    let outVal := (outC_of t₁).map Subtype.val
    have houtVal_nodup : outVal.Nodup := hnodup.map Subtype.val_injective
    have houtVal_set : outVal.toFinset = zhTetFinset t₁ \ C_ann := by
      ext w
      simp only [outVal, List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨w', hw'⟩, hm, rfl⟩
        exact ⟨(hmem_iff w' hw').mp hm, hw'⟩
      · rintro ⟨hw_in, hw_notC⟩
        exact ⟨⟨w, hw_notC⟩, (hmem_iff w hw_notC).mpr hw_in, rfl⟩
    have hlen : (outC_of t₁).length = (zhTetFinset t₁ \ C_ann).card := by
      calc (outC_of t₁).length
          = outVal.length := (List.length_map _).symm
        _ = outVal.toFinset.card := (List.toFinset_card_of_nodup houtVal_nodup).symm
        _ = (zhTetFinset t₁ \ C_ann).card := congrArg Finset.card houtVal_set
    exact ⟨hnodup, hlen, fun w hw hw_in => (hmem_iff w hw).mpr hw_in⟩
  
  have hArm_c2 : ∀ t₁ ∈ T_c2,
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 2 ∧
      ∀ (w : Fin K₁.n) (hw : w ∉ C_ann), w ∈ zhTetFinset t₁ →
        ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ vMap u_next ∈ g := by
    intro t₁ ht₁_c2
    have ht₁_Tab : t₁ ∈ T_ab.toFinset := (Finset.mem_filter.mp ht₁_c2).1
    have ht₁_K1 : t₁ ∈ K₁.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tab)).1
    have hI_eq : zhTetFinset t₁ ∩ C_ann = {va, vb} := (Finset.mem_filter.mp ht₁_c2).2
    have hinC_pw : List.Pairwise (· < ·) (inC_of t₁) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange C_ann.card)
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC_of t₁ ↔ i = a ∨ i = b := by
      intro i
      dsimp only [inC_of]
      simp only [List.mem_filter, List.mem_finRange, true_and,
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      have hiff : vAnn i ∈ zhTetFinset t₁ ↔ vAnn i ∈ zhTetFinset t₁ ∩ C_ann :=
        ⟨fun h => Finset.mem_inter.mpr ⟨h, hvAnn_mem i⟩, fun h => (Finset.mem_inter.mp h).1⟩
      change vAnn i ∈ zhTetFinset t₁ ↔ i = a ∨ i = b
      rw [hiff, hI_eq]
      simp only [va, vb, Finset.mem_insert, Finset.mem_singleton, hvAnn_inj.eq_iff]
    have hinC_eq : inC_of t₁ = [a, b] := by
      rcases hL : inC_of t₁ with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
      · exfalso; have := (hinC_mem a).mpr (Or.inl rfl); rw [hL] at this; simp at this
      · exfalso
        have ha : a = x := by simpa [hL] using (hinC_mem a).mpr (Or.inl rfl)
        have hb : b = x := by simpa [hL] using (hinC_mem b).mpr (Or.inr rfl)
        exact hab.ne (ha.trans hb.symm)
      · rw [hL] at hinC_pw
        have hxy : x < y := (List.pairwise_cons.mp hinC_pw).1 y (List.mem_singleton.mpr rfl)
        have hx_ab : x = a ∨ x = b := (hinC_mem x).mp (by rw [hL]; simp)
        have hy_ab : y = a ∨ y = b := (hinC_mem y).mp (by rw [hL]; simp)
        rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl
        · exact absurd rfl hxy.ne
        · rfl
        · exact absurd (hab.trans hxy) (lt_irrefl _)
        · exact absurd rfl hxy.ne
      · exfalso
        rw [hL] at hinC_pw
        have hxy : x < y := (List.pairwise_cons.mp hinC_pw).1 y (by simp)
        have hyz : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hinC_pw).2).1 z (by simp)
        have hx_ab : x = a ∨ x = b := (hinC_mem x).mp (by rw [hL]; simp)
        have hy_ab : y = a ∨ y = b := (hinC_mem y).mp (by rw [hL]; simp)
        have hz_ab : z = a ∨ z = b := (hinC_mem z).mp (by rw [hL]; simp)
        rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl <;> rcases hz_ab with rfl | rfl <;>
          omega
    obtain ⟨_, hout_len, hout_mem⟩ := houtC_props t₁ ht₁_K1
    have hout_len2 : (outC_of t₁).length = 2 := by
      have hp := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
      rw [hCard4K₁ t₁ ht₁_K1, hI_eq, Finset.card_pair hvab_ne] at hp
      omega
    obtain ⟨x_a, x_b, houtC_eq⟩ : ∃ x_a x_b, outC_of t₁ = [x_a, x_b] := by
      rcases hL : outC_of t₁ with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
        (rw [hL] at hout_len2; try simp at hout_len2)
      exact ⟨x_a, x_b, rfl⟩
    let w₀ := if zhTetHasOrientedFace t₁ x_b.1 va vb then x_a else x_b
    let w₁ := if zhTetHasOrientedFace t₁ x_b.1 va vb then x_b else x_a
    have hemit_eq : emit t₁ = (List.finRange (ch.length - 1)).map (fun k =>
        (emb_out w₀, emb_out w₁,
         vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
         vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) := by
      have hinC_raw := hinC_eq
      have houtC_raw := houtC_eq
      dsimp only [inC_of] at hinC_raw
      dsimp only [outC_of] at houtC_raw
      dsimp only [emit]
      unfold cut2epzEmitTet
      dsimp only
      rw [hinC_raw, houtC_raw]
      dsimp only [w₀, w₁, va, vb, vAnn, vMap, emb_out, ch]
      by_cases hOri : zhTetHasOrientedFace t₁ x_b.1 (C_ann.equivFin.symm a).1
          (C_ann.equivFin.symm b).1 = true <;>
        (simp only [hOri, Bool.false_eq_true, ↓reduceIte]; rfl)
    constructor
    · rw [hemit_eq, List.filter_map, List.length_map]
      have hcongr : (List.finRange (ch.length - 1)).filter
          ((fun t' => decide (v ∈ zhTetFinset t')) ∘ fun k : Fin (ch.length - 1) =>
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) =
          (List.finRange (ch.length - 1)).filter (fun k : Fin (ch.length - 1) =>
            decide (u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ∨
                    u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) := by
        refine List.filter_congr ?_
        intro k _
        simp only [Function.comp_apply, decide_eq_decide, zhTetFinset,
          Finset.mem_insert, Finset.mem_singleton]
        change (vMap u = emb_out w₀ ∨ vMap u = emb_out w₁ ∨
            vMap u = vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))) ∨
            vMap u = vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) ↔ _
        simp only [(hemb_ne_vMap w₀ u).symm, (hemb_ne_vMap w₁ u).symm, false_or, hvMap_inj.eq_iff]
      rw [hcongr]
      exact hChFilt2
    · intro w hw hw_tet
      let k_seg : Fin (ch.length - 1) := ⟨k₀, Nat.lt_sub_of_add_lt hk₀⟩
      let t'_seg := (emb_out w₀, emb_out w₁,
        vMap (ch[k_seg.val]'(Nat.lt_of_lt_of_le k_seg.isLt (Nat.sub_le _ _))),
        vMap (ch[k_seg.val + 1]'(Nat.add_lt_of_lt_sub k_seg.isLt)))
      have ht'_emit : t'_seg ∈ emit t₁ := by
        rw [hemit_eq]
        exact List.mem_map.mpr ⟨k_seg, List.mem_finRange k_seg, rfl⟩
      have ht'_K' : t'_seg ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁_K1, ht'_emit⟩
      have hu0_eq : ch[k_seg.val]'(Nat.lt_of_lt_of_le k_seg.isLt (Nat.sub_le _ _)) = u :=
        hk₀_eq
      have hu1_eq : ch[k_seg.val + 1]'(Nat.add_lt_of_lt_sub k_seg.isLt) = u_next := rfl
      have hv_in : v ∈ zhTetFinset t'_seg := by
        simp only [t'_seg, zhTetFinset, hu0_eq, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr (Or.inl rfl))
      refine ⟨zhTetFinset t'_seg \ {v}, List.mem_map.mpr ⟨t'_seg,
        List.mem_filter.mpr ⟨ht'_K', decide_eq_true hv_in⟩, rfl⟩, ?_, ?_⟩
      · have hw_out : (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = x_a ∨
            (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = x_b := by
          have hm := hout_mem w hw hw_tet
          rw [houtC_eq] at hm
          simpa using hm
        have hw_w01 : (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = w₀ ∨
            (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = w₁ := by
          dsimp only [w₀, w₁]
          split_ifs <;> tauto
        refine Finset.mem_sdiff.mpr
          ⟨?_, fun hm => hemb_ne_vMap ⟨w, hw⟩ u (Finset.mem_singleton.mp hm)⟩
        rcases hw_w01 with h0 | h1
        · rw [h0]; exact Finset.mem_insert_self _ _
        · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine Finset.mem_sdiff.mpr
          ⟨?_, fun hm => hunext_ne (hvMap_inj (Finset.mem_singleton.mp hm))⟩
        dsimp only [t'_seg, zhTetFinset]
        rw [hu1_eq]
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  
  have hArm_c3 : ∀ (σ : CombTri C_ann.card) (τ_w : CombTri N₂),
      σ ∈ tris_ann → (dTriFinset σ).card = 3 →
      τ_w ∈ cut2epPatchTris σ tris₂ ι_surf →
      ({u, u_next} : Finset (Fin N₂)) ⊆ dTriFinset τ_w →
      ∀ t₁ ∈ K₁.tets, zhTetFinset t₁ ∩ C_ann = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} →
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length =
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length ∧
      ∀ (w : Fin K₁.n) (hw : w ∉ C_ann), w ∈ zhTetFinset t₁ →
        ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ vMap u_next ∈ g := by
    intro σ τ_w hσ_mem hσ_card hτw_mem hτw_sub t₁ ht₁_K1 hI_eq
    have hinC_nodup : (inC_of t₁).Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_set : (inC_of t₁).toFinset = dTriFinset σ := by
      ext i
      dsimp only [inC_of]
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      have hiff : vAnn i ∈ zhTetFinset t₁ ↔ vAnn i ∈ zhTetFinset t₁ ∩ C_ann :=
        ⟨fun h => Finset.mem_inter.mpr ⟨h, hvAnn_mem i⟩, fun h => (Finset.mem_inter.mp h).1⟩
      change vAnn i ∈ zhTetFinset t₁ ↔ i ∈ dTriFinset σ
      rw [hiff, hI_eq]
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, hvAnn_inj.eq_iff]
    have hinC_len3 : (inC_of t₁).length = 3 := by
      rw [← List.toFinset_card_of_nodup hinC_nodup, hinC_set, hσ_card]
    obtain ⟨i₀, i₁, i₂, hinC_eq⟩ : ∃ i₀ i₁ i₂, inC_of t₁ = [i₀, i₁, i₂] := by
      rcases hL : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;>
        (rw [hL] at hinC_len3; try simp at hinC_len3)
      exact ⟨i₀, i₁, i₂, rfl⟩
    have hi012_set : ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) = dTriFinset σ := by
      rw [← hinC_set, hinC_eq]; simp
    obtain ⟨_, hout_len, hout_mem⟩ := houtC_props t₁ ht₁_K1
    have hout_len1 : (outC_of t₁).length = 1 := by
      have hp := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
      have hf_card : ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)).card = 3 := by
        have himg : ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) =
            (dTriFinset σ).image vAnn := by ext x; simp [dTriFinset]
        rw [himg, Finset.card_image_of_injective _ hvAnn_inj, hσ_card]
      rw [hCard4K₁ t₁ ht₁_K1, hI_eq, hf_card] at hp
      omega
    obtain ⟨w_out, houtC_eq⟩ : ∃ w_out, outC_of t₁ = [w_out] := by
      rcases hL : outC_of t₁ with _ | ⟨w_out, _ | _⟩ <;>
        (rw [hL] at hout_len1; try simp at hout_len1)
      exact ⟨w_out, rfl⟩
    let p_find : CombTri C_ann.card → Bool :=
      letI := Classical.propDecidable
      fun σ' => decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
    have hp_iff : ∀ σ', p_find σ' = true ↔ dTriFinset σ' = {i₀, i₁, i₂} := by
      intro σ'
      dsimp only [p_find]
      rw [hdecC]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hfind_σ : tris_ann.find? p_find = some σ := by
      have his : (tris_ann.find? p_find).isSome = true :=
        List.find?_isSome.mpr ⟨σ, hσ_mem, (hp_iff σ).mpr hi012_set.symm⟩
      rcases Option.isSome_iff_exists.mp his with ⟨σ_f, hσf_eq⟩
      have hσf_mem : σ_f ∈ tris_ann := List.mem_of_find?_eq_some hσf_eq
      have hσf_set : dTriFinset σ_f = {i₀, i₁, i₂} := (hp_iff σ_f).mp (List.find?_some hσf_eq)
      have heq_f : σ_f = σ :=
        (List.nodup_map_iff_inj_on hTris1_nodup).mp hF1_nodup
          σ_f hσf_mem σ hσ_mem (hσf_set.trans hi012_set)
      exact heq_f ▸ hσf_eq
    let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
    let mk_tet : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := fun τ =>
      if posOri then (emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      else (emb_out w_out, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
    have hemit_eq : emit t₁ = (cut2epPatchTris σ tris₂ ι_surf).map mk_tet := by
      have hinC_raw := hinC_eq
      have houtC_raw := houtC_eq
      have hfind_raw := hfind_σ
      dsimp only [inC_of] at hinC_raw
      dsimp only [outC_of] at houtC_raw
      dsimp only [p_find] at hfind_raw
      dsimp only [emit]
      unfold cut2epzEmitTet
      dsimp only
      rw [hinC_raw, houtC_raw]
      dsimp only
      rw [hfind_raw]
      dsimp only [mk_tet, posOri, vAnn, vMap, emb_out]
      by_cases hOri : zhTetHasOrientedFace t₁ (C_ann.equivFin.symm σ.1).1
          (C_ann.equivFin.symm σ.2.1).1 (C_ann.equivFin.symm σ.2.2).1 = true <;>
        (simp only [hOri, Bool.false_eq_true, ↓reduceIte]; rfl)
    have hmk_set : ∀ τ : CombTri N₂,
        zhTetFinset (mk_tet τ) = {emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
      intro τ
      dsimp only [mk_tet]
      by_cases hOri : posOri = true
      · simp only [hOri, ↓reduceIte, zhTetFinset]
      · simp only [hOri, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
          Finset.pair_comm (vMap τ.2.2) (vMap τ.2.1)]
    constructor
    · rw [hemit_eq, List.filter_map, List.length_map]
      have hcongr : (cut2epPatchTris σ tris₂ ι_surf).filter
          ((fun t' => decide (v ∈ zhTetFinset t')) ∘ mk_tet) =
          (cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ)) := by
        refine List.filter_congr ?_
        intro τ _
        simp only [Function.comp_apply, decide_eq_decide, hmk_set τ, dTriFinset,
          Finset.mem_insert, Finset.mem_singleton]
        change (vMap u = emb_out w_out ∨ vMap u = vMap τ.1 ∨
            vMap u = vMap τ.2.1 ∨ vMap u = vMap τ.2.2) ↔ _
        simp only [(hemb_ne_vMap w_out u).symm, false_or, hvMap_inj.eq_iff]
      rw [hcongr]
    · intro w hw hw_tet
      have hw_eq : (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = w_out := by
        have hm := hout_mem w hw hw_tet
        rw [houtC_eq] at hm
        simpa using hm
      let t'_w := mk_tet τ_w
      have ht'_emit : t'_w ∈ emit t₁ := by
        rw [hemit_eq]
        exact List.mem_map.mpr ⟨τ_w, hτw_mem, rfl⟩
      have ht'_K' : t'_w ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁_K1, ht'_emit⟩
      have hu_in_τw : u ∈ dTriFinset τ_w := hτw_sub (Finset.mem_insert_self u {u_next})
      have hunext_in_τw : u_next ∈ dTriFinset τ_w :=
        hτw_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u_next))
      have hv_in : v ∈ zhTetFinset t'_w := by
        rw [hmk_set τ_w]
        dsimp only [v, vMap]
        rcases Finset.mem_insert.mp hu_in_τw with rfl | h23
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp h23 with rfl | h3
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [Finset.mem_singleton.mp h3]
            exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      refine ⟨zhTetFinset t'_w \ {v}, List.mem_map.mpr ⟨t'_w,
        List.mem_filter.mpr ⟨ht'_K', decide_eq_true hv_in⟩, rfl⟩, ?_, ?_⟩
      · rw [hw_eq]
        refine Finset.mem_sdiff.mpr
          ⟨?_, fun hm => hemb_ne_vMap w_out u (Finset.mem_singleton.mp hm)⟩
        rw [hmk_set τ_w]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_sdiff.mpr
          ⟨?_, fun hm => hunext_ne (hvMap_inj (Finset.mem_singleton.mp hm))⟩
        rw [hmk_set τ_w]
        rcases Finset.mem_insert.mp hunext_in_τw with h1 | h23
        · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp h23 with h2 | h3
          · rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · rw [Finset.mem_singleton.mp h3]
            exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  
  
  
  have hLen_eq : lkTris.length = 2 * d₂ + 2 * (m_E - 4) := by
    let cnt := fun t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n =>
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length
    have hlk_sum : lkTris.length = ∑ t₁ ∈ K₁.tets.toFinset, cnt t₁ := by
      dsimp only [lkTris, v, K', cut2epzMan]
      rw [List.length_map, List.filter_flatMap, List.length_flatMap]
      exact (List.sum_toFinset cnt hNodupK₁).symm
    have hTab_sub : T_ab.toFinset ⊆ K₁.tets.toFinset := by
      intro t₁ ht₁
      exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
    have hSum_rest : (∑ t₁ ∈ T_ab.toFinset, cnt t₁) = ∑ t₁ ∈ K₁.tets.toFinset, cnt t₁ := by
      refine Finset.sum_subset hTab_sub ?_
      intro t₁ ht₁ hnot_Tab
      have ht₁_K1 : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁
      have hnot_sub : ¬ (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) := by
        intro hsub
        exact hnot_Tab (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁_K1, decide_eq_true hsub⟩))
      dsimp only [cnt]
      rw [hOffStarVanish t₁ ht₁_K1 hnot_sub]
      rfl
    have hSum_c2 : (∑ t₁ ∈ T_c2, cnt t₁) = (m_E - 4) * 2 := by
      have hcongr : ∀ t₁ ∈ T_c2, cnt t₁ = 2 := fun t₁ ht₁ => (hArm_c2 t₁ ht₁).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hTc2_card]
    have hSum_f1 : (∑ t₁ ∈ T_f₁, cnt t₁) = 2 * P₁_u.length := by
      have hcongr : ∀ t₁ ∈ T_f₁, cnt t₁ = P₁_u.length := fun t₁ ht₁ =>
        (hArm_c3 σ₁ τ₁ hσ₁_mem hd1_card hτ₁_mem hτ₁_sub t₁
          (List.mem_toFinset.mp (Finset.mem_filter.mp ht₁).1)
          (Finset.mem_filter.mp ht₁).2).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hTf₁_card]
    have hSum_f2 : (∑ t₁ ∈ T_f₂, cnt t₁) = 2 * P₂_u.length := by
      have hcongr : ∀ t₁ ∈ T_f₂, cnt t₁ = P₂_u.length := fun t₁ ht₁ =>
        (hArm_c3 σ₂ τ₂ hσ₂_mem hd2_card hτ₂_mem hτ₂_sub t₁
          (List.mem_toFinset.mp (Finset.mem_filter.mp ht₁).1)
          (Finset.mem_filter.mp ht₁).2).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hTf₂_card]
    rw [hlk_sum, ← hSum_rest, hTab_part,
        Finset.sum_union hDisj_c2_f12, Finset.sum_union hDisj_f1_f2,
        hSum_c2, hSum_f1, hSum_f2]
    omega
  
  let embW : {w : Fin K₁.n // w ∈ W_out} → Fin K'.n :=
    fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
  let OutImg : Finset (Fin K'.n) := W_out.attach.image embW
  have hembW_inj : Function.Injective embW := by
    intro x y hxy
    have hsub := hemb_inj hxy
    injection hsub with hval
    exact Subtype.ext hval
  have hW_adj : ∀ (w : Fin K₁.n) (hw_W : w ∈ W_out),
      ∃ g ∈ lkTris, embW ⟨w, hw_W⟩ ∈ g ∧ vMap u_next ∈ g := by
    intro w hw_W
    have hw_notC : w ∉ C_ann := (Finset.mem_sdiff.mp hw_W).2
    obtain ⟨t₁, ht₁_Tab, hw_tet⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hw_W).1
    have ht₁_part : t₁ ∈ T_c2 ∪ (T_f₁ ∪ T_f₂) := hTab_part ▸ ht₁_Tab
    rcases Finset.mem_union.mp ht₁_part with hc2 | hf12
    · exact (hArm_c2 t₁ hc2).2 w hw_notC hw_tet
    · rcases Finset.mem_union.mp hf12 with hf1 | hf2
      · exact (hArm_c3 σ₁ τ₁ hσ₁_mem hd1_card hτ₁_mem hτ₁_sub t₁
          (List.mem_toFinset.mp (Finset.mem_filter.mp hf1).1)
          (Finset.mem_filter.mp hf1).2).2 w hw_notC hw_tet
      · exact (hArm_c3 σ₂ τ₂ hσ₂_mem hd2_card hτ₂_mem hτ₂_sub t₁
          (List.mem_toFinset.mp (Finset.mem_filter.mp hf2).1)
          (Finset.mem_filter.mp hf2).2).2 w hw_notC hw_tet
  have hVlk_sdiff_eq : V_lk \ C'₂ = OutImg := by
    ext q
    constructor
    · intro hq
      have hq_V : q ∈ V_lk := (Finset.mem_sdiff.mp hq).1
      have hq_notC2 : q ∉ C'₂ := (Finset.mem_sdiff.mp hq).2
      obtain ⟨g, hg_lk, hq_g⟩ := (Finset.mem_filter.mp hq_V).2
      rcases List.mem_map.mp hg_lk with ⟨t', ht'_filt, rfl⟩
      have ht'_K' : t' ∈ K'.tets := (List.mem_filter.mp ht'_filt).1
      have hv_in : v ∈ zhTetFinset t' := of_decide_eq_true (List.mem_filter.mp ht'_filt).2
      obtain ⟨t₁, ht₁_K1, ht'_emit⟩ := List.mem_flatMap.mp ht'_K'
      have hsub_ab : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        by_contra hnot
        have hnil := hOffStarVanish t₁ ht₁_K1 hnot
        have hmem_f : t' ∈ (emit t₁).filter (fun q' => decide (v ∈ zhTetFinset q')) :=
          List.mem_filter.mpr ⟨ht'_emit, decide_eq_true hv_in⟩
        rw [hnil] at hmem_f
        exact List.not_mem_nil hmem_f
      have ht₁_Tab : t₁ ∈ T_ab.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁_K1, decide_eq_true hsub_ab⟩)
      obtain ⟨hOut_eq, _⟩ := hEmitCarr ht₁_K1 ht'_emit
      have hq_sdiff : q ∈ zhTetFinset t' \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq_g).1, hq_notC2⟩
      rw [hOut_eq] at hq_sdiff
      rcases Finset.mem_image.mp hq_sdiff with ⟨⟨w, hw_s⟩, _, rfl⟩
      have hw_W : w ∈ W_out := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨t₁, ht₁_Tab, (Finset.mem_sdiff.mp hw_s).1⟩,
         (Finset.mem_sdiff.mp hw_s).2⟩
      exact Finset.mem_image.mpr ⟨⟨w, hw_W⟩, Finset.mem_attach _ _, rfl⟩
    · intro hq
      rcases Finset.mem_image.mp hq with ⟨⟨w, hw_W⟩, _, rfl⟩
      obtain ⟨g, hg_lk, hq_g, _⟩ := hW_adj w hw_W
      have hq_V : embW ⟨w, hw_W⟩ ∈ V_lk :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hq_g⟩
      exact Finset.mem_sdiff.mpr ⟨hq_V, hemb_not_C2 ⟨w, (Finset.mem_sdiff.mp hw_W).2⟩⟩
  have hOutCard_eq : (V_lk \ C'₂).card = m_E - 2 := by
    rw [hVlk_sdiff_eq, Finset.card_image_of_injective _ hembW_inj,
        Finset.card_attach, hW_out_card]
  refine ⟨m_E, hm4, hLen_eq, hOutCard_eq, ?_⟩
  intro q hq
  rw [hVlk_sdiff_eq] at hq
  rcases Finset.mem_image.mp hq with ⟨⟨w, hw_W⟩, _, rfl⟩
  obtain ⟨g, hg_lk, hq_g, hq'_g⟩ := hW_adj w hw_W
  have hq'_V : vMap u_next ∈ V_lk :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hq'_g⟩
  have hq'_C2 : vMap u_next ∈ C'₂ :=
    Finset.mem_image_of_mem vMap (Finset.mem_univ u_next)
  exact ⟨vMap u_next, Finset.mem_inter.mpr ⟨hq'_V, hq'_C2⟩, g, hg_lk, hq_g, hq'_g⟩

