import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part048

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_kst_cut_vert_link_wheel_euler : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsFC1CombMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      let M_cut := kstCutMan M u c
      ∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        let lkTris := (M_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})
        ((surf2Verts M_cut.n lkTris).card : ℤ) - ((surf2Edges M_cut.n lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 1 :=
by
  
  
  
  have hFanEuler : ∀ (N M_n : ℕ)
      (U_rel : Fin N → Finset (Fin M_n))
      (h₀ : Fin N)
      (spokeVerts : Fin M_n → Finset (Fin N))
      (spokeEdges : Fin M_n → Finset (Finset (Fin N)))
      (sectors : List (Finset (Fin M_n)))
      (secTris : Finset (Fin M_n) → List (Finset (Fin N))),
      sectors ≠ [] →
      sectors.Nodup →
      (∀ S ∈ sectors, S.card = 2) →
      (∀ S ∈ sectors, ∀ w ∈ S, (spokeVerts w).card = (spokeEdges w).card) →
      (∀ S ∈ sectors, ∀ f ∈ secTris S, f.biUnion U_rel = S) →
      (∀ S ∈ sectors, (surf2Verts N (secTris S)).filter (fun y => (U_rel y).card = 0) = {h₀}) →
      (∀ S ∈ sectors, ∀ w ∈ S,
        (surf2Verts N (secTris S)).filter (fun y => U_rel y = {w}) = spokeVerts w) →
      (∀ S ∈ sectors, ∀ w ∈ S,
        (surf2Edges N (secTris S)).filter (fun e => e.biUnion U_rel = {w}) = spokeEdges w) →
      (∀ S ∈ sectors,
        ((surf2Verts N (secTris S)).filter (fun y => U_rel y = S)).card + (secTris S).length =
          ((surf2Edges N (secTris S)).filter (fun e => e.biUnion U_rel = S)).card) →
      let tris := sectors.flatMap secTris
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) +
        (tris.length : ℤ) = 1 := by
    intro N M_n U_rel h₀ spokeVerts spokeEdges sectors secTris
      hSecNe hSecNodup hCard2 hSpokeCard hBiU hV0 hV1 hE1 hCard2Eq
    dsimp only
    set tris := sectors.flatMap secTris with htris_def
    set V_all := surf2Verts N tris with hVall_def
    set E_all := surf2Edges N tris with hEall_def
    let U_E : Finset (Fin N) → Finset (Fin M_n) := fun e => e.biUnion U_rel
    let V₂ : Finset (Fin M_n) → Finset (Fin N) :=
      fun S => (surf2Verts N (secTris S)).filter (fun y => U_rel y = S)
    let E₂ : Finset (Fin M_n) → Finset (Finset (Fin N)) :=
      fun S => (surf2Edges N (secTris S)).filter (fun e => e.biUnion U_rel = S)
    let W : Finset (Fin M_n) := sectors.toFinset.biUnion id
    have hMemV : ∀ y : Fin N, y ∈ V_all ↔ ∃ S ∈ sectors, y ∈ surf2Verts N (secTris S) := by
      intro y
      simp only [hVall_def, htris_def, surf2Verts, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_flatMap]
      exact ⟨fun ⟨f, ⟨S, hS, hf⟩, hy⟩ => ⟨S, hS, f, hf, hy⟩,
             fun ⟨S, hS, f, hf, hy⟩ => ⟨f, ⟨S, hS, hf⟩, hy⟩⟩
    have hMemE : ∀ e : Finset (Fin N),
        e ∈ E_all ↔ ∃ S ∈ sectors, e ∈ surf2Edges N (secTris S) := by
      intro e
      simp only [hEall_def, htris_def, surf2Edges, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_flatMap]
      exact ⟨fun ⟨hc, f, ⟨S, hS, hf⟩, hsub⟩ => ⟨S, hS, hc, f, hf, hsub⟩,
             fun ⟨S, hS, hc, f, hf, hsub⟩ => ⟨hc, f, ⟨S, hS, hf⟩, hsub⟩⟩
    have hSuppV : ∀ S ∈ sectors, ∀ y ∈ surf2Verts N (secTris S),
        U_rel y ⊆ S ∧ (U_rel y).card ≤ 2 := by
      intro S hS y hy
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨f, hf, hyf⟩
      have hsub : U_rel y ⊆ S := by
        rw [← hBiU S hS f hf]
        exact Finset.subset_biUnion_of_mem U_rel hyf
      exact ⟨hsub, (Finset.card_le_card hsub).trans_eq (hCard2 S hS)⟩
    have hSuppE : ∀ S ∈ sectors, ∀ e ∈ surf2Edges N (secTris S),
        U_E e ⊆ S ∧ ((U_E e).card = 1 ∨ (U_E e).card = 2) := by
      intro S hS e he
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨he_card, f, hf, he_sub⟩
      have hsub : U_E e ⊆ S := by
        rw [← hBiU S hS f hf]
        intro w hw
        rw [Finset.mem_biUnion] at hw ⊢
        rcases hw with ⟨y, hye, hwy⟩
        exact ⟨y, he_sub hye, hwy⟩
      have hle2 : (U_E e).card ≤ 2 := (Finset.card_le_card hsub).trans_eq (hCard2 S hS)
      have hne0 : (U_E e).card ≠ 0 := by
        intro h0
        have hempty : U_E e = ∅ := Finset.card_eq_zero.mp h0
        have he_h0 : e ⊆ {h₀} := by
          intro y hy
          have hy_sec : y ∈ surf2Verts N (secTris S) := by
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f, hf, he_sub hy⟩
          have hy_sub : U_rel y ⊆ ∅ := by
            rw [← hempty]
            exact Finset.subset_biUnion_of_mem U_rel hy
          have hy_c0 : (U_rel y).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.subset_empty.mp hy_sub)
          have hy_mem : y ∈ (surf2Verts N (secTris S)).filter (fun z => (U_rel z).card = 0) :=
            Finset.mem_filter.mpr ⟨hy_sec, hy_c0⟩
          rwa [hV0 S hS] at hy_mem
        have hle1 : e.card ≤ ({h₀} : Finset (Fin N)).card := Finset.card_le_card he_h0
        rw [he_card, Finset.card_singleton] at hle1
        omega
      exact ⟨hsub, by omega⟩
    set V_all0 := V_all.filter (fun y => (U_rel y).card = 0)
    set V_all1 := V_all.filter (fun y => (U_rel y).card = 1)
    set V_all2 := V_all.filter (fun y => (U_rel y).card = 2)
    have hV_union : V_all = V_all0 ∪ (V_all1 ∪ V_all2) := by
      ext y
      simp only [V_all0, V_all1, V_all2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        obtain ⟨S, hS, hyS⟩ := (hMemV y).mp hy
        have hle := (hSuppV S hS y hyS).2
        rcases (by omega : (U_rel y).card = 0 ∨ (U_rel y).card = 1 ∨ (U_rel y).card = 2) with
          h0 | h1 | h2
        · exact Or.inl ⟨hy, h0⟩
        · exact Or.inr (Or.inl ⟨hy, h1⟩)
        · exact Or.inr (Or.inr ⟨hy, h2⟩)
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hDisjV12 : Disjoint V_all1 V_all2 := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      omega
    have hDisjV0_12 : Disjoint V_all0 (V_all1 ∪ V_all2) := by
      rw [Finset.disjoint_left]
      intro y h0 h12
      have hc0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have hc1 := (Finset.mem_filter.mp h1).2; omega
      · have hc2 := (Finset.mem_filter.mp h2).2; omega
    have hVall_card : V_all.card = V_all0.card + V_all1.card + V_all2.card := by
      rw [hV_union, Finset.card_union_of_disjoint hDisjV0_12,
        Finset.card_union_of_disjoint hDisjV12, Nat.add_assoc]
    have hVall0_eq : V_all0 = {h₀} := by
      ext y
      simp only [V_all0, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hc0⟩
        obtain ⟨S, hS, hyS⟩ := (hMemV y).mp hy
        have hm : y ∈ (surf2Verts N (secTris S)).filter (fun z => (U_rel z).card = 0) :=
          Finset.mem_filter.mpr ⟨hyS, hc0⟩
        rw [hV0 S hS] at hm
        exact Finset.mem_singleton.mp hm
      · intro hy_eq
        rw [hy_eq]
        obtain ⟨S₀, hS₀⟩ := List.exists_mem_of_ne_nil sectors hSecNe
        have hm : h₀ ∈ (surf2Verts N (secTris S₀)).filter (fun z => (U_rel z).card = 0) := by
          rw [hV0 S₀ hS₀]
          exact Finset.mem_singleton_self h₀
        rcases Finset.mem_filter.mp hm with ⟨hh₀_S₀, hc0⟩
        exact ⟨(hMemV h₀).mpr ⟨S₀, hS₀, hh₀_S₀⟩, hc0⟩
    have hMemW : ∀ w : Fin M_n, w ∈ W ↔ ∃ S ∈ sectors, w ∈ S := by
      intro w
      simp [W, Finset.mem_biUnion]
    have hSpokeV_spec : ∀ w ∈ W, ∀ y ∈ spokeVerts w, U_rel y = {w} ∧ y ∈ V_all1 := by
      intro w hw y hy
      obtain ⟨S, hS, hwS⟩ := (hMemW w).mp hw
      rw [← hV1 S hS w hwS] at hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hUy⟩
      refine ⟨hUy, Finset.mem_filter.mpr ⟨(hMemV y).mpr ⟨S, hS, hyS⟩, ?_⟩⟩
      rw [hUy, Finset.card_singleton]
    have hVall1_eq : V_all1 = W.biUnion spokeVerts := by
      ext y
      simp only [Finset.mem_biUnion]
      constructor
      · intro hy1
        rcases Finset.mem_filter.mp hy1 with ⟨hy, hc1⟩
        obtain ⟨S, hS, hyS⟩ := (hMemV y).mp hy
        obtain ⟨w, hUw⟩ := Finset.card_eq_one.mp hc1
        have hwS : w ∈ S := by
          have hsub := (hSuppV S hS y hyS).1
          rw [hUw, Finset.singleton_subset_iff] at hsub
          exact hsub
        refine ⟨w, (hMemW w).mpr ⟨S, hS, hwS⟩, ?_⟩
        rw [← hV1 S hS w hwS]
        exact Finset.mem_filter.mpr ⟨hyS, hUw⟩
      · rintro ⟨w, hwW, hy_sp⟩
        exact (hSpokeV_spec w hwW y hy_sp).2
    have hDisjSpokeV : (W : Set (Fin M_n)).PairwiseDisjoint spokeVerts := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 := (hSpokeV_spec w₁ hw₁ y hy₁).1
      have h2 := (hSpokeV_spec w₂ hw₂ y hy₂).1
      exact hne (Finset.singleton_injective (h1.symm.trans h2))
    have hVall1_card : V_all1.card = ∑ w ∈ W, (spokeVerts w).card := by
      rw [hVall1_eq, Finset.card_biUnion hDisjSpokeV]
    have hVall2_eq : V_all2 = sectors.toFinset.biUnion V₂ := by
      ext y
      simp only [Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · intro hy2
        rcases Finset.mem_filter.mp hy2 with ⟨hy, hc2⟩
        obtain ⟨S, hS, hyS⟩ := (hMemV y).mp hy
        have hsub := (hSuppV S hS y hyS).1
        have hUS : U_rel y = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hCard2 S hS, hc2])
        exact ⟨S, hS, Finset.mem_filter.mpr ⟨hyS, hUS⟩⟩
      · rintro ⟨S, hS, hyV₂⟩
        rcases Finset.mem_filter.mp hyV₂ with ⟨hyS, hUS⟩
        exact Finset.mem_filter.mpr ⟨(hMemV y).mpr ⟨S, hS, hyS⟩, by rw [hUS, hCard2 S hS]⟩
    have hDisjV₂ : (sectors.toFinset : Set (Finset (Fin M_n))).PairwiseDisjoint V₂ := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      exact hne (h1.symm.trans h2)
    have hVall2_card : V_all2.card = ∑ S ∈ sectors.toFinset, (V₂ S).card := by
      rw [hVall2_eq, Finset.card_biUnion hDisjV₂]
    set E_all1 := E_all.filter (fun e => (U_E e).card = 1)
    set E_all2 := E_all.filter (fun e => (U_E e).card = 2)
    have hE_union : E_all = E_all1 ∪ E_all2 := by
      ext e
      simp only [E_all1, E_all2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        obtain ⟨S, hS, heS⟩ := (hMemE e).mp he
        rcases (hSuppE S hS e heS).2 with h1 | h2
        · exact Or.inl ⟨he, h1⟩
        · exact Or.inr ⟨he, h2⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hDisjE12 : Disjoint E_all1 E_all2 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      omega
    have hEall_card : E_all.card = E_all1.card + E_all2.card := by
      rw [hE_union, Finset.card_union_of_disjoint hDisjE12]
    have hSpokeE_spec : ∀ w ∈ W, ∀ e ∈ spokeEdges w, U_E e = {w} ∧ e ∈ E_all1 := by
      intro w hw e he
      obtain ⟨S, hS, hwS⟩ := (hMemW w).mp hw
      rw [← hE1 S hS w hwS] at he
      rcases Finset.mem_filter.mp he with ⟨heS, hUe⟩
      refine ⟨hUe, Finset.mem_filter.mpr ⟨(hMemE e).mpr ⟨S, hS, heS⟩, ?_⟩⟩
      dsimp only [U_E]
      rw [hUe, Finset.card_singleton]
    have hEall1_eq : E_all1 = W.biUnion spokeEdges := by
      ext e
      simp only [Finset.mem_biUnion]
      constructor
      · intro he1
        rcases Finset.mem_filter.mp he1 with ⟨he, hc1⟩
        obtain ⟨S, hS, heS⟩ := (hMemE e).mp he
        obtain ⟨w, hUw⟩ := Finset.card_eq_one.mp hc1
        have hwS : w ∈ S := by
          have hsub := (hSuppE S hS e heS).1
          rw [hUw, Finset.singleton_subset_iff] at hsub
          exact hsub
        refine ⟨w, (hMemW w).mpr ⟨S, hS, hwS⟩, ?_⟩
        rw [← hE1 S hS w hwS]
        exact Finset.mem_filter.mpr ⟨heS, hUw⟩
      · rintro ⟨w, hwW, he_sp⟩
        exact (hSpokeE_spec w hwW e he_sp).2
    have hDisjSpokeE : (W : Set (Fin M_n)).PairwiseDisjoint spokeEdges := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      have h1 := (hSpokeE_spec w₁ hw₁ e he₁).1
      have h2 := (hSpokeE_spec w₂ hw₂ e he₂).1
      exact hne (Finset.singleton_injective (h1.symm.trans h2))
    have hEall1_card : E_all1.card = V_all1.card := by
      rw [hEall1_eq, Finset.card_biUnion hDisjSpokeE, hVall1_card]
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨S, hS, hwS⟩ := (hMemW w).mp hw
      exact (hSpokeCard S hS w hwS).symm
    have hEall2_eq : E_all2 = sectors.toFinset.biUnion E₂ := by
      ext e
      simp only [Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · intro he2
        rcases Finset.mem_filter.mp he2 with ⟨he, hc2⟩
        obtain ⟨S, hS, heS⟩ := (hMemE e).mp he
        have hsub := (hSuppE S hS e heS).1
        have hUS : U_E e = S :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hCard2 S hS, hc2])
        exact ⟨S, hS, Finset.mem_filter.mpr ⟨heS, hUS⟩⟩
      · rintro ⟨S, hS, heE₂⟩
        rcases Finset.mem_filter.mp heE₂ with ⟨heS, hUS⟩
        exact Finset.mem_filter.mpr
          ⟨(hMemE e).mpr ⟨S, hS, heS⟩, by dsimp only [U_E]; rw [hUS, hCard2 S hS]⟩
    have hDisjE₂ : (sectors.toFinset : Set (Finset (Fin M_n))).PairwiseDisjoint E₂ := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      exact hne (h1.symm.trans h2)
    have hEall2_card : E_all2.card = ∑ S ∈ sectors.toFinset, (E₂ S).card := by
      rw [hEall2_eq, Finset.card_biUnion hDisjE₂]
    have hTris_len : tris.length = ∑ S ∈ sectors.toFinset, (secTris S).length := by
      rw [htris_def, List.length_flatMap, ← List.sum_toFinset (fun S => (secTris S).length) hSecNodup]
    have hSum2 : V_all2.card + tris.length = E_all2.card := by
      rw [hVall2_card, hTris_len, ← Finset.sum_add_distrib, hEall2_card]
      apply Finset.sum_congr rfl
      intro S hS
      exact hCard2Eq S (List.mem_toFinset.mp hS)
    have hVall0_card : V_all0.card = 1 := by
      rw [hVall0_eq, Finset.card_singleton]
    have hNatEq : V_all.card + tris.length = 1 + E_all.card := by
      omega
    omega

  
  
  
  have hTemplateSpec : ∀ (N M_n : ℕ)
      (U_rel : Fin N → Finset (Fin M_n))
      (h₀ : Fin N)
      (isSp : Fin M_n → Bool)
      (ψ m_orig : Fin M_n → Fin N),
      U_rel h₀ = ∅ →
      let spokeVerts : Fin M_n → Finset (Fin N) :=
        fun w => if isSp w then {m_orig w, ψ w} else {ψ w}
      let spokeEdges : Fin M_n → Finset (Finset (Fin N)) :=
        fun w => if isSp w then {{h₀, m_orig w}, {m_orig w, ψ w}} else {{h₀, ψ w}}
      (∀ w : Fin M_n,
        U_rel (ψ w) = {w} →
        (isSp w = true → U_rel (m_orig w) = {w} ∧ m_orig w ≠ ψ w) →
        (spokeVerts w).card = (spokeEdges w).card) ∧
      (∀ (x y : Fin M_n) (L : List (Finset (Fin N))),
        x ≠ y →
        U_rel (ψ x) = {x} →
        U_rel (ψ y) = {y} →
        (isSp x = true → U_rel (m_orig x) = {x} ∧ m_orig x ≠ ψ x) →
        (isSp y = true → U_rel (m_orig y) = {y} ∧ m_orig y ≠ ψ y) →
        ((isSp x = false ∧ isSp y = false ∧ L = [{h₀, ψ x, ψ y}]) ∨
         (isSp x = false ∧ isSp y = true ∧
           (L = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}] ∨
            L = [{ψ x, ψ y, m_orig y}, {ψ x, h₀, m_orig y}])) ∨
         (isSp x = false ∧ isSp y = false ∧
           ∃ r_xy : Fin N, U_rel r_xy = {x, y} ∧
             L = [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}]) ∨
         (isSp x = false ∧ isSp y = true ∧
           ∃ r_xy : Fin N, U_rel r_xy = {x, y} ∧
             L = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}]) ∨
         (isSp x = true ∧ isSp y = true ∧
           L = [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}])) →
        (∀ f ∈ L, f.biUnion U_rel = {x, y}) ∧
        (surf2Verts N L).filter (fun z => (U_rel z).card = 0) = {h₀} ∧
        (∀ w ∈ ({x, y} : Finset (Fin M_n)),
          (surf2Verts N L).filter (fun z => U_rel z = {w}) = spokeVerts w) ∧
        (∀ w ∈ ({x, y} : Finset (Fin M_n)),
          (surf2Edges N L).filter (fun e => e.biUnion U_rel = {w}) = spokeEdges w) ∧
        ((surf2Verts N L).filter (fun z => U_rel z = {x, y})).card + L.length =
          ((surf2Edges N L).filter (fun e => e.biUnion U_rel = {x, y})).card) := by
    intro N M_n U_rel h₀ isSp ψ m_orig hUh₀ spokeVerts spokeEdges
    have hNe_of_U : ∀ {u v : Fin N}, U_rel u ≠ U_rel v → u ≠ v :=
      fun h heq => h (heq ▸ rfl)
    have hVertsSingle : ∀ f : Finset (Fin N), surf2Verts N [f] = f := by
      intro f; ext v; simp [surf2Verts]
    have hVertsCons : ∀ (f : Finset (Fin N)) (fs : List (Finset (Fin N))),
        surf2Verts N (f :: fs) = f ∪ surf2Verts N fs := by
      intro f fs; ext v; simp [surf2Verts, List.mem_cons, or_and_right, exists_or]
    have hEdgesSingle : ∀ {a b c : Fin N}, a ≠ b → a ≠ c → b ≠ c →
        surf2Edges N [{a, b, c}] = {{a, b}, {a, c}, {b, c}} := by
      intro a b c hab hac hbc
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_singleton, exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he2, he_sub⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
        have hu : u ∈ ({a, b, c} : Finset (Fin N)) := he_sub (by simp)
        have hv : v ∈ ({a, b, c} : Finset (Fin N)) := he_sub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
        · exact False.elim (huv (hu.trans hv.symm))
        · rw [hu, hv]; left; rfl
        · rw [hu, hv]; right; left; rfl
        · rw [hu, hv]; left; exact Finset.pair_comm b a
        · exact False.elim (huv (hu.trans hv.symm))
        · rw [hu, hv]; right; right; rfl
        · rw [hu, hv]; right; left; exact Finset.pair_comm c a
        · rw [hu, hv]; right; right; exact Finset.pair_comm c b
        · exact False.elim (huv (hu.trans hv.symm))
      · rintro (rfl | rfl | rfl)
        · refine ⟨Finset.card_pair hab, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp
        · refine ⟨Finset.card_pair hac, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp
        · refine ⟨Finset.card_pair hbc, fun z hz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp
    have hEdgesCons : ∀ (f : Finset (Fin N)) (fs : List (Finset (Fin N))),
        surf2Edges N (f :: fs) = surf2Edges N [f] ∪ surf2Edges N fs := by
      intro f fs
      ext e
      simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hc, g, hg | hg, hsub⟩
        · exact Or.inl ⟨hc, g, hg, hsub⟩
        · exact Or.inr ⟨hc, g, hg, hsub⟩
      · rintro (⟨hc, g, hg, hsub⟩ | ⟨hc, g, hg, hsub⟩)
        · exact ⟨hc, g, Or.inl hg, hsub⟩
        · exact ⟨hc, g, Or.inr hg, hsub⟩
    have hBiU2 : ∀ u v : Fin N, ({u, v} : Finset (Fin N)).biUnion U_rel = U_rel u ∪ U_rel v := by
      intro u v
      rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    have hBiU3 : ∀ u v z : Fin N,
        ({u, v, z} : Finset (Fin N)).biUnion U_rel = U_rel u ∪ (U_rel v ∪ U_rel z) := by
      intro u v z
      rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
    have hPairRightInj : ∀ {a b r : Fin N}, a ≠ r → a ≠ b →
        ({a, r} : Finset (Fin N)) ≠ {b, r} := by
      intro a b r har hab h
      have ha : a ∈ ({b, r} : Finset (Fin N)) := h ▸ Finset.mem_insert_self a {r}
      simp [hab, har] at ha
    refine ⟨?_, ?_⟩
    · intro w hUψ hSp_w
      cases hsp : isSp w
      · dsimp only [spokeVerts, spokeEdges]
        simp only [hsp, Bool.false_eq_true, ↓reduceIte, Finset.card_singleton]
      · obtain ⟨hUm, hm_ne_ψ⟩ := hSp_w hsp
        have hh₀_ne_m : h₀ ≠ m_orig w :=
          hNe_of_U (by rw [hUh₀, hUm]; exact (Finset.singleton_ne_empty w).symm)
        have hh₀_ne_ψ : h₀ ≠ ψ w :=
          hNe_of_U (by rw [hUh₀, hUψ]; exact (Finset.singleton_ne_empty w).symm)
        have hedge_ne : ({h₀, m_orig w} : Finset (Fin N)) ≠ {m_orig w, ψ w} := by
          intro heq
          have hh₀_in : h₀ ∈ ({m_orig w, ψ w} : Finset (Fin N)) :=
            heq ▸ Finset.mem_insert_self h₀ {m_orig w}
          simp [hh₀_ne_m, hh₀_ne_ψ] at hh₀_in
        dsimp only [spokeVerts, spokeEdges]
        simp only [hsp, ↓reduceIte]
        rw [Finset.card_pair hm_ne_ψ, Finset.card_pair hedge_ne]
    · intro x y L hxy hUψx hUψy hSpx hSpy hCases
      have hx_ne_empty : ({x} : Finset (Fin M_n)) ≠ ∅ := Finset.singleton_ne_empty x
      have hy_ne_empty : ({y} : Finset (Fin M_n)) ≠ ∅ := Finset.singleton_ne_empty y
      have hxy_ne_empty : ({x, y} : Finset (Fin M_n)) ≠ ∅ := Finset.insert_ne_empty x {y}
      have hx_ne_y : ({x} : Finset (Fin M_n)) ≠ {y} := fun h => hxy (Finset.singleton_injective h)
      have hxy_ne_x : ({x, y} : Finset (Fin M_n)) ≠ {x} := by
        intro h
        have hy_in : y ∈ ({x} : Finset (Fin M_n)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        exact hxy (Finset.mem_singleton.mp hy_in).symm
      have hxy_ne_y : ({x, y} : Finset (Fin M_n)) ≠ {y} := by
        intro h
        have hx_in : x ∈ ({y} : Finset (Fin M_n)) := h ▸ Finset.mem_insert_self x {y}
        exact hxy (Finset.mem_singleton.mp hx_in)
      have hU_xy : ({x} : Finset (Fin M_n)) ∪ {y} = {x, y} := Finset.singleton_union x {y}
      have hU_yx : ({y} : Finset (Fin M_n)) ∪ {x} = {x, y} := by ext z; simp [or_comm]
      have hU_x_xy : ({x} : Finset (Fin M_n)) ∪ {x, y} = {x, y} := by ext z; simp
      have hU_xy_x : ({x, y} : Finset (Fin M_n)) ∪ {x} = {x, y} := by ext z; simp; tauto
      have hU_y_xy : ({y} : Finset (Fin M_n)) ∪ {x, y} = {x, y} := by ext z; simp
      have hU_xy_y : ({x, y} : Finset (Fin M_n)) ∪ {y} = {x, y} := by ext z; simp
      have hh₀_ne_ψx : h₀ ≠ ψ x := hNe_of_U (by rw [hUh₀, hUψx]; exact hx_ne_empty.symm)
      have hh₀_ne_ψy : h₀ ≠ ψ y := hNe_of_U (by rw [hUh₀, hUψy]; exact hy_ne_empty.symm)
      have hψx_ne_ψy : ψ x ≠ ψ y := hNe_of_U (by rw [hUψx, hUψy]; exact hx_ne_y)
      have hc0_h₀ : (U_rel h₀).card = 0 := by rw [hUh₀]; rfl
      have hc1_ψx : (U_rel (ψ x)).card = 1 := by rw [hUψx]; rfl
      have hc1_ψy : (U_rel (ψ y)).card = 1 := by rw [hUψy]; rfl
      suffices hMain : ∀ L₀ : List (Finset (Fin N)),
          ((isSp x = false ∧ isSp y = false ∧ L₀ = [{h₀, ψ x, ψ y}]) ∨
           (isSp x = false ∧ isSp y = true ∧
             L₀ = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}]) ∨
           (isSp x = false ∧ isSp y = false ∧
             ∃ r_xy : Fin N, U_rel r_xy = {x, y} ∧
               L₀ = [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}]) ∨
           (isSp x = false ∧ isSp y = true ∧
             ∃ r_xy : Fin N, U_rel r_xy = {x, y} ∧
               L₀ = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}]) ∨
           (isSp x = true ∧ isSp y = true ∧
             L₀ = [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}])) →
          (∀ f ∈ L₀, f.biUnion U_rel = {x, y}) ∧
          (surf2Verts N L₀).filter (fun z => (U_rel z).card = 0) = {h₀} ∧
          (∀ w ∈ ({x, y} : Finset (Fin M_n)),
            (surf2Verts N L₀).filter (fun z => U_rel z = {w}) = spokeVerts w) ∧
          (∀ w ∈ ({x, y} : Finset (Fin M_n)),
            (surf2Edges N L₀).filter (fun e => e.biUnion U_rel = {w}) = spokeEdges w) ∧
          ((surf2Verts N L₀).filter (fun z => U_rel z = {x, y})).card + L₀.length =
            ((surf2Edges N L₀).filter (fun e => e.biUnion U_rel = {x, y})).card by
        rcases hCases with hT1 | ⟨hsx, hsy, hL2 | hL2b⟩ | hT3 | hT4 | hT5
        · exact hMain L (Or.inl hT1)
        · exact hMain L (Or.inr (Or.inl ⟨hsx, hsy, hL2⟩))
        · let L' : List (Finset (Fin N)) := [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}]
          have hT2a := hMain L' (Or.inr (Or.inl ⟨hsx, hsy, rfl⟩))
          have hSet1 : ({ψ x, ψ y, m_orig y} : Finset (Fin N)) = {m_orig y, ψ x, ψ y} := by
            ext z; simp; tauto
          have hSet2 : ({ψ x, h₀, m_orig y} : Finset (Fin N)) = {h₀, m_orig y, ψ x} := by
            ext z; simp; tauto
          have hMemEq : ∀ f : Finset (Fin N), f ∈ L ↔ f ∈ L' := by
            intro f; rw [hL2b, hSet1, hSet2]; simp [L', or_comm]
          have hVEq : surf2Verts N L = surf2Verts N L' := by ext z; simp [surf2Verts, hMemEq]
          have hEEq : surf2Edges N L = surf2Edges N L' := by ext e; simp [surf2Edges, hMemEq]
          have hLenEq : L.length = L'.length := by rw [hL2b]; rfl
          rw [hVEq, hEEq, hLenEq]
          exact ⟨fun f hf => hT2a.1 f ((hMemEq f).mp hf), hT2a.2⟩
        · exact hMain L (Or.inr (Or.inr (Or.inl hT3)))
        · exact hMain L (Or.inr (Or.inr (Or.inr (Or.inl hT4))))
        · exact hMain L (Or.inr (Or.inr (Or.inr (Or.inr hT5))))
      intro L₀ hCases'
      rcases hCases' with
        ⟨hsx, hsy, rfl⟩ |
        ⟨hsx, hsy, rfl⟩ |
        ⟨hsx, hsy, r_xy, hUr, rfl⟩ |
        ⟨hsx, hsy, r_xy, hUr, rfl⟩ |
        ⟨hsx, hsy, rfl⟩
      · 
        have hV : surf2Verts N [{h₀, ψ x, ψ y}] = {h₀, ψ x, ψ y} := hVertsSingle _
        have hE : surf2Edges N [{h₀, ψ x, ψ y}] =
            {{h₀, ψ x}, {h₀, ψ y}, {ψ x, ψ y}} :=
          hEdgesSingle hh₀_ne_ψx hh₀_ne_ψy hψx_ne_ψy
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f hf
          simp only [List.mem_singleton] at hf
          rw [hf, hBiU3, hUh₀, hUψx, hUψy, Finset.empty_union, hU_xy]
        · rw [hV]; ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz | hz | hz, hc⟩ <;> rw [hz] at hc
            · exact hz
            · omega
            · omega
          · intro hz; rw [hz]; exact ⟨by simp, hc0_h₀⟩
        · intro w hw
          rw [hV]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeVerts]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hx_ne_empty (hUh₀ ▸ hU).symm)
              · exact hz
              · exact False.elim (hx_ne_y (hUψy ▸ hU).symm)
            · intro hz; rw [hz]; exact ⟨by simp, hUψx⟩
          · dsimp only [spokeVerts]
            simp only [hsy, Bool.false_eq_true, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hy_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hx_ne_y (hUψx ▸ hU))
              · exact hz
            · intro hz; rw [hz]; exact ⟨by simp, hUψy⟩
        · intro w hw
          rw [hE]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeEdges]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨he | he | he, hU⟩ <;> rw [he] at hU
              · exact he
              · rw [hBiU2, hUh₀, hUψy, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU.symm)
              · rw [hBiU2, hUψx, hUψy, hU_xy] at hU
                exact False.elim (hxy_ne_x hU)
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUh₀, hUψx, Finset.empty_union]
          · dsimp only [spokeEdges]
            simp only [hsy, Bool.false_eq_true, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨he | he | he, hU⟩ <;> rw [he] at hU
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU)
              · exact he
              · rw [hBiU2, hUψx, hUψy, hU_xy] at hU
                exact False.elim (hxy_ne_y hU)
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUh₀, hUψy, Finset.empty_union]
        · have hV2 : (surf2Verts N [{h₀, ψ x, ψ y}]).filter (fun z => U_rel z = {x, y}) = ∅ := by
            rw [hV]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (hz | hz | hz) hU <;> rw [hz] at hU
            · exact hxy_ne_empty (hUh₀ ▸ hU).symm
            · exact hxy_ne_x (hUψx ▸ hU).symm
            · exact hxy_ne_y (hUψy ▸ hU).symm
          have hE2 : (surf2Edges N [{h₀, ψ x, ψ y}]).filter
              (fun e => e.biUnion U_rel = {x, y}) = {{ψ x, ψ y}} := by
            rw [hE]; ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨he | he | he, hU⟩ <;> rw [he] at hU
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU
                exact False.elim (hxy_ne_x hU.symm)
              · rw [hBiU2, hUh₀, hUψy, Finset.empty_union] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · exact he
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUψx, hUψy, hU_xy]
          rw [hV2, hE2, Finset.card_empty, Finset.card_singleton]; rfl
      · 
        obtain ⟨hUmy, hmy_ne_ψy⟩ := hSpy hsy
        have hc1_my : (U_rel (m_orig y)).card = 1 := by rw [hUmy]; rfl
        have hh₀_ne_my : h₀ ≠ m_orig y := hNe_of_U (by rw [hUh₀, hUmy]; exact hy_ne_empty.symm)
        have hmy_ne_ψx : m_orig y ≠ ψ x := hNe_of_U (by rw [hUmy, hUψx]; exact hx_ne_y.symm)
        have hV : surf2Verts N [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}] =
            {h₀, m_orig y, ψ x, ψ y} := by
          rw [hVertsCons, hVertsSingle]
          ext z; simp
        have hE : surf2Edges N [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}] =
            {{h₀, m_orig y}, {h₀, ψ x}, {m_orig y, ψ x}} ∪
            {{m_orig y, ψ x}, {m_orig y, ψ y}, {ψ x, ψ y}} := by
          rw [hEdgesCons, hEdgesSingle hh₀_ne_my hh₀_ne_ψx hmy_ne_ψx,
            hEdgesSingle hmy_ne_ψx hmy_ne_ψy hψx_ne_ψy]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · rw [hBiU3, hUh₀, hUmy, hUψx, Finset.empty_union, hU_yx]
          · rw [hBiU3, hUmy, hUψx, hUψy, hU_xy, hU_y_xy]
        · rw [hV]; ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz | hz | hz | hz, hc⟩ <;> rw [hz] at hc
            · exact hz
            · omega
            · omega
            · omega
          · intro hz; rw [hz]; exact ⟨by simp, hc0_h₀⟩
        · intro w hw
          rw [hV]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeVerts]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hx_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hx_ne_y (hUmy ▸ hU).symm)
              · exact hz
              · exact False.elim (hx_ne_y (hUψy ▸ hU).symm)
            · intro hz; rw [hz]; exact ⟨by simp, hUψx⟩
          · dsimp only [spokeVerts]
            simp only [hsy, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU ⊢
              · exact False.elim (hy_ne_empty (hUh₀ ▸ hU).symm)
              · exact Or.inl rfl
              · exact False.elim (hx_ne_y (hUψx ▸ hU))
              · exact Or.inr rfl
            · rintro (hz | hz) <;> rw [hz]
              · exact ⟨by simp, hUmy⟩
              · exact ⟨by simp, hUψy⟩
        · intro w hw
          rw [hE]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeEdges]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | (he | he | he), hU⟩ <;> rw [he] at hU
              · rw [hBiU2, hUh₀, hUmy, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU.symm)
              · exact he
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUmy, hUψy, Finset.union_idempotent] at hU
                exact False.elim (hx_ne_y hU.symm)
              · rw [hBiU2, hUψx, hUψy, hU_xy] at hU; exact False.elim (hxy_ne_x hU)
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUh₀, hUψx, Finset.empty_union]
          · dsimp only [spokeEdges]
            simp only [hsy, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | (he | he | he), hU⟩ <;> rw [he] at hU ⊢
              · exact Or.inl rfl
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU)
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_y hU)
              · exact Or.inr rfl
              · rw [hBiU2, hUψx, hUψy, hU_xy] at hU; exact False.elim (hxy_ne_y hU)
            · rintro (he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUh₀, hUmy, Finset.empty_union]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUmy, hUψy, Finset.union_idempotent]
        · have hV2 : (surf2Verts N [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}]).filter
              (fun z => U_rel z = {x, y}) = ∅ := by
            rw [hV]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (hz | hz | hz | hz) hU <;> rw [hz] at hU
            · exact hxy_ne_empty (hUh₀ ▸ hU).symm
            · exact hxy_ne_y (hUmy ▸ hU).symm
            · exact hxy_ne_x (hUψx ▸ hU).symm
            · exact hxy_ne_y (hUψy ▸ hU).symm
          have hE2 : (surf2Edges N [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}]).filter
              (fun e => e.biUnion U_rel = {x, y}) = {{m_orig y, ψ x}, {ψ x, ψ y}} := by
            rw [hE]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | (he | he | he), hU⟩ <;> rw [he] at hU ⊢
              · rw [hBiU2, hUh₀, hUmy, Finset.empty_union] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU
                exact False.elim (hxy_ne_x hU.symm)
              · exact Or.inl rfl
              · exact Or.inl rfl
              · rw [hBiU2, hUmy, hUψy, Finset.union_idempotent] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · exact Or.inr rfl
            · rintro (he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUmy, hUψx, hU_yx]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUψx, hUψy, hU_xy]
          have hE2_ne : ({m_orig y, ψ x} : Finset (Fin N)) ≠ {ψ x, ψ y} := by
            rw [Finset.pair_comm (ψ x) (ψ y)]
            exact hPairRightInj hmy_ne_ψx hmy_ne_ψy
          rw [hV2, hE2, Finset.card_empty, Finset.card_pair hE2_ne]; rfl
      · 
        have hc2_r : (U_rel r_xy).card = 2 := by rw [hUr, Finset.card_pair hxy]
        have hh₀_ne_r : h₀ ≠ r_xy := hNe_of_U (by rw [hUh₀, hUr]; exact hxy_ne_empty.symm)
        have hψx_ne_r : ψ x ≠ r_xy := hNe_of_U (by rw [hUψx, hUr]; exact hxy_ne_x.symm)
        have hψy_ne_r : ψ y ≠ r_xy := hNe_of_U (by rw [hUψy, hUr]; exact hxy_ne_y.symm)
        have hV : surf2Verts N [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}] = {h₀, ψ x, ψ y, r_xy} := by
          rw [hVertsCons, hVertsSingle]
          ext z; simp; tauto
        have hE : surf2Edges N [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}] =
            {{h₀, ψ y}, {h₀, r_xy}, {ψ y, r_xy}} ∪
            {{h₀, r_xy}, {h₀, ψ x}, {r_xy, ψ x}} := by
          rw [hEdgesCons, hEdgesSingle hh₀_ne_ψy hh₀_ne_r hψy_ne_r,
            hEdgesSingle hh₀_ne_r hh₀_ne_ψx hψx_ne_r.symm]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · rw [hBiU3, hUh₀, hUψy, hUr, Finset.empty_union, hU_y_xy]
          · rw [hBiU3, hUh₀, hUr, hUψx, Finset.empty_union, hU_xy_x]
        · rw [hV]; ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz | hz | hz | hz, hc⟩ <;> rw [hz] at hc
            · exact hz
            · omega
            · omega
            · omega
          · intro hz; rw [hz]; exact ⟨by simp, hc0_h₀⟩
        · intro w hw
          rw [hV]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeVerts]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hx_ne_empty (hUh₀ ▸ hU).symm)
              · exact hz
              · exact False.elim (hx_ne_y (hUψy ▸ hU).symm)
              · exact False.elim (hxy_ne_x (hUr ▸ hU))
            · intro hz; rw [hz]; exact ⟨by simp, hUψx⟩
          · dsimp only [spokeVerts]
            simp only [hsy, Bool.false_eq_true, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hy_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hx_ne_y (hUψx ▸ hU))
              · exact hz
              · exact False.elim (hxy_ne_y (hUr ▸ hU))
            · intro hz; rw [hz]; exact ⟨by simp, hUψy⟩
        · intro w hw
          rw [hE]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeEdges]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | (he | he | he), hU⟩ <;> rw [he] at hU
              · rw [hBiU2, hUh₀, hUψy, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU.symm)
              · rw [hBiU2, hUh₀, hUr, Finset.empty_union] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUψy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUh₀, hUr, Finset.empty_union] at hU; exact False.elim (hxy_ne_x hU)
              · exact he
              · rw [hBiU2, hUr, hUψx, hU_xy_x] at hU; exact False.elim (hxy_ne_x hU)
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUh₀, hUψx, Finset.empty_union]
          · dsimp only [spokeEdges]
            simp only [hsy, Bool.false_eq_true, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | (he | he | he), hU⟩ <;> rw [he] at hU
              · exact he
              · rw [hBiU2, hUh₀, hUr, Finset.empty_union] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUψy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUh₀, hUr, Finset.empty_union] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU; exact False.elim (hx_ne_y hU)
              · rw [hBiU2, hUr, hUψx, hU_xy_x] at hU; exact False.elim (hxy_ne_y hU)
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUh₀, hUψy, Finset.empty_union]
        · have hV2 : (surf2Verts N [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}]).filter
              (fun z => U_rel z = {x, y}) = {r_xy} := by
            rw [hV]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hxy_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hxy_ne_x (hUψx ▸ hU).symm)
              · exact False.elim (hxy_ne_y (hUψy ▸ hU).symm)
              · exact hz
            · intro hz; rw [hz]; exact ⟨by simp, hUr⟩
          have hE2 : (surf2Edges N [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}]).filter
              (fun e => e.biUnion U_rel = {x, y}) =
              {{h₀, r_xy}, {ψ y, r_xy}, {ψ x, r_xy}} := by
            rw [hE]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | (he | he | he), hU⟩ <;> rw [he] at hU ⊢
              · rw [hBiU2, hUh₀, hUψy, Finset.empty_union] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU
                exact False.elim (hxy_ne_x hU.symm)
              · exact Or.inr (Or.inr (Finset.pair_comm r_xy (ψ x)))
            · rintro (he | he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUh₀, hUr, Finset.empty_union]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUψy, hUr, hU_y_xy]
              · refine ⟨by simp [Finset.pair_comm], ?_⟩; rw [hBiU2, hUψx, hUr, hU_x_xy]
          have hne1 : ({h₀, r_xy} : Finset (Fin N)) ∉
              ({{ψ y, r_xy}, {ψ x, r_xy}} : Finset (Finset (Fin N))) := by
            simp [hPairRightInj hh₀_ne_r hh₀_ne_ψy, hPairRightInj hh₀_ne_r hh₀_ne_ψx]
          have hne2 : ({ψ y, r_xy} : Finset (Fin N)) ≠ {ψ x, r_xy} :=
            hPairRightInj hψy_ne_r hψx_ne_ψy.symm
          rw [hV2, hE2, Finset.card_singleton, Finset.card_insert_of_notMem hne1,
            Finset.card_pair hne2]; rfl
      · 
        obtain ⟨hUmy, hmy_ne_ψy⟩ := hSpy hsy
        have hc1_my : (U_rel (m_orig y)).card = 1 := by rw [hUmy]; rfl
        have hc2_r : (U_rel r_xy).card = 2 := by rw [hUr, Finset.card_pair hxy]
        have hh₀_ne_my : h₀ ≠ m_orig y := hNe_of_U (by rw [hUh₀, hUmy]; exact hy_ne_empty.symm)
        have hmy_ne_ψx : m_orig y ≠ ψ x := hNe_of_U (by rw [hUmy, hUψx]; exact hx_ne_y.symm)
        have hmy_ne_r : m_orig y ≠ r_xy := hNe_of_U (by rw [hUmy, hUr]; exact hxy_ne_y.symm)
        have hψx_ne_r : ψ x ≠ r_xy := hNe_of_U (by rw [hUψx, hUr]; exact hxy_ne_x.symm)
        have hψy_ne_r : ψ y ≠ r_xy := hNe_of_U (by rw [hUψy, hUr]; exact hxy_ne_y.symm)
        have hV : surf2Verts N
            [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}] =
            {h₀, m_orig y, ψ x, ψ y, r_xy} := by
          rw [hVertsCons, hVertsCons, hVertsSingle]
          ext z; simp; tauto
        have hE : surf2Edges N
            [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}] =
            {{h₀, m_orig y}, {h₀, ψ x}, {m_orig y, ψ x}} ∪
            ({{m_orig y, ψ x}, {m_orig y, r_xy}, {ψ x, r_xy}} ∪
             {{m_orig y, ψ y}, {m_orig y, r_xy}, {ψ y, r_xy}}) := by
          rw [hEdgesCons _ [_, _], hEdgesCons _ [_],
            hEdgesSingle hh₀_ne_my hh₀_ne_ψx hmy_ne_ψx,
            hEdgesSingle hmy_ne_ψx hmy_ne_r hψx_ne_r,
            hEdgesSingle hmy_ne_ψy hmy_ne_r hψy_ne_r]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · rw [hBiU3, hUh₀, hUmy, hUψx, Finset.empty_union, hU_yx]
          · rw [hBiU3, hUmy, hUψx, hUr, hU_x_xy, hU_y_xy]
          · rw [hBiU3, hUmy, hUψy, hUr, hU_y_xy, hU_y_xy]
        · rw [hV]; ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz | hz | hz | hz | hz, hc⟩ <;> rw [hz] at hc
            · exact hz
            · omega
            · omega
            · omega
            · omega
          · intro hz; rw [hz]; exact ⟨by simp, hc0_h₀⟩
        · intro w hw
          rw [hV]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeVerts]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hx_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hx_ne_y (hUmy ▸ hU).symm)
              · exact hz
              · exact False.elim (hx_ne_y (hUψy ▸ hU).symm)
              · exact False.elim (hxy_ne_x (hUr ▸ hU))
            · intro hz; rw [hz]; exact ⟨by simp, hUψx⟩
          · dsimp only [spokeVerts]
            simp only [hsy, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU ⊢
              · exact False.elim (hy_ne_empty (hUh₀ ▸ hU).symm)
              · exact Or.inl rfl
              · exact False.elim (hx_ne_y (hUψx ▸ hU))
              · exact Or.inr rfl
              · exact False.elim (hxy_ne_y (hUr ▸ hU))
            · rintro (hz | hz) <;> rw [hz]
              · exact ⟨by simp, hUmy⟩
              · exact ⟨by simp, hUψy⟩
        · intro w hw
          rw [hE]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeEdges]
            simp only [hsx, Bool.false_eq_true, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | ((he | he | he) | (he | he | he)), hU⟩ <;> rw [he] at hU
              · rw [hBiU2, hUh₀, hUmy, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU.symm)
              · exact he
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUmy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUψx, hUr, hU_x_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUmy, hUψy, Finset.union_idempotent] at hU
                exact False.elim (hx_ne_y hU.symm)
              · rw [hBiU2, hUmy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUψy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_x hU)
            · intro he; rw [he]; refine ⟨by simp, ?_⟩
              rw [hBiU2, hUh₀, hUψx, Finset.empty_union]
          · dsimp only [spokeEdges]
            simp only [hsy, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | ((he | he | he) | (he | he | he)), hU⟩ <;> rw [he] at hU ⊢
              · exact Or.inl rfl
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU; exact False.elim (hx_ne_y hU)
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUmy, hUψx, hU_yx] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUmy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUψx, hUr, hU_x_xy] at hU; exact False.elim (hxy_ne_y hU)
              · exact Or.inr rfl
              · rw [hBiU2, hUmy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUψy, hUr, hU_y_xy] at hU; exact False.elim (hxy_ne_y hU)
            · rintro (he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUh₀, hUmy, Finset.empty_union]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUmy, hUψy, Finset.union_idempotent]
        · have hV2 : (surf2Verts N
              [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}]).filter
              (fun z => U_rel z = {x, y}) = {r_xy} := by
            rw [hV]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU
              · exact False.elim (hxy_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hxy_ne_y (hUmy ▸ hU).symm)
              · exact False.elim (hxy_ne_x (hUψx ▸ hU).symm)
              · exact False.elim (hxy_ne_y (hUψy ▸ hU).symm)
              · exact hz
            · intro hz; rw [hz]; exact ⟨by simp, hUr⟩
          have hE2 : (surf2Edges N
              [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}]).filter
              (fun e => e.biUnion U_rel = {x, y}) =
              {{m_orig y, ψ x}, {m_orig y, r_xy}, {ψ x, r_xy}, {ψ y, r_xy}} := by
            rw [hE]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | ((he | he | he) | (he | he | he)), hU⟩ <;> rw [he] at hU ⊢
              · rw [hBiU2, hUh₀, hUmy, Finset.empty_union] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · rw [hBiU2, hUh₀, hUψx, Finset.empty_union] at hU
                exact False.elim (hxy_ne_x hU.symm)
              · exact Or.inl rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · rw [hBiU2, hUmy, hUψy, Finset.union_idempotent] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr rfl))
            · rintro (he | he | he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUmy, hUψx, hU_yx]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUmy, hUr, hU_y_xy]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUψx, hUr, hU_x_xy]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUψy, hUr, hU_y_xy]
          have hne_0 : ({m_orig y, ψ x} : Finset (Fin N)) ∉
              ({{m_orig y, r_xy}, {ψ x, r_xy}, {ψ y, r_xy}} : Finset (Finset (Fin N))) := by
            intro hm
            have hr_not : r_xy ∉ ({m_orig y, ψ x} : Finset (Fin N)) := by
              simp [hmy_ne_r.symm, hψx_ne_r.symm]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm | hm <;> (rw [hm] at hr_not; simp at hr_not)
          have hne_1 : ({m_orig y, r_xy} : Finset (Fin N)) ∉
              ({{ψ x, r_xy}, {ψ y, r_xy}} : Finset (Finset (Fin N))) := by
            simp [hPairRightInj hmy_ne_r hmy_ne_ψx, hPairRightInj hmy_ne_r hmy_ne_ψy]
          have hne_2 : ({ψ x, r_xy} : Finset (Fin N)) ≠ {ψ y, r_xy} :=
            hPairRightInj hψx_ne_r hψx_ne_ψy
          rw [hV2, hE2, Finset.card_singleton, Finset.card_insert_of_notMem hne_0,
            Finset.card_insert_of_notMem hne_1, Finset.card_pair hne_2]; rfl
      · 
        obtain ⟨hUmx, hmx_ne_ψx⟩ := hSpx hsx
        obtain ⟨hUmy, hmy_ne_ψy⟩ := hSpy hsy
        have hc1_mx : (U_rel (m_orig x)).card = 1 := by rw [hUmx]; rfl
        have hc1_my : (U_rel (m_orig y)).card = 1 := by rw [hUmy]; rfl
        have hh₀_ne_mx : h₀ ≠ m_orig x := hNe_of_U (by rw [hUh₀, hUmx]; exact hx_ne_empty.symm)
        have hh₀_ne_my : h₀ ≠ m_orig y := hNe_of_U (by rw [hUh₀, hUmy]; exact hy_ne_empty.symm)
        have hmx_ne_my : m_orig x ≠ m_orig y := hNe_of_U (by rw [hUmx, hUmy]; exact hx_ne_y)
        have hmx_ne_ψy : m_orig x ≠ ψ y := hNe_of_U (by rw [hUmx, hUψy]; exact hx_ne_y)
        have hψx_ne_my : ψ x ≠ m_orig y := hNe_of_U (by rw [hUψx, hUmy]; exact hx_ne_y)
        have hV : surf2Verts N
            [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}] =
            {h₀, m_orig x, ψ x, m_orig y, ψ y} := by
          rw [hVertsCons, hVertsCons, hVertsSingle]
          ext z; simp; tauto
        have hE : surf2Edges N
            [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}] =
            {{ψ x, ψ y}, {ψ x, m_orig y}, {ψ y, m_orig y}} ∪
            ({{ψ x, m_orig x}, {ψ x, m_orig y}, {m_orig x, m_orig y}} ∪
             {{h₀, m_orig x}, {h₀, m_orig y}, {m_orig x, m_orig y}}) := by
          rw [hEdgesCons _ [_, _], hEdgesCons _ [_],
            hEdgesSingle hψx_ne_ψy hψx_ne_my hmy_ne_ψy.symm,
            hEdgesSingle hmx_ne_ψx.symm hψx_ne_my hmx_ne_my,
            hEdgesSingle hh₀_ne_mx hh₀_ne_my hmx_ne_my]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · rw [hBiU3, hUψx, hUψy, hUmy, Finset.union_idempotent, hU_xy]
          · rw [hBiU3, hUψx, hUmx, hUmy, hU_xy, hU_x_xy]
          · rw [hBiU3, hUh₀, hUmx, hUmy, Finset.empty_union, hU_xy]
        · rw [hV]; ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz | hz | hz | hz | hz, hc⟩ <;> rw [hz] at hc
            · exact hz
            · omega
            · omega
            · omega
            · omega
          · intro hz; rw [hz]; exact ⟨by simp, hc0_h₀⟩
        · intro w hw
          rw [hV]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeVerts]
            simp only [hsx, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU ⊢
              · exact False.elim (hx_ne_empty (hUh₀ ▸ hU).symm)
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hx_ne_y (hUmy ▸ hU).symm)
              · exact False.elim (hx_ne_y (hUψy ▸ hU).symm)
            · rintro (hz | hz) <;> rw [hz]
              · exact ⟨by simp, hUmx⟩
              · exact ⟨by simp, hUψx⟩
          · dsimp only [spokeVerts]
            simp only [hsy, ↓reduceIte]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz | hz | hz | hz | hz, hU⟩ <;> rw [hz] at hU ⊢
              · exact False.elim (hy_ne_empty (hUh₀ ▸ hU).symm)
              · exact False.elim (hx_ne_y (hUmx ▸ hU))
              · exact False.elim (hx_ne_y (hUψx ▸ hU))
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (hz | hz) <;> rw [hz]
              · exact ⟨by simp, hUmy⟩
              · exact ⟨by simp, hUψy⟩
        · intro w hw
          rw [hE]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]
          · dsimp only [spokeEdges]
            simp only [hsx, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | ((he | he | he) | (he | he | he)), hU⟩ <;> rw [he] at hU ⊢
              · rw [hBiU2, hUψx, hUψy, hU_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUψx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUψy, hUmy, Finset.union_idempotent] at hU
                exact False.elim (hx_ne_y hU.symm)
              · exact Or.inr (Finset.pair_comm (ψ x) (m_orig x))
              · rw [hBiU2, hUψx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_x hU)
              · rw [hBiU2, hUmx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_x hU)
              · exact Or.inl rfl
              · rw [hBiU2, hUh₀, hUmy, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU.symm)
              · rw [hBiU2, hUmx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_x hU)
            · rintro (he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUh₀, hUmx, Finset.empty_union]
              · refine ⟨by simp [Finset.pair_comm], ?_⟩
                rw [hBiU2, hUmx, hUψx, Finset.union_idempotent]
          · dsimp only [spokeEdges]
            simp only [hsy, ↓reduceIte]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | ((he | he | he) | (he | he | he)), hU⟩ <;> rw [he] at hU ⊢
              · rw [hBiU2, hUψx, hUψy, hU_xy] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUψx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_y hU)
              · exact Or.inr (Finset.pair_comm (ψ y) (m_orig y))
              · rw [hBiU2, hUψx, hUmx, Finset.union_idempotent] at hU
                exact False.elim (hx_ne_y hU)
              · rw [hBiU2, hUψx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUmx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_y hU)
              · rw [hBiU2, hUh₀, hUmx, Finset.empty_union] at hU
                exact False.elim (hx_ne_y hU)
              · exact Or.inl rfl
              · rw [hBiU2, hUmx, hUmy, hU_xy] at hU; exact False.elim (hxy_ne_y hU)
            · rintro (he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUh₀, hUmy, Finset.empty_union]
              · refine ⟨by simp [Finset.pair_comm], ?_⟩
                rw [hBiU2, hUmy, hUψy, Finset.union_idempotent]
        · have hV2 : (surf2Verts N
              [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}]).filter
              (fun z => U_rel z = {x, y}) = ∅ := by
            rw [hV]; ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (hz | hz | hz | hz | hz) hU <;> rw [hz] at hU
            · exact hxy_ne_empty (hUh₀ ▸ hU).symm
            · exact hxy_ne_x (hUmx ▸ hU).symm
            · exact hxy_ne_x (hUψx ▸ hU).symm
            · exact hxy_ne_y (hUmy ▸ hU).symm
            · exact hxy_ne_y (hUψy ▸ hU).symm
          have hE2 : (surf2Edges N
              [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}]).filter
              (fun e => e.biUnion U_rel = {x, y}) =
              {{m_orig x, m_orig y}, {ψ x, ψ y}, {ψ x, m_orig y}} := by
            rw [hE]; ext e
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨(he | he | he) | ((he | he | he) | (he | he | he)), hU⟩ <;> rw [he] at hU ⊢
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · rw [hBiU2, hUψy, hUmy, Finset.union_idempotent] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · rw [hBiU2, hUψx, hUmx, Finset.union_idempotent] at hU
                exact False.elim (hxy_ne_x hU.symm)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
              · rw [hBiU2, hUh₀, hUmx, Finset.empty_union] at hU
                exact False.elim (hxy_ne_x hU.symm)
              · rw [hBiU2, hUh₀, hUmy, Finset.empty_union] at hU
                exact False.elim (hxy_ne_y hU.symm)
              · exact Or.inl rfl
            · rintro (he | he | he) <;> rw [he]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUmx, hUmy, hU_xy]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUψx, hUψy, hU_xy]
              · refine ⟨by simp, ?_⟩; rw [hBiU2, hUψx, hUmy, hU_xy]
          have hne_0 : ({m_orig x, m_orig y} : Finset (Fin N)) ∉
              ({{ψ x, ψ y}, {ψ x, m_orig y}} : Finset (Finset (Fin N))) := by
            intro hm
            have hmx_in : m_orig x ∈ ({m_orig x, m_orig y} : Finset (Fin N)) :=
              Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm
            · rw [hm] at hmx_in; simp [hmx_ne_ψx, hmx_ne_ψy] at hmx_in
            · rw [hm] at hmx_in; simp [hmx_ne_ψx, hmx_ne_my] at hmx_in
          have hne_1 : ({ψ x, ψ y} : Finset (Fin N)) ≠ {ψ x, m_orig y} := by
            rw [Finset.pair_comm (ψ x) (ψ y), Finset.pair_comm (ψ x) (m_orig y)]
            exact hPairRightInj hψx_ne_ψy.symm hmy_ne_ψy.symm
          rw [hV2, hE2, Finset.card_empty, Finset.card_insert_of_notMem hne_0,
            Finset.card_pair hne_1]; rfl

  
  
  
  have hFindFin_some : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α) (i : Fin l.length),
      kstFindFin l x = some i → l[i.val]'i.isLt = x := by
    intro α _ l x i hfind
    unfold kstFindFin at hfind
    have hbeq := List.find?_some hfind
    exact beq_iff_eq.mp hbeq
  have hFindFin_getElem : ∀ {α : Type} [DecidableEq α] (l : List α), l.Nodup →
      ∀ (i : Fin l.length), kstFindFin l (l[i.val]'i.isLt) = some i := by
    intro α _ l hl i
    unfold kstFindFin
    have hisSome : ((List.finRange l.length).find?
        (fun k => l[k.val]'k.isLt == l[i.val]'i.isLt)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨i, List.mem_finRange i, beq_self_eq_true _⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hisSome
    have hbeq := List.find?_some hk
    have heq : l[k.val]'k.isLt = l[i.val]'i.isLt := beq_iff_eq.mp hbeq
    have hval : k.val = i.val := (hl.getElem_inj_iff).mp heq
    exact hk.trans (congrArg some (Fin.ext hval))
  have hFindFin_of_mem : ∀ {α : Type} [DecidableEq α] {l : List α} {x : α},
      l.Nodup → x ∈ l → ∃ i : Fin l.length, kstFindFin l x = some i := by
    intro α _ l x hl hx
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨n, hn⟩, hFindFin_getElem l hl ⟨n, hn⟩⟩
  have hFlatMapFilter : ∀ {α β : Type} (xs : List α) (p : α → Bool) (g : α → List β),
      (∀ x ∈ xs, p x = false → g x = []) →
      xs.flatMap g = (xs.filter p).flatMap g := by
    intro α β xs p g hzero
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases hpx : p x
        · have hnp : ¬ (p x = true) := by rw [hpx]; decide
          rw [List.flatMap_cons, List.filter_cons_of_neg hnp,
            hzero x (by simp) hpx, List.nil_append]
          exact ih (fun y hy => hzero y (List.mem_cons_of_mem x hy))
        · rw [List.flatMap_cons, List.filter_cons_of_pos hpx, List.flatMap_cons]
          exact congrArg (g x ++ ·) (ih (fun y hy => hzero y (List.mem_cons_of_mem x hy)))
  have hFlatMapCongr : ∀ {α β : Type} (xs : List α) (g₁ g₂ : α → List β),
      (∀ x ∈ xs, g₁ x = g₂ x) → xs.flatMap g₁ = xs.flatMap g₂ := by
    intro α β xs g₁ g₂ hfg
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.flatMap_cons, hfg x (by simp)]
        exact congrArg (g₂ x ++ ·) (ih (fun y hy => hfg y (List.mem_cons_of_mem x hy)))
  have hOrientFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    cases posPar
    · ext y; simp [kstOrientFix, zhTetFinset]; tauto
    · rfl
  have hTri_bac : ∀ {α : Type} [DecidableEq α] (a b c : α), ({b, a, c} : Finset α) = {a, b, c} := by
    intro _ _ a b c; ext; simp; tauto
  have hTri_acb : ∀ {α : Type} [DecidableEq α] (a b c : α), ({a, c, b} : Finset α) = {a, b, c} := by
    intro _ _ a b c; ext; simp; tauto
  have hTri_bca : ∀ {α : Type} [DecidableEq α] (a b c : α), ({b, c, a} : Finset α) = {a, b, c} := by
    intro _ _ a b c; ext; simp; tauto
  have hTri_cab : ∀ {α : Type} [DecidableEq α] (a b c : α), ({c, a, b} : Finset α) = {a, b, c} := by
    intro _ _ a b c; ext; simp; tauto
  have hTri_cba : ∀ {α : Type} [DecidableEq α] (a b c : α), ({c, b, a} : Finset α) = {a, b, c} := by
    intro _ _ a b c; ext; simp; tauto
  have hSdiffPoly : ∀ {N : ℕ} (z : Fin N) (S₀ : Finset (Fin N)),
      z ∉ S₀ → (insert z S₀) \ {z} = S₀ := by
    intro N z S₀ hz_not
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hz_not]
  have hPrismB0 : ∀ {N : ℕ} (z B₁ B₂ T₀ T₁ T₂ : Fin N),
      z ≠ B₁ → z ≠ B₂ → z ≠ T₀ → z ≠ T₁ → z ≠ T₂ →
      (([{z, B₁, B₂, T₂}, {z, B₁, T₂, T₁}, {z, T₀, T₁, T₂}] :
          List (Finset (Fin N))).filter
        (fun F => decide (z ∈ F))).map (fun F => F \ {z}) =
      [{B₁, B₂, T₂}, {B₁, T₂, T₁}, {T₀, T₁, T₂}] := by
    intro N z B₁ B₂ T₀ T₁ T₂ h1 h2 h3 h4 h5
    have hz1 : z ∉ ({B₁, B₂, T₂} : Finset _) := by simp [h1, h2, h5]
    have hz2 : z ∉ ({B₁, T₂, T₁} : Finset _) := by simp [h1, h5, h4]
    have hz3 : z ∉ ({T₀, T₁, T₂} : Finset _) := by simp [h3, h4, h5]
    simp [hSdiffPoly z _ hz1, hSdiffPoly z _ hz2, hSdiffPoly z _ hz3]
  have hPrismB1 : ∀ {N : ℕ} (z B₀ B₂ T₀ T₁ T₂ : Fin N),
      z ≠ B₀ → z ≠ B₂ → z ≠ T₀ → z ≠ T₁ → z ≠ T₂ →
      (([{B₀, z, B₂, T₂}, {B₀, z, T₂, T₁}, {B₀, T₀, T₁, T₂}] :
          List (Finset (Fin N))).filter
        (fun F => decide (z ∈ F))).map (fun F => F \ {z}) =
      [{B₀, B₂, T₂}, {B₀, T₂, T₁}] := by
    intro N z B₀ B₂ T₀ T₁ T₂ h0 h2 h3 h4 h5
    have hins1 : ({B₀, z, B₂, T₂} : Finset _) = insert z {B₀, B₂, T₂} := by ext q; simp; tauto
    have hins2 : ({B₀, z, T₂, T₁} : Finset _) = insert z {B₀, T₂, T₁} := by ext q; simp; tauto
    have hz1 : z ∉ ({B₀, B₂, T₂} : Finset _) := by simp [h0, h2, h5]
    have hz2 : z ∉ ({B₀, T₂, T₁} : Finset _) := by simp [h0, h5, h4]
    have hz3 : z ∉ ({B₀, T₀, T₁, T₂} : Finset _) := by simp [h0, h3, h4, h5]
    rw [hins1, hins2]
    simp [hz3, hSdiffPoly z _ hz1, hSdiffPoly z _ hz2]
  have hPrismB2 : ∀ {N : ℕ} (z B₀ B₁ T₀ T₁ T₂ : Fin N),
      z ≠ B₀ → z ≠ B₁ → z ≠ T₀ → z ≠ T₁ → z ≠ T₂ →
      (([{B₀, B₁, z, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}] :
          List (Finset (Fin N))).filter
        (fun F => decide (z ∈ F))).map (fun F => F \ {z}) =
      [{B₀, B₁, T₂}] := by
    intro N z B₀ B₁ T₀ T₁ T₂ h0 h1 h3 h4 h5
    have hins1 : ({B₀, B₁, z, T₂} : Finset _) = insert z {B₀, B₁, T₂} := by ext q; simp; tauto
    have hz1 : z ∉ ({B₀, B₁, T₂} : Finset _) := by simp [h0, h1, h5]
    have hz2 : z ∉ ({B₀, B₁, T₂, T₁} : Finset _) := by simp [h0, h1, h5, h4]
    have hz3 : z ∉ ({B₀, T₀, T₁, T₂} : Finset _) := by simp [h0, h3, h4, h5]
    rw [hins1]
    simp [hz2, hz3, hSdiffPoly z _ hz1]
  have hPrismT0 : ∀ {N : ℕ} (z B₀ B₁ B₂ T₁ T₂ : Fin N),
      z ≠ B₀ → z ≠ B₁ → z ≠ B₂ → z ≠ T₁ → z ≠ T₂ →
      (([{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, z, T₁, T₂}] :
          List (Finset (Fin N))).filter
        (fun F => decide (z ∈ F))).map (fun F => F \ {z}) =
      [{B₀, T₁, T₂}] := by
    intro N z B₀ B₁ B₂ T₁ T₂ h0 h1 h2 h4 h5
    have hins3 : ({B₀, z, T₁, T₂} : Finset _) = insert z {B₀, T₁, T₂} := by ext q; simp; tauto
    have hz1 : z ∉ ({B₀, B₁, B₂, T₂} : Finset _) := by simp [h0, h1, h2, h5]
    have hz2 : z ∉ ({B₀, B₁, T₂, T₁} : Finset _) := by simp [h0, h1, h5, h4]
    have hz3 : z ∉ ({B₀, T₁, T₂} : Finset _) := by simp [h0, h4, h5]
    rw [hins3]
    simp [hz1, hz2, hSdiffPoly z _ hz3]
  have hPrismT1 : ∀ {N : ℕ} (z B₀ B₁ B₂ T₀ T₂ : Fin N),
      z ≠ B₀ → z ≠ B₁ → z ≠ B₂ → z ≠ T₀ → z ≠ T₂ →
      (([{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, z}, {B₀, T₀, z, T₂}] :
          List (Finset (Fin N))).filter
        (fun F => decide (z ∈ F))).map (fun F => F \ {z}) =
      [{B₀, B₁, T₂}, {B₀, T₀, T₂}] := by
    intro N z B₀ B₁ B₂ T₀ T₂ h0 h1 h2 h3 h5
    have hins2 : ({B₀, B₁, T₂, z} : Finset _) = insert z {B₀, B₁, T₂} := by ext q; simp; tauto
    have hins3 : ({B₀, T₀, z, T₂} : Finset _) = insert z {B₀, T₀, T₂} := by ext q; simp; tauto
    have hz1 : z ∉ ({B₀, B₁, B₂, T₂} : Finset _) := by simp [h0, h1, h2, h5]
    have hz2 : z ∉ ({B₀, B₁, T₂} : Finset _) := by simp [h0, h1, h5]
    have hz3 : z ∉ ({B₀, T₀, T₂} : Finset _) := by simp [h0, h3, h5]
    rw [hins2, hins3]
    simp [hz1, hSdiffPoly z _ hz2, hSdiffPoly z _ hz3]
  have hSort1 : ∀ {n : ℕ} (L : List (Fin n)) (v₀ : Fin n),
      L.Nodup → (∀ v, v ∈ L ↔ v = v₀) → L = [v₀] := by
    intro n L v₀ hnd hmem
    have htf : L.toFinset = {v₀} := by ext v; simp [hmem]
    have hlen : L.length = 1 := by
      rw [← List.toFinset_card_of_nodup hnd, htf, Finset.card_singleton]
    rcases L with _ | ⟨x, _ | _⟩
    · simp at hlen
    · rw [(hmem x).mp (by simp)]
    · simp at hlen
  have hSort2 : ∀ {n : ℕ} (L : List (Fin n)) (v₀ v₁ : Fin n),
      L.Nodup → List.Pairwise (· < ·) L → v₀ < v₁ →
      (∀ v, v ∈ L ↔ v = v₀ ∨ v = v₁) → L = [v₀, v₁] := by
    intro n L v₀ v₁ hnd hpw hlt hmem
    have htf : L.toFinset = {v₀, v₁} := by ext v; simp [hmem]
    have hlen : L.length = 2 := by
      rw [← List.toFinset_card_of_nodup hnd, htf, Finset.card_pair (ne_of_lt hlt)]
    rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hx := (hmem x).mp (by simp)
      have hy := (hmem y).mp (by simp)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (lt_irrefl _ hxy)
      · rfl
      · exact False.elim (lt_asymm hlt hxy)
      · exact False.elim (lt_irrefl _ hxy)
    · simp at hlen
  have hSort3 : ∀ {n : ℕ} (L : List (Fin n)) (v₀ v₁ v₂ : Fin n),
      L.Nodup → List.Pairwise (· < ·) L → v₀ < v₁ → v₁ < v₂ →
      (∀ v, v ∈ L ↔ v = v₀ ∨ v = v₁ ∨ v = v₂) → L = [v₀, v₁, v₂] := by
    intro n L v₀ v₁ v₂ hnd hpw h01 h12 hmem
    have h02 : v₀ < v₂ := lt_trans h01 h12
    have htf : L.toFinset = {v₀, v₁, v₂} := by ext v; simp [hmem]
    have hlen : L.length = 3 := by
      rw [← List.toFinset_card_of_nodup hnd, htf,
        Finset.card_insert_of_notMem (by simp [ne_of_lt h01, ne_of_lt h02]),
        Finset.card_pair (ne_of_lt h12)]
    rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · obtain ⟨hx_lt, hpw_yw⟩ := List.pairwise_cons.mp hpw
      have hxy : x < y := hx_lt y (by simp)
      have hyw : y < w := (List.pairwise_cons.mp hpw_yw).1 w (by simp)
      have hx := (hmem x).mp (by simp)
      have hy := (hmem y).mp (by simp)
      have hw := (hmem w).mp (by simp)
      rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_asymm h01 hyw)
      · exact False.elim (lt_irrefl _ hyw)
      · rfl
      · exact False.elim (lt_asymm h02 hyw)
      · exact False.elim (lt_asymm h12 hyw)
      · exact False.elim (lt_irrefl _ hyw)
      · exact False.elim (lt_asymm h01 hxy)
      · exact False.elim (lt_asymm h01 hxy)
      · exact False.elim (lt_asymm h01 hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_asymm h02 hyw)
      · exact False.elim (lt_asymm h12 hyw)
      · exact False.elim (lt_irrefl _ hyw)
      · exact False.elim (lt_asymm h02 hxy)
      · exact False.elim (lt_asymm h02 hxy)
      · exact False.elim (lt_asymm h02 hxy)
      · exact False.elim (lt_asymm h12 hxy)
      · exact False.elim (lt_asymm h12 hxy)
      · exact False.elim (lt_asymm h12 hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_irrefl _ hxy)
    · simp at hlen

  
  
  
  intro M u c hFC1 hNe _hIso
  dsimp only [kstCutMan]
  intro z hz_cut
  have hNodup_M : (M.tets.map zhTetFinset).Nodup := hFC1.2.1
  have hCard4_M : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
  have hOrigNodup : (kstOrigVerts M u c).Nodup :=
    (List.nodup_finRange M.n).filter _
  have hCutNodup : (kstCutEdges M u c).Nodup := by
    refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a₀ _
      exact (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2)
    · refine (List.nodup_finRange M.n).imp ?_
      intro a₁ a₂ hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨b₁, _, heq₁⟩
      rcases List.mem_map.mp hp₂ with ⟨b₂, _, heq₂⟩
      exact hne ((congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm)
  have hCutMemProp : ∀ ab ∈ kstCutEdges M u c,
      u ab.1 < c ∧ c < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
    intro ab hab
    unfold kstCutEdges at hab
    rw [List.mem_filter] at hab
    exact @of_decide_eq_true _ (Classical.propDecidable _) hab.2
  have hSuppPkg : ∃ suppRaw : Fin (kstNumVerts M u c) → Finset (Fin M.n),
      Function.Injective suppRaw ∧
      (∀ (ab : Fin M.n × Fin M.n) (idx : Fin (kstNumVerts M u c)),
        kstCutIdx M u c ab = some idx →
        suppRaw idx = {ab.1, ab.2} ∧ kstIsCut M u c idx = true) ∧
      (∀ (v : Fin M.n) (idx : Fin (kstNumVerts M u c)),
        kstOrigIdx M u c v = some idx →
        suppRaw idx = {v} ∧ kstIsCut M u c idx = false) := by
    let sRaw : Fin (kstNumVerts M u c) → Finset (Fin M.n) := fun y =>
      if hy : y.val < (kstCutEdges M u c).length then
        let ab := (kstCutEdges M u c)[y.val]'hy
        {ab.1, ab.2}
      else
        have hy' : y.val - (kstCutEdges M u c).length < (kstOrigVerts M u c).length := by
          have := y.isLt; dsimp [kstNumVerts] at this; omega
        {(kstOrigVerts M u c)[y.val - (kstCutEdges M u c).length]'hy'}
    refine ⟨sRaw, ?_, ?_, ?_⟩
    · intro y₁ y₂ hEq
      dsimp only [sRaw] at hEq
      split_ifs at hEq with hy₁ hy₂ hy₂'
      · set ab₁ := (kstCutEdges M u c)[y₁.val]'hy₁
        set ab₂ := (kstCutEdges M u c)[y₂.val]'hy₂
        have hab₁ := hCutMemProp ab₁ (List.getElem_mem hy₁)
        have hab₂ := hCutMemProp ab₂ (List.getElem_mem hy₂)
        have ha₁_in : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) :=
          hEq ▸ Finset.mem_insert_self _ _
        have hb₁_in : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in hb₁_in
        have ha_eq : ab₁.1 = ab₂.1 := by
          rcases ha₁_in with h1 | h2
          · exact h1
          · linarith [hab₁.1, h2 ▸ hab₂.2.1]
        have hb_eq : ab₁.2 = ab₂.2 := by
          rcases hb₁_in with h1 | h2
          · linarith [hab₁.2.1, h1 ▸ hab₂.1]
          · exact h2
        have hab_eq : ab₁ = ab₂ := Prod.ext ha_eq hb_eq
        exact Fin.ext ((hCutNodup.getElem_inj_iff).mp hab_eq)
      · set ab₁ := (kstCutEdges M u c)[y₁.val]'hy₁
        have hab₁ := hCutMemProp ab₁ (List.getElem_mem hy₁)
        have hne : ab₁.1 ≠ ab₁.2 := fun h => by linarith [hab₁.1, h ▸ hab₁.2.1]
        have hc := congrArg Finset.card hEq
        rw [Finset.card_pair hne, Finset.card_singleton] at hc
        omega
      · set ab₂ := (kstCutEdges M u c)[y₂.val]'hy₂'
        have hab₂ := hCutMemProp ab₂ (List.getElem_mem hy₂')
        have hne : ab₂.1 ≠ ab₂.2 := fun h => by linarith [hab₂.1, h ▸ hab₂.2.1]
        have hc := congrArg Finset.card hEq
        rw [Finset.card_singleton, Finset.card_pair hne] at hc
        omega
      · have hv_eq := Finset.singleton_injective hEq
        have hsub_eq := (hOrigNodup.getElem_inj_iff).mp hv_eq
        exact Fin.ext (by omega)
    · intro ab idx hidx
      unfold kstCutIdx at hidx
      cases hfind : kstFindFin (kstCutEdges M u c) ab with
      | none => simp [hfind] at hidx
      | some i =>
          simp only [hfind, Option.some.injEq] at hidx
          rw [← hidx]
          have hab_eq := hFindFin_some (kstCutEdges M u c) ab i hfind
          refine ⟨?_, decide_eq_true i.isLt⟩
          dsimp only [sRaw]
          simp only [i.isLt, ↓reduceDIte, hab_eq]
    · intro v idx hidx
      unfold kstOrigIdx at hidx
      cases hfind : kstFindFin (kstOrigVerts M u c) v with
      | none => simp [hfind] at hidx
      | some j =>
          simp only [hfind, Option.some.injEq] at hidx
          rw [← hidx]
          have hv_eq := hFindFin_some (kstOrigVerts M u c) v j hfind
          have hnot_lt : ¬ ((kstCutEdges M u c).length + j.val < (kstCutEdges M u c).length) := by
            omega
          refine ⟨?_, decide_eq_false hnot_lt⟩
          dsimp only [sRaw]
          simp only [hnot_lt, ↓reduceDIte]
          have hidx_eq : (kstCutEdges M u c).length + j.val - (kstCutEdges M u c).length = j.val :=
            Nat.add_sub_cancel_left _ _
          simp only [hidx_eq, hv_eq]
  obtain ⟨suppRaw, _hSuppInj, hSuppCut, hSuppOrig⟩ := hSuppPkg
  have hOrigIdx_of_gt : ∀ (v : Fin M.n), c < u v →
      ∃ idx : Fin (kstNumVerts M u c), kstOrigIdx M u c v = some idx := by
    intro v hv
    have hmem : v ∈ kstOrigVerts M u c := by
      unfold kstOrigVerts
      rw [List.mem_filter]
      exact ⟨List.mem_finRange v, @decide_eq_true _ (Classical.propDecidable _) hv⟩
    obtain ⟨j, hj⟩ := hFindFin_of_mem hOrigNodup hmem
    exact ⟨_, by unfold kstOrigIdx; rw [hj]⟩
  have hCutIdx_of_edge : ∀ (x y : Fin M.n),
      u x < c → c < u y → (∃ t ∈ M.tets, x ∈ zhTetFinset t ∧ y ∈ zhTetFinset t) →
      ∃ idx : Fin (kstNumVerts M u c), kstCutIdx M u c (x, y) = some idx := by
    intro x y hx hy ht
    have hmem : (x, y) ∈ kstCutEdges M u c := by
      unfold kstCutEdges
      rw [List.mem_filter]
      refine ⟨List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
        List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩,
        @decide_eq_true _ (Classical.propDecidable _) ⟨hx, hy, ht⟩⟩
    obtain ⟨i, hi⟩ := hFindFin_of_mem hCutNodup hmem
    exact ⟨_, by unfold kstCutIdx; rw [hi]⟩

  
  have hz_lt : z.val < (kstCutEdges M u c).length := of_decide_eq_true hz_cut
  let iz : Fin (kstCutEdges M u c).length := ⟨z.val, hz_lt⟩
  let ab := (kstCutEdges M u c)[z.val]'hz_lt
  let a : Fin M.n := ab.1
  let b : Fin M.n := ab.2
  have hCutIdx_ab : kstCutIdx M u c (a, b) = some z := by
    unfold kstCutIdx
    have hfind := hFindFin_getElem (kstCutEdges M u c) hCutNodup iz
    change kstFindFin (kstCutEdges M u c) (a, b) = some iz at hfind
    rw [hfind]
  have hSupp_z : suppRaw z = {a, b} := (hSuppCut (a, b) z hCutIdx_ab).1
  obtain ⟨hua, hub, t₀, ht₀_mem, ha_t₀, hb_t₀⟩ := hCutMemProp ab (List.getElem_mem hz_lt)
  change u a < c at hua
  change c < u b at hub
  change a ∈ zhTetFinset t₀ at ha_t₀
  change b ∈ zhTetFinset t₀ at hb_t₀
  have hab_ne : a ≠ b := fun heq => by rw [heq] at hua; linarith

  
  let U_rel : Fin (kstNumVerts M u c) → Finset (Fin M.n) := fun y => suppRaw y \ {a, b}
  have hUz : U_rel z = ∅ := by
    dsimp only [U_rel]
    rw [hSupp_z, Finset.sdiff_self]
  obtain ⟨h₀, hh₀_idx⟩ := hOrigIdx_of_gt b hub
  obtain ⟨hSupp_h₀, hIsCut_h₀⟩ := hSuppOrig b h₀ hh₀_idx
  have hUh₀ : U_rel h₀ = ∅ := by
    dsimp only [U_rel]
    rw [hSupp_h₀]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨hv, hnot⟩
    exact hnot (Or.inr hv)
  have hz_ne_h₀ : z ≠ h₀ := fun heq => by
    rw [heq, hIsCut_h₀] at hz_cut
    cases hz_cut
  have hz_ne_of_U_ne : ∀ y : Fin (kstNumVerts M u c), U_rel y ≠ ∅ → z ≠ y :=
    fun _ hUy heq => hUy (heq ▸ hUz)
  let isSp : Fin M.n → Bool := fun w => @decide (c < u w ∧ b < w) (Classical.propDecidable _)
  let m_orig : Fin M.n → Fin (kstNumVerts M u c) := fun w => (kstOrigIdx M u c w).getD h₀
  let ψ : Fin M.n → Fin (kstNumVerts M u c) := fun w =>
    if @decide (u w < c) (Classical.propDecidable _) then
      (kstCutIdx M u c (w, b)).getD h₀
    else
      (kstCutIdx M u c (a, w)).getD h₀
  let T_ab := M.tets.filter (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))
  let sectors : List (Finset (Fin M.n)) := T_ab.map (fun t => zhTetFinset t \ {a, b})

  have hSecNe : sectors ≠ [] := by
    have ht₀_Tab : t₀ ∈ T_ab :=
      List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true ⟨ha_t₀, hb_t₀⟩⟩
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨t₀, ht₀_Tab, rfl⟩)
  have hInsAB : ∀ t ∈ T_ab, insert a (insert b (zhTetFinset t \ {a, b})) = zhTetFinset t := by
    intro t ht
    obtain ⟨_, hab_in⟩ := List.mem_filter.mp ht
    obtain ⟨ha_in, hb_in⟩ := of_decide_eq_true hab_in
    ext v
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨hv, _⟩)
      · exact ha_in
      · exact hb_in
      · exact hv
    · intro hv
      by_cases hva : v = a
      · exact Or.inl hva
      · by_cases hvb : v = b
        · exact Or.inr (Or.inl hvb)
        · exact Or.inr (Or.inr ⟨hv, by simp [hva, hvb]⟩)
  have hSecNodup : sectors.Nodup := by
    have hMapEq : sectors.map (fun S => insert a (insert b S)) =
        (M.tets.map zhTetFinset).filter (fun s => decide (a ∈ s ∧ b ∈ s)) := by
      dsimp only [sectors, T_ab]
      rw [List.map_map, List.filter_map]
      apply List.map_congr_left
      intro t ht
      exact hInsAB t ht
    have hMapNd : (sectors.map (fun S => insert a (insert b S))).Nodup := by
      rw [hMapEq]
      exact hNodup_M.filter _
    exact List.Nodup.of_map _ hMapNd
  have hSecCard2 : ∀ S ∈ sectors, S.card = 2 := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨t, ht_Tab, rfl⟩
    obtain ⟨ht_M, hab_in⟩ := List.mem_filter.mp ht_Tab
    obtain ⟨ha_in, hb_in⟩ := of_decide_eq_true hab_in
    have hsub : ({a, b} : Finset (Fin M.n)) ⊆ zhTetFinset t :=
      Finset.insert_subset_iff.mpr ⟨ha_in, Finset.singleton_subset_iff.mpr hb_in⟩
    rw [Finset.card_sdiff_of_subset hsub, hCard4_M t ht_M, Finset.card_pair hab_ne]

  
  have hW_lt : ∀ t ∈ T_ab, ∀ w ∈ zhTetFinset t \ {a, b}, u w < c →
      kstCutIdx M u c (w, b) = some (ψ w) ∧ U_rel (ψ w) = {w} ∧ isSp w = false := by
    intro t ht_Tab w hw huw
    obtain ⟨ht_M, hab_in⟩ := List.mem_filter.mp ht_Tab
    obtain ⟨_, hb_in⟩ := of_decide_eq_true hab_in
    obtain ⟨hw_in, hw_not_ab⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not_ab
    obtain ⟨idx, hidx⟩ := hCutIdx_of_edge w b huw hub ⟨t, ht_M, hw_in, hb_in⟩
    have hψ_eq : ψ w = idx := by
      dsimp only [ψ]
      have hdec : @decide (u w < c) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) huw
      simp only [hdec, ↓reduceIte, hidx]
      rfl
    rw [hψ_eq]
    have hsupp := (hSuppCut (w, b) idx hidx).1
    refine ⟨hidx, ?_, ?_⟩
    · dsimp only [U_rel]
      rw [hsupp]
      ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right (fun hvb => h2 (Or.inr hvb)),
             fun hv => by rw [hv]; exact ⟨Or.inl rfl, by simp [hw_not_ab.1, hw_not_ab.2]⟩⟩
    · dsimp only [isSp]
      exact @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.1])
  have hW_gt : ∀ t ∈ T_ab, ∀ w ∈ zhTetFinset t \ {a, b}, c < u w →
      kstCutIdx M u c (a, w) = some (ψ w) ∧
      kstOrigIdx M u c w = some (m_orig w) ∧
      U_rel (ψ w) = {w} ∧
      U_rel (m_orig w) = {w} ∧
      m_orig w ≠ ψ w ∧
      (isSp w = true ↔ b < w) := by
    intro t ht_Tab w hw huw
    obtain ⟨ht_M, hab_in⟩ := List.mem_filter.mp ht_Tab
    obtain ⟨ha_in, _⟩ := of_decide_eq_true hab_in
    obtain ⟨hw_in, hw_not_ab⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not_ab
    obtain ⟨idx_c, hidx_c⟩ := hCutIdx_of_edge a w hua huw ⟨t, ht_M, ha_in, hw_in⟩
    obtain ⟨idx_o, hidx_o⟩ := hOrigIdx_of_gt w huw
    have hψ_eq : ψ w = idx_c := by
      dsimp only [ψ]
      have hdec : @decide (u w < c) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (by linarith)
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hidx_c]
      rfl
    have hm_eq : m_orig w = idx_o := by
      dsimp only [m_orig]
      rw [hidx_o]; rfl
    rw [hψ_eq, hm_eq]
    obtain ⟨hsupp_c, hcut_c⟩ := hSuppCut (a, w) idx_c hidx_c
    obtain ⟨hsupp_o, hcut_o⟩ := hSuppOrig w idx_o hidx_o
    refine ⟨hidx_c, hidx_o, ?_, ?_, ?_, ?_⟩
    · dsimp only [U_rel]
      rw [hsupp_c]
      ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left (fun hva => h2 (Or.inl hva)),
             fun hv => by rw [hv]; exact ⟨Or.inr rfl, by simp [hw_not_ab.1, hw_not_ab.2]⟩⟩
    · dsimp only [U_rel]
      rw [hsupp_o]
      ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, _⟩ => h1,
             fun hv => by rw [hv]; exact ⟨rfl, by simp [hw_not_ab.1, hw_not_ab.2]⟩⟩
    · intro heq
      rw [heq, hcut_c] at hcut_o
      cases hcut_o
    · dsimp only [isSp]
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
      exact ⟨fun h => h.2, fun hbw => ⟨huw, hbw⟩⟩
  have hVertsW : ∀ S ∈ sectors, ∀ w ∈ S,
      U_rel (ψ w) = {w} ∧ (isSp w = true → U_rel (m_orig w) = {w} ∧ m_orig w ≠ ψ w) := by
    intro S hS w hw
    rcases List.mem_map.mp hS with ⟨t, ht_Tab, rfl⟩
    rcases lt_trichotomy (u w) c with hlt | heq | hgt
    · obtain ⟨_, hUψ, hsp_f⟩ := hW_lt t ht_Tab w hw hlt
      exact ⟨hUψ, fun hsp => by rw [hsp_f] at hsp; cases hsp⟩
    · exact False.elim (hNe w heq)
    · obtain ⟨_, _, hUψ, hUm, hm_ne, _⟩ := hW_gt t ht_Tab w hw hgt
      exact ⟨hUψ, fun _ => ⟨hUm, hm_ne⟩⟩
  
  let emitSet : Finset (Fin M.n) → List (Finset (Fin (kstNumVerts M u c))) := fun s =>
    let A := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _))
    let Bp := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _))
    match A, Bp with
    | [a₀, a₁, a₂], [b'] =>
        match kstCutIdx M u c (a₀, b'), kstCutIdx M u c (a₁, b'),
              kstCutIdx M u c (a₂, b'), kstOrigIdx M u c b' with
        | some e₀, some e₁, some e₂, some zb => [{e₀, e₁, e₂, zb}]
        | _, _, _, _ => []
    | [a'], [b₀, b₁, b₂] =>
        match kstCutIdx M u c (a', b₀), kstCutIdx M u c (a', b₁),
              kstCutIdx M u c (a', b₂),
              kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
        | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
            [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}]
        | _, _, _, _, _, _ => []
    | [a₀, a₁], [b₀, b₁] =>
        match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
              kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
        | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
            [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}]
        | _, _, _, _, _, _ => []
    | _, _ => []
  let secTris : Finset (Fin M.n) → List (Finset (Fin (kstNumVerts M u c))) := fun S =>
    ((emitSet (insert a (insert b S))).filter (fun F => decide (z ∈ F))).map (fun F => F \ {z})

  have hEmitSupp : ∀ t ∈ M.tets, ∀ τ ∈ kstEmitTets M u c t, ∀ y ∈ zhTetFinset τ,
      suppRaw y ⊆ zhTetFinset t := by
    intro t _ τ hτ y hy
    let s := zhTetFinset t
    let A := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _))
    let Bp := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _))
    let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
    have hMemA : ∀ v ∈ A, v ∈ s := fun v hv =>
      (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2).1
    have hMemBp : ∀ v ∈ Bp, v ∈ s := fun v hv =>
      (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2).1
    have hCutSub : ∀ {x w : Fin M.n} {idx : Fin (kstNumVerts M u c)},
        x ∈ s → w ∈ s → kstCutIdx M u c (x, w) = some idx → suppRaw idx ⊆ s := by
      intro x w idx hxs hws hidx
      rw [(hSuppCut (x, w) idx hidx).1]
      exact Finset.insert_subset_iff.mpr ⟨hxs, Finset.singleton_subset_iff.mpr hws⟩
    have hOrigSub : ∀ {v : Fin M.n} {idx : Fin (kstNumVerts M u c)},
        v ∈ s → kstOrigIdx M u c v = some idx → suppRaw idx ⊆ s := by
      intro v idx hvs hidx
      rw [(hSuppOrig v idx hidx).1]
      exact Finset.singleton_subset_iff.mpr hvs
    change τ ∈ (match A, Bp with
      | [], [_, _, _, _] =>
          match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
          | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
          | _, _, _, _ => []
      | [a₀, a₁, a₂], [b'] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b'.val % 2)
          match kstCutIdx M u c (a₀, b'), kstCutIdx M u c (a₁, b'),
                kstCutIdx M u c (a₂, b'), kstOrigIdx M u c b' with
          | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
          | _, _, _, _ => []
      | [a'], [b₀, b₁, b₂] =>
          let posPar := decide (rawPar = kstInvCount4 a'.val b₀.val b₁.val b₂.val % 2)
          match kstCutIdx M u c (a', b₀), kstCutIdx M u c (a', b₁),
                kstCutIdx M u c (a', b₂),
                kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | [a₀, a₁], [b₀, b₁] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
          match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | _, _ => []) at hτ
    rcases hA : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩ <;>
      rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩ <;>
      rw [hA, hBp] at hτ <;>
      dsimp only at hτ
    all_goals
      try exact False.elim (List.not_mem_nil hτ)
    · 
      cases hm0 : kstOrigIdx M u c t.1 <;>
        cases hm1 : kstOrigIdx M u c t.2.1 <;>
        cases hm2 : kstOrigIdx M u c t.2.2.1 <;>
        cases hm3 : kstOrigIdx M u c t.2.2.2 <;>
        simp only [hm0, hm1, hm2, hm3, List.not_mem_nil] at hτ
      simp only [List.mem_singleton] at hτ
      rw [hτ] at hy
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hOrigSub (by simp [s, zhTetFinset]) hm0
      · exact hOrigSub (by simp [s, zhTetFinset]) hm1
      · exact hOrigSub (by simp [s, zhTetFinset]) hm2
      · exact hOrigSub (by simp [s, zhTetFinset]) hm3
    · 
      have ha₀ : a₀ ∈ s := hMemA a₀ (by rw [hA]; simp)
      have hb₀ : b₀ ∈ s := hMemBp b₀ (by rw [hBp]; simp)
      have hb₁ : b₁ ∈ s := hMemBp b₁ (by rw [hBp]; simp)
      have hb₂ : b₂ ∈ s := hMemBp b₂ (by rw [hBp]; simp)
      cases hc0 : kstCutIdx M u c (a₀, b₀) <;>
        cases hc1 : kstCutIdx M u c (a₀, b₁) <;>
        cases hc2 : kstCutIdx M u c (a₀, b₂) <;>
        cases ho0 : kstOrigIdx M u c b₀ <;>
        cases ho1 : kstOrigIdx M u c b₁ <;>
        cases ho2 : kstOrigIdx M u c b₂ <;>
        simp only [hc0, hc1, hc2, ho0, ho1, ho2, List.not_mem_nil] at hτ
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;>
        (rw [hOrientFinset] at hy;
         simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy;
         rcases hy with rfl | rfl | rfl | rfl)
      · exact hCutSub ha₀ hb₀ hc0
      · exact hCutSub ha₀ hb₁ hc1
      · exact hCutSub ha₀ hb₂ hc2
      · exact hOrigSub hb₂ ho2
      · exact hCutSub ha₀ hb₀ hc0
      · exact hCutSub ha₀ hb₁ hc1
      · exact hOrigSub hb₂ ho2
      · exact hOrigSub hb₁ ho1
      · exact hCutSub ha₀ hb₀ hc0
      · exact hOrigSub hb₀ ho0
      · exact hOrigSub hb₁ ho1
      · exact hOrigSub hb₂ ho2
    · 
      have ha₀ : a₀ ∈ s := hMemA a₀ (by rw [hA]; simp)
      have ha₁ : a₁ ∈ s := hMemA a₁ (by rw [hA]; simp)
      have hb₀ : b₀ ∈ s := hMemBp b₀ (by rw [hBp]; simp)
      have hb₁ : b₁ ∈ s := hMemBp b₁ (by rw [hBp]; simp)
      cases hc00 : kstCutIdx M u c (a₀, b₀) <;>
        cases hc10 : kstCutIdx M u c (a₁, b₀) <;>
        cases ho0 : kstOrigIdx M u c b₀ <;>
        cases hc01 : kstCutIdx M u c (a₀, b₁) <;>
        cases hc11 : kstCutIdx M u c (a₁, b₁) <;>
        cases ho1 : kstOrigIdx M u c b₁ <;>
        simp only [hc00, hc10, ho0, hc01, hc11, ho1, List.not_mem_nil] at hτ
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;>
        (rw [hOrientFinset] at hy;
         simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy;
         rcases hy with rfl | rfl | rfl | rfl)
      · exact hCutSub ha₀ hb₀ hc00
      · exact hCutSub ha₁ hb₀ hc10
      · exact hOrigSub hb₀ ho0
      · exact hOrigSub hb₁ ho1
      · exact hCutSub ha₀ hb₀ hc00
      · exact hCutSub ha₁ hb₀ hc10
      · exact hOrigSub hb₁ ho1
      · exact hCutSub ha₁ hb₁ hc11
      · exact hCutSub ha₀ hb₀ hc00
      · exact hCutSub ha₀ hb₁ hc01
      · exact hCutSub ha₁ hb₁ hc11
      · exact hOrigSub hb₁ ho1
    · 
      have ha₀ : a₀ ∈ s := hMemA a₀ (by rw [hA]; simp)
      have ha₁ : a₁ ∈ s := hMemA a₁ (by rw [hA]; simp)
      have ha₂ : a₂ ∈ s := hMemA a₂ (by rw [hA]; simp)
      have hb₀ : b₀ ∈ s := hMemBp b₀ (by rw [hBp]; simp)
      cases hc0 : kstCutIdx M u c (a₀, b₀) <;>
        cases hc1 : kstCutIdx M u c (a₁, b₀) <;>
        cases hc2 : kstCutIdx M u c (a₂, b₀) <;>
        cases ho0 : kstOrigIdx M u c b₀ <;>
        simp only [hc0, hc1, hc2, ho0, List.not_mem_nil] at hτ
      simp only [List.mem_singleton] at hτ
      rw [hτ, hOrientFinset] at hy
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hCutSub ha₀ hb₀ hc0
      · exact hCutSub ha₁ hb₀ hc1
      · exact hCutSub ha₂ hb₀ hc2
      · exact hOrigSub hb₀ ho0

  have hEmitMapEq : ∀ t ∈ T_ab,
      (kstEmitTets M u c t).map zhTetFinset = emitSet (zhTetFinset t) := by
    intro t ht_Tab
    obtain ⟨_, hab_in⟩ := List.mem_filter.mp ht_Tab
    obtain ⟨ha_in, _⟩ := of_decide_eq_true hab_in
    let s := zhTetFinset t
    let A := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _))
    let Bp := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _))
    let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
    change (match A, Bp with
      | [], [_, _, _, _] =>
          match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
          | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
          | _, _, _, _ => []
      | [a₀, a₁, a₂], [b'] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b'.val % 2)
          match kstCutIdx M u c (a₀, b'), kstCutIdx M u c (a₁, b'),
                kstCutIdx M u c (a₂, b'), kstOrigIdx M u c b' with
          | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
          | _, _, _, _ => []
      | [a'], [b₀, b₁, b₂] =>
          let posPar := decide (rawPar = kstInvCount4 a'.val b₀.val b₁.val b₂.val % 2)
          match kstCutIdx M u c (a', b₀), kstCutIdx M u c (a', b₁),
                kstCutIdx M u c (a', b₂),
                kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | [a₀, a₁], [b₀, b₁] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
          match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | _, _ => []).map zhTetFinset =
      (match A, Bp with
      | [a₀, a₁, a₂], [b'] =>
          match kstCutIdx M u c (a₀, b'), kstCutIdx M u c (a₁, b'),
                kstCutIdx M u c (a₂, b'), kstOrigIdx M u c b' with
          | some e₀, some e₁, some e₂, some zb => [{e₀, e₁, e₂, zb}]
          | _, _, _, _ => []
      | [a'], [b₀, b₁, b₂] =>
          match kstCutIdx M u c (a', b₀), kstCutIdx M u c (a', b₁),
                kstCutIdx M u c (a', b₂),
                kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}]
          | _, _, _, _, _, _ => []
      | [a₀, a₁], [b₀, b₁] =>
          match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}]
          | _, _, _, _, _, _ => []
      | _, _ => [])
    have ha_A : a ∈ A := List.mem_filter.mpr
      ⟨List.mem_finRange a, @decide_eq_true _ (Classical.propDecidable _) ⟨ha_in, hua⟩⟩
    rcases hA : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩
    · rw [hA] at ha_A; exact False.elim (List.not_mem_nil ha_A)
    · rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;> dsimp only
      all_goals try rfl
      cases kstCutIdx M u c (a₀, b₀) <;>
        cases kstCutIdx M u c (a₀, b₁) <;>
        cases kstCutIdx M u c (a₀, b₂) <;>
        cases kstOrigIdx M u c b₀ <;>
        cases kstOrigIdx M u c b₁ <;>
        cases kstOrigIdx M u c b₂ <;>
        simp [kstPrism3, hOrientFinset]
      exact ⟨rfl, rfl, rfl⟩
    · rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;> dsimp only
      all_goals try rfl
      cases kstCutIdx M u c (a₀, b₀) <;>
        cases kstCutIdx M u c (a₁, b₀) <;>
        cases kstOrigIdx M u c b₀ <;>
        cases kstCutIdx M u c (a₀, b₁) <;>
        cases kstCutIdx M u c (a₁, b₁) <;>
        cases kstOrigIdx M u c b₁ <;>
        simp [kstPrism3, hOrientFinset]
      exact ⟨rfl, rfl, rfl⟩
    · rcases hBp : Bp with _ | ⟨b₀, _ | _⟩ <;> dsimp only
      all_goals try rfl
      cases kstCutIdx M u c (a₀, b₀) <;>
        cases kstCutIdx M u c (a₁, b₀) <;>
        cases kstCutIdx M u c (a₂, b₀) <;>
        cases kstOrigIdx M u c b₀ <;>
        simp [hOrientFinset]
      rfl
    · rfl

  set lkTris := ((M.tets.flatMap (kstEmitTets M u c)).filter
      (fun t' => decide (z ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {z}) with hLk_def
  have hLkEq : lkTris = sectors.flatMap secTris := by
    rw [hLk_def, List.filter_flatMap, List.map_flatMap]
    rw [hFlatMapFilter M.tets (fun t => decide (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t))]
    · dsimp only [sectors]
      rw [List.flatMap_map]
      apply hFlatMapCongr T_ab
      intro t ht_Tab
      dsimp only [secTris]
      rw [hInsAB t ht_Tab, ← hEmitMapEq t ht_Tab, List.filter_map, List.map_map]
      rfl
    · intro t ht_M hdec_f
      have hnot_ab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) :=
        of_decide_eq_false hdec_f
      have hfilt_nil : (kstEmitTets M u c t).filter (fun t' => decide (z ∈ zhTetFinset t')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro τ hτ hz_in
        have hsub := hEmitSupp t ht_M τ hτ z (of_decide_eq_true hz_in)
        rw [hSupp_z] at hsub
        exact hnot_ab ⟨hsub (by simp), hsub (by simp)⟩
      rw [hfilt_nil, List.map_nil]

  
  have hSecCases : ∀ S ∈ sectors,
      ∃ x y : Fin M.n,
        x ≠ y ∧
        S = {x, y} ∧
        ((isSp x = false ∧ isSp y = false ∧ secTris S = [{h₀, ψ x, ψ y}]) ∨
         (isSp x = false ∧ isSp y = true ∧
           (secTris S = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}] ∨
            secTris S = [{ψ x, ψ y, m_orig y}, {ψ x, h₀, m_orig y}])) ∨
         (isSp x = false ∧ isSp y = false ∧
           ∃ r_xy : Fin (kstNumVerts M u c), U_rel r_xy = {x, y} ∧
             secTris S = [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}]) ∨
         (isSp x = false ∧ isSp y = true ∧
           ∃ r_xy : Fin (kstNumVerts M u c), U_rel r_xy = {x, y} ∧
             secTris S = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}]) ∨
         (isSp x = true ∧ isSp y = true ∧
           secTris S = [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}])) := by
    intro S hS
    obtain ⟨t, ht_Tab, hS_eq⟩ := List.mem_map.mp hS
    obtain ⟨ht_M, hab_in⟩ := List.mem_filter.mp ht_Tab
    obtain ⟨ha_t, hb_t⟩ := of_decide_eq_true hab_in
    set s := zhTetFinset t with hs_def
    have hs_ins : insert a (insert b S) = s := by
      rw [← hS_eq]
      exact hInsAB t ht_Tab
    set A := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ u v < c) (Classical.propDecidable _)) with hA_def
    set Bp := (List.finRange M.n).filter
      (fun v => @decide (v ∈ s ∧ c < u v) (Classical.propDecidable _)) with hBp_def
    have hANd : A.Nodup := (List.nodup_finRange M.n).filter _
    have hAPw : List.Pairwise (· < ·) A := (List.pairwise_lt_finRange M.n).filter _
    have hBpNd : Bp.Nodup := (List.nodup_finRange M.n).filter _
    have hBpPw : List.Pairwise (· < ·) Bp := (List.pairwise_lt_finRange M.n).filter _
    have hMemA_iff : ∀ v : Fin M.n, v ∈ A ↔ v ∈ s ∧ u v < c := by
      intro v
      simp only [hA_def, List.mem_filter, List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hMemBp_iff : ∀ v : Fin M.n, v ∈ Bp ↔ v ∈ s ∧ c < u v := by
      intro v
      simp only [hBp_def, List.mem_filter, List.mem_finRange, true_and]
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    obtain ⟨p, q, hpq, hS_pq⟩ := Finset.card_eq_two.mp (hSecCard2 S hS)
    have hp_S : p ∈ zhTetFinset t \ {a, b} := by rw [hS_eq, hS_pq]; simp
    have hq_S : q ∈ zhTetFinset t \ {a, b} := by rw [hS_eq, hS_pq]; simp
    have hs_apq : ∀ v : Fin M.n, v ∈ s ↔ v = a ∨ v = b ∨ v = p ∨ v = q := by
      intro v
      rw [← hs_ins, hS_pq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hp_dich : u p < c ∨ c < u p := lt_or_gt_of_ne (hNe p)
    have hq_dich : u q < c ∨ c < u q := lt_or_gt_of_ne (hNe q)
    rcases hp_dich with hup_lt | hup_gt <;> rcases hq_dich with huq_lt | huq_gt
    · 
      obtain ⟨hCut_p, hUψp, hsp_p⟩ := hW_lt t ht_Tab p hp_S hup_lt
      obtain ⟨hCut_q, hUψq, hsp_q⟩ := hW_lt t ht_Tab q hq_S huq_lt
      have hpa : p ≠ a := by
        have := (Finset.mem_sdiff.mp hp_S).2; simp at this; exact this.1
      have hqa : q ≠ a := by
        have := (Finset.mem_sdiff.mp hq_S).2; simp at this; exact this.1
      have hBp_eq : Bp = [b] := by
        apply hSort1 Bp b hBpNd
        intro v; rw [hMemBp_iff, hs_apq]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
          · linarith [hua]
          · rfl
          · linarith [hup_lt]
          · linarith [huq_lt]
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hub⟩
      have hA_mem : ∀ v : Fin M.n, v ∈ A ↔ v = a ∨ v = p ∨ v = q := by
        intro v; rw [hMemA_iff, hs_apq]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
          · exact Or.inl rfl
          · linarith [hub]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hua⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hup_lt⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huq_lt⟩
      have hA_tf : A.toFinset = {a, p, q} := by ext v; simp [hA_mem]
      have hA_len : A.length = 3 := by
        rw [← List.toFinset_card_of_nodup hANd, hA_tf,
          Finset.card_insert_of_notMem (by simp [hpa.symm, hqa.symm]),
          Finset.card_pair hpq]
      rcases hA_list : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩
      · rw [hA_list] at hA_len; simp at hA_len
      · rw [hA_list] at hA_len; simp at hA_len
      · rw [hA_list] at hA_len; simp at hA_len
      · have hCut_ai : ∀ w ∈ ([a₀, a₁, a₂] : List (Fin M.n)),
            ∃ e_w : Fin (kstNumVerts M u c),
              kstCutIdx M u c (w, b) = some e_w ∧ (e_w = z ∨ e_w = ψ p ∨ e_w = ψ q) := by
          intro w hw
          have hwA : w ∈ A := by rw [hA_list]; exact hw
          rcases (hA_mem w).mp hwA with hw_eq | hw_eq | hw_eq <;> rw [hw_eq]
          · exact ⟨z, hCutIdx_ab, Or.inl rfl⟩
          · exact ⟨ψ p, hCut_p, Or.inr (Or.inl rfl)⟩
          · exact ⟨ψ q, hCut_q, Or.inr (Or.inr rfl)⟩
        obtain ⟨e₀, he₀, he₀_in⟩ := hCut_ai a₀ (by simp)
        obtain ⟨e₁, he₁, he₁_in⟩ := hCut_ai a₁ (by simp)
        obtain ⟨e₂, he₂, he₂_in⟩ := hCut_ai a₂ (by simp)
        have ha_in3 : a ∈ ([a₀, a₁, a₂] : List (Fin M.n)) := by rw [← hA_list]; exact (hA_mem a).mpr (Or.inl rfl)
        have hp_in3 : p ∈ ([a₀, a₁, a₂] : List (Fin M.n)) := by rw [← hA_list]; exact (hA_mem p).mpr (Or.inr (Or.inl rfl))
        have hq_in3 : q ∈ ([a₀, a₁, a₂] : List (Fin M.n)) := by rw [← hA_list]; exact (hA_mem q).mpr (Or.inr (Or.inr rfl))
        have hSet4 : ({e₀, e₁, e₂, h₀} : Finset (Fin (kstNumVerts M u c))) =
            insert z {h₀, ψ p, ψ q} := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · rcases he₀_in with rfl | rfl | rfl <;> simp
            · rcases he₁_in with rfl | rfl | rfl <;> simp
            · rcases he₂_in with rfl | rfl | rfl <;> simp
            · simp
          · rintro (rfl | rfl | rfl | rfl)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in3
              rcases ha_in3 with ha0 | ha1 | ha2
              · rw [← ha0, hCutIdx_ab] at he₀; injection he₀ with h; simp [h]
              · rw [← ha1, hCutIdx_ab] at he₁; injection he₁ with h; simp [h]
              · rw [← ha2, hCutIdx_ab] at he₂; injection he₂ with h; simp [h]
            · simp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in3
              rcases hp_in3 with hp0 | hp1 | hp2
              · rw [← hp0, hCut_p] at he₀; injection he₀ with h; simp [h]
              · rw [← hp1, hCut_p] at he₁; injection he₁ with h; simp [h]
              · rw [← hp2, hCut_p] at he₂; injection he₂ with h; simp [h]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in3
              rcases hq_in3 with hq0 | hq1 | hq2
              · rw [← hq0, hCut_q] at he₀; injection he₀ with h; simp [h]
              · rw [← hq1, hCut_q] at he₁; injection he₁ with h; simp [h]
              · rw [← hq2, hCut_q] at he₂; injection he₂ with h; simp [h]
        have hz_not3 : z ∉ ({h₀, ψ p, ψ q} : Finset (Fin (kstNumVerts M u c))) := by
          simp [hz_ne_h₀,
            hz_ne_of_U_ne (ψ p) (by rw [hUψp]; exact Finset.singleton_ne_empty p),
            hz_ne_of_U_ne (ψ q) (by rw [hUψq]; exact Finset.singleton_ne_empty q)]
        have hEmit_s : emitSet s = [insert z {h₀, ψ p, ψ q}] := by
          dsimp only [emitSet]
          change (match A, Bp with
            | [a₀, a₁, a₂], [b'] => _
            | [a'], [b₀, b₁, b₂] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => _) = _
          rw [hA_list, hBp_eq]
          simp only [he₀, he₁, he₂, hh₀_idx, hSet4]
        have hSec_S : secTris S = [{h₀, ψ p, ψ q}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s]
          simp [hSdiffPoly z _ hz_not3]
        exact ⟨p, q, hpq, hS_pq, Or.inl ⟨hsp_p, hsp_q, hSec_S⟩⟩
      · rw [hA_list] at hA_len; simp at hA_len

    · 
      let x := p; let y := q
      obtain ⟨hCut_x, hUψx, hsx⟩ := hW_lt t ht_Tab x hp_S hup_lt
      obtain ⟨hCut_y, hOrig_y, hUψy, hUmy, _hmy_ne, hSpy_iff⟩ := hW_gt t ht_Tab y hq_S huq_gt
      have hxa : x ≠ a := by
        have := (Finset.mem_sdiff.mp hp_S).2; simp at this; exact this.1
      have hxb : x ≠ b := by
        have := (Finset.mem_sdiff.mp hp_S).2; simp at this; exact this.2
      have hya : y ≠ a := by
        have := (Finset.mem_sdiff.mp hq_S).2; simp at this; exact this.1
      have hyb : y ≠ b := by
        have := (Finset.mem_sdiff.mp hq_S).2; simp at this; exact this.2
      obtain ⟨r_xy, hr_idx⟩ :=
        hCutIdx_of_edge x y hup_lt huq_gt ⟨t, ht_M, (Finset.mem_sdiff.mp hp_S).1, (Finset.mem_sdiff.mp hq_S).1⟩
      have hUr : U_rel r_xy = {x, y} := by
        dsimp only [U_rel]
        rw [(hSuppCut (x, y) r_xy hr_idx).1]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, _⟩ => h1,
               fun h1 => ⟨h1, fun hab =>
                 h1.elim
                   (fun hvx => hab.elim (fun hva => hxa (hvx.symm.trans hva))
                                        (fun hvb => hxb (hvx.symm.trans hvb)))
                   (fun hvy => hab.elim (fun hva => hya (hvy.symm.trans hva))
                                        (fun hvb => hyb (hvy.symm.trans hvb)))⟩⟩
      have hz_ne_ψx : z ≠ ψ x := hz_ne_of_U_ne _ (by rw [hUψx]; exact Finset.singleton_ne_empty x)
      have hz_ne_ψy : z ≠ ψ y := hz_ne_of_U_ne _ (by rw [hUψy]; exact Finset.singleton_ne_empty y)
      have hz_ne_my : z ≠ m_orig y := hz_ne_of_U_ne _ (by rw [hUmy]; exact Finset.singleton_ne_empty y)
      have hz_ne_r : z ≠ r_xy := hz_ne_of_U_ne _ (by rw [hUr]; exact Finset.insert_ne_empty x {y})
      have hA_mem : ∀ v : Fin M.n, v ∈ A ↔ v = a ∨ v = x := by
        intro v; rw [hMemA_iff, hs_apq]
        constructor
        · rintro ⟨hv_eq, hv_lt⟩
          rcases hv_eq with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · linarith [hub]
          · exact Or.inr rfl
          · linarith [huq_gt]
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hua⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hup_lt⟩
      have hBp_mem : ∀ v : Fin M.n, v ∈ Bp ↔ v = b ∨ v = y := by
        intro v; rw [hMemBp_iff, hs_apq]
        constructor
        · rintro ⟨hv_eq, hv_gt⟩
          rcases hv_eq with rfl | rfl | rfl | rfl
          · linarith [hua]
          · exact Or.inl rfl
          · linarith [hup_lt]
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hub⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huq_gt⟩
      rcases lt_or_gt_of_ne hxa.symm with hax | hxa_lt <;>
        rcases lt_or_gt_of_ne hyb.symm with hby | hyb_lt
      · 
        have hA_eq : A = [a, x] := hSort2 A a x hANd hAPw hax hA_mem
        have hBp_eq : Bp = [b, y] := hSort2 Bp b y hBpNd hBpPw hby hBp_mem
        have hsy : isSp y = true := hSpy_iff.mpr hby
        have hEmit_s : emitSet s =
            [{z, ψ x, h₀, m_orig y}, {z, ψ x, m_orig y, r_xy}, {z, ψ y, r_xy, m_orig y}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCutIdx_ab, hCut_x, hh₀_idx, hCut_y, hr_idx, hOrig_y]
        have hSec_S : secTris S =
            [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismB0 z (ψ x) h₀ (ψ y) r_xy (m_orig y) hz_ne_ψx hz_ne_h₀ hz_ne_ψy hz_ne_r hz_ne_my,
            hTri_cab h₀ (m_orig y) (ψ x), hTri_bac (m_orig y) (ψ x) r_xy, hTri_bca (m_orig y) (ψ y) r_xy]
        exact ⟨x, y, hpq, hS_pq, Or.inr (Or.inr (Or.inr (Or.inl ⟨hsx, hsy, r_xy, hUr, hSec_S⟩)))⟩
      · 
        have hA_eq : A = [a, x] := hSort2 A a x hANd hAPw hax hA_mem
        have hBp_eq : Bp = [y, b] :=
          hSort2 Bp y b hBpNd hBpPw hyb_lt (fun v => (hBp_mem v).trans or_comm)
        have hsy : isSp y = false := by
          cases h : isSp y
          · rfl
          · exact False.elim (lt_asymm hyb_lt (hSpy_iff.mp h))
        have hEmit_s : emitSet s =
            [{ψ y, r_xy, m_orig y, h₀}, {ψ y, r_xy, h₀, ψ x}, {ψ y, z, ψ x, h₀}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCut_y, hr_idx, hOrig_y, hCutIdx_ab, hCut_x, hh₀_idx]
        have hSec_S : secTris S = [{h₀, ψ x, ψ y}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismT0 z (ψ y) r_xy (m_orig y) (ψ x) h₀ hz_ne_ψy hz_ne_r hz_ne_my hz_ne_ψx hz_ne_h₀,
            hTri_cba h₀ (ψ x) (ψ y)]
        exact ⟨x, y, hpq, hS_pq, Or.inl ⟨hsx, hsy, hSec_S⟩⟩
      · 
        have hA_eq : A = [x, a] :=
          hSort2 A x a hANd hAPw hxa_lt (fun v => (hA_mem v).trans or_comm)
        have hBp_eq : Bp = [b, y] := hSort2 Bp b y hBpNd hBpPw hby hBp_mem
        have hsy : isSp y = true := hSpy_iff.mpr hby
        have hEmit_s : emitSet s =
            [{ψ x, z, h₀, m_orig y}, {ψ x, z, m_orig y, ψ y}, {ψ x, r_xy, ψ y, m_orig y}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCut_x, hCutIdx_ab, hh₀_idx, hr_idx, hCut_y, hOrig_y]
        have hSec_S : secTris S = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismB1 z (ψ x) h₀ r_xy (ψ y) (m_orig y) hz_ne_ψx hz_ne_h₀ hz_ne_r hz_ne_ψy hz_ne_my,
            hTri_cab h₀ (m_orig y) (ψ x), hTri_bac (m_orig y) (ψ x) (ψ y)]
        exact ⟨x, y, hpq, hS_pq, Or.inr (Or.inl ⟨hsx, hsy, Or.inl hSec_S⟩)⟩
      · 
        have hA_eq : A = [x, a] :=
          hSort2 A x a hANd hAPw hxa_lt (fun v => (hA_mem v).trans or_comm)
        have hBp_eq : Bp = [y, b] :=
          hSort2 Bp y b hBpNd hBpPw hyb_lt (fun v => (hBp_mem v).trans or_comm)
        have hsy : isSp y = false := by
          cases h : isSp y
          · rfl
          · exact False.elim (lt_asymm hyb_lt (hSpy_iff.mp h))
        have hEmit_s : emitSet s =
            [{r_xy, ψ y, m_orig y, h₀}, {r_xy, ψ y, h₀, z}, {r_xy, ψ x, z, h₀}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hr_idx, hCut_y, hOrig_y, hCut_x, hCutIdx_ab, hh₀_idx]
        have hSec_S : secTris S = [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismT1 z r_xy (ψ y) (m_orig y) (ψ x) h₀ hz_ne_r hz_ne_ψy hz_ne_my hz_ne_ψx hz_ne_h₀,
            hTri_cba h₀ (ψ y) r_xy, hTri_bca h₀ r_xy (ψ x)]
        exact ⟨x, y, hpq, hS_pq, Or.inr (Or.inr (Or.inl ⟨hsx, hsy, r_xy, hUr, hSec_S⟩))⟩

    · 
      let x := q; let y := p
      have hxy_ne : x ≠ y := hpq.symm
      have hS_xy : S = {x, y} := hS_pq.trans (Finset.pair_comm p q)
      obtain ⟨hCut_x, hUψx, hsx⟩ := hW_lt t ht_Tab x hq_S huq_lt
      obtain ⟨hCut_y, hOrig_y, hUψy, hUmy, _hmy_ne, hSpy_iff⟩ := hW_gt t ht_Tab y hp_S hup_gt
      have hxa : x ≠ a := by
        have := (Finset.mem_sdiff.mp hq_S).2; simp at this; exact this.1
      have hxb : x ≠ b := by
        have := (Finset.mem_sdiff.mp hq_S).2; simp at this; exact this.2
      have hya : y ≠ a := by
        have := (Finset.mem_sdiff.mp hp_S).2; simp at this; exact this.1
      have hyb : y ≠ b := by
        have := (Finset.mem_sdiff.mp hp_S).2; simp at this; exact this.2
      obtain ⟨r_xy, hr_idx⟩ :=
        hCutIdx_of_edge x y huq_lt hup_gt ⟨t, ht_M, (Finset.mem_sdiff.mp hq_S).1, (Finset.mem_sdiff.mp hp_S).1⟩
      have hUr : U_rel r_xy = {x, y} := by
        dsimp only [U_rel]
        rw [(hSuppCut (x, y) r_xy hr_idx).1]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, _⟩ => h1,
               fun h1 => ⟨h1, fun hab =>
                 h1.elim
                   (fun hvx => hab.elim (fun hva => hxa (hvx.symm.trans hva))
                                        (fun hvb => hxb (hvx.symm.trans hvb)))
                   (fun hvy => hab.elim (fun hva => hya (hvy.symm.trans hva))
                                        (fun hvb => hyb (hvy.symm.trans hvb)))⟩⟩
      have hz_ne_ψx : z ≠ ψ x := hz_ne_of_U_ne _ (by rw [hUψx]; exact Finset.singleton_ne_empty x)
      have hz_ne_ψy : z ≠ ψ y := hz_ne_of_U_ne _ (by rw [hUψy]; exact Finset.singleton_ne_empty y)
      have hz_ne_my : z ≠ m_orig y := hz_ne_of_U_ne _ (by rw [hUmy]; exact Finset.singleton_ne_empty y)
      have hz_ne_r : z ≠ r_xy := hz_ne_of_U_ne _ (by rw [hUr]; exact Finset.insert_ne_empty x {y})
      have hA_mem : ∀ v : Fin M.n, v ∈ A ↔ v = a ∨ v = x := by
        intro v; rw [hMemA_iff, hs_apq]
        constructor
        · rintro ⟨hv_eq, hv_lt⟩
          rcases hv_eq with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · linarith [hub]
          · linarith [hup_gt]
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hua⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huq_lt⟩
      have hBp_mem : ∀ v : Fin M.n, v ∈ Bp ↔ v = b ∨ v = y := by
        intro v; rw [hMemBp_iff, hs_apq]
        constructor
        · rintro ⟨hv_eq, hv_gt⟩
          rcases hv_eq with rfl | rfl | rfl | rfl
          · linarith [hua]
          · exact Or.inl rfl
          · exact Or.inr rfl
          · linarith [huq_lt]
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hub⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hup_gt⟩
      rcases lt_or_gt_of_ne hxa.symm with hax | hxa_lt <;>
        rcases lt_or_gt_of_ne hyb.symm with hby | hyb_lt
      · have hA_eq : A = [a, x] := hSort2 A a x hANd hAPw hax hA_mem
        have hBp_eq : Bp = [b, y] := hSort2 Bp b y hBpNd hBpPw hby hBp_mem
        have hsy : isSp y = true := hSpy_iff.mpr hby
        have hEmit_s : emitSet s =
            [{z, ψ x, h₀, m_orig y}, {z, ψ x, m_orig y, r_xy}, {z, ψ y, r_xy, m_orig y}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCutIdx_ab, hCut_x, hh₀_idx, hCut_y, hr_idx, hOrig_y]
        have hSec_S : secTris S =
            [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, r_xy}, {m_orig y, ψ y, r_xy}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismB0 z (ψ x) h₀ (ψ y) r_xy (m_orig y) hz_ne_ψx hz_ne_h₀ hz_ne_ψy hz_ne_r hz_ne_my,
            hTri_cab h₀ (m_orig y) (ψ x), hTri_bac (m_orig y) (ψ x) r_xy, hTri_bca (m_orig y) (ψ y) r_xy]
        exact ⟨x, y, hxy_ne, hS_xy, Or.inr (Or.inr (Or.inr (Or.inl ⟨hsx, hsy, r_xy, hUr, hSec_S⟩)))⟩
      · have hA_eq : A = [a, x] := hSort2 A a x hANd hAPw hax hA_mem
        have hBp_eq : Bp = [y, b] :=
          hSort2 Bp y b hBpNd hBpPw hyb_lt (fun v => (hBp_mem v).trans or_comm)
        have hsy : isSp y = false := by
          cases h : isSp y
          · rfl
          · exact False.elim (lt_asymm hyb_lt (hSpy_iff.mp h))
        have hEmit_s : emitSet s =
            [{ψ y, r_xy, m_orig y, h₀}, {ψ y, r_xy, h₀, ψ x}, {ψ y, z, ψ x, h₀}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCut_y, hr_idx, hOrig_y, hCutIdx_ab, hCut_x, hh₀_idx]
        have hSec_S : secTris S = [{h₀, ψ x, ψ y}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismT0 z (ψ y) r_xy (m_orig y) (ψ x) h₀ hz_ne_ψy hz_ne_r hz_ne_my hz_ne_ψx hz_ne_h₀,
            hTri_cba h₀ (ψ x) (ψ y)]
        exact ⟨x, y, hxy_ne, hS_xy, Or.inl ⟨hsx, hsy, hSec_S⟩⟩
      · have hA_eq : A = [x, a] :=
          hSort2 A x a hANd hAPw hxa_lt (fun v => (hA_mem v).trans or_comm)
        have hBp_eq : Bp = [b, y] := hSort2 Bp b y hBpNd hBpPw hby hBp_mem
        have hsy : isSp y = true := hSpy_iff.mpr hby
        have hEmit_s : emitSet s =
            [{ψ x, z, h₀, m_orig y}, {ψ x, z, m_orig y, ψ y}, {ψ x, r_xy, ψ y, m_orig y}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCut_x, hCutIdx_ab, hh₀_idx, hr_idx, hCut_y, hOrig_y]
        have hSec_S : secTris S = [{h₀, m_orig y, ψ x}, {m_orig y, ψ x, ψ y}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismB1 z (ψ x) h₀ r_xy (ψ y) (m_orig y) hz_ne_ψx hz_ne_h₀ hz_ne_r hz_ne_ψy hz_ne_my,
            hTri_cab h₀ (m_orig y) (ψ x), hTri_bac (m_orig y) (ψ x) (ψ y)]
        exact ⟨x, y, hxy_ne, hS_xy, Or.inr (Or.inl ⟨hsx, hsy, Or.inl hSec_S⟩)⟩
      · have hA_eq : A = [x, a] :=
          hSort2 A x a hANd hAPw hxa_lt (fun v => (hA_mem v).trans or_comm)
        have hBp_eq : Bp = [y, b] :=
          hSort2 Bp y b hBpNd hBpPw hyb_lt (fun v => (hBp_mem v).trans or_comm)
        have hsy : isSp y = false := by
          cases h : isSp y
          · rfl
          · exact False.elim (lt_asymm hyb_lt (hSpy_iff.mp h))
        have hEmit_s : emitSet s =
            [{r_xy, ψ y, m_orig y, h₀}, {r_xy, ψ y, h₀, z}, {r_xy, ψ x, z, h₀}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hr_idx, hCut_y, hOrig_y, hCut_x, hCutIdx_ab, hh₀_idx]
        have hSec_S : secTris S = [{h₀, ψ y, r_xy}, {h₀, r_xy, ψ x}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismT1 z r_xy (ψ y) (m_orig y) (ψ x) h₀ hz_ne_r hz_ne_ψy hz_ne_my hz_ne_ψx hz_ne_h₀,
            hTri_cba h₀ (ψ y) r_xy, hTri_bca h₀ r_xy (ψ x)]
        exact ⟨x, y, hxy_ne, hS_xy, Or.inr (Or.inr (Or.inl ⟨hsx, hsy, r_xy, hUr, hSec_S⟩))⟩

    · 
      have hOrd : ∃ x y : Fin M.n, x < y ∧ S = {x, y} ∧
          x ∈ zhTetFinset t \ {a, b} ∧ y ∈ zhTetFinset t \ {a, b} ∧ c < u x ∧ c < u y := by
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact ⟨p, q, hlt, hS_pq, hp_S, hq_S, hup_gt, huq_gt⟩
        · exact ⟨q, p, hgt, hS_pq.trans (Finset.pair_comm p q), hq_S, hp_S, huq_gt, hup_gt⟩
      obtain ⟨x, y, hxy_lt, hS_xy, hx_S, hy_S, hux_gt, huy_gt⟩ := hOrd
      have hxy_ne : x ≠ y := ne_of_lt hxy_lt
      obtain ⟨hCut_x, hOrig_x, hUψx, hUmx, _hmx_ne, hSpx_iff⟩ := hW_gt t ht_Tab x hx_S hux_gt
      obtain ⟨hCut_y, hOrig_y, hUψy, hUmy, _hmy_ne, hSpy_iff⟩ := hW_gt t ht_Tab y hy_S huy_gt
      have hxb : x ≠ b := by
        have := (Finset.mem_sdiff.mp hx_S).2; simp at this; exact this.2
      have hyb : y ≠ b := by
        have := (Finset.mem_sdiff.mp hy_S).2; simp at this; exact this.2
      have hz_ne_ψx : z ≠ ψ x := hz_ne_of_U_ne _ (by rw [hUψx]; exact Finset.singleton_ne_empty x)
      have hz_ne_ψy : z ≠ ψ y := hz_ne_of_U_ne _ (by rw [hUψy]; exact Finset.singleton_ne_empty y)
      have hz_ne_mx : z ≠ m_orig x := hz_ne_of_U_ne _ (by rw [hUmx]; exact Finset.singleton_ne_empty x)
      have hz_ne_my : z ≠ m_orig y := hz_ne_of_U_ne _ (by rw [hUmy]; exact Finset.singleton_ne_empty y)
      have hs_abxy : ∀ v : Fin M.n, v ∈ s ↔ v = a ∨ v = b ∨ v = x ∨ v = y := by
        intro v
        rw [← hs_ins, hS_xy]
        simp only [Finset.mem_insert, Finset.mem_singleton]
      have hA_eq : A = [a] := by
        apply hSort1 A a hANd
        intro v; rw [hMemA_iff, hs_abxy]
        constructor
        · rintro ⟨hv_eq, hv_lt⟩
          rcases hv_eq with rfl | rfl | rfl | rfl
          · rfl
          · linarith [hub]
          · linarith [hux_gt]
          · linarith [huy_gt]
        · intro hv; rw [hv]; exact ⟨Or.inl rfl, hua⟩
      have hBp_mem : ∀ v : Fin M.n, v ∈ Bp ↔ v = b ∨ v = x ∨ v = y := by
        intro v; rw [hMemBp_iff, hs_abxy]
        constructor
        · rintro ⟨hv_eq, hv_gt⟩
          rcases hv_eq with rfl | rfl | rfl | rfl
          · linarith [hua]
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hub⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hux_gt⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huy_gt⟩
      rcases lt_or_gt_of_ne hxb.symm with hbx | hxb_lt
      · 
        have hby : b < y := lt_trans hbx hxy_lt
        have hBp_eq : Bp = [b, x, y] := hSort3 Bp b x y hBpNd hBpPw hbx hxy_lt hBp_mem
        have hsx : isSp x = true := hSpx_iff.mpr hbx
        have hsy : isSp y = true := hSpy_iff.mpr hby
        have hEmit_s : emitSet s =
            [{z, ψ x, ψ y, m_orig y}, {z, ψ x, m_orig y, m_orig x}, {z, h₀, m_orig x, m_orig y}] := by
          dsimp only [emitSet]
          change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
          rw [hA_eq, hBp_eq]
          simp only [hCutIdx_ab, hCut_x, hCut_y, hh₀_idx, hOrig_x, hOrig_y]
        have hSec_S : secTris S =
            [{ψ x, ψ y, m_orig y}, {ψ x, m_orig x, m_orig y}, {h₀, m_orig x, m_orig y}] := by
          dsimp only [secTris]
          rw [hs_ins, hEmit_s, hPrismB0 z (ψ x) (ψ y) h₀ (m_orig x) (m_orig y) hz_ne_ψx hz_ne_ψy hz_ne_h₀ hz_ne_mx hz_ne_my,
            hTri_acb (ψ x) (m_orig x) (m_orig y)]
        exact ⟨x, y, hxy_ne, hS_xy, Or.inr (Or.inr (Or.inr (Or.inr ⟨hsx, hsy, hSec_S⟩)))⟩
      · rcases lt_or_gt_of_ne hyb.symm with hby | hyb_lt
        · 
          have hBp_eq : Bp = [x, b, y] :=
            hSort3 Bp x b y hBpNd hBpPw hxb_lt hby (fun v => (hBp_mem v).trans
              ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                 (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
               fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                 (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩)
          have hsx : isSp x = false := by
            cases h : isSp x
            · rfl
            · exact False.elim (lt_asymm hxb_lt (hSpx_iff.mp h))
          have hsy : isSp y = true := hSpy_iff.mpr hby
          have hEmit_s : emitSet s =
              [{ψ x, z, ψ y, m_orig y}, {ψ x, z, m_orig y, h₀}, {ψ x, m_orig x, h₀, m_orig y}] := by
            dsimp only [emitSet]
            change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
            rw [hA_eq, hBp_eq]
            simp only [hCut_x, hCutIdx_ab, hCut_y, hOrig_x, hh₀_idx, hOrig_y]
          have hSec_S : secTris S = [{ψ x, ψ y, m_orig y}, {ψ x, h₀, m_orig y}] := by
            dsimp only [secTris]
            rw [hs_ins, hEmit_s, hPrismB1 z (ψ x) (ψ y) (m_orig x) h₀ (m_orig y) hz_ne_ψx hz_ne_ψy hz_ne_mx hz_ne_h₀ hz_ne_my,
              hTri_acb (ψ x) h₀ (m_orig y)]
          exact ⟨x, y, hxy_ne, hS_xy, Or.inr (Or.inl ⟨hsx, hsy, Or.inr hSec_S⟩)⟩
        · 
          have hBp_eq : Bp = [x, y, b] :=
            hSort3 Bp x y b hBpNd hBpPw hxy_lt hyb_lt (fun v => (hBp_mem v).trans
              ⟨fun h => h.elim (fun h1 => Or.inr (Or.inr h1))
                 (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inl h3))),
               fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
                 (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr h3)) Or.inl)⟩)
          have hsx : isSp x = false := by
            cases h : isSp x
            · rfl
            · exact False.elim (lt_asymm hxb_lt (hSpx_iff.mp h))
          have hsy : isSp y = false := by
            cases h : isSp y
            · rfl
            · exact False.elim (lt_asymm hyb_lt (hSpy_iff.mp h))
          have hEmit_s : emitSet s =
              [{ψ x, ψ y, z, h₀}, {ψ x, ψ y, h₀, m_orig y}, {ψ x, m_orig x, m_orig y, h₀}] := by
            dsimp only [emitSet]
            change (match A, Bp with | [a₀, a₁, a₂], [b'] => _ | [a'], [b₀, b₁, b₂] => _ | [a₀, a₁], [b₀, b₁] => _ | _, _ => _) = _
            rw [hA_eq, hBp_eq]
            simp only [hCut_x, hCut_y, hCutIdx_ab, hOrig_x, hOrig_y, hh₀_idx]
          have hSec_S : secTris S = [{h₀, ψ x, ψ y}] := by
            dsimp only [secTris]
            rw [hs_ins, hEmit_s, hPrismB2 z (ψ x) (ψ y) (m_orig x) (m_orig y) h₀ hz_ne_ψx hz_ne_ψy hz_ne_mx hz_ne_my hz_ne_h₀,
              hTri_bca h₀ (ψ x) (ψ y)]
          exact ⟨x, y, hxy_ne, hS_xy, Or.inl ⟨hsx, hsy, hSec_S⟩⟩

  
  
  
  obtain ⟨hSpokeCardEq, hLocSpec⟩ :=
    hTemplateSpec (kstNumVerts M u c) M.n U_rel h₀ isSp ψ m_orig hUh₀
  let spokeVerts : Fin M.n → Finset (Fin (kstNumVerts M u c)) :=
    fun w => if isSp w then {m_orig w, ψ w} else {ψ w}
  let spokeEdges : Fin M.n → Finset (Finset (Fin (kstNumVerts M u c))) :=
    fun w => if isSp w then {{h₀, m_orig w}, {m_orig w, ψ w}} else {{h₀, ψ w}}
  have hSecAll : ∀ S ∈ sectors,
      (∀ f ∈ secTris S, f.biUnion U_rel = S) ∧
      (surf2Verts (kstNumVerts M u c) (secTris S)).filter (fun y => (U_rel y).card = 0) = {h₀} ∧
      (∀ w ∈ S, (surf2Verts (kstNumVerts M u c) (secTris S)).filter (fun y => U_rel y = {w}) =
        spokeVerts w) ∧
      (∀ w ∈ S, (surf2Edges (kstNumVerts M u c) (secTris S)).filter
        (fun e => e.biUnion U_rel = {w}) = spokeEdges w) ∧
      ((surf2Verts (kstNumVerts M u c) (secTris S)).filter (fun y => U_rel y = S)).card +
        (secTris S).length =
        ((surf2Edges (kstNumVerts M u c) (secTris S)).filter
          (fun e => e.biUnion U_rel = S)).card := by
    intro S hS
    obtain ⟨x, y, hxy, hS_xy, hDisj5⟩ := hSecCases S hS
    have hxS : x ∈ S := by rw [hS_xy]; simp
    have hyS : y ∈ S := by rw [hS_xy]; simp
    have hSpec := hLocSpec x y (secTris S) hxy
      (hVertsW S hS x hxS).1 (hVertsW S hS y hyS).1
      (hVertsW S hS x hxS).2 (hVertsW S hS y hyS).2 hDisj5
    rwa [← hS_xy] at hSpec
  rw [hLkEq]
  exact hFanEuler (kstNumVerts M u c) M.n U_rel h₀ spokeVerts spokeEdges sectors secTris
    hSecNe hSecNodup hSecCard2
    (fun S hS w hw => hSpokeCardEq w (hVertsW S hS w hw).1 (hVertsW S hS w hw).2)
    (fun S hS => (hSecAll S hS).1)
    (fun S hS => (hSecAll S hS).2.1)
    (fun S hS => (hSecAll S hS).2.2.1)
    (fun S hS => (hSecAll S hS).2.2.2.1)
    (fun S hS => (hSecAll S hS).2.2.2.2)


theorem pecs_kst_cut_vert_link_conn_and_rim : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsFC1CombMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      let M_cut := kstCutMan M u c
      ∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        let lkTris := (M_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})
        (∀ v ∈ surf2Verts M_cut.n lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges) ∧
        IsSimpleGraphConn (surf2Verts M_cut.n lkTris) lkTris ∧
        (surf2BdryEdges M_cut.n lkTris).Nonempty ∧
        (∀ u₁ : Fin M_cut.n, (∃ e ∈ surf2BdryEdges M_cut.n lkTris, u₁ ∈ e) →
          ∀ u₂ : Fin M_cut.n, (∃ e ∈ surf2BdryEdges M_cut.n lkTris, u₂ ∈ e) →
            Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges M_cut.n lkTris, x ∈ e ∧ y ∈ e) u₁ u₂) :=
by
  have hWheelProps :
      ∀ (N N' : ℕ)
        (W_ab : Finset (Fin N))
        (lkEdges_ab : List (Finset (Fin N)))
        (W_sp : Finset (Fin N))
        (R_sub : Finset (Finset (Fin N)))
        (h₀ : Fin N')
        (σ ψ : Fin N → Fin N')
        (ρ : Finset (Fin N) → Fin N')
        (sectorTris : Finset (Fin N) → List (Finset (Fin N'))),
        lkEdges_ab.Nodup →
        (∀ S ∈ lkEdges_ab, S.card = 2 ∧ S ⊆ W_ab) →
        IsSimpleGraphConn W_ab lkEdges_ab →
        (∀ w ∈ W_ab, (lkEdges_ab.filter (fun S => decide (w ∈ S))).length = 2) →
        W_sp ⊆ W_ab →
        (∀ S ∈ R_sub, S ∈ lkEdges_ab) →
        (∀ w ∈ W_sp, σ w ≠ h₀) →
        (∀ w ∈ W_ab, ψ w ≠ h₀) →
        (∀ S ∈ R_sub, ρ S ≠ h₀) →
        (∀ w₁ ∈ W_sp, ∀ w₂ ∈ W_sp, σ w₁ = σ w₂ → w₁ = w₂) →
        (∀ w₁ ∈ W_ab, ∀ w₂ ∈ W_ab, ψ w₁ = ψ w₂ → w₁ = w₂) →
        (∀ S₁ ∈ R_sub, ∀ S₂ ∈ R_sub, ρ S₁ = ρ S₂ → S₁ = S₂) →
        (∀ w₁ ∈ W_sp, ∀ w₂ ∈ W_ab, σ w₁ ≠ ψ w₂) →
        (∀ w ∈ W_sp, ∀ S ∈ R_sub, σ w ≠ ρ S) →
        (∀ w ∈ W_ab, ∀ S ∈ R_sub, ψ w ≠ ρ S) →
        (∀ S ∈ lkEdges_ab,
          (∃ p q : Fin N, p ≠ q ∧ S = {p, q} ∧ p ∉ W_sp ∧ q ∉ W_sp ∧ S ∉ R_sub ∧
            sectorTris S = [({h₀, ψ p, ψ q} : Finset (Fin N'))]) ∨
          (∃ x y : Fin N, x ≠ y ∧ S = {x, y} ∧ x ∉ W_sp ∧ y ∉ W_sp ∧ S ∈ R_sub ∧
            sectorTris S = [({h₀, ψ y, ρ S} : Finset (Fin N')),
                            ({h₀, ρ S, ψ x} : Finset (Fin N'))]) ∨
          (∃ y r : Fin N, y ≠ r ∧ S = {y, r} ∧ y ∈ W_sp ∧ r ∉ W_sp ∧ S ∉ R_sub ∧
            (sectorTris S = [({h₀, σ y, ψ r} : Finset (Fin N')),
                             ({σ y, ψ r, ψ y} : Finset (Fin N'))] ∨
             sectorTris S = [({σ y, ψ r, ψ y} : Finset (Fin N')),
                             ({h₀, σ y, ψ r} : Finset (Fin N'))])) ∨
          (∃ y x : Fin N, y ≠ x ∧ S = {y, x} ∧ y ∈ W_sp ∧ x ∉ W_sp ∧ S ∈ R_sub ∧
            sectorTris S = [({h₀, σ y, ψ x} : Finset (Fin N')),
                            ({σ y, ψ x, ρ S} : Finset (Fin N')),
                            ({σ y, ψ y, ρ S} : Finset (Fin N'))]) ∨
          (∃ y₀ y₁ : Fin N, y₀ ≠ y₁ ∧ S = {y₀, y₁} ∧ y₀ ∈ W_sp ∧ y₁ ∈ W_sp ∧ S ∉ R_sub ∧
            sectorTris S = [({ψ y₀, ψ y₁, σ y₁} : Finset (Fin N')),
                            ({ψ y₀, σ y₀, σ y₁} : Finset (Fin N')),
                            ({h₀, σ y₀, σ y₁} : Finset (Fin N'))])) →
        let lkTris := lkEdges_ab.flatMap sectorTris
        (∀ v ∈ surf2Verts N' lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges) ∧
        IsSimpleGraphConn (surf2Verts N' lkTris) lkTris ∧
        (surf2BdryEdges N' lkTris).Nonempty ∧
        (∀ u₁ : Fin N', (∃ e ∈ surf2BdryEdges N' lkTris, u₁ ∈ e) →
          ∀ u₂ : Fin N', (∃ e ∈ surf2BdryEdges N' lkTris, u₂ ∈ e) →
            Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N' lkTris, x ∈ e ∧ y ∈ e) u₁ u₂) := by
    intro N N' W_ab lkEdges_ab W_sp R_sub h₀ σ ψ ρ sectorTris
      hNodup hEdges hConnW hReg2 hWsp_sub hRsub_mem
      hne_σh hne_ψh hne_ρh hinj_σ hinj_ψ hinj_ρ hne_σψ hne_σρ hne_ψρ hArms
    dsimp only
    set lkTris := lkEdges_ab.flatMap sectorTris with hlkTris_def
    
    have hSymmWalk : ∀ {α : Type} {r : α → α → Prop},
        (∀ x y, r x y → r y x) → ∀ {a b : α},
          Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
      intro α r hsym a b hw
      induction hw with
      | refl => exact .refl
      | tail _ hstep ih => exact .head (hsym _ _ hstep) ih
    have hStep2 : ∀ {E : List (Finset (Fin N'))} {x z : Fin N'} (m : Fin N')
        {s₁ s₂ : Finset (Fin N')},
        s₁ ∈ E → s₂ ∈ E → x ∈ s₁ → m ∈ s₁ → m ∈ s₂ → z ∈ s₂ →
        Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) x z := by
      intro E x z m s₁ s₂ hs₁ hs₂ hx hm₁ hm₂ hz
      exact Relation.ReflTransGen.head ⟨s₁, hs₁, hx, hm₁⟩
        (Relation.ReflTransGen.single ⟨s₂, hs₂, hm₂, hz⟩)
    have hStep3 : ∀ {E : List (Finset (Fin N'))} {x z : Fin N'} (m₁ m₂ : Fin N')
        {s₁ s₂ s₃ : Finset (Fin N')},
        s₁ ∈ E → s₂ ∈ E → s₃ ∈ E →
        x ∈ s₁ → m₁ ∈ s₁ → m₁ ∈ s₂ → m₂ ∈ s₂ → m₂ ∈ s₃ → z ∈ s₃ →
        Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) x z := by
      intro E x z m₁ m₂ s₁ s₂ s₃ hs₁ hs₂ hs₃ hx hm₁a hm₁b hm₂a hm₂b hz
      exact Relation.ReflTransGen.head ⟨s₁, hs₁, hx, hm₁a⟩
        (Relation.ReflTransGen.head ⟨s₂, hs₂, hm₁b, hm₂a⟩
          (Relation.ReflTransGen.single ⟨s₃, hs₃, hm₂b, hz⟩))
    have hStarConn : ∀ (E : List (Finset (Fin N'))) (a₀ : Fin N'),
        (∃ s₀ ∈ E, a₀ ∈ s₀) →
        (∀ s ∈ E, ∀ q ∈ s, Relation.ReflTransGen (fun x y => ∃ c ∈ E, x ∈ c ∧ y ∈ c) q a₀) →
        IsSimpleGraphConn (Finset.univ.filter (fun q => ∃ s ∈ E, q ∈ s)) E := by
      intro E a₀ ⟨s₀, hs₀, ha₀⟩ hTo
      refine ⟨⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, s₀, hs₀, ha₀⟩⟩, ?_⟩
      intro u hu v hv
      rcases (Finset.mem_filter.mp hu).2 with ⟨su, hsu, hu_s⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨sv, hsv, hv_s⟩
      have h1 := hTo su hsu u hu_s
      have h2 := hSymmWalk (fun x y ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩) (hTo sv hsv v hv_s)
      exact h1.trans h2
    have hLiftCycleWalk : ∀ (ι : Fin N → Fin N') (R : Fin N' → Fin N' → Prop),
        (∀ x y, R x y → R y x) →
        (∀ S ∈ lkEdges_ab, ∀ p q : Fin N, p ≠ q → S = {p, q} →
          Relation.ReflTransGen R (ι p) (ι q)) →
        ∀ w₁ ∈ W_ab, ∀ w₂ ∈ W_ab, Relation.ReflTransGen R (ι w₁) (ι w₂) := by
      intro ι R hRsym hStepEdge w₁ hw₁ w₂ hw₂
      have hw := hConnW.2 w₁ hw₁ w₂ hw₂
      clear hw₁ hw₂
      induction hw with
      | refl => exact .refl
      | @tail mid dst _hprev hstep ih =>
        rcases hstep with ⟨S, hS_mem, hmid_S, hdst_S⟩
        by_cases hEq : mid = dst
        · subst hEq; exact ih
        · have hpair_sub : ({mid, dst} : Finset (Fin N)) ⊆ S := by
            rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hmid_S, hdst_S⟩
          have hS_eq : S = {mid, dst} :=
            (Finset.eq_of_subset_of_card_le hpair_sub
              (by rw [(hEdges S hS_mem).1, Finset.card_pair hEq])).symm
          exact ih.trans (hStepEdge S hS_mem mid dst hEq hS_eq)
    have hExSectorOfW : ∀ w ∈ W_ab, ∃ S ∈ lkEdges_ab, w ∈ S := by
      intro w hw
      have hne : lkEdges_ab.filter (fun S => decide (w ∈ S)) ≠ [] := by
        intro hnil
        have hlen := hReg2 w hw
        rw [hnil] at hlen
        contradiction
      obtain ⟨S, hS⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [List.mem_filter, decide_eq_true_eq] at hS
      exact ⟨S, hS.1, hS.2⟩
    
    have hVertInSector : ∀ S ∈ lkEdges_ab, ∀ f ∈ sectorTris S, ∀ v ∈ f,
        v = h₀ ∨ (∃ u ∈ S, u ∈ W_sp ∧ v = σ u) ∨ (S ∈ R_sub ∧ v = ρ S) ∨ (∃ u ∈ S, v = ψ u) := by
      intro S hS f hf v hv
      rcases hArms S hS with
        ⟨p, q, _, hS_eq, _, _, _, hsec⟩ |
        ⟨x, y, _, hS_eq, _, _, hSr, hsec⟩ |
        ⟨y, r, _, hS_eq, hy_sp, _, _, hsec⟩ |
        ⟨y, x, _, hS_eq, hy_sp, _, hSr, hsec⟩ |
        ⟨y₀, y₁, _, hS_eq, hy₀_sp, hy₁_sp, _, hsec⟩
      · rw [hsec] at hf
        simp only [List.mem_singleton] at hf
        subst hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨p, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨q, by rw [hS_eq]; simp, rfl⟩))
      · rw [hsec] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
          rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨y, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hSr, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨hSr, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, by rw [hS_eq]; simp, rfl⟩))
      · have hmf : f = {h₀, σ y, ψ r} ∨ f = {σ y, ψ r, ψ y} := by
          rcases hsec with h | h <;> rw [h] at hf <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          · exact hf
          · exact hf.symm
        rcases hmf with rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
          rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨y, by rw [hS_eq]; simp, hy_sp, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨r, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inl ⟨y, by rw [hS_eq]; simp, hy_sp, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨r, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨y, by rw [hS_eq]; simp, rfl⟩))
      · rw [hsec] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
          rcases hv with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨y, by rw [hS_eq]; simp, hy_sp, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨x, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inl ⟨y, by rw [hS_eq]; simp, hy_sp, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨x, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hSr, rfl⟩))
        · exact Or.inr (Or.inl ⟨y, by rw [hS_eq]; simp, hy_sp, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨y, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hSr, rfl⟩))
      · rw [hsec] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
          rcases hv with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨y₀, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨y₁, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inl ⟨y₁, by rw [hS_eq]; simp, hy₁_sp, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨y₀, by rw [hS_eq]; simp, rfl⟩))
        · exact Or.inr (Or.inl ⟨y₀, by rw [hS_eq]; simp, hy₀_sp, rfl⟩)
        · exact Or.inr (Or.inl ⟨y₁, by rw [hS_eq]; simp, hy₁_sp, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨y₀, by rw [hS_eq]; simp, hy₀_sp, rfl⟩)
        · exact Or.inr (Or.inl ⟨y₁, by rw [hS_eq]; simp, hy₁_sp, rfl⟩)
    have hLoc_σ : ∀ w ∈ W_sp, ∀ S ∈ lkEdges_ab, ∀ f ∈ sectorTris S, σ w ∈ f → w ∈ S := by
      intro w hw S hS f hf hmem
      rcases hVertInSector S hS f hf (σ w) hmem with h1 | ⟨u, huS, hu_sp, h2⟩ | ⟨hSr, h3⟩ | ⟨u, huS, h4⟩
      · exact False.elim (hne_σh w hw h1)
      · exact hinj_σ w hw u hu_sp h2 ▸ huS
      · exact False.elim (hne_σρ w hw S hSr h3)
      · exact False.elim (hne_σψ w hw u ((hEdges S hS).2 huS) h4)
    have hLoc_ρ : ∀ S₀ ∈ R_sub, ∀ S ∈ lkEdges_ab, ∀ f ∈ sectorTris S, ρ S₀ ∈ f → S = S₀ := by
      intro S₀ hS₀ S hS f hf hmem
      rcases hVertInSector S hS f hf (ρ S₀) hmem with h1 | ⟨u, _, hu_sp, h2⟩ | ⟨hSr, h3⟩ | ⟨u, huS, h4⟩
      · exact False.elim (hne_ρh S₀ hS₀ h1)
      · exact False.elim (hne_σρ u hu_sp S₀ hS₀ h2.symm)
      · exact (hinj_ρ S₀ hS₀ S hSr h3).symm
      · exact False.elim (hne_ψρ u ((hEdges S hS).2 huS) S₀ hS₀ h4.symm)
    have hLoc_ψ : ∀ w ∈ W_ab, ∀ S ∈ lkEdges_ab, ∀ f ∈ sectorTris S, ψ w ∈ f → w ∈ S := by
      intro w hw S hS f hf hmem
      rcases hVertInSector S hS f hf (ψ w) hmem with h1 | ⟨u, _, hu_sp, h2⟩ | ⟨hSr, h3⟩ | ⟨u, huS, h4⟩
      · exact False.elim (hne_ψh w hw h1)
      · exact False.elim (hne_σψ u hu_sp w hw h2.symm)
      · exact False.elim (hne_ψρ w hw S hSr h3)
      · exact hinj_ψ w hw u ((hEdges S hS).2 huS) h4 ▸ huS
    
    obtain ⟨w₀_wit, hw₀_wit⟩ := hConnW.1
    obtain ⟨S₀_wit, hS₀_wit, _⟩ := hExSectorOfW w₀_wit hw₀_wit
    have h2D_sector_to_h0 : ∀ S ∈ lkEdges_ab,
        (∃ f₀ ∈ sectorTris S, h₀ ∈ f₀) ∧
        ∀ f ∈ sectorTris S, ∀ q ∈ f,
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) q h₀ := by
      intro S hS
      have hMemSub : ∀ {f : Finset (Fin N')}, f ∈ sectorTris S → f ∈ lkTris :=
        fun hf => List.mem_flatMap.mpr ⟨S, hS, hf⟩
      rcases hArms S hS with
        ⟨p, q, _, _, _, _, _, hsec⟩ |
        ⟨x, y, _, _, _, _, _, hsec⟩ |
        ⟨y, r, _, _, _, _, _, hsec⟩ |
        ⟨y, x, _, _, _, _, _, hsec⟩ |
        ⟨y₀, y₁, _, _, _, _, _, hsec⟩
      · refine ⟨⟨{h₀, ψ p, ψ q}, by rw [hsec]; simp, by simp⟩, ?_⟩
        intro f hf u hu
        have hf_lk := hMemSub hf
        rw [hsec] at hf; simp only [List.mem_singleton] at hf; subst hf
        exact .single ⟨{h₀, ψ p, ψ q}, hf_lk, hu, by simp⟩
      · refine ⟨⟨{h₀, ψ y, ρ S}, by rw [hsec]; simp, by simp⟩, ?_⟩
        intro f hf u hu
        have hf_lk := hMemSub hf
        rw [hsec] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact .single ⟨{h₀, ψ y, ρ S}, hf_lk, hu, by simp⟩
        · exact .single ⟨{h₀, ρ S, ψ x}, hf_lk, hu, by simp⟩
      · have hT1 : ({h₀, σ y, ψ r} : Finset (Fin N')) ∈ lkTris := by
          apply hMemSub; rcases hsec with h | h <;> rw [h] <;> simp
        have hT2 : ({σ y, ψ r, ψ y} : Finset (Fin N')) ∈ lkTris := by
          apply hMemSub; rcases hsec with h | h <;> rw [h] <;> simp
        refine ⟨⟨{h₀, σ y, ψ r}, by rcases hsec with h | h <;> rw [h] <;> simp, by simp⟩, ?_⟩
        intro f hf u hu
        have hmf : f = {h₀, σ y, ψ r} ∨ f = {σ y, ψ r, ψ y} := by
          rcases hsec with h | h <;> rw [h] at hf <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          · exact hf
          · exact hf.symm
        rcases hmf with rfl | rfl
        · exact .single ⟨{h₀, σ y, ψ r}, hT1, hu, by simp⟩
        · exact hStep2 (σ y) hT2 hT1 hu (by simp) (by simp) (by simp)
      · have hT1 : ({h₀, σ y, ψ x} : Finset (Fin N')) ∈ lkTris := hMemSub (by rw [hsec]; simp)
        have hT2 : ({σ y, ψ x, ρ S} : Finset (Fin N')) ∈ lkTris := hMemSub (by rw [hsec]; simp)
        have hT3 : ({σ y, ψ y, ρ S} : Finset (Fin N')) ∈ lkTris := hMemSub (by rw [hsec]; simp)
        refine ⟨⟨{h₀, σ y, ψ x}, by rw [hsec]; simp, by simp⟩, ?_⟩
        intro f hf u hu
        rw [hsec] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact .single ⟨{h₀, σ y, ψ x}, hT1, hu, by simp⟩
        · exact hStep2 (σ y) hT2 hT1 hu (by simp) (by simp) (by simp)
        · exact hStep2 (σ y) hT3 hT1 hu (by simp) (by simp) (by simp)
      · have hT1 : ({ψ y₀, ψ y₁, σ y₁} : Finset (Fin N')) ∈ lkTris := hMemSub (by rw [hsec]; simp)
        have hT2 : ({ψ y₀, σ y₀, σ y₁} : Finset (Fin N')) ∈ lkTris := hMemSub (by rw [hsec]; simp)
        have hT3 : ({h₀, σ y₀, σ y₁} : Finset (Fin N')) ∈ lkTris := hMemSub (by rw [hsec]; simp)
        refine ⟨⟨{h₀, σ y₀, σ y₁}, by rw [hsec]; simp, by simp⟩, ?_⟩
        intro f hf u hu
        rw [hsec] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact hStep2 (σ y₁) hT1 hT3 hu (by simp) (by simp) (by simp)
        · exact hStep2 (σ y₁) hT2 hT3 hu (by simp) (by simp) (by simp)
        · exact .single ⟨{h₀, σ y₀, σ y₁}, hT3, hu, by simp⟩
    have hConn2D : IsSimpleGraphConn (surf2Verts N' lkTris) lkTris := by
      obtain ⟨f₀, hf₀, hh₀⟩ := (h2D_sector_to_h0 S₀_wit hS₀_wit).1
      refine hStarConn lkTris h₀ ⟨f₀, List.mem_flatMap.mpr ⟨S₀_wit, hS₀_wit, hf₀⟩, hh₀⟩ ?_
      intro f hf q hq
      obtain ⟨S, hS, hfS⟩ := List.mem_flatMap.mp hf
      exact (h2D_sector_to_h0 S hS).2 f hfS q hq
    
    have hTriSubsets : ∀ {e' : Finset (Fin N')} {a b d : Fin N'},
        e'.card = 2 → e' ⊆ ({a, b, d} : Finset (Fin N')) →
        e' = {a, b} ∨ e' = {a, d} ∨ e' = {b, d} := by
      intro e' a b d hcard hsub
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      rcases hsub with ⟨hu, hv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact False.elim (huv rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact False.elim (huv rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact False.elim (huv rfl)
    have hFilterFlatSingle : ∀ (S₀ : Finset (Fin N)) (p : Finset (Fin N') → Bool),
        S₀ ∈ lkEdges_ab →
        ((sectorTris S₀).filter p).length ≤ (lkTris.filter p).length := by
      intro S₀ p hS₀
      rw [hlkTris_def, List.filter_flatMap, List.length_flatMap]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _)
        (((sectorTris S₀).filter p).length)
        (List.mem_map.mpr ⟨S₀, hS₀, rfl⟩)
    have hFilterFlatTwo : ∀ (q : Finset (Fin N) → Bool) (p : Finset (Fin N') → Bool),
        (∀ S ∈ lkEdges_ab, q S = true → 1 ≤ ((sectorTris S).filter p).length) →
        (lkEdges_ab.filter q).length ≤ (lkTris.filter p).length := by
      intro q p h1
      rw [hlkTris_def]
      have hGen : ∀ (L : List (Finset (Fin N))),
          (∀ S ∈ L, q S = true → 1 ≤ ((sectorTris S).filter p).length) →
          (L.filter q).length ≤ ((L.flatMap sectorTris).filter p).length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons S tl ih =>
          intro hL
          rw [List.flatMap_cons, List.filter_append, List.length_append]
          have htl := ih (fun S' hS' => hL S' (List.mem_cons_of_mem _ hS'))
          cases hq : q S
          · simp [hq]; omega
          · have hhd := hL S List.mem_cons_self hq
            simp [hq]; omega
      exact hGen lkEdges_ab h1
    have hFilterFlatUnique : ∀ (S₀ : Finset (Fin N)) (p : Finset (Fin N') → Bool),
        S₀ ∈ lkEdges_ab →
        (∀ S ∈ lkEdges_ab, S ≠ S₀ → ((sectorTris S).filter p).length = 0) →
        (lkTris.filter p).length = ((sectorTris S₀).filter p).length := by
      intro S₀ p hS₀ hZero
      rw [hlkTris_def]
      have hGen : ∀ (L : List (Finset (Fin N))),
          L.Nodup → S₀ ∈ L →
          (∀ S ∈ L, S ≠ S₀ → ((sectorTris S).filter p).length = 0) →
          ((L.flatMap sectorTris).filter p).length = ((sectorTris S₀).filter p).length := by
        intro L
        induction L with
        | nil => intro _ hmem _; cases hmem
        | cons S tl ih =>
          intro hnd hmem hZ
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.filter_append, List.length_append]
          rcases List.mem_cons.mp hmem with rfl | htl_mem
          · have hRestZero : ∀ (L' : List (Finset (Fin N))),
                (∀ S' ∈ L', ((sectorTris S').filter p).length = 0) →
                ((L'.flatMap sectorTris).filter p).length = 0 := by
              intro L'
              induction L' with
              | nil => intro _; simp
              | cons a l' ih' =>
                intro h0
                rw [List.flatMap_cons, List.filter_append, List.length_append,
                    h0 a List.mem_cons_self,
                    ih' (fun x hx => h0 x (List.mem_cons_of_mem _ hx))]
            rw [hRestZero tl (fun S' hS' => hZ S' (List.mem_cons_of_mem _ hS') (fun heq => hnd.1 (heq ▸ hS')))]
            omega
          · have hS_ne : S ≠ S₀ := fun heq => hnd.1 (heq ▸ htl_mem)
            rw [hZ S List.mem_cons_self hS_ne, zero_add]
            exact ih hnd.2 htl_mem (fun S' hS' => hZ S' (List.mem_cons_of_mem _ hS'))
      exact hGen lkEdges_ab hNodup hS₀ hZero
    have hSub3_iff : ∀ (x y a b d : Fin N'),
        ({x, y} : Finset (Fin N')) ⊆ {a, b, d} ↔
        (x = a ∨ x = b ∨ x = d) ∧ (y = a ∨ y = b ∨ y = d) := by
      intro x y a b d
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hFilterPos : ∀ {L : List (Finset (Fin N'))} {e' f : Finset (Fin N')},
        f ∈ L → e' ⊆ f → 1 ≤ (L.filter (fun g => decide (e' ⊆ g))).length := by
      intro L e' f hf hsub
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩)
    have hSpokeCountGe2 : ∀ (e' : Finset (Fin N')),
        ((∃ w ∈ W_ab, w ∉ W_sp ∧ e' = {h₀, ψ w}) ∨
         (∃ w ∈ W_sp, e' = {h₀, σ w} ∨ e' = {σ w, ψ w})) →
        2 ≤ (lkTris.filter (fun f => decide (e' ⊆ f))).length := by
      intro e' hsp
      rcases hsp with ⟨w, hw, hw_nsp, rfl⟩ | ⟨w, hw_sp, he_eq⟩
      · rw [← hReg2 w hw]
        refine hFilterFlatTwo (fun S => decide (w ∈ S)) _ ?_
        intro S hS hw_dec
        have hwS : w ∈ S := of_decide_eq_true hw_dec
        rcases hArms S hS with
          ⟨p, q, _, hS_eq, _, _, _, hsec⟩ |
          ⟨x, y, _, hS_eq, _, _, _, hsec⟩ |
          ⟨y, r, _, hS_eq, hy_sp, _, _, hsec⟩ |
          ⟨y, x, _, hS_eq, hy_sp, _, _, hsec⟩ |
          ⟨y₀, y₁, _, hS_eq, hy₀_sp, hy₁_sp, _, _⟩
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          refine hFilterPos (f := {h₀, ψ p, ψ q}) (by rw [hsec]; simp) ?_
          rw [hSub3_iff]; rcases hwS with rfl | rfl <;> simp
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact hFilterPos (f := {h₀, ρ S, ψ w}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
          · exact hFilterPos (f := {h₀, ψ w, ρ S}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hwr : w = r := by rcases hwS with rfl | rfl; exact False.elim (hw_nsp hy_sp); rfl
          subst hwr
          refine hFilterPos (f := {h₀, σ y, ψ w}) ?_ (by rw [hSub3_iff]; simp)
          rcases hsec with h | h <;> rw [h] <;> simp
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hwx : w = x := by rcases hwS with rfl | rfl; exact False.elim (hw_nsp hy_sp); rfl
          subst hwx
          exact hFilterPos (f := {h₀, σ y, ψ w}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact False.elim (hw_nsp hy₀_sp)
          · exact False.elim (hw_nsp hy₁_sp)
      · have hw : w ∈ W_ab := hWsp_sub hw_sp
        rw [← hReg2 w hw]
        refine hFilterFlatTwo (fun S => decide (w ∈ S)) _ ?_
        intro S hS hw_dec
        have hwS : w ∈ S := of_decide_eq_true hw_dec
        rcases hArms S hS with
          ⟨p, q, _, hS_eq, hp_nsp, hq_nsp, _, _⟩ |
          ⟨x, y, _, hS_eq, hx_nsp, hy_nsp, _, _⟩ |
          ⟨y, r, _, hS_eq, _, hr_nsp, _, hsec⟩ |
          ⟨y, x, _, hS_eq, _, hx_nsp, _, hsec⟩ |
          ⟨y₀, y₁, _, hS_eq, _, _, _, hsec⟩
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact False.elim (hp_nsp hw_sp)
          · exact False.elim (hq_nsp hw_sp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact False.elim (hx_nsp hw_sp)
          · exact False.elim (hy_nsp hw_sp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hwy : w = y := by rcases hwS with rfl | rfl; rfl; exact False.elim (hr_nsp hw_sp)
          subst hwy
          rcases he_eq with rfl | rfl
          · refine hFilterPos (f := {h₀, σ w, ψ r}) ?_ (by rw [hSub3_iff]; simp)
            rcases hsec with h | h <;> rw [h] <;> simp
          · refine hFilterPos (f := {σ w, ψ r, ψ w}) ?_ (by rw [hSub3_iff]; simp)
            rcases hsec with h | h <;> rw [h] <;> simp
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hwy : w = y := by rcases hwS with rfl | rfl; rfl; exact False.elim (hx_nsp hw_sp)
          subst hwy
          rcases he_eq with rfl | rfl
          · exact hFilterPos (f := {h₀, σ w, ψ x}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
          · exact hFilterPos (f := {σ w, ψ w, ρ S}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases he_eq with rfl | rfl
          · refine hFilterPos (f := {h₀, σ y₀, σ y₁}) (by rw [hsec]; simp) ?_
            rw [hSub3_iff]; rcases hwS with rfl | rfl <;> simp
          · rcases hwS with rfl | rfl
            · exact hFilterPos (f := {ψ w, σ w, σ y₁}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
            · exact hFilterPos (f := {ψ y₀, ψ w, σ w}) (by rw [hsec]; simp) (by rw [hSub3_iff]; simp)
    let IsRimEdge (e' : Finset (Fin N')) : Prop :=
      ∃ S ∈ lkEdges_ab,
        (S ∉ R_sub ∧ ∃ p q : Fin N, p ≠ q ∧ S = {p, q} ∧ e' = {ψ p, ψ q}) ∨
        (S ∈ R_sub ∧ ∃ w ∈ S, e' = {ψ w, ρ S})
    have hRimIff : ∀ e' : Finset (Fin N'),
        e' ∈ surf2BdryEdges N' lkTris ↔ IsRimEdge e' := by
      intro e'
      constructor
      · intro hbdry
        simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hbdry
        rcases hbdry with ⟨⟨hcard2, f, hf_lk, he_sub⟩, hlen1⟩
        obtain ⟨S₀, hS₀, hf_sec⟩ := List.mem_flatMap.mp hf_lk
        have hNotGe2 : ¬ (2 ≤ (lkTris.filter (fun g => decide (e' ⊆ g))).length) := by omega
        have hDiag2 : ∀ {T₁ T₂ : Finset (Fin N')},
            (sectorTris S₀ = [T₁, T₂] ∨ sectorTris S₀ = [T₂, T₁] ∨
             (∃ T₃, sectorTris S₀ = [T₁, T₂, T₃] ∨ sectorTris S₀ = [T₃, T₁, T₂] ∨
                    sectorTris S₀ = [T₁, T₃, T₂])) →
            e' ⊆ T₁ → e' ⊆ T₂ → False := by
          intro T₁ T₂ hcases h1 h2
          have hGe2 : ∀ (p : Finset (Fin N') → Bool), p T₁ = true → p T₂ = true →
              2 ≤ ((sectorTris S₀).filter p).length := by
            intro p hp1 hp2
            rcases hcases with h | h | ⟨T₃, h | h | h⟩
            · rw [h, List.filter_cons_of_pos hp1, List.filter_cons_of_pos hp2, List.filter_nil]; simp
            · rw [h, List.filter_cons_of_pos hp2, List.filter_cons_of_pos hp1, List.filter_nil]; simp
            · rw [h, List.filter_cons_of_pos hp1, List.filter_cons_of_pos hp2]; simp
            · rw [h]; cases hp3 : p T₃
              · rw [List.filter_cons_of_neg (by simp [hp3]), List.filter_cons_of_pos hp1, List.filter_cons_of_pos hp2]; simp
              · rw [List.filter_cons_of_pos hp3, List.filter_cons_of_pos hp1, List.filter_cons_of_pos hp2]; simp
            · rw [h, List.filter_cons_of_pos hp1]; cases hp3 : p T₃
              · rw [List.filter_cons_of_neg (by simp [hp3]), List.filter_cons_of_pos hp2]; simp
              · rw [List.filter_cons_of_pos hp3, List.filter_cons_of_pos hp2]; simp
          exact hNotGe2 (le_trans
            (hGe2 (fun g => decide (e' ⊆ g)) (decide_eq_true h1) (decide_eq_true h2))
            (hFilterFlatSingle S₀ _ hS₀))
        have hS₀_sub := (hEdges S₀ hS₀).2
        rcases hArms S₀ hS₀ with
          ⟨p, q, hpq, hS_eq, hp_nsp, hq_nsp, hSnr, hsec⟩ |
          ⟨x, y, hxy, hS_eq, hx_nsp, hy_nsp, hSr, hsec⟩ |
          ⟨y, r, hyr, hS_eq, hy_sp, hr_nsp, hSnr, hsec⟩ |
          ⟨y, x, hyx, hS_eq, hy_sp, hx_nsp, hSr, hsec⟩ |
          ⟨y₀, y₁, hy01, hS_eq, hy₀_sp, hy₁_sp, hSnr, hsec⟩
        · have hpW : p ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
          have hqW : q ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
          rw [hsec] at hf_sec; simp only [List.mem_singleton] at hf_sec; subst hf_sec
          rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
          · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inl ⟨p, hpW, hp_nsp, rfl⟩)))
          · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inl ⟨q, hqW, hq_nsp, rfl⟩)))
          · exact ⟨S₀, hS₀, Or.inl ⟨hSnr, p, q, hpq, hS_eq, rfl⟩⟩
        · have hxW : x ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
          have hyW : y ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
          rw [hsec] at hf_sec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_sec
          rcases hf_sec with rfl | rfl
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inl ⟨y, hyW, hy_nsp, rfl⟩)))
            · exact False.elim (hDiag2 (Or.inl hsec) (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact ⟨S₀, hS₀, Or.inr ⟨hSr, y, by rw [hS_eq]; simp, rfl⟩⟩
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hDiag2 (Or.inl hsec) (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inl ⟨x, hxW, hx_nsp, rfl⟩)))
            · exact ⟨S₀, hS₀, Or.inr ⟨hSr, x, by rw [hS_eq]; simp, Finset.pair_comm _ _⟩⟩
        · have hrW : r ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
          have hmf : f = {h₀, σ y, ψ r} ∨ f = {σ y, ψ r, ψ y} := by
            rcases hsec with h | h <;> rw [h] at hf_sec <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_sec
            · exact hf_sec
            · exact hf_sec.symm
          rcases hmf with rfl | rfl
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y, hy_sp, Or.inl rfl⟩)))
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inl ⟨r, hrW, hr_nsp, rfl⟩)))
            · exact False.elim (hDiag2 (T₁ := {h₀, σ y, ψ r}) (T₂ := {σ y, ψ r, ψ y})
                (by rcases hsec with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hDiag2 (T₁ := {h₀, σ y, ψ r}) (T₂ := {σ y, ψ r, ψ y})
                (by rcases hsec with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y, hy_sp, Or.inr rfl⟩)))
            · exact ⟨S₀, hS₀, Or.inl ⟨hSnr, y, r, hyr, hS_eq, Finset.pair_comm _ _⟩⟩
        · have hxW : x ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
          rw [hsec] at hf_sec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_sec
          rcases hf_sec with rfl | rfl | rfl
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y, hy_sp, Or.inl rfl⟩)))
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inl ⟨x, hxW, hx_nsp, rfl⟩)))
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{σ y, ψ y, ρ S₀}, Or.inl hsec⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{σ y, ψ y, ρ S₀}, Or.inl hsec⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{h₀, σ y, ψ x}, Or.inr (Or.inl hsec)⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact ⟨S₀, hS₀, Or.inr ⟨hSr, x, by rw [hS_eq]; simp, rfl⟩⟩
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y, hy_sp, Or.inr rfl⟩)))
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{h₀, σ y, ψ x}, Or.inr (Or.inl hsec)⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact ⟨S₀, hS₀, Or.inr ⟨hSr, y, by rw [hS_eq]; simp, rfl⟩⟩
        · rw [hsec] at hf_sec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_sec
          rcases hf_sec with rfl | rfl | rfl
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact ⟨S₀, hS₀, Or.inl ⟨hSnr, y₀, y₁, hy01, hS_eq, rfl⟩⟩
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{h₀, σ y₀, σ y₁}, Or.inl hsec⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y₁, hy₁_sp, Or.inr (Finset.pair_comm _ _)⟩)))
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y₀, hy₀_sp, Or.inr (Finset.pair_comm _ _)⟩)))
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{h₀, σ y₀, σ y₁}, Or.inl hsec⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{ψ y₀, ψ y₁, σ y₁}, Or.inr (Or.inl hsec)⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
          · rcases hTriSubsets hcard2 he_sub with rfl | rfl | rfl
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y₀, hy₀_sp, Or.inl rfl⟩)))
            · exact False.elim (hNotGe2 (hSpokeCountGe2 _ (Or.inr ⟨y₁, hy₁_sp, Or.inl rfl⟩)))
            · exact False.elim (hDiag2 (Or.inr (Or.inr ⟨{ψ y₀, ψ y₁, σ y₁}, Or.inr (Or.inl hsec)⟩))
                (by rw [hSub3_iff]; simp) (by rw [hSub3_iff]; simp))
      · rintro ⟨S₀, hS₀, ⟨hSnr, p, q, hpq, hS_eq, rfl⟩ | ⟨hSr, w, hwS₀, rfl⟩⟩
        · have hpW : p ∈ W_ab := (hEdges S₀ hS₀).2 (by rw [hS_eq]; simp)
          have hqW : q ∈ W_ab := (hEdges S₀ hS₀).2 (by rw [hS_eq]; simp)
          have hψne : ψ p ≠ ψ q := fun heq => hpq (hinj_ψ p hpW q hqW heq)
          have hcard2 : ({ψ p, ψ q} : Finset (Fin N')).card = 2 := Finset.card_pair hψne
          have hOther0 : ∀ S ∈ lkEdges_ab, S ≠ S₀ →
              ((sectorTris S).filter (fun f => decide (({ψ p, ψ q} : Finset (Fin N')) ⊆ f))).length = 0 := by
            intro S hS hne
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f hf
            simp only [decide_eq_true_eq]
            intro hsub
            rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
            have hpS : p ∈ S := hLoc_ψ p hpW S hS f hf hsub.1
            have hqS : q ∈ S := hLoc_ψ q hqW S hS f hf hsub.2
            have hSS₀ : S₀ ⊆ S := by
              rw [hS_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨hpS, hqS⟩
            have hEq := Finset.eq_of_subset_of_card_le hSS₀
              (by rw [(hEdges S hS).1, (hEdges S₀ hS₀).1])
            exact hne hEq.symm
          have hSelf1 : ((sectorTris S₀).filter (fun f => decide (({ψ p, ψ q} : Finset (Fin N')) ⊆ f))).length = 1 := by
            rcases hArms S₀ hS₀ with
              ⟨p', q', _, hS_eq', _, _, _, hsec⟩ |
              ⟨_, _, _, _, _, _, hSr, _⟩ |
              ⟨y, r, hyr, hS_eq', hy_sp, _, _, hsec⟩ |
              ⟨_, _, _, _, _, _, hSr, _⟩ |
              ⟨y₀, y₁, hy01, hS_eq', hy₀_sp, hy₁_sp, _, hsec⟩
            · have hpair_eq : ({ψ p, ψ q} : Finset (Fin N')) = {ψ p', ψ q'} := by
                have hpq' : ({p, q} : Finset (Fin N)) = {p', q'} := hS_eq.symm.trans hS_eq'
                have hp_mem : p ∈ ({p', q'} : Finset (Fin N)) := by rw [← hpq']; simp
                have hq_mem : q ∈ ({p', q'} : Finset (Fin N)) := by rw [← hpq']; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
                rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
                · exact False.elim (hpq rfl)
                · rfl
                · exact Finset.pair_comm _ _
                · exact False.elim (hpq rfl)
              rw [hpair_eq, hsec]
              have hsub : ({ψ p', ψ q'} : Finset (Fin N')) ⊆ {h₀, ψ p', ψ q'} := by rw [hSub3_iff]; simp
              simp [hsub]
            · exact False.elim (hSnr hSr)
            · have hpair_eq : ({ψ p, ψ q} : Finset (Fin N')) = {ψ y, ψ r} := by
                have hpq' : ({p, q} : Finset (Fin N)) = {y, r} := hS_eq.symm.trans hS_eq'
                have hp_mem : p ∈ ({y, r} : Finset (Fin N)) := by rw [← hpq']; simp
                have hq_mem : q ∈ ({y, r} : Finset (Fin N)) := by rw [← hpq']; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
                rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
                · exact False.elim (hpq rfl)
                · rfl
                · exact Finset.pair_comm _ _
                · exact False.elim (hpq rfl)
              have hyW : y ∈ W_ab := hWsp_sub hy_sp
              have hrW : r ∈ W_ab := (hEdges S₀ hS₀).2 (by rw [hS_eq']; simp)
              have hnsub1 : ¬ (({ψ y, ψ r} : Finset (Fin N')) ⊆ {h₀, σ y, ψ r}) := by
                rw [hSub3_iff]
                rintro ⟨h1 | h2 | h3, _⟩
                · exact hne_ψh y hyW h1
                · exact hne_σψ y hy_sp y hyW h2.symm
                · exact hyr (hinj_ψ y hyW r hrW h3)
              have hsub2 : ({ψ y, ψ r} : Finset (Fin N')) ⊆ {σ y, ψ r, ψ y} := by rw [hSub3_iff]; simp
              rw [hpair_eq]
              rcases hsec with h | h <;> rw [h] <;> simp [hnsub1, hsub2]
            · exact False.elim (hSnr hSr)
            · have hpair_eq : ({ψ p, ψ q} : Finset (Fin N')) = {ψ y₀, ψ y₁} := by
                have hpq' : ({p, q} : Finset (Fin N)) = {y₀, y₁} := hS_eq.symm.trans hS_eq'
                have hp_mem : p ∈ ({y₀, y₁} : Finset (Fin N)) := by rw [← hpq']; simp
                have hq_mem : q ∈ ({y₀, y₁} : Finset (Fin N)) := by rw [← hpq']; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
                rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
                · exact False.elim (hpq rfl)
                · rfl
                · exact Finset.pair_comm _ _
                · exact False.elim (hpq rfl)
              have hy₀W : y₀ ∈ W_ab := hWsp_sub hy₀_sp
              have hy₁W : y₁ ∈ W_ab := hWsp_sub hy₁_sp
              have hsub1 : ({ψ y₀, ψ y₁} : Finset (Fin N')) ⊆ {ψ y₀, ψ y₁, σ y₁} := by rw [hSub3_iff]; simp
              have hnsub2 : ¬ (({ψ y₀, ψ y₁} : Finset (Fin N')) ⊆ {ψ y₀, σ y₀, σ y₁}) := by
                rw [hSub3_iff]
                rintro ⟨_, h1 | h2 | h3⟩
                · exact hy01 (hinj_ψ y₀ hy₀W y₁ hy₁W h1.symm)
                · exact hne_σψ y₀ hy₀_sp y₁ hy₁W h2.symm
                · exact hne_σψ y₁ hy₁_sp y₁ hy₁W h3.symm
              have hnsub3 : ¬ (({ψ y₀, ψ y₁} : Finset (Fin N')) ⊆ {h₀, σ y₀, σ y₁}) := by
                rw [hSub3_iff]
                rintro ⟨h1 | h2 | h3, _⟩
                · exact hne_ψh y₀ hy₀W h1
                · exact hne_σψ y₀ hy₀_sp y₀ hy₀W h2.symm
                · exact hne_σψ y₁ hy₁_sp y₀ hy₀W h3.symm
              rw [hpair_eq, hsec]
              simp [hsub1, hnsub2, hnsub3]
          have hTot1 : (lkTris.filter (fun f => decide (({ψ p, ψ q} : Finset (Fin N')) ⊆ f))).length = 1 :=
            (hFilterFlatUnique S₀ _ hS₀ hOther0).trans hSelf1
          have hne_f : lkTris.filter (fun f => decide (({ψ p, ψ q} : Finset (Fin N')) ⊆ f)) ≠ [] := by
            intro hnil; rw [hnil] at hTot1; contradiction
          obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil _ hne_f
          simp only [List.mem_filter, decide_eq_true_eq] at hf₀
          simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hcard2, f₀, hf₀.1, hf₀.2⟩, hTot1⟩
        · have hwW : w ∈ W_ab := (hEdges S₀ hS₀).2 hwS₀
          have hcard2 : ({ψ w, ρ S₀} : Finset (Fin N')).card = 2 := Finset.card_pair (hne_ψρ w hwW S₀ hSr)
          have hOther0 : ∀ S ∈ lkEdges_ab, S ≠ S₀ →
              ((sectorTris S).filter (fun f => decide (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ f))).length = 0 := by
            intro S hS hne
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f hf
            simp only [decide_eq_true_eq]
            intro hsub
            rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
            exact hne (hLoc_ρ S₀ hSr S hS f hf hsub.2)
          have hSelf1 : ((sectorTris S₀).filter (fun f => decide (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ f))).length = 1 := by
            rcases hArms S₀ hS₀ with
              ⟨_, _, _, _, _, _, hSnr, _⟩ |
              ⟨x, y, hxy, hS_eq, _, _, _, hsec⟩ |
              ⟨_, _, _, _, _, _, hSnr, _⟩ |
              ⟨y, x, hyx, hS_eq, hy_sp, _, _, hsec⟩ |
              ⟨_, _, _, _, _, _, hSnr, _⟩
            · exact False.elim (hSnr hSr)
            · have hxW : x ∈ W_ab := (hEdges S₀ hS₀).2 (by rw [hS_eq]; simp)
              have hyW : y ∈ W_ab := (hEdges S₀ hS₀).2 (by rw [hS_eq]; simp)
              rw [hS_eq] at hwS₀; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS₀
              rw [hsec]
              rcases hwS₀ with rfl | rfl
              · have hn1 : ¬ (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {h₀, ψ y, ρ S₀}) := by
                  rw [hSub3_iff]
                  rintro ⟨h1 | h2 | h3, _⟩
                  · exact hne_ψh w hxW h1
                  · exact hxy (hinj_ψ w hxW y hyW h2)
                  · exact hne_ψρ w hxW S₀ hSr h3
                have hs2 : ({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {h₀, ρ S₀, ψ w} := by rw [hSub3_iff]; simp
                simp [hn1, hs2]
              · have hs1 : ({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {h₀, ψ w, ρ S₀} := by rw [hSub3_iff]; simp
                have hn2 : ¬ (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {h₀, ρ S₀, ψ x}) := by
                  rw [hSub3_iff]
                  rintro ⟨h1 | h2 | h3, _⟩
                  · exact hne_ψh w hyW h1
                  · exact hne_ψρ w hyW S₀ hSr h2
                  · exact hxy (hinj_ψ x hxW w hyW h3.symm)
                simp [hs1, hn2]
            · exact False.elim (hSnr hSr)
            · have hxW : x ∈ W_ab := (hEdges S₀ hS₀).2 (by rw [hS_eq]; simp)
              have hyW : y ∈ W_ab := hWsp_sub hy_sp
              rw [hS_eq] at hwS₀; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS₀
              rw [hsec]
              have hn0 : ¬ (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {h₀, σ y, ψ x}) := by
                rw [hSub3_iff]
                rintro ⟨_, h1 | h2 | h3⟩
                · exact hne_ρh S₀ hSr h1
                · exact hne_σρ y hy_sp S₀ hSr h2.symm
                · exact hne_ψρ x hxW S₀ hSr h3.symm
              rcases hwS₀ with rfl | rfl
              · have hn1 : ¬ (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {σ w, ψ x, ρ S₀}) := by
                  rw [hSub3_iff]
                  rintro ⟨h1 | h2 | h3, _⟩
                  · exact hne_σψ w hy_sp w hyW h1.symm
                  · exact hyx (hinj_ψ w hyW x hxW h2)
                  · exact hne_ψρ w hyW S₀ hSr h3
                have hs2 : ({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {σ w, ψ w, ρ S₀} := by rw [hSub3_iff]; simp
                simp [hn0, hn1, hs2]
              · have hs1 : ({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {σ y, ψ w, ρ S₀} := by rw [hSub3_iff]; simp
                have hn2 : ¬ (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ {σ y, ψ y, ρ S₀}) := by
                  rw [hSub3_iff]
                  rintro ⟨h1 | h2 | h3, _⟩
                  · exact hne_σψ y hy_sp w hxW h1.symm
                  · exact hyx (hinj_ψ y hyW w hxW h2.symm)
                  · exact hne_ψρ w hxW S₀ hSr h3
                simp [hn0, hs1, hn2]
            · exact False.elim (hSnr hSr)
          have hTot1 : (lkTris.filter (fun f => decide (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ f))).length = 1 :=
            (hFilterFlatUnique S₀ _ hS₀ hOther0).trans hSelf1
          have hne_f : lkTris.filter (fun f => decide (({ψ w, ρ S₀} : Finset (Fin N')) ⊆ f)) ≠ [] := by
            intro hnil; rw [hnil] at hTot1; contradiction
          obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil _ hne_f
          simp only [List.mem_filter, decide_eq_true_eq] at hf₀
          simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hcard2, f₀, hf₀.1, hf₀.2⟩, hTot1⟩
    have hBdryNe : (surf2BdryEdges N' lkTris).Nonempty := by
      obtain ⟨p₀, q₀, hpq₀, hS₀_pq⟩ := Finset.card_eq_two.mp (hEdges S₀_wit hS₀_wit).1
      by_cases hSr : S₀_wit ∈ R_sub
      · refine ⟨{ψ p₀, ρ S₀_wit}, (hRimIff _).mpr ⟨S₀_wit, hS₀_wit, Or.inr ⟨hSr, p₀, ?_, rfl⟩⟩⟩
        rw [hS₀_pq]; simp
      · exact ⟨{ψ p₀, ψ q₀}, (hRimIff _).mpr ⟨S₀_wit, hS₀_wit, Or.inl ⟨hSr, p₀, q₀, hpq₀, hS₀_pq, rfl⟩⟩⟩
    have hBdryConn : ∀ u₁ : Fin N', (∃ e ∈ surf2BdryEdges N' lkTris, u₁ ∈ e) →
        ∀ u₂ : Fin N', (∃ e ∈ surf2BdryEdges N' lkTris, u₂ ∈ e) →
          Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N' lkTris, x ∈ e ∧ y ∈ e) u₁ u₂ := by
      have hCornerWalk : ∀ w₁ ∈ W_ab, ∀ w₂ ∈ W_ab,
          Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N' lkTris, x ∈ e ∧ y ∈ e) (ψ w₁) (ψ w₂) := by
        refine hLiftCycleWalk ψ _ (fun x y ⟨e, he, hx, hy⟩ => ⟨e, he, hy, hx⟩) ?_
        intro S hS p q hpq hS_eq
        by_cases hSr : S ∈ R_sub
        · have he1 : ({ψ p, ρ S} : Finset (Fin N')) ∈ surf2BdryEdges N' lkTris :=
            (hRimIff _).mpr ⟨S, hS, Or.inr ⟨hSr, p, by rw [hS_eq]; simp, rfl⟩⟩
          have he2 : ({ψ q, ρ S} : Finset (Fin N')) ∈ surf2BdryEdges N' lkTris :=
            (hRimIff _).mpr ⟨S, hS, Or.inr ⟨hSr, q, by rw [hS_eq]; simp, rfl⟩⟩
          exact .head ⟨{ψ p, ρ S}, he1, by simp, show ρ S ∈ ({ψ p, ρ S} : Finset (Fin N')) by simp⟩
            (.single ⟨{ψ q, ρ S}, he2, by simp, by simp⟩)
        · have he : ({ψ p, ψ q} : Finset (Fin N')) ∈ surf2BdryEdges N' lkTris :=
            (hRimIff _).mpr ⟨S, hS, Or.inl ⟨hSr, p, q, hpq, hS_eq, rfl⟩⟩
          exact .single ⟨{ψ p, ψ q}, he, by simp, by simp⟩
      have hToCorner : ∀ u : Fin N', (∃ e ∈ surf2BdryEdges N' lkTris, u ∈ e) →
          ∃ w ∈ W_ab,
            Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N' lkTris, x ∈ e ∧ y ∈ e) u (ψ w) := by
        rintro u ⟨e, he, hu⟩
        rcases (hRimIff e).mp he with ⟨S, hS, ⟨_, p, q, _, hS_eq, rfl⟩ | ⟨hSr, w, hwS, rfl⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact ⟨p, (hEdges S hS).2 (by rw [hS_eq]; simp), .refl⟩
          · exact ⟨q, (hEdges S hS).2 (by rw [hS_eq]; simp), .refl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          have hwW : w ∈ W_ab := (hEdges S hS).2 hwS
          rcases hu with rfl | rfl
          · exact ⟨w, hwW, .refl⟩
          · exact ⟨w, hwW, .single ⟨{ψ w, ρ S}, he, by simp, by simp⟩⟩
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨w₁, hw₁, h1⟩ := hToCorner u₁ hu₁
      obtain ⟨w₂, hw₂, h2⟩ := hToCorner u₂ hu₂
      exact h1.trans ((hCornerWalk w₁ hw₁ w₂ hw₂).trans
        (hSymmWalk (fun x y ⟨e, he, hx, hy⟩ => ⟨e, he, hy, hx⟩) h2))
    
    let lkMap (v : Fin N') (L : List (Finset (Fin N'))) : List (Finset (Fin N')) :=
      (L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    have hLkMapFlat : ∀ (v : Fin N'),
        (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) =
          lkEdges_ab.flatMap (fun S => lkMap v (sectorTris S)) := by
      intro v
      rw [hlkTris_def, List.filter_flatMap, List.map_flatMap]
    have hLkMap2 : ∀ (v : Fin N') (f₁ f₂ : Finset (Fin N')),
        lkMap v [f₁, f₂] = lkMap v [f₁] ++ lkMap v [f₂] := by
      intro v f₁ f₂
      change (([f₁] ++ [f₂]).filter (fun g => decide (v ∈ g))).map (fun g => g \ {v}) = _
      rw [List.filter_append, List.map_append]
    have hLkMap3 : ∀ (v : Fin N') (f₁ f₂ f₃ : Finset (Fin N')),
        lkMap v [f₁, f₂, f₃] = lkMap v [f₁] ++ lkMap v [f₂] ++ lkMap v [f₃] := by
      intro v f₁ f₂ f₃
      change (([f₁] ++ [f₂] ++ [f₃]).filter (fun g => decide (v ∈ g))).map (fun g => g \ {v}) = _
      rw [List.filter_append, List.filter_append, List.map_append, List.map_append]
    have hSdiff3_1 : ∀ {a b d : Fin N'}, b ≠ a → d ≠ a →
        lkMap a [{a, b, d}] = [{b, d}] := by
      intro a b d hba hda
      have hmem : a ∈ ({a, b, d} : Finset (Fin N')) := by simp
      have hsd : ({a, b, d} : Finset (Fin N')) \ {a} = {b, d} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ rfl | rfl | rfl, hne⟩
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hba⟩
          · exact ⟨Or.inr (Or.inr rfl), hda⟩
      simp [lkMap, hmem, hsd]
    have hSdiff3_2 : ∀ {a b d : Fin N'}, a ≠ b → d ≠ b →
        lkMap b [{a, b, d}] = [{a, d}] := by
      intro a b d hab hdb
      have heq : ({a, b, d} : Finset (Fin N')) = {b, a, d} := by ext z; simp; tauto
      rw [heq]; exact hSdiff3_1 hab hdb
    have hSdiff3_3 : ∀ {a b d : Fin N'}, a ≠ d → b ≠ d →
        lkMap d [{a, b, d}] = [{a, b}] := by
      intro a b d had hbd
      have heq : ({a, b, d} : Finset (Fin N')) = {d, a, b} := by ext z; simp; tauto
      rw [heq]; exact hSdiff3_1 had hbd
    have hSdiff3_0 : ∀ {v a b d : Fin N'}, v ≠ a → v ≠ b → v ≠ d →
        lkMap v [{a, b, d}] = [] := by
      intro v a b d hva hvb hvd
      have hnmem : v ∉ ({a, b, d} : Finset (Fin N')) := by
        simp [hva, hvb, hvd]
      simp [lkMap, hnmem]
    have h1D_h₀ :
        let lkEdges := (lkTris.filter (fun f => decide (h₀ ∈ f))).map (fun f => f \ {h₀})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges := by
      dsimp only
      set lkEdges := (lkTris.filter (fun f => decide (h₀ ∈ f))).map (fun f => f \ {h₀})
      let ν : Fin N → Fin N' := fun w => if w ∈ W_sp then σ w else ψ w
      have hSecH0 : ∀ S ∈ lkEdges_ab,
          (∃ p q : Fin N, p ≠ q ∧ S = {p, q} ∧ lkMap h₀ (sectorTris S) = [{ν p, ν q}]) ∨
          (∃ x y : Fin N, x ≠ y ∧ S = {x, y} ∧ S ∈ R_sub ∧
            lkMap h₀ (sectorTris S) = [{ν y, ρ S}, {ρ S, ν x}]) := by
        intro S hS
        have hS_sub := (hEdges S hS).2
        rcases hArms S hS with
          ⟨p, q, hpq, hS_eq, hp_nsp, hq_nsp, _, hsec⟩ |
          ⟨x, y, hxy, hS_eq, hx_nsp, hy_nsp, hSr, hsec⟩ |
          ⟨y, r, hyr, hS_eq, hy_sp, hr_nsp, _, hsec⟩ |
          ⟨y, x, hyx, hS_eq, hy_sp, hx_nsp, hSr, hsec⟩ |
          ⟨y₀, y₁, hy01, hS_eq, hy₀_sp, hy₁_sp, _, hsec⟩
        · left; refine ⟨p, q, hpq, hS_eq, ?_⟩
          have hpW : p ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          have hqW : q ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          rw [hsec, hSdiff3_1 (hne_ψh p hpW) (hne_ψh q hqW)]
          simp [ν, hp_nsp, hq_nsp]
        · right; refine ⟨x, y, hxy, hS_eq, hSr, ?_⟩
          have hxW : x ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          have hyW : y ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          rw [hsec, hLkMap2,
              hSdiff3_1 (hne_ψh y hyW) (hne_ρh S hSr),
              hSdiff3_1 (hne_ρh S hSr) (hne_ψh x hxW)]
          simp [ν, hx_nsp, hy_nsp]
        · left; refine ⟨y, r, hyr, hS_eq, ?_⟩
          have hyW : y ∈ W_ab := hWsp_sub hy_sp
          have hrW : r ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          rcases hsec with h | h <;> rw [h, hLkMap2]
          · rw [hSdiff3_1 (hne_σh y hy_sp) (hne_ψh r hrW),
                hSdiff3_0 (hne_σh y hy_sp).symm (hne_ψh r hrW).symm (hne_ψh y hyW).symm]
            simp [ν, hy_sp, hr_nsp]
          · rw [hSdiff3_0 (hne_σh y hy_sp).symm (hne_ψh r hrW).symm (hne_ψh y hyW).symm,
                hSdiff3_1 (hne_σh y hy_sp) (hne_ψh r hrW)]
            simp [ν, hy_sp, hr_nsp]
        · left; refine ⟨y, x, hyx, hS_eq, ?_⟩
          have hyW : y ∈ W_ab := hWsp_sub hy_sp
          have hxW : x ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          rw [hsec, hLkMap3,
              hSdiff3_1 (hne_σh y hy_sp) (hne_ψh x hxW),
              hSdiff3_0 (hne_σh y hy_sp).symm (hne_ψh x hxW).symm (hne_ρh S hSr).symm,
              hSdiff3_0 (hne_σh y hy_sp).symm (hne_ψh y hyW).symm (hne_ρh S hSr).symm]
          simp [ν, hy_sp, hx_nsp]
        · left; refine ⟨y₀, y₁, hy01, hS_eq, ?_⟩
          have hy₀W : y₀ ∈ W_ab := hWsp_sub hy₀_sp
          have hy₁W : y₁ ∈ W_ab := hWsp_sub hy₁_sp
          rw [hsec, hLkMap3,
              hSdiff3_0 (hne_ψh y₀ hy₀W).symm (hne_ψh y₁ hy₁W).symm (hne_σh y₁ hy₁_sp).symm,
              hSdiff3_0 (hne_ψh y₀ hy₀W).symm (hne_σh y₀ hy₀_sp).symm (hne_σh y₁ hy₁_sp).symm,
              hSdiff3_1 (hne_σh y₀ hy₀_sp) (hne_σh y₁ hy₁_sp)]
          simp [ν, hy₀_sp, hy₁_sp]
      have hMemSubH0 : ∀ {S : Finset (Fin N)} {s : Finset (Fin N')},
          S ∈ lkEdges_ab → s ∈ lkMap h₀ (sectorTris S) → s ∈ lkEdges := by
        intro S s hS hs
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap h₀ (sectorTris S')) from hLkMapFlat h₀]
        exact List.mem_flatMap.mpr ⟨S, hS, hs⟩
      have hNuWalk : ∀ w₁ ∈ W_ab, ∀ w₂ ∈ W_ab,
          Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) (ν w₁) (ν w₂) := by
        refine hLiftCycleWalk ν _ (fun a b ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩) ?_
        intro S hS p q hpq hS_eq
        rcases hSecH0 S hS with ⟨p', q', _, hS_eq', hlk⟩ | ⟨x, y, _, hS_eq', _, hlk⟩
        · have hs : ({ν p', ν q'} : Finset (Fin N')) ∈ lkEdges :=
            hMemSubH0 hS (by rw [hlk]; simp)
          have hp_mem : p ∈ ({p', q'} : Finset (Fin N)) := by rw [← hS_eq', hS_eq]; simp
          have hq_mem : q ∈ ({p', q'} : Finset (Fin N)) := by rw [← hS_eq', hS_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
          rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
          · exact .refl
          · exact .single ⟨{ν p, ν q}, hs, by simp, by simp⟩
          · exact .single ⟨{ν q, ν p}, hs, by simp, by simp⟩
          · exact .refl
        · have hs1 : ({ν y, ρ S} : Finset (Fin N')) ∈ lkEdges :=
            hMemSubH0 hS (by rw [hlk]; simp)
          have hs2 : ({ρ S, ν x} : Finset (Fin N')) ∈ lkEdges :=
            hMemSubH0 hS (by rw [hlk]; simp)
          have hp_mem : p ∈ ({x, y} : Finset (Fin N)) := by rw [← hS_eq', hS_eq]; simp
          have hq_mem : q ∈ ({x, y} : Finset (Fin N)) := by rw [← hS_eq', hS_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
          rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
          · exact .refl
          · exact hStep2 (ρ S) hs2 hs1 (by simp) (by simp) (by simp) (by simp)
          · exact hStep2 (ρ S) hs1 hs2 (by simp) (by simp) (by simp) (by simp)
          · exact .refl
      have hVertsH0_ne : (Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)).Nonempty := by
        rcases hSecH0 S₀_wit hS₀_wit with ⟨p, q, _, _, hlk⟩ | ⟨x, y, _, _, _, hlk⟩
        · exact ⟨ν p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {ν p, ν q},
            hMemSubH0 hS₀_wit (by rw [hlk]; simp), by simp⟩⟩
        · exact ⟨ν y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {ν y, ρ S₀_wit},
            hMemSubH0 hS₀_wit (by rw [hlk]; simp), by simp⟩⟩
      have hToNu : ∀ q : Fin N', (∃ s ∈ lkEdges, q ∈ s) →
          ∃ w ∈ W_ab, Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) q (ν w) := by
        rintro q ⟨s, hs, hq⟩
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap h₀ (sectorTris S')) from hLkMapFlat h₀] at hs
        obtain ⟨S, hS, hs_sec⟩ := List.mem_flatMap.mp hs
        have hS_sub := (hEdges S hS).2
        rcases hSecH0 S hS with ⟨p, p', _, hS_eq, hlk⟩ | ⟨x, y, _, hS_eq, _, hlk⟩
        · rw [hlk] at hs_sec; simp only [List.mem_singleton] at hs_sec; subst hs_sec
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact ⟨p, hS_sub (by rw [hS_eq]; simp), .refl⟩
          · exact ⟨p', hS_sub (by rw [hS_eq]; simp), .refl⟩
        · have hs1 : ({ν y, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSubH0 hS (by rw [hlk]; simp)
          rw [hlk] at hs_sec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_sec
          rcases hs_sec with rfl | rfl <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq <;>
            rcases hq with rfl | rfl
          · exact ⟨y, hS_sub (by rw [hS_eq]; simp), .refl⟩
          · exact ⟨y, hS_sub (by rw [hS_eq]; simp), .single ⟨{ν y, ρ S}, hs1, by simp, by simp⟩⟩
          · exact ⟨y, hS_sub (by rw [hS_eq]; simp), .single ⟨{ν y, ρ S}, hs1, by simp, by simp⟩⟩
          · exact ⟨x, hS_sub (by rw [hS_eq]; simp), .refl⟩
      refine ⟨hVertsH0_ne, ?_⟩
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨w₁, hw₁, h1⟩ := hToNu u₁ (Finset.mem_filter.mp hu₁).2
      obtain ⟨w₂, hw₂, h2⟩ := hToNu u₂ (Finset.mem_filter.mp hu₂).2
      exact h1.trans ((hNuWalk w₁ hw₁ w₂ hw₂).trans
        (hSymmWalk (fun a b ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩) h2))
    have h1D_σ : ∀ w ∈ W_sp,
        let v := σ w
        let lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges := by
      intro w hw_sp
      dsimp only
      set lkEdges := (lkTris.filter (fun f => decide (σ w ∈ f))).map (fun f => f \ {σ w})
      have hwW : w ∈ W_ab := hWsp_sub hw_sp
      have hMemSub : ∀ {S : Finset (Fin N)} {s : Finset (Fin N')},
          S ∈ lkEdges_ab → s ∈ lkMap (σ w) (sectorTris S) → s ∈ lkEdges := by
        intro S s hS hs
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (σ w) (sectorTris S')) from hLkMapFlat (σ w)]
        exact List.mem_flatMap.mpr ⟨S, hS, hs⟩
      have hSecSigma : ∀ S ∈ lkEdges_ab, w ∈ S →
          (∃ s₀ ∈ lkMap (σ w) (sectorTris S), h₀ ∈ s₀) ∧
          ∀ s ∈ lkMap (σ w) (sectorTris S), ∀ q ∈ s,
            Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) q h₀ := by
        intro S hS hwS
        have hS_sub := (hEdges S hS).2
        rcases hArms S hS with
          ⟨p, q, _, hS_eq, hp_nsp, hq_nsp, _, _⟩ |
          ⟨x, y, _, hS_eq, hx_nsp, hy_nsp, _, _⟩ |
          ⟨y, r, _, hS_eq, _, hr_nsp, _, hsec⟩ |
          ⟨y, x, _, hS_eq, _, hx_nsp, hSr, hsec⟩ |
          ⟨y₀, y₁, hy01, hS_eq, hy₀_sp, hy₁_sp, _, hsec⟩
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact False.elim (hp_nsp hw_sp)
          · exact False.elim (hq_nsp hw_sp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact False.elim (hx_nsp hw_sp)
          · exact False.elim (hy_nsp hw_sp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hwy : w = y := by rcases hwS with rfl | rfl; rfl; exact False.elim (hr_nsp hw_sp)
          subst hwy
          have hrW : r ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          have hlk : lkMap (σ w) (sectorTris S) = [{h₀, ψ r}, {ψ r, ψ w}] ∨
              lkMap (σ w) (sectorTris S) = [{ψ r, ψ w}, {h₀, ψ r}] := by
            rcases hsec with h | h
            · left; rw [h, hLkMap2,
                hSdiff3_2 (hne_σh w hw_sp).symm (hne_σψ w hw_sp r hrW).symm,
                hSdiff3_1 (hne_σψ w hw_sp r hrW).symm (hne_σψ w hw_sp w hwW).symm]; rfl
            · right; rw [h, hLkMap2,
                hSdiff3_1 (hne_σψ w hw_sp r hrW).symm (hne_σψ w hw_sp w hwW).symm,
                hSdiff3_2 (hne_σh w hw_sp).symm (hne_σψ w hw_sp r hrW).symm]; rfl
          have hs1 : ({h₀, ψ r} : Finset (Fin N')) ∈ lkEdges :=
            hMemSub hS (by rcases hlk with h | h <;> rw [h] <;> simp)
          have hs2 : ({ψ r, ψ w} : Finset (Fin N')) ∈ lkEdges :=
            hMemSub hS (by rcases hlk with h | h <;> rw [h] <;> simp)
          refine ⟨⟨{h₀, ψ r}, by rcases hlk with h | h <;> rw [h] <;> simp, by simp⟩, ?_⟩
          intro s hs q hq
          have hms : s = {h₀, ψ r} ∨ s = {ψ r, ψ w} := by
            rcases hlk with h | h <;> rw [h] at hs <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            · exact hs
            · exact hs.symm
          rcases hms with rfl | rfl
          · exact .single ⟨{h₀, ψ r}, hs1, hq, by simp⟩
          · exact hStep2 (ψ r) hs2 hs1 hq (by simp) (by simp) (by simp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hwy : w = y := by rcases hwS with rfl | rfl; rfl; exact False.elim (hx_nsp hw_sp)
          subst hwy
          have hxW : x ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
          have hlk : lkMap (σ w) (sectorTris S) = [{h₀, ψ x}, {ψ x, ρ S}, {ψ w, ρ S}] := by
            rw [hsec, hLkMap3,
                hSdiff3_2 (hne_σh w hw_sp).symm (hne_σψ w hw_sp x hxW).symm,
                hSdiff3_1 (hne_σψ w hw_sp x hxW).symm (hne_σρ w hw_sp S hSr).symm,
                hSdiff3_1 (hne_σψ w hw_sp w hwW).symm (hne_σρ w hw_sp S hSr).symm]
            rfl
          have hs1 : ({h₀, ψ x} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
          have hs2 : ({ψ x, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
          have hs3 : ({ψ w, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
          refine ⟨⟨{h₀, ψ x}, by rw [hlk]; simp, by simp⟩, ?_⟩
          intro s hs q hq
          rw [hlk] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact .single ⟨{h₀, ψ x}, hs1, hq, by simp⟩
          · exact hStep2 (ψ x) hs2 hs1 hq (by simp) (by simp) (by simp)
          · exact hStep3 (ρ S) (ψ x) hs3 hs2 hs1 hq (by simp) (by simp) (by simp) (by simp) (by simp)
        · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          have hy₀W : y₀ ∈ W_ab := hWsp_sub hy₀_sp
          have hy₁W : y₁ ∈ W_ab := hWsp_sub hy₁_sp
          have hσ01 : σ y₀ ≠ σ y₁ := fun heq => hy01 (hinj_σ y₀ hy₀_sp y₁ hy₁_sp heq)
          rcases hwS with rfl | rfl
          · have hlk : lkMap (σ w) (sectorTris S) = [{ψ w, σ y₁}, {h₀, σ y₁}] := by
              rw [hsec, hLkMap3,
                  hSdiff3_0 (hne_σψ w hy₀_sp w hy₀W) (hne_σψ w hy₀_sp y₁ hy₁W) hσ01,
                  hSdiff3_2 (hne_σψ w hy₀_sp w hy₀W).symm hσ01.symm,
                  hSdiff3_2 (hne_σh w hy₀_sp).symm hσ01.symm]
              rfl
            have hs1 : ({ψ w, σ y₁} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            have hs2 : ({h₀, σ y₁} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            refine ⟨⟨{h₀, σ y₁}, by rw [hlk]; simp, by simp⟩, ?_⟩
            intro s hs q hq
            rw [hlk] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact hStep2 (σ y₁) hs1 hs2 hq (by simp) (by simp) (by simp)
            · exact .single ⟨{h₀, σ y₁}, hs2, hq, by simp⟩
          · have hlk : lkMap (σ w) (sectorTris S) = [{ψ y₀, ψ w}, {ψ y₀, σ y₀}, {h₀, σ y₀}] := by
              rw [hsec, hLkMap3,
                  hSdiff3_3 (hne_σψ w hy₁_sp y₀ hy₀W).symm (hne_σψ w hy₁_sp w hy₁W).symm,
                  hSdiff3_3 (hne_σψ w hy₁_sp y₀ hy₀W).symm hσ01,
                  hSdiff3_3 (hne_σh w hy₁_sp).symm hσ01]
              rfl
            have hs1 : ({ψ y₀, ψ w} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            have hs2 : ({ψ y₀, σ y₀} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            have hs3 : ({h₀, σ y₀} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            refine ⟨⟨{h₀, σ y₀}, by rw [hlk]; simp, by simp⟩, ?_⟩
            intro s hs q hq
            rw [hlk] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl
            · exact hStep3 (ψ y₀) (σ y₀) hs1 hs2 hs3 hq (by simp) (by simp) (by simp) (by simp) (by simp)
            · exact hStep2 (σ y₀) hs2 hs3 hq (by simp) (by simp) (by simp)
            · exact .single ⟨{h₀, σ y₀}, hs3, hq, by simp⟩
      obtain ⟨S_w, hS_w, hw_Sw⟩ := hExSectorOfW w hwW
      obtain ⟨s₀, hs₀, hh₀⟩ := (hSecSigma S_w hS_w hw_Sw).1
      refine hStarConn lkEdges h₀ ⟨s₀, hMemSub hS_w hs₀, hh₀⟩ ?_
      intro s hs q hq
      rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (σ w) (sectorTris S')) from hLkMapFlat (σ w)] at hs
      obtain ⟨S, hS, hs_sec⟩ := List.mem_flatMap.mp hs
      obtain ⟨f, hf, _⟩ := List.mem_map.mp hs_sec
      simp only [List.mem_filter, decide_eq_true_eq] at hf
      have hwS : w ∈ S := hLoc_σ w hw_sp S hS f hf.1 hf.2
      exact (hSecSigma S hS hwS).2 s hs_sec q hq
    have h1D_ρ : ∀ S₀ ∈ R_sub,
        let v := ρ S₀
        let lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges := by
      intro S₀ hSr₀
      dsimp only
      set lkEdges := (lkTris.filter (fun f => decide (ρ S₀ ∈ f))).map (fun f => f \ {ρ S₀})
      have hS₀ : S₀ ∈ lkEdges_ab := hRsub_mem S₀ hSr₀
      have hMemSub : ∀ {s : Finset (Fin N')},
          s ∈ lkMap (ρ S₀) (sectorTris S₀) → s ∈ lkEdges := by
        intro s hs
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (ρ S₀) (sectorTris S')) from hLkMapFlat (ρ S₀)]
        exact List.mem_flatMap.mpr ⟨S₀, hS₀, hs⟩
      have hOnlyS₀ : ∀ s ∈ lkEdges, s ∈ lkMap (ρ S₀) (sectorTris S₀) := by
        intro s hs
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (ρ S₀) (sectorTris S')) from hLkMapFlat (ρ S₀)] at hs
        obtain ⟨S, hS, hs_sec⟩ := List.mem_flatMap.mp hs
        obtain ⟨f, hf, _⟩ := List.mem_map.mp hs_sec
        simp only [List.mem_filter, decide_eq_true_eq] at hf
        have hEq : S = S₀ := hLoc_ρ S₀ hSr₀ S hS f hf.1 hf.2
        exact hEq ▸ hs_sec
      have hS₀_sub := (hEdges S₀ hS₀).2
      rcases hArms S₀ hS₀ with
        ⟨_, _, _, _, _, _, hSnr, _⟩ |
        ⟨x, y, _, hS_eq, _, _, _, hsec⟩ |
        ⟨_, _, _, _, _, _, hSnr, _⟩ |
        ⟨y, x, _, hS_eq, hy_sp, _, _, hsec⟩ |
        ⟨_, _, _, _, _, _, hSnr, _⟩
      · exact False.elim (hSnr hSr₀)
      · have hxW : x ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
        have hyW : y ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
        have hlk : lkMap (ρ S₀) (sectorTris S₀) = [{h₀, ψ y}, {h₀, ψ x}] := by
          rw [hsec, hLkMap2,
              hSdiff3_3 (hne_ρh S₀ hSr₀).symm (hne_ψρ y hyW S₀ hSr₀),
              hSdiff3_2 (hne_ρh S₀ hSr₀).symm (hne_ψρ x hxW S₀ hSr₀)]
          rfl
        have hs1 : ({h₀, ψ y} : Finset (Fin N')) ∈ lkEdges := hMemSub (by rw [hlk]; simp)
        have hs2 : ({h₀, ψ x} : Finset (Fin N')) ∈ lkEdges := hMemSub (by rw [hlk]; simp)
        refine hStarConn lkEdges h₀ ⟨{h₀, ψ y}, hs1, by simp⟩ ?_
        intro s hs q hq
        have hs_sec := hOnlyS₀ s hs
        rw [hlk] at hs_sec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_sec
        rcases hs_sec with rfl | rfl
        · exact .single ⟨{h₀, ψ y}, hs1, hq, by simp⟩
        · exact .single ⟨{h₀, ψ x}, hs2, hq, by simp⟩
      · exact False.elim (hSnr hSr₀)
      · have hxW : x ∈ W_ab := hS₀_sub (by rw [hS_eq]; simp)
        have hyW : y ∈ W_ab := hWsp_sub hy_sp
        have hlk : lkMap (ρ S₀) (sectorTris S₀) = [{σ y, ψ x}, {σ y, ψ y}] := by
          rw [hsec, hLkMap3,
              hSdiff3_0 (hne_ρh S₀ hSr₀) (hne_σρ y hy_sp S₀ hSr₀).symm (hne_ψρ x hxW S₀ hSr₀).symm,
              hSdiff3_3 (hne_σρ y hy_sp S₀ hSr₀) (hne_ψρ x hxW S₀ hSr₀),
              hSdiff3_3 (hne_σρ y hy_sp S₀ hSr₀) (hne_ψρ y hyW S₀ hSr₀)]
          rfl
        have hs1 : ({σ y, ψ x} : Finset (Fin N')) ∈ lkEdges := hMemSub (by rw [hlk]; simp)
        have hs2 : ({σ y, ψ y} : Finset (Fin N')) ∈ lkEdges := hMemSub (by rw [hlk]; simp)
        refine hStarConn lkEdges (σ y) ⟨{σ y, ψ x}, hs1, by simp⟩ ?_
        intro s hs q hq
        have hs_sec := hOnlyS₀ s hs
        rw [hlk] at hs_sec; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_sec
        rcases hs_sec with rfl | rfl
        · exact .single ⟨{σ y, ψ x}, hs1, hq, by simp⟩
        · exact .single ⟨{σ y, ψ y}, hs2, hq, by simp⟩
      · exact False.elim (hSnr hSr₀)
    have h1D_ψ : ∀ w ∈ W_ab,
        let v := ψ w
        let lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges := by
      intro w hwW
      dsimp only
      set lkEdges := (lkTris.filter (fun f => decide (ψ w ∈ f))).map (fun f => f \ {ψ w})
      have hMemSub : ∀ {S : Finset (Fin N)} {s : Finset (Fin N')},
          S ∈ lkEdges_ab → s ∈ lkMap (ψ w) (sectorTris S) → s ∈ lkEdges := by
        intro S s hS hs
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (ψ w) (sectorTris S')) from hLkMapFlat (ψ w)]
        exact List.mem_flatMap.mpr ⟨S, hS, hs⟩
      obtain ⟨S_w, hS_w, hw_Sw⟩ := hExSectorOfW w hwW
      by_cases hw_sp : w ∈ W_sp
      · have hSecPsiSp : ∀ S ∈ lkEdges_ab, w ∈ S →
            (∃ s₀ ∈ lkMap (ψ w) (sectorTris S), σ w ∈ s₀) ∧
            ∀ s ∈ lkMap (ψ w) (sectorTris S), ∀ q ∈ s,
              Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) q (σ w) := by
          intro S hS hwS
          have hS_sub := (hEdges S hS).2
          rcases hArms S hS with
            ⟨p, q, _, hS_eq, hp_nsp, hq_nsp, _, _⟩ |
            ⟨x, y, _, hS_eq, hx_nsp, hy_nsp, _, _⟩ |
            ⟨y, r, hyr, hS_eq, _, hr_nsp, _, hsec⟩ |
            ⟨y, x, hyx, hS_eq, _, hx_nsp, hSr, hsec⟩ |
            ⟨y₀, y₁, hy01, hS_eq, hy₀_sp, hy₁_sp, _, hsec⟩
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            rcases hwS with rfl | rfl
            · exact False.elim (hp_nsp hw_sp)
            · exact False.elim (hq_nsp hw_sp)
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            rcases hwS with rfl | rfl
            · exact False.elim (hx_nsp hw_sp)
            · exact False.elim (hy_nsp hw_sp)
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hwy : w = y := by rcases hwS with rfl | rfl; rfl; exact False.elim (hr_nsp hw_sp)
            subst hwy
            have hrW : r ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
            have hψyr : ψ w ≠ ψ r := fun heq => hyr (hinj_ψ w hwW r hrW heq)
            have hlk : lkMap (ψ w) (sectorTris S) = [{σ w, ψ r}] := by
              rcases hsec with h | h <;> rw [h, hLkMap2]
              · rw [hSdiff3_0 (hne_ψh w hwW) (hne_σψ w hw_sp w hwW).symm hψyr,
                    hSdiff3_3 (hne_σψ w hw_sp w hwW) hψyr.symm]; rfl
              · rw [hSdiff3_3 (hne_σψ w hw_sp w hwW) hψyr.symm,
                    hSdiff3_0 (hne_ψh w hwW) (hne_σψ w hw_sp w hwW).symm hψyr]; rfl
            have hs1 : ({σ w, ψ r} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            refine ⟨⟨{σ w, ψ r}, by rw [hlk]; simp, by simp⟩, ?_⟩
            intro s hs q hq
            rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
            exact .single ⟨{σ w, ψ r}, hs1, hq, by simp⟩
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hwy : w = y := by rcases hwS with rfl | rfl; rfl; exact False.elim (hx_nsp hw_sp)
            subst hwy
            have hxW : x ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
            have hψyx : ψ w ≠ ψ x := fun heq => hyx (hinj_ψ w hwW x hxW heq)
            have hlk : lkMap (ψ w) (sectorTris S) = [{σ w, ρ S}] := by
              rw [hsec, hLkMap3,
                  hSdiff3_0 (hne_ψh w hwW) (hne_σψ w hw_sp w hwW).symm hψyx,
                  hSdiff3_0 (hne_σψ w hw_sp w hwW).symm hψyx (hne_ψρ w hwW S hSr),
                  hSdiff3_2 (hne_σψ w hw_sp w hwW) (hne_ψρ w hwW S hSr).symm]
              rfl
            have hs1 : ({σ w, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            refine ⟨⟨{σ w, ρ S}, by rw [hlk]; simp, by simp⟩, ?_⟩
            intro s hs q hq
            rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
            exact .single ⟨{σ w, ρ S}, hs1, hq, by simp⟩
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hy₀W : y₀ ∈ W_ab := hWsp_sub hy₀_sp
            have hy₁W : y₁ ∈ W_ab := hWsp_sub hy₁_sp
            have hψ01 : ψ y₀ ≠ ψ y₁ := fun heq => hy01 (hinj_ψ y₀ hy₀W y₁ hy₁W heq)
            rcases hwS with rfl | rfl
            · have hlk : lkMap (ψ w) (sectorTris S) = [{ψ y₁, σ y₁}, {σ w, σ y₁}] := by
                rw [hsec, hLkMap3,
                    hSdiff3_1 hψ01.symm (hne_σψ y₁ hy₁_sp w hy₀W),
                    hSdiff3_1 (hne_σψ w hy₀_sp w hy₀W) (hne_σψ y₁ hy₁_sp w hy₀W),
                    hSdiff3_0 (hne_ψh w hy₀W) (hne_σψ w hy₀_sp w hy₀W).symm (hne_σψ y₁ hy₁_sp w hy₀W).symm]
                rfl
              have hs1 : ({ψ y₁, σ y₁} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              have hs2 : ({σ w, σ y₁} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              refine ⟨⟨{σ w, σ y₁}, by rw [hlk]; simp, by simp⟩, ?_⟩
              intro s hs q hq
              rw [hlk] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              · exact hStep2 (σ y₁) hs1 hs2 hq (by simp) (by simp) (by simp)
              · exact .single ⟨{σ w, σ y₁}, hs2, hq, by simp⟩
            · have hlk : lkMap (ψ w) (sectorTris S) = [{ψ y₀, σ w}] := by
                rw [hsec, hLkMap3,
                    hSdiff3_2 hψ01 (hne_σψ w hy₁_sp w hy₁W),
                    hSdiff3_0 hψ01.symm (hne_σψ y₀ hy₀_sp w hy₁W).symm (hne_σψ w hy₁_sp w hy₁W).symm,
                    hSdiff3_0 (hne_ψh w hy₁W) (hne_σψ y₀ hy₀_sp w hy₁W).symm (hne_σψ w hy₁_sp w hy₁W).symm]
                rfl
              have hs1 : ({ψ y₀, σ w} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              refine ⟨⟨{ψ y₀, σ w}, by rw [hlk]; simp, by simp⟩, ?_⟩
              intro s hs q hq
              rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
              exact .single ⟨{ψ y₀, σ w}, hs1, hq, by simp⟩
        obtain ⟨s₀, hs₀, hσ⟩ := (hSecPsiSp S_w hS_w hw_Sw).1
        refine hStarConn lkEdges (σ w) ⟨s₀, hMemSub hS_w hs₀, hσ⟩ ?_
        intro s hs q hq
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (ψ w) (sectorTris S')) from hLkMapFlat (ψ w)] at hs
        obtain ⟨S, hS, hs_sec⟩ := List.mem_flatMap.mp hs
        obtain ⟨f, hf, _⟩ := List.mem_map.mp hs_sec
        simp only [List.mem_filter, decide_eq_true_eq] at hf
        have hwS : w ∈ S := hLoc_ψ w hwW S hS f hf.1 hf.2
        exact (hSecPsiSp S hS hwS).2 s hs_sec q hq
      · have hSecPsiNsp : ∀ S ∈ lkEdges_ab, w ∈ S →
            (∃ s₀ ∈ lkMap (ψ w) (sectorTris S), h₀ ∈ s₀) ∧
            ∀ s ∈ lkMap (ψ w) (sectorTris S), ∀ q ∈ s,
              Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) q h₀ := by
          intro S hS hwS
          have hS_sub := (hEdges S hS).2
          rcases hArms S hS with
            ⟨p, q, hpq, hS_eq, _, _, _, hsec⟩ |
            ⟨x, y, hxy, hS_eq, _, _, hSr, hsec⟩ |
            ⟨y, r, hyr, hS_eq, hy_sp, _, _, hsec⟩ |
            ⟨y, x, hyx, hS_eq, hy_sp, _, hSr, hsec⟩ |
            ⟨y₀, y₁, _, hS_eq, hy₀_sp, hy₁_sp, _, _⟩
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hpW : p ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
            have hqW : q ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
            have hψpq : ψ p ≠ ψ q := fun heq => hpq (hinj_ψ p hpW q hqW heq)
            rcases hwS with rfl | rfl
            · have hlk : lkMap (ψ w) (sectorTris S) = [{h₀, ψ q}] := by
                rw [hsec, hSdiff3_2 (hne_ψh w hpW).symm hψpq.symm]
              have hs1 : ({h₀, ψ q} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              refine ⟨⟨{h₀, ψ q}, by rw [hlk]; simp, by simp⟩, ?_⟩
              intro s hs u hu; rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
              exact .single ⟨{h₀, ψ q}, hs1, hu, by simp⟩
            · have hlk : lkMap (ψ w) (sectorTris S) = [{h₀, ψ p}] := by
                rw [hsec, hSdiff3_3 (hne_ψh w hqW).symm hψpq]
              have hs1 : ({h₀, ψ p} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              refine ⟨⟨{h₀, ψ p}, by rw [hlk]; simp, by simp⟩, ?_⟩
              intro s hs u hu; rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
              exact .single ⟨{h₀, ψ p}, hs1, hu, by simp⟩
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hxW : x ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
            have hyW : y ∈ W_ab := hS_sub (by rw [hS_eq]; simp)
            have hψxy : ψ x ≠ ψ y := fun heq => hxy (hinj_ψ x hxW y hyW heq)
            rcases hwS with rfl | rfl
            · have hlk : lkMap (ψ w) (sectorTris S) = [{h₀, ρ S}] := by
                rw [hsec, hLkMap2,
                    hSdiff3_0 (hne_ψh w hxW) hψxy (hne_ψρ w hxW S hSr),
                    hSdiff3_3 (hne_ψh w hxW).symm (hne_ψρ w hxW S hSr).symm]; rfl
              have hs1 : ({h₀, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              refine ⟨⟨{h₀, ρ S}, by rw [hlk]; simp, by simp⟩, ?_⟩
              intro s hs u hu; rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
              exact .single ⟨{h₀, ρ S}, hs1, hu, by simp⟩
            · have hlk : lkMap (ψ w) (sectorTris S) = [{h₀, ρ S}] := by
                rw [hsec, hLkMap2,
                    hSdiff3_2 (hne_ψh w hyW).symm (hne_ψρ w hyW S hSr).symm,
                    hSdiff3_0 (hne_ψh w hyW) (hne_ψρ w hyW S hSr) hψxy.symm]; rfl
              have hs1 : ({h₀, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
              refine ⟨⟨{h₀, ρ S}, by rw [hlk]; simp, by simp⟩, ?_⟩
              intro s hs u hu; rw [hlk] at hs; simp only [List.mem_singleton] at hs; subst hs
              exact .single ⟨{h₀, ρ S}, hs1, hu, by simp⟩
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hwr : w = r := by rcases hwS with rfl | rfl; exact False.elim (hw_sp hy_sp); rfl
            subst hwr
            have hyW : y ∈ W_ab := hWsp_sub hy_sp
            have hψyr : ψ y ≠ ψ w := fun heq => hyr (hinj_ψ y hyW w hwW heq)
            have hlk : lkMap (ψ w) (sectorTris S) = [{h₀, σ y}, {σ y, ψ y}] ∨
                lkMap (ψ w) (sectorTris S) = [{σ y, ψ y}, {h₀, σ y}] := by
              rcases hsec with h | h
              · left; rw [h, hLkMap2,
                  hSdiff3_3 (hne_ψh w hwW).symm (hne_σψ y hy_sp w hwW),
                  hSdiff3_2 (hne_σψ y hy_sp w hwW) hψyr]; rfl
              · right; rw [h, hLkMap2,
                  hSdiff3_2 (hne_σψ y hy_sp w hwW) hψyr,
                  hSdiff3_3 (hne_ψh w hwW).symm (hne_σψ y hy_sp w hwW)]; rfl
            have hs1 : ({h₀, σ y} : Finset (Fin N')) ∈ lkEdges :=
              hMemSub hS (by rcases hlk with h | h <;> rw [h] <;> simp)
            have hs2 : ({σ y, ψ y} : Finset (Fin N')) ∈ lkEdges :=
              hMemSub hS (by rcases hlk with h | h <;> rw [h] <;> simp)
            refine ⟨⟨{h₀, σ y}, by rcases hlk with h | h <;> rw [h] <;> simp, by simp⟩, ?_⟩
            intro s hs u hu
            have hms : s = {h₀, σ y} ∨ s = {σ y, ψ y} := by
              rcases hlk with h | h <;> rw [h] at hs <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              · exact hs
              · exact hs.symm
            rcases hms with rfl | rfl
            · exact .single ⟨{h₀, σ y}, hs1, hu, by simp⟩
            · exact hStep2 (σ y) hs2 hs1 hu (by simp) (by simp) (by simp)
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            have hwx : w = x := by rcases hwS with rfl | rfl; exact False.elim (hw_sp hy_sp); rfl
            subst hwx
            have hyW : y ∈ W_ab := hWsp_sub hy_sp
            have hψyx : ψ w ≠ ψ y := fun heq => hyx (hinj_ψ y hyW w hwW heq.symm)
            have hlk : lkMap (ψ w) (sectorTris S) = [{h₀, σ y}, {σ y, ρ S}] := by
              rw [hsec, hLkMap3,
                  hSdiff3_3 (hne_ψh w hwW).symm (hne_σψ y hy_sp w hwW),
                  hSdiff3_2 (hne_σψ y hy_sp w hwW) (hne_ψρ w hwW S hSr).symm,
                  hSdiff3_0 (hne_σψ y hy_sp w hwW).symm hψyx (hne_ψρ w hwW S hSr)]
              rfl
            have hs1 : ({h₀, σ y} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            have hs2 : ({σ y, ρ S} : Finset (Fin N')) ∈ lkEdges := hMemSub hS (by rw [hlk]; simp)
            refine ⟨⟨{h₀, σ y}, by rw [hlk]; simp, by simp⟩, ?_⟩
            intro s hs u hu
            rw [hlk] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact .single ⟨{h₀, σ y}, hs1, hu, by simp⟩
            · exact hStep2 (σ y) hs2 hs1 hu (by simp) (by simp) (by simp)
          · rw [hS_eq] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            rcases hwS with rfl | rfl
            · exact False.elim (hw_sp hy₀_sp)
            · exact False.elim (hw_sp hy₁_sp)
        obtain ⟨s₀, hs₀, hh₀⟩ := (hSecPsiNsp S_w hS_w hw_Sw).1
        refine hStarConn lkEdges h₀ ⟨s₀, hMemSub hS_w hs₀, hh₀⟩ ?_
        intro s hs q hq
        rw [show lkEdges = lkEdges_ab.flatMap (fun S' => lkMap (ψ w) (sectorTris S')) from hLkMapFlat (ψ w)] at hs
        obtain ⟨S, hS, hs_sec⟩ := List.mem_flatMap.mp hs
        obtain ⟨f, hf, _⟩ := List.mem_map.mp hs_sec
        simp only [List.mem_filter, decide_eq_true_eq] at hf
        have hwS : w ∈ S := hLoc_ψ w hwW S hS f hf.1 hf.2
        exact (hSecPsiNsp S hS hwS).2 s hs_sec q hq
    
    refine ⟨?_, hConn2D, hBdryNe, hBdryConn⟩
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf_lk, hv_f⟩
    obtain ⟨S, hS, hf_sec⟩ := List.mem_flatMap.mp hf_lk
    rcases hVertInSector S hS f hf_sec v hv_f with rfl | ⟨u, _, hu_sp, rfl⟩ | ⟨hSr, rfl⟩ | ⟨u, huS, rfl⟩
    · exact h1D_h₀
    · exact h1D_σ u hu_sp
    · exact h1D_ρ S hSr
    · exact h1D_ψ u ((hEdges S hS).2 huS)
  have hWheelDecomp :
      ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
        IsFC1CombMan3 M →
        (∀ v : Fin M.n, u v ≠ c) →
        (∀ t ∈ M.tets,
          (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
          (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
          ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
        let M_cut := kstCutMan M u c
        ∀ z : Fin M_cut.n, kstIsCut M u c z = true →
          let lkTris := (M_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {z})
          ∃ (W_ab : Finset (Fin M.n))
            (lkEdges_ab : List (Finset (Fin M.n)))
            (W_sp : Finset (Fin M.n))
            (R_sub : Finset (Finset (Fin M.n)))
            (h₀ : Fin M_cut.n)
            (σ ψ : Fin M.n → Fin M_cut.n)
            (ρ : Finset (Fin M.n) → Fin M_cut.n)
            (sectorTris : Finset (Fin M.n) → List (Finset (Fin M_cut.n))),
            lkEdges_ab.Nodup ∧
            (∀ S ∈ lkEdges_ab, S.card = 2 ∧ S ⊆ W_ab) ∧
            IsSimpleGraphConn W_ab lkEdges_ab ∧
            (∀ w ∈ W_ab, (lkEdges_ab.filter (fun S => decide (w ∈ S))).length = 2) ∧
            W_sp ⊆ W_ab ∧
            (∀ S ∈ R_sub, S ∈ lkEdges_ab) ∧
            (∀ w ∈ W_sp, σ w ≠ h₀) ∧
            (∀ w ∈ W_ab, ψ w ≠ h₀) ∧
            (∀ S ∈ R_sub, ρ S ≠ h₀) ∧
            (∀ w₁ ∈ W_sp, ∀ w₂ ∈ W_sp, σ w₁ = σ w₂ → w₁ = w₂) ∧
            (∀ w₁ ∈ W_ab, ∀ w₂ ∈ W_ab, ψ w₁ = ψ w₂ → w₁ = w₂) ∧
            (∀ S₁ ∈ R_sub, ∀ S₂ ∈ R_sub, ρ S₁ = ρ S₂ → S₁ = S₂) ∧
            (∀ w₁ ∈ W_sp, ∀ w₂ ∈ W_ab, σ w₁ ≠ ψ w₂) ∧
            (∀ w ∈ W_sp, ∀ S ∈ R_sub, σ w ≠ ρ S) ∧
            (∀ w ∈ W_ab, ∀ S ∈ R_sub, ψ w ≠ ρ S) ∧
            lkTris = lkEdges_ab.flatMap sectorTris ∧
            (∀ S ∈ lkEdges_ab,
              (∃ p q : Fin M.n, p ≠ q ∧ S = {p, q} ∧ p ∉ W_sp ∧ q ∉ W_sp ∧ S ∉ R_sub ∧
                sectorTris S = [({h₀, ψ p, ψ q} : Finset (Fin M_cut.n))]) ∨
              (∃ x y : Fin M.n, x ≠ y ∧ S = {x, y} ∧ x ∉ W_sp ∧ y ∉ W_sp ∧ S ∈ R_sub ∧
                sectorTris S = [({h₀, ψ y, ρ S} : Finset (Fin M_cut.n)),
                                ({h₀, ρ S, ψ x} : Finset (Fin M_cut.n))]) ∨
              (∃ y r : Fin M.n, y ≠ r ∧ S = {y, r} ∧ y ∈ W_sp ∧ r ∉ W_sp ∧ S ∉ R_sub ∧
                (sectorTris S = [({h₀, σ y, ψ r} : Finset (Fin M_cut.n)),
                                 ({σ y, ψ r, ψ y} : Finset (Fin M_cut.n))] ∨
                 sectorTris S = [({σ y, ψ r, ψ y} : Finset (Fin M_cut.n)),
                                 ({h₀, σ y, ψ r} : Finset (Fin M_cut.n))])) ∨
              (∃ y x : Fin M.n, y ≠ x ∧ S = {y, x} ∧ y ∈ W_sp ∧ x ∉ W_sp ∧ S ∈ R_sub ∧
                sectorTris S = [({h₀, σ y, ψ x} : Finset (Fin M_cut.n)),
                                ({σ y, ψ x, ρ S} : Finset (Fin M_cut.n)),
                                ({σ y, ψ y, ρ S} : Finset (Fin M_cut.n))]) ∨
              (∃ y₀ y₁ : Fin M.n, y₀ ≠ y₁ ∧ S = {y₀, y₁} ∧ y₀ ∈ W_sp ∧ y₁ ∈ W_sp ∧ S ∉ R_sub ∧
                sectorTris S = [({ψ y₀, ψ y₁, σ y₁} : Finset (Fin M_cut.n)),
                                ({ψ y₀, σ y₀, σ y₁} : Finset (Fin M_cut.n)),
                                ({h₀, σ y₀, σ y₁} : Finset (Fin M_cut.n))])) := by
    
    have hDitePos : ∀ {α : Type} {P : Prop} [Decidable P] {t : P → α} {e : ¬ P → α} (h : P),
        dite P t e = t h := by
      intro α P inst t e h
      cases inst with
      | isFalse hn => exact False.elim (hn h)
      | isTrue _ => rfl
    have hDiteNeg : ∀ {α : Type} {P : Prop} [Decidable P] {t : P → α} {e : ¬ P → α} (h : ¬ P),
        dite P t e = e h := by
      intro α P inst t e h
      cases inst with
      | isFalse _ => rfl
      | isTrue hp => exact False.elim (h hp)
    have hProdNodup : ∀ {α β : Type} (l₁ : List α) (l₂ : List β),
        l₁.Nodup → l₂.Nodup → (l₁.flatMap fun x => l₂.map fun y => (x, y)).Nodup := by
      intro α β l₁ l₂ hl₁ hl₂
      induction l₁ with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hl₁
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hl₂.map (fun y₁ y₂ h => (Prod.mk.inj h).2), ih hl₁.2, ?_⟩
        rintro pq₁ hpq₁ pq₂ hpq₂ rfl
        obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp hpq₁
        obtain ⟨x₂, hx₂, hpq₂'⟩ := List.mem_flatMap.mp hpq₂
        obtain ⟨y₂, _, heq⟩ := List.mem_map.mp hpq₂'
        exact hl₁.1 ((Prod.mk.inj heq).1 ▸ hx₂)
    have hFindSome : ∀ {α : Type} [DecidableEq α] [LawfulBEq α] (l : List α) (x : α) (i : Fin l.length),
        kstFindFin l x = some i → l[i.val]'i.isLt = x := by
      intro α _ _ l x i h
      have hs := List.find?_some h
      exact beq_iff_eq.mp hs
    have hMemFind : ∀ {α : Type} [DecidableEq α] [LawfulBEq α] (l : List α) (x : α),
        x ∈ l → ∃ i : Fin l.length, kstFindFin l x = some i := by
      intro α _ _ l x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have his : (kstFindFin l (l[k]'hk)).isSome = true := by
        unfold kstFindFin
        exact List.find?_isSome.mpr ⟨⟨k, hk⟩, List.mem_finRange _, beq_self_eq_true _⟩
      exact Option.isSome_iff_exists.mp his
    have hGetFind : ∀ {α : Type} [DecidableEq α] [LawfulBEq α] (l : List α),
        l.Nodup → ∀ k : Fin l.length, kstFindFin l (l[k.val]'k.isLt) = some k := by
      intro α _ _ l hl k
      obtain ⟨i, hi⟩ := hMemFind l _ (List.getElem_mem k.isLt)
      have heq := hFindSome l _ i hi
      have hval : i.val = k.val := (hl.getElem_inj_iff).mp heq
      exact (Fin.ext hval) ▸ hi
    have hOrientFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
        zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
      intro N tet posPar
      cases posPar
      · ext v; simp only [kstOrientFix, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · rfl
    
    have hMapInj : ∀ {α β : Type} (f : α → β) (L : List α),
        (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
      intro α β f L
      induction L with
      | nil => intro _ x hx; cases hx
      | cons a tl ih =>
        rw [List.map_cons, List.nodup_cons]
        rintro ⟨hnot, hnd⟩ x hx y hy hfeq
        rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
        · rfl
        · exact False.elim (hnot (hfeq ▸ List.mem_map_of_mem hytl))
        · exact False.elim (hnot (hfeq.symm ▸ List.mem_map_of_mem hxtl))
        · exact ih hnd x hxtl y hytl hfeq
    have hPerm3_cab : ∀ {α : Type} [DecidableEq α] (a b d : α),
        ({a, b, d} : Finset α) = {d, a, b} := by
      intro α _ a b d; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl,
             by rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩
    have hPerm3_acb : ∀ {α : Type} [DecidableEq α] (a b d : α),
        ({a, b, d} : Finset α) = {a, d, b} := by
      intro α _ a b d; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
             by rintro (rfl | rfl | rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
    have hPerm3_bca : ∀ {α : Type} [DecidableEq α] (a b d : α),
        ({a, b, d} : Finset α) = {b, d, a} := by
      intro α _ a b d; rw [hPerm3_cab, hPerm3_cab]
    have hPerm3_bac : ∀ {α : Type} [DecidableEq α] (a b d : α),
        ({a, b, d} : Finset α) = {b, a, d} := by
      intro α _ a b d; rw [hPerm3_acb, hPerm3_cab]
    have hPerm3_cba : ∀ {α : Type} [DecidableEq α] (a b d : α),
        ({a, b, d} : Finset α) = {d, b, a} := by
      intro α _ a b d; rw [hPerm3_cab, hPerm3_acb]
    have hSorted1 : ∀ {α : Type} [DecidableEq α] (L : List α) (x : α),
        L.Nodup → L.toFinset = {x} → L = [x] := by
      intro α _ L x hnd htf
      have hlen : L.length = 1 := by
        rw [← List.toFinset_card_of_nodup hnd, htf, Finset.card_singleton]
      rcases L with _ | ⟨v₀, _ | ⟨v₁, _⟩⟩
      · simp at hlen
      · have hv₀ : v₀ ∈ ({x} : Finset α) := by rw [← htf]; simp
        rw [Finset.mem_singleton.mp hv₀]
      · simp at hlen
    have hSorted2 : ∀ {n : ℕ} (L : List (Fin n)) (x y : Fin n),
        L.Nodup → List.Pairwise (· < ·) L → x < y → L.toFinset = {x, y} → L = [x, y] := by
      intro n L x y hnd hp hxy htf
      have hx_ne_y : x ≠ y := ne_of_lt hxy
      have hlen : L.length = 2 := by
        rw [← List.toFinset_card_of_nodup hnd, htf, Finset.card_pair hx_ne_y]
      rcases L with _ | ⟨v₀, _ | ⟨v₁, _ | _⟩⟩
      · simp at hlen
      · simp at hlen
      · have hv₀_lt : v₀ < v₁ := (List.pairwise_cons.mp hp).1 v₁ (List.mem_singleton.mpr rfl)
        have hv₀_mem : v₀ ∈ ({x, y} : Finset (Fin n)) := by rw [← htf]; simp
        have hv₁_mem : v₁ ∈ ({x, y} : Finset (Fin n)) := by rw [← htf]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₀_mem hv₁_mem
        rcases hv₀_mem with rfl | rfl <;> rcases hv₁_mem with rfl | rfl
        · exact False.elim (lt_irrefl _ hv₀_lt)
        · rfl
        · exact False.elim (lt_asymm hxy hv₀_lt)
        · exact False.elim (lt_irrefl _ hv₀_lt)
      · simp at hlen
    have hSorted3 : ∀ {n : ℕ} (L : List (Fin n)) (x y w : Fin n),
        L.Nodup → List.Pairwise (· < ·) L → x < y → y < w →
        L.toFinset = {x, y, w} → L = [x, y, w] := by
      intro n L x y w hnd hp hxy hyw htf
      have hxw : x < w := lt_trans hxy hyw
      have hcard3 : ({x, y, w} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hxy, ne_of_lt hxw]),
            Finset.card_pair (ne_of_lt hyw)]
      have hlen : L.length = 3 := by
        rw [← List.toFinset_card_of_nodup hnd, htf, hcard3]
      rcases L with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · have hp0 := List.pairwise_cons.mp hp
        have hp1 := List.pairwise_cons.mp hp0.2
        have hv01 : v₀.val < v₁.val := hp0.1 v₁ (by simp)
        have hv12 : v₁.val < v₂.val := hp1.1 v₂ (by simp)
        have hmem : ∀ u : Fin n, (u = v₀ ∨ u = v₁ ∨ u = v₂) ↔ (u = x ∨ u = y ∨ u = w) := by
          intro u
          have hu := Finset.ext_iff.mp htf u
          simpa [List.toFinset_cons, List.toFinset_nil] using hu
        have hm0 := (hmem v₀).mp (Or.inl rfl)
        have hm1 := (hmem v₁).mp (Or.inr (Or.inl rfl))
        have hm2 := (hmem v₂).mp (Or.inr (Or.inr rfl))
        have hmx := (hmem x).mpr (Or.inl rfl)
        have hmy := (hmem y).mpr (Or.inr (Or.inl rfl))
        have hmw := (hmem w).mpr (Or.inr (Or.inr rfl))
        simp only [Fin.ext_iff] at hm0 hm1 hm2 hmx hmy hmw
        have hxy' : x.val < y.val := hxy
        have hyw' : y.val < w.val := hyw
        have heq0 : v₀ = x := Fin.ext (by omega)
        have heq1 : v₁ = y := Fin.ext (by omega)
        have heq2 : v₂ = w := Fin.ext (by omega)
        rw [heq0, heq1, heq2]
      · simp at hlen
    
    have hSdiff4_1 : ∀ {N : ℕ} {z a b d : Fin N}, a ≠ z → b ≠ z → d ≠ z →
        ({z, a, b, d} : Finset (Fin N)) \ {z} = {a, b, d} := by
      intro N z a b d haz hbz hdz
      ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), haz⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbz⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hdz⟩
    have hPrismB0 : ∀ {N : ℕ} (z B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
        B₁ ≠ z → B₂ ≠ z → T₀ ≠ z → T₁ ≠ z → T₂ ≠ z →
        ((kstPrism3 (z, B₁, B₂) (T₀, T₁, T₂) posPar).filter (fun τ => decide (z ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {z}) =
        [{B₁, B₂, T₂}, {B₁, T₂, T₁}, {T₀, T₁, T₂}] := by
      intro N z B₁ B₂ T₀ T₁ T₂ posPar hB₁ hB₂ hT₀ hT₁ hT₂
      unfold kstPrism3; dsimp only
      let p : (Fin N × Fin N × Fin N × Fin N) → Bool := fun τ => decide (z ∈ zhTetFinset τ)
      have hm0 : p (kstOrientFix (z, B₁, B₂, T₂) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      have hm1 : p (kstOrientFix (z, B₁, T₂, T₁) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      have hm2 : p (kstOrientFix (z, T₀, T₁, T₂) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      change (([_, _, _].filter p).map _) = _
      rw [List.filter_cons_of_pos hm0, List.filter_cons_of_pos hm1, List.filter_cons_of_pos hm2,
          List.filter_nil]
      simp only [List.map_cons, List.map_nil, hOrientFinset]
      dsimp only [zhTetFinset]
      rw [hSdiff4_1 hB₁ hB₂ hT₂, hSdiff4_1 hB₁ hT₂ hT₁, hSdiff4_1 hT₀ hT₁ hT₂]
    have hPrismB1 : ∀ {N : ℕ} (B₀ z B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
        B₀ ≠ z → B₂ ≠ z → T₀ ≠ z → T₁ ≠ z → T₂ ≠ z →
        ((kstPrism3 (B₀, z, B₂) (T₀, T₁, T₂) posPar).filter (fun τ => decide (z ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {z}) =
        [{B₀, B₂, T₂}, {B₀, T₂, T₁}] := by
      intro N B₀ z B₂ T₀ T₁ T₂ posPar hB₀ hB₂ hT₀ hT₁ hT₂
      unfold kstPrism3; dsimp only
      let p : (Fin N × Fin N × Fin N × Fin N) → Bool := fun τ => decide (z ∈ zhTetFinset τ)
      have hm0 : p (kstOrientFix (B₀, z, B₂, T₂) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      have hm1 : p (kstOrientFix (B₀, z, T₂, T₁) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      have hm2 : ¬ (p (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = true) := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset, hB₀.symm, hT₀.symm, hT₁.symm, hT₂.symm]
      change (([_, _, _].filter p).map _) = _
      rw [List.filter_cons_of_pos hm0, List.filter_cons_of_pos hm1, List.filter_cons_of_neg hm2,
          List.filter_nil]
      simp only [List.map_cons, List.map_nil, hOrientFinset]
      dsimp only [zhTetFinset]
      have heq0 : ({B₀, z, B₂, T₂} : Finset (Fin N)) = {z, B₀, B₂, T₂} := by ext v; simp; tauto
      have heq1 : ({B₀, z, T₂, T₁} : Finset (Fin N)) = {z, B₀, T₂, T₁} := by ext v; simp; tauto
      rw [heq0, heq1, hSdiff4_1 hB₀ hB₂ hT₂, hSdiff4_1 hB₀ hT₂ hT₁]
    have hPrismB2 : ∀ {N : ℕ} (B₀ B₁ z T₀ T₁ T₂ : Fin N) (posPar : Bool),
        B₀ ≠ z → B₁ ≠ z → T₀ ≠ z → T₁ ≠ z → T₂ ≠ z →
        ((kstPrism3 (B₀, B₁, z) (T₀, T₁, T₂) posPar).filter (fun τ => decide (z ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {z}) =
        [{B₀, B₁, T₂}] := by
      intro N B₀ B₁ z T₀ T₁ T₂ posPar hB₀ hB₁ hT₀ hT₁ hT₂
      unfold kstPrism3; dsimp only
      let p : (Fin N × Fin N × Fin N × Fin N) → Bool := fun τ => decide (z ∈ zhTetFinset τ)
      have hm0 : p (kstOrientFix (B₀, B₁, z, T₂) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      have hm1 : ¬ (p (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = true) := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset, hB₀.symm, hB₁.symm, hT₂.symm, hT₁.symm]
      have hm2 : ¬ (p (kstOrientFix (B₀, T₀, T₁, T₂) posPar) = true) := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset, hB₀.symm, hT₀.symm, hT₁.symm, hT₂.symm]
      change (([_, _, _].filter p).map _) = _
      rw [List.filter_cons_of_pos hm0, List.filter_cons_of_neg hm1, List.filter_cons_of_neg hm2,
          List.filter_nil]
      simp only [List.map_cons, List.map_nil, hOrientFinset]
      dsimp only [zhTetFinset]
      have heq0 : ({B₀, B₁, z, T₂} : Finset (Fin N)) = {z, B₀, B₁, T₂} := by ext v; simp; tauto
      rw [heq0, hSdiff4_1 hB₀ hB₁ hT₂]
    have hPrismT0 : ∀ {N : ℕ} (B₀ B₁ B₂ z T₁ T₂ : Fin N) (posPar : Bool),
        B₀ ≠ z → B₁ ≠ z → B₂ ≠ z → T₁ ≠ z → T₂ ≠ z →
        ((kstPrism3 (B₀, B₁, B₂) (z, T₁, T₂) posPar).filter (fun τ => decide (z ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {z}) =
        [{B₀, T₁, T₂}] := by
      intro N B₀ B₁ B₂ z T₁ T₂ posPar hB₀ hB₁ hB₂ hT₁ hT₂
      unfold kstPrism3; dsimp only
      let p : (Fin N × Fin N × Fin N × Fin N) → Bool := fun τ => decide (z ∈ zhTetFinset τ)
      have hm0 : ¬ (p (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = true) := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset, hB₀.symm, hB₁.symm, hB₂.symm, hT₂.symm]
      have hm1 : ¬ (p (kstOrientFix (B₀, B₁, T₂, T₁) posPar) = true) := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset, hB₀.symm, hB₁.symm, hT₂.symm, hT₁.symm]
      have hm2 : p (kstOrientFix (B₀, z, T₁, T₂) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      change (([_, _, _].filter p).map _) = _
      rw [List.filter_cons_of_neg hm0, List.filter_cons_of_neg hm1, List.filter_cons_of_pos hm2,
          List.filter_nil]
      simp only [List.map_cons, List.map_nil, hOrientFinset]
      dsimp only [zhTetFinset]
      have heq2 : ({B₀, z, T₁, T₂} : Finset (Fin N)) = {z, B₀, T₁, T₂} := by ext v; simp; tauto
      rw [heq2, hSdiff4_1 hB₀ hT₁ hT₂]
    have hPrismT1 : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ z T₂ : Fin N) (posPar : Bool),
        B₀ ≠ z → B₁ ≠ z → B₂ ≠ z → T₀ ≠ z → T₂ ≠ z →
        ((kstPrism3 (B₀, B₁, B₂) (T₀, z, T₂) posPar).filter (fun τ => decide (z ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {z}) =
        [{B₀, B₁, T₂}, {B₀, T₀, T₂}] := by
      intro N B₀ B₁ B₂ T₀ z T₂ posPar hB₀ hB₁ hB₂ hT₀ hT₂
      unfold kstPrism3; dsimp only
      let p : (Fin N × Fin N × Fin N × Fin N) → Bool := fun τ => decide (z ∈ zhTetFinset τ)
      have hm0 : ¬ (p (kstOrientFix (B₀, B₁, B₂, T₂) posPar) = true) := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset, hB₀.symm, hB₁.symm, hB₂.symm, hT₂.symm]
      have hm1 : p (kstOrientFix (B₀, B₁, T₂, z) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      have hm2 : p (kstOrientFix (B₀, T₀, z, T₂) posPar) = true := by
        dsimp [p]; rw [hOrientFinset]; simp [zhTetFinset]
      change (([_, _, _].filter p).map _) = _
      rw [List.filter_cons_of_neg hm0, List.filter_cons_of_pos hm1, List.filter_cons_of_pos hm2,
          List.filter_nil]
      simp only [List.map_cons, List.map_nil, hOrientFinset]
      dsimp only [zhTetFinset]
      have heq1 : ({B₀, B₁, T₂, z} : Finset (Fin N)) = {z, B₀, B₁, T₂} := by ext v; simp; tauto
      have heq2 : ({B₀, T₀, z, T₂} : Finset (Fin N)) = {z, B₀, T₀, T₂} := by ext v; simp; tauto
      rw [heq1, heq2, hSdiff4_1 hB₀ hB₁ hT₂, hSdiff4_1 hB₀ hT₀ hT₂]
    
    intro M u c hFC1 hNe hIso
    dsimp only
    dsimp only [kstCutMan]
    intro z hz_cut
    have hz_lt : z.val < (kstCutEdges M u c).length := of_decide_eq_true hz_cut
    set ab := (kstCutEdges M u c)[z.val]'hz_lt with hab_def
    set a := ab.1 with ha_def
    set b := ab.2 with hb_def
    have hab_mem : ab ∈ kstCutEdges M u c := List.getElem_mem hz_lt
    have hab_props : u a < c ∧ c < u b ∧ ∃ t₀ ∈ M.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀ := by
      have hflt := (List.mem_filter.mp hab_mem).2
      exact @of_decide_eq_true _ (Classical.propDecidable _) hflt
    rcases hab_props with ⟨hua, hub, t₀, ht₀_mem, ha_t₀, hb_t₀⟩
    have hab_ne : a ≠ b := fun heq => by rw [heq] at hua; linarith
    have hNodup_orig : (kstOrigVerts M u c).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange M.n)
    have hNodup_cut : (kstCutEdges M u c).Nodup :=
      List.Nodup.filter _ (hProdNodup _ _ (List.nodup_finRange M.n) (List.nodup_finRange M.n))
    let E_cut := (kstCutEdges M u c).length
    let N_cut := kstNumVerts M u c
    
    have hSuppPkg : ∃ suppRaw : Fin N_cut → Finset (Fin M.n),
        suppRaw z = {a, b} ∧
        kstCutIdx M u c (a, b) = some z ∧
        (∀ (x y : Fin M.n), u x < c → c < u y →
          (∃ t ∈ M.tets, x ∈ zhTetFinset t ∧ y ∈ zhTetFinset t) →
          ∃ q : Fin N_cut, kstCutIdx M u c (x, y) = some q ∧ kstIsCut M u c q = true ∧ suppRaw q = {x, y}) ∧
        (∀ (x y : Fin M.n) (q : Fin N_cut),
          kstCutIdx M u c (x, y) = some q → kstIsCut M u c q = true ∧ suppRaw q = {x, y}) ∧
        (∀ (v : Fin M.n), c < u v →
          ∃ q : Fin N_cut, kstOrigIdx M u c v = some q ∧ kstIsCut M u c q = false ∧ suppRaw q = {v}) ∧
        (∀ (v : Fin M.n) (q : Fin N_cut),
          kstOrigIdx M u c v = some q → kstIsCut M u c q = false ∧ suppRaw q = {v}) ∧
        (∀ t ∈ M.tets, ∀ τ ∈ kstEmitTets M u c t, ∀ q ∈ zhTetFinset τ,
          suppRaw q ⊆ zhTetFinset t) := by
      let suppRaw : Fin N_cut → Finset (Fin M.n) := fun q =>
        if hq : q.val < E_cut then
          let pq := (kstCutEdges M u c)[q.val]'hq
          {pq.1, pq.2}
        else
          {(kstOrigVerts M u c)[q.val - E_cut]'(by
            have hlt := q.isLt
            dsimp [N_cut, kstNumVerts, E_cut] at hlt ⊢
            omega)}
      have hSZ : suppRaw z = {a, b} := by
        dsimp [suppRaw]; rw [hDitePos hz_lt]
      have hCut_ab : kstCutIdx M u c (a, b) = some z := by
        have hk := hGetFind (kstCutEdges M u c) hNodup_cut ⟨z.val, hz_lt⟩
        have hab_eq : (kstCutEdges M u c)[z.val]'hz_lt = (a, b) := rfl
        rw [hab_eq] at hk
        unfold kstCutIdx
        rw [hk]
      have hCutSpec : ∀ (x y : Fin M.n) (q : Fin N_cut),
          kstCutIdx M u c (x, y) = some q → kstIsCut M u c q = true ∧ suppRaw q = {x, y} := by
        intro x y q hci
        unfold kstCutIdx at hci
        cases hff : kstFindFin (kstCutEdges M u c) (x, y) with
        | none => rw [hff] at hci; contradiction
        | some idx =>
          rw [hff] at hci
          injection hci with hq_eq
          subst hq_eq
          have hget := hFindSome (kstCutEdges M u c) (x, y) idx hff
          have hlt : idx.val < E_cut := idx.isLt
          refine ⟨decide_eq_true hlt, ?_⟩
          dsimp [suppRaw]; rw [hDitePos hlt]
          rw [hget]
      have hCutOfMem : ∀ (x y : Fin M.n), u x < c → c < u y →
          (∃ t ∈ M.tets, x ∈ zhTetFinset t ∧ y ∈ zhTetFinset t) →
          ∃ q : Fin N_cut, kstCutIdx M u c (x, y) = some q ∧ kstIsCut M u c q = true ∧ suppRaw q = {x, y} := by
        intro x y hux huy hex
        have hmem : (x, y) ∈ kstCutEdges M u c := by
          unfold kstCutEdges
          rw [List.mem_filter]
          refine ⟨List.mem_flatMap.mpr ⟨x, List.mem_finRange x, List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩, ?_⟩
          exact @decide_eq_true _ (Classical.propDecidable _) ⟨hux, huy, hex⟩
        obtain ⟨idx, hff⟩ := hMemFind (kstCutEdges M u c) (x, y) hmem
        let q : Fin N_cut := ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩
        have hci : kstCutIdx M u c (x, y) = some q := by unfold kstCutIdx; rw [hff]
        exact ⟨q, hci, hCutSpec x y q hci⟩
      have hOrigSpec : ∀ (v : Fin M.n) (q : Fin N_cut),
          kstOrigIdx M u c v = some q → kstIsCut M u c q = false ∧ suppRaw q = {v} := by
        intro v q hoi
        unfold kstOrigIdx at hoi
        cases hff : kstFindFin (kstOrigVerts M u c) v with
        | none => rw [hff] at hoi; contradiction
        | some j =>
          rw [hff] at hoi
          injection hoi with hq_eq
          subst hq_eq
          have hget := hFindSome (kstOrigVerts M u c) v j hff
          have hnlt : ¬ (E_cut + j.val < E_cut) := by omega
          refine ⟨decide_eq_false hnlt, ?_⟩
          dsimp [suppRaw]; rw [hDiteNeg hnlt]
          have heq_get : (kstOrigVerts M u c)[E_cut + j.val - E_cut]'(by omega) =
              (kstOrigVerts M u c)[j.val]'j.isLt := by congr 1; omega
          rw [heq_get, hget]
      have hOrigOfGt : ∀ (v : Fin M.n), c < u v →
          ∃ q : Fin N_cut, kstOrigIdx M u c v = some q ∧ kstIsCut M u c q = false ∧ suppRaw q = {v} := by
        intro v huv
        have hmem : v ∈ kstOrigVerts M u c := by
          unfold kstOrigVerts
          rw [List.mem_filter]
          exact ⟨List.mem_finRange v, @decide_eq_true _ (Classical.propDecidable _) huv⟩
        obtain ⟨j, hff⟩ := hMemFind (kstOrigVerts M u c) v hmem
        let q : Fin N_cut := ⟨E_cut + j.val, Nat.add_lt_add_left j.isLt _⟩
        have hoi : kstOrigIdx M u c v = some q := by unfold kstOrigIdx; rw [hff]
        exact ⟨q, hoi, hOrigSpec v q hoi⟩
      have hEmit : ∀ t ∈ M.tets, ∀ τ ∈ kstEmitTets M u c t, ∀ q ∈ zhTetFinset τ,
          suppRaw q ⊆ zhTetFinset t := by
        intro t _ τ hτ q hq
        unfold kstEmitTets at hτ
        dsimp only at hτ
        have hA_sub : ∀ v ∈ (List.finRange M.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _)),
            v ∈ zhTetFinset t := fun v hv =>
          (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2).1
        have hBp_sub : ∀ v ∈ (List.finRange M.n).filter
            (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _)),
            v ∈ zhTetFinset t := fun v hv =>
          (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hv).2).1
        have hCutSub : ∀ {x y : Fin M.n} {r : Fin N_cut},
            x ∈ zhTetFinset t → y ∈ zhTetFinset t → kstCutIdx M u c (x, y) = some r →
            suppRaw r ⊆ zhTetFinset t := by
          intro x y r hx hy hr
          rw [(hCutSpec x y r hr).2, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hx, hy⟩
        have hOrigSub : ∀ {v : Fin M.n} {r : Fin N_cut},
            v ∈ zhTetFinset t → kstOrigIdx M u c v = some r →
            suppRaw r ⊆ zhTetFinset t := by
          intro v r hv hr
          rw [(hOrigSpec v r hr).2, Finset.singleton_subset_iff]
          exact hv
        have hPrismSub : ∀ {B₀ B₁ B₂ T₀ T₁ T₂ : Fin N_cut} {pp : Bool},
            suppRaw B₀ ⊆ zhTetFinset t → suppRaw B₁ ⊆ zhTetFinset t → suppRaw B₂ ⊆ zhTetFinset t →
            suppRaw T₀ ⊆ zhTetFinset t → suppRaw T₁ ⊆ zhTetFinset t → suppRaw T₂ ⊆ zhTetFinset t →
            τ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) pp → suppRaw q ⊆ zhTetFinset t := by
          intro B₀ B₁ B₂ T₀ T₁ T₂ pp sB₀ sB₁ sB₂ sT₀ sT₁ sT₂ hmemP
          simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hmemP
          rcases hmemP with rfl | rfl | rfl <;>
            rw [hOrientFinset] at hq <;>
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq <;>
            rcases hq with rfl | rfl | rfl | rfl <;> assumption
        split at hτ
        · split at hτ
          · simp only [List.mem_singleton] at hτ; subst hτ
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact hOrigSub (v := t.1) (by simp [zhTetFinset]) ‹_›
            · exact hOrigSub (v := t.2.1) (by simp [zhTetFinset]) ‹_›
            · exact hOrigSub (v := t.2.2.1) (by simp [zhTetFinset]) ‹_›
            · exact hOrigSub (v := t.2.2.2) (by simp [zhTetFinset]) ‹_›
          · cases hτ
        · rename_i a₀ a₁ a₂ b' hA_eq hBp_eq
          have ha₀ : a₀ ∈ zhTetFinset t := hA_sub a₀ (by rw [hA_eq]; simp)
          have ha₁ : a₁ ∈ zhTetFinset t := hA_sub a₁ (by rw [hA_eq]; simp)
          have ha₂ : a₂ ∈ zhTetFinset t := hA_sub a₂ (by rw [hA_eq]; simp)
          have hb' : b' ∈ zhTetFinset t := hBp_sub b' (by rw [hBp_eq]; simp)
          split at hτ
          · simp only [List.mem_singleton] at hτ; subst hτ
            rw [hOrientFinset] at hq
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact hCutSub ha₀ hb' ‹_›
            · exact hCutSub ha₁ hb' ‹_›
            · exact hCutSub ha₂ hb' ‹_›
            · exact hOrigSub hb' ‹_›
          · cases hτ
        · rename_i a' b₀ b₁ b₂ hA_eq hBp_eq
          have ha' : a' ∈ zhTetFinset t := hA_sub a' (by rw [hA_eq]; simp)
          have hb₀ : b₀ ∈ zhTetFinset t := hBp_sub b₀ (by rw [hBp_eq]; simp)
          have hb₁ : b₁ ∈ zhTetFinset t := hBp_sub b₁ (by rw [hBp_eq]; simp)
          have hb₂ : b₂ ∈ zhTetFinset t := hBp_sub b₂ (by rw [hBp_eq]; simp)
          split at hτ
          · exact hPrismSub (hCutSub ha' hb₀ ‹_›) (hCutSub ha' hb₁ ‹_›) (hCutSub ha' hb₂ ‹_›)
              (hOrigSub hb₀ ‹_›) (hOrigSub hb₁ ‹_›) (hOrigSub hb₂ ‹_›) hτ
          · cases hτ
        · rename_i a₀ a₁ b₀ b₁ hA_eq hBp_eq
          have ha₀ : a₀ ∈ zhTetFinset t := hA_sub a₀ (by rw [hA_eq]; simp)
          have ha₁ : a₁ ∈ zhTetFinset t := hA_sub a₁ (by rw [hA_eq]; simp)
          have hb₀ : b₀ ∈ zhTetFinset t := hBp_sub b₀ (by rw [hBp_eq]; simp)
          have hb₁ : b₁ ∈ zhTetFinset t := hBp_sub b₁ (by rw [hBp_eq]; simp)
          split at hτ
          · exact hPrismSub (hCutSub ha₀ hb₀ ‹_›) (hCutSub ha₁ hb₀ ‹_›) (hOrigSub hb₀ ‹_›)
              (hCutSub ha₀ hb₁ ‹_›) (hCutSub ha₁ hb₁ ‹_›) (hOrigSub hb₁ ‹_›) hτ
          · cases hτ
        · cases hτ
      exact ⟨suppRaw, hSZ, hCut_ab, hCutOfMem, hCutSpec, hOrigOfGt, hOrigSpec, hEmit⟩
    obtain ⟨suppRaw, hSuppZ, hCutIdx_ab, hCutOfMem, hCutSpec, hOrigOfGt, hOrigSpec, hSuppEmit⟩ := hSuppPkg
    have hOrigNeZ : ∀ {v : Fin M.n} {q : Fin N_cut},
        kstOrigIdx M u c v = some q → q ≠ z := by
      intro v q hq heq
      have hc := (hOrigSpec v q hq).1
      rw [heq, hz_cut] at hc; contradiction
    have hCutNeZ : ∀ {x y : Fin M.n} {q : Fin N_cut},
        u x < c → c < u y → (x ≠ a ∨ y ≠ b) → kstCutIdx M u c (x, y) = some q → q ≠ z := by
      intro x y q hux huy hne hq heq
      have hs : ({x, y} : Finset (Fin M.n)) = {a, b} := by
        rw [← (hCutSpec x y q hq).2, heq, hSuppZ]
      have hx_mem : x ∈ ({a, b} : Finset (Fin M.n)) := by rw [← hs]; simp
      have hy_mem : y ∈ ({a, b} : Finset (Fin M.n)) := by rw [← hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
      have hxa : x = a := by rcases hx_mem with rfl | rfl; rfl; linarith
      have hyb : y = b := by rcases hy_mem with rfl | rfl; linarith; rfl
      rcases hne with h1 | h2
      · exact h1 hxa
      · exact h2 hyb
    
    have ⟨_, hNodup_M, hCard4_M, _, _, _, hVertLinks_M⟩ := hFC1
    have ha_int : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → a ∉ f_M :=
      hIso t₀ ht₀_mem ⟨a, ha_t₀, hua⟩ ⟨b, hb_t₀, hub⟩ a ha_t₀
    have hClosed_a := ((hVertLinks_M a).1 ha_int).1
    set lkTris_a := (M.tets.filter (fun t => decide (a ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {a})
    have hb_in_lka : b ∈ surf2Verts M.n lkTris_a := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨zhTetFinset t₀ \ {a}, ?_, Finset.mem_sdiff.mpr ⟨hb_t₀, by simp [hab_ne.symm]⟩⟩
      exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true ha_t₀⟩, rfl⟩
    set lkEdges_ab := (lkTris_a.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
    set W_ab := Finset.univ.filter (fun w : Fin M.n => ∃ S ∈ lkEdges_ab, w ∈ S)
    obtain ⟨hConnW, hReg2⟩ := hClosed_a.2.2.2.2 b hb_in_lka
    have hNodup_ab : lkEdges_ab.Nodup := by
      have hmap : lkEdges_ab.map (insert b) = lkTris_a.filter (fun f => decide (b ∈ f)) := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id (lkTris_a.filter (fun f => decide (b ∈ f)))]
        apply List.map_congr_left
        intro f hf
        simp only [List.mem_filter, decide_eq_true_eq] at hf
        simp only [Function.comp_apply, id_eq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hf.2]
      have hnd_map : (lkEdges_ab.map (insert b)).Nodup := by
        rw [hmap]; exact hClosed_a.2.1.filter _
      exact List.Nodup.of_map (insert b) hnd_map
    set T_ab := M.tets.filter (fun t => decide (b ∈ zhTetFinset t ∧ a ∈ zhTetFinset t))
    have hLkEdgesEq : lkEdges_ab = T_ab.map (fun t => zhTetFinset t \ {a, b}) := by
      have hGen : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
          (((L.filter (fun t => decide (a ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {a})).filter
            (fun f => decide (b ∈ f))).map (fun f => f \ {b}) =
          (L.filter (fun t => decide (b ∈ zhTetFinset t ∧ a ∈ zhTetFinset t))).map
            (fun t => zhTetFinset t \ {a, b}) := by
        intro L
        induction L with
        | nil => rfl
        | cons t tl ih =>
          by_cases ha : a ∈ zhTetFinset t
          · by_cases hb : b ∈ zhTetFinset t
            · have hb_sd : b ∈ zhTetFinset t \ {a} :=
                Finset.mem_sdiff.mpr ⟨hb, Finset.notMem_singleton.mpr hab_ne.symm⟩
              have hsd_eq : (zhTetFinset t \ {a}) \ {b} = zhTetFinset t \ {a, b} := by
                ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨⟨hv, hva⟩, hvb⟩ => ⟨hv, not_or.mpr ⟨hva, hvb⟩⟩,
                       fun ⟨hv, hne⟩ => ⟨⟨hv, (not_or.mp hne).1⟩, (not_or.mp hne).2⟩⟩
              simp [ha, hb, hb_sd, hsd_eq, ih]
            · have hb_sd : b ∉ zhTetFinset t \ {a} := fun h => hb (Finset.mem_sdiff.mp h).1
              simp [ha, hb, hb_sd, ih]
          · simp [ha, ih]
      exact hGen M.tets
    have hTabProps : ∀ t ∈ T_ab,
        t ∈ M.tets ∧ a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
        (zhTetFinset t \ {a, b}).card = 2 ∧
        a ∉ zhTetFinset t \ {a, b} ∧ b ∉ zhTetFinset t \ {a, b} ∧
        insert a (insert b (zhTetFinset t \ {a, b})) = zhTetFinset t := by
      intro t ht
      simp only [T_ab, List.mem_filter, decide_eq_true_eq] at ht
      rcases ht with ⟨ht_mem, hb_t, ha_t⟩
      have hsub : ({a, b} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha_t, hb_t⟩
      have hcard2 : (zhTetFinset t \ {a, b}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hsub, hCard4_M t ht_mem, Finset.card_pair hab_ne]
      refine ⟨ht_mem, ha_t, hb_t, hcard2, by simp, by simp, ?_⟩
      ext v; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨hv, _⟩) <;> assumption
      · intro hv
        by_cases hva : v = a
        · exact Or.inl hva
        · by_cases hvb : v = b
          · exact Or.inr (Or.inl hvb)
          · exact Or.inr (Or.inr ⟨hv, not_or.mpr ⟨hva, hvb⟩⟩)
    have hEdges : ∀ S ∈ lkEdges_ab, S.card = 2 ∧ S ⊆ W_ab := by
      intro S hS
      have hS' : S ∈ T_ab.map (fun t => zhTetFinset t \ {a, b}) := hLkEdgesEq ▸ hS
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS'
      refine ⟨(hTabProps t ht).2.2.2.1, ?_⟩
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, _, hS, hw⟩
    have hWabProps : ∀ w ∈ W_ab,
        w ≠ a ∧ w ≠ b ∧ ∃ t ∈ M.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ w ∈ zhTetFinset t := by
      intro w hw
      obtain ⟨S, hS, hwS⟩ := (Finset.mem_filter.mp hw).2
      have hS' : S ∈ T_ab.map (fun t => zhTetFinset t \ {a, b}) := hLkEdgesEq ▸ hS
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS'
      have htp := hTabProps t ht
      exact ⟨fun heq => htp.2.2.2.2.1 (heq ▸ hwS),
             fun heq => htp.2.2.2.2.2.1 (heq ▸ hwS),
             t, htp.1, htp.2.1, htp.2.2.1, (Finset.mem_sdiff.mp hwS).1⟩
    
    let W_sp : Finset (Fin M.n) :=
      W_ab.filter (fun w => @decide (c < u w ∧ b < w) (Classical.propDecidable _))
    let R_sub : Finset (Finset (Fin M.n)) :=
      lkEdges_ab.toFinset.filter (fun S =>
        @decide (∃ x ∈ S, ∃ y ∈ S, u x < c ∧ c < u y ∧ (a < x ↔ b < y)) (Classical.propDecidable _))
    obtain ⟨h₀, hh₀_idx, hh₀_cut, hh₀_supp⟩ := hOrigOfGt b hub
    have hWsp_sub : W_sp ⊆ W_ab := Finset.filter_subset _ _
    have hRsub_mem : ∀ S ∈ R_sub, S ∈ lkEdges_ab := fun S hS =>
      List.mem_toFinset.mp (Finset.mem_filter.mp hS).1
    let U_rel : Fin N_cut → Finset (Fin M.n) := fun q => suppRaw q \ {a, b}
    have hU_h0 : U_rel h₀ = ∅ := by
      dsimp [U_rel]; rw [hh₀_supp]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, not_not]
      intro hvb; exact Or.inr hvb
    have hWitnessPkg :
        ∃ (σ : Fin M.n → Fin N_cut) (ψ : Fin M.n → Fin N_cut) (ρ : Finset (Fin M.n) → Fin N_cut),
          (∀ w : Fin M.n, c < u w →
            kstOrigIdx M u c w = some (σ w) ∧ kstIsCut M u c (σ w) = false ∧ suppRaw (σ w) = {w}) ∧
          (∀ w ∈ W_sp, kstIsCut M u c (σ w) = false ∧ U_rel (σ w) = {w}) ∧
          (∀ w ∈ W_ab, u w < c →
            kstCutIdx M u c (w, b) = some (ψ w) ∧ kstIsCut M u c (ψ w) = true ∧ U_rel (ψ w) = {w}) ∧
          (∀ w ∈ W_ab, c < u w →
            kstCutIdx M u c (a, w) = some (ψ w) ∧ kstIsCut M u c (ψ w) = true ∧ U_rel (ψ w) = {w}) ∧
          (∀ w ∈ W_ab, kstIsCut M u c (ψ w) = true ∧ U_rel (ψ w) = {w}) ∧
          (∀ (S : Finset (Fin M.n)) (x y : Fin M.n),
            S ∈ lkEdges_ab → S = {x, y} → u x < c → c < u y →
            kstCutIdx M u c (x, y) = some (ρ S) ∧ kstIsCut M u c (ρ S) = true ∧ U_rel (ρ S) = S) ∧
          (∀ S ∈ R_sub, kstIsCut M u c (ρ S) = true ∧ U_rel (ρ S) = S) := by
      let σ : Fin M.n → Fin N_cut := fun w => (kstOrigIdx M u c w).getD z
      let ψ : Fin M.n → Fin N_cut := fun w =>
        if @decide (u w < c) (Classical.propDecidable _) then
          (kstCutIdx M u c (w, b)).getD z
        else
          (kstCutIdx M u c (a, w)).getD z
      let cutPairs : Finset (Fin M.n) → List (Fin M.n × Fin M.n) := fun S =>
        ((List.finRange M.n).flatMap fun x => (List.finRange M.n).map fun y => (x, y)).filter
          (fun pq => @decide (pq.1 ∈ S ∧ pq.2 ∈ S ∧ u pq.1 < c ∧ c < u pq.2) (Classical.propDecidable _))
      let ρ : Finset (Fin M.n) → Fin N_cut := fun S =>
        match cutPairs S with
        | pq :: _ => (kstCutIdx M u c pq).getD z
        | [] => z
      have hSigmaSpec : ∀ w : Fin M.n, c < u w →
          kstOrigIdx M u c w = some (σ w) ∧ kstIsCut M u c (σ w) = false ∧ suppRaw (σ w) = {w} := by
        intro w huw
        obtain ⟨q, hq_idx, hq_cut, hq_supp⟩ := hOrigOfGt w huw
        have heq : σ w = q := by dsimp [σ]; rw [hq_idx]; rfl
        rw [heq]; exact ⟨hq_idx, hq_cut, hq_supp⟩
      have hU_σ : ∀ w ∈ W_sp, kstIsCut M u c (σ w) = false ∧ U_rel (σ w) = {w} := by
        intro w hw_sp
        have huw : c < u w := (@of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hw_sp).2).1
        obtain ⟨hw_na, hw_nb, _⟩ := hWabProps w (hWsp_sub hw_sp)
        obtain ⟨_, hcut, hsupp⟩ := hSigmaSpec w huw
        refine ⟨hcut, ?_⟩
        dsimp [U_rel]; rw [hsupp]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun hv => ⟨hv, by subst hv; simp [hw_na, hw_nb]⟩⟩
      have hPsiLt : ∀ w ∈ W_ab, u w < c →
          kstCutIdx M u c (w, b) = some (ψ w) ∧ kstIsCut M u c (ψ w) = true ∧ U_rel (ψ w) = {w} := by
        intro w hw huw
        obtain ⟨hw_na, hw_nb, t, ht, _, hb_t, hw_t⟩ := hWabProps w hw
        obtain ⟨q, hq_idx, hq_cut, hq_supp⟩ := hCutOfMem w b huw hub ⟨t, ht, hw_t, hb_t⟩
        have heq : ψ w = q := by
          dsimp [ψ]
          simp only [@decide_eq_true _ (Classical.propDecidable _) huw, ↓reduceIte]
          rw [hq_idx]; rfl
        rw [heq]; refine ⟨hq_idx, hq_cut, ?_⟩
        dsimp [U_rel]; rw [hq_supp]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact False.elim (hne (Or.inr rfl))
        · rintro rfl; exact ⟨Or.inl rfl, not_or.mpr ⟨hw_na, hw_nb⟩⟩
      have hPsiGt : ∀ w ∈ W_ab, c < u w →
          kstCutIdx M u c (a, w) = some (ψ w) ∧ kstIsCut M u c (ψ w) = true ∧ U_rel (ψ w) = {w} := by
        intro w hw huw
        obtain ⟨hw_na, hw_nb, t, ht, ha_t, _, hw_t⟩ := hWabProps w hw
        obtain ⟨q, hq_idx, hq_cut, hq_supp⟩ := hCutOfMem a w hua huw ⟨t, ht, ha_t, hw_t⟩
        have hnlt : ¬ u w < c := by linarith
        have heq : ψ w = q := by
          dsimp [ψ]
          simp only [@decide_eq_false _ (Classical.propDecidable _) hnlt, Bool.false_eq_true, ↓reduceIte]
          rw [hq_idx]; rfl
        rw [heq]; refine ⟨hq_idx, hq_cut, ?_⟩
        dsimp [U_rel]; rw [hq_supp]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · exact False.elim (hne (Or.inl rfl))
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, not_or.mpr ⟨hw_na, hw_nb⟩⟩
      have hU_ψ : ∀ w ∈ W_ab, kstIsCut M u c (ψ w) = true ∧ U_rel (ψ w) = {w} := by
        intro w hw
        rcases lt_or_gt_of_ne (hNe w) with hlt | hgt
        · exact ⟨(hPsiLt w hw hlt).2.1, (hPsiLt w hw hlt).2.2⟩
        · exact ⟨(hPsiGt w hw hgt).2.1, (hPsiGt w hw hgt).2.2⟩
      have hRhoPair : ∀ (S : Finset (Fin M.n)) (x y : Fin M.n),
          S ∈ lkEdges_ab → S = {x, y} → u x < c → c < u y →
          kstCutIdx M u c (x, y) = some (ρ S) ∧ kstIsCut M u c (ρ S) = true ∧ U_rel (ρ S) = S := by
        intro S x y hS hS_eq hux huy
        have hnd_cp : (cutPairs S).Nodup :=
          List.Nodup.filter _ (hProdNodup _ _ (List.nodup_finRange M.n) (List.nodup_finRange M.n))
        have htf_cp : (cutPairs S).toFinset = {(x, y)} := by
          ext ⟨x', y'⟩
          simp only [cutPairs, List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_finRange,
            List.mem_map, true_and, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨a', b', rfl, rfl⟩, hdec⟩
            obtain ⟨hx', hy', hux', huy'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hdec
            rw [hS_eq] at hx' hy'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
            refine ⟨?_, ?_⟩
            · rcases hx' with rfl | rfl; rfl; linarith
            · rcases hy' with rfl | rfl; linarith; rfl
          · rintro ⟨hx_eq, hy_eq⟩
            subst hx_eq hy_eq
            refine ⟨⟨x', y', rfl, rfl⟩, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
            rw [hS_eq]; exact ⟨by simp, by simp, hux, huy⟩
        have hcp_eq : cutPairs S = [(x, y)] := hSorted1 (cutPairs S) (x, y) hnd_cp htf_cp
        have hS' : S ∈ T_ab.map (fun t => zhTetFinset t \ {a, b}) := hLkEdgesEq ▸ hS
        obtain ⟨t, ht, hSt⟩ := List.mem_map.mp hS'
        have htp := hTabProps t ht
        have hx_in : x ∈ zhTetFinset t \ {a, b} := by rw [hSt, hS_eq]; simp
        have hy_in : y ∈ zhTetFinset t \ {a, b} := by rw [hSt, hS_eq]; simp
        have hx_t : x ∈ zhTetFinset t := (Finset.mem_sdiff.mp hx_in).1
        have hy_t : y ∈ zhTetFinset t := (Finset.mem_sdiff.mp hy_in).1
        obtain ⟨q, hq_idx, hq_cut, hq_supp⟩ := hCutOfMem x y hux huy ⟨t, htp.1, hx_t, hy_t⟩
        have hρ_eq : ρ S = q := by dsimp [ρ]; rw [hcp_eq]; dsimp only; rw [hq_idx]; rfl
        rw [hρ_eq]; refine ⟨hq_idx, hq_cut, ?_⟩
        have hxW : x ∈ W_ab := (hEdges S hS).2 (by rw [hS_eq]; simp)
        have hyW : y ∈ W_ab := (hEdges S hS).2 (by rw [hS_eq]; simp)
        obtain ⟨hx_na, hx_nb, _⟩ := hWabProps x hxW
        obtain ⟨hy_na, hy_nb, _⟩ := hWabProps y hyW
        dsimp [U_rel]; rw [hq_supp, hS_eq]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, not_or.mpr ⟨hx_na, hx_nb⟩⟩
          · exact ⟨Or.inr rfl, not_or.mpr ⟨hy_na, hy_nb⟩⟩
      have hU_ρ : ∀ S ∈ R_sub, kstIsCut M u c (ρ S) = true ∧ U_rel (ρ S) = S := by
        intro S hSr
        have hS : S ∈ lkEdges_ab := hRsub_mem S hSr
        have hdec := (Finset.mem_filter.mp hSr).2
        obtain ⟨x, hxS, y, hyS, hux, huy, _⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        have hxy : x ≠ y := fun heq => by rw [heq] at hux; linarith
        have hS_eq : S = {x, y} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hxS, hyS⟩
          · rw [(hEdges S hS).1, Finset.card_pair hxy]
        exact ⟨(hRhoPair S x y hS hS_eq hux huy).2.1, (hRhoPair S x y hS hS_eq hux huy).2.2⟩
      exact ⟨σ, ψ, ρ, hSigmaSpec, hU_σ, hPsiLt, hPsiGt, hU_ψ, hRhoPair, hU_ρ⟩
    obtain ⟨σ, ψ, ρ, hSigmaSpec, hU_σ, hPsiLt, hPsiGt, hU_ψ, hRhoPair, hU_ρ⟩ := hWitnessPkg
    
    have hne_σh : ∀ w ∈ W_sp, σ w ≠ h₀ := by
      intro w hw heq
      have h1 := (hU_σ w hw).2
      rw [heq, hU_h0] at h1
      exact Finset.singleton_ne_empty w h1.symm
    have hne_ψh : ∀ w ∈ W_ab, ψ w ≠ h₀ := by
      intro w hw heq
      have h1 := (hU_ψ w hw).1
      rw [heq, hh₀_cut] at h1; contradiction
    have hne_ρh : ∀ S ∈ R_sub, ρ S ≠ h₀ := by
      intro S hSr heq
      have h1 := (hU_ρ S hSr).1
      rw [heq, hh₀_cut] at h1; contradiction
    have hinj_σ : ∀ w₁ ∈ W_sp, ∀ w₂ ∈ W_sp, σ w₁ = σ w₂ → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ heq
      apply Finset.singleton_injective
      rw [← (hU_σ w₁ hw₁).2, ← (hU_σ w₂ hw₂).2, heq]
    have hinj_ψ : ∀ w₁ ∈ W_ab, ∀ w₂ ∈ W_ab, ψ w₁ = ψ w₂ → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ heq
      apply Finset.singleton_injective
      rw [← (hU_ψ w₁ hw₁).2, ← (hU_ψ w₂ hw₂).2, heq]
    have hinj_ρ : ∀ S₁ ∈ R_sub, ∀ S₂ ∈ R_sub, ρ S₁ = ρ S₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      rw [← (hU_ρ S₁ hS₁).2, ← (hU_ρ S₂ hS₂).2, heq]
    have hne_σψ : ∀ w₁ ∈ W_sp, ∀ w₂ ∈ W_ab, σ w₁ ≠ ψ w₂ := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (hU_σ w₁ hw₁).1
      rw [heq, (hU_ψ w₂ hw₂).1] at h1; contradiction
    have hne_σρ : ∀ w ∈ W_sp, ∀ S ∈ R_sub, σ w ≠ ρ S := by
      intro w hw S hSr heq
      have h1 := (hU_σ w hw).1
      rw [heq, (hU_ρ S hSr).1] at h1; contradiction
    have hne_ψρ : ∀ w ∈ W_ab, ∀ S ∈ R_sub, ψ w ≠ ρ S := by
      intro w hw S hSr heq
      have hc1 : (U_rel (ψ w)).card = 1 := by rw [(hU_ψ w hw).2, Finset.card_singleton]
      have hc2 : (U_rel (ρ S)).card = 2 := by rw [(hU_ρ S hSr).2]; exact (hEdges S (hRsub_mem S hSr)).1
      rw [heq] at hc1; omega
    
    let emitLk : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (Finset (Fin N_cut)) := fun t =>
      ((kstEmitTets M u c t).filter (fun τ => decide (z ∈ zhTetFinset τ))).map
        (fun τ => zhTetFinset τ \ {z})
    let sectorTris : Finset (Fin M.n) → List (Finset (Fin N_cut)) := fun S =>
      match T_ab.find? (fun t => decide (zhTetFinset t \ {a, b} = S)) with
      | some t => emitLk t
      | none => []
    have hTabInj : ∀ t₁ ∈ T_ab, ∀ t₂ ∈ T_ab,
        zhTetFinset t₁ \ {a, b} = zhTetFinset t₂ \ {a, b} → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hp1 := hTabProps t₁ ht₁
      have hp2 := hTabProps t₂ ht₂
      have hfeq : zhTetFinset t₁ = zhTetFinset t₂ := by
        rw [← hp1.2.2.2.2.2.2, ← hp2.2.2.2.2.2.2, heq]
      exact hMapInj zhTetFinset M.tets hNodup_M t₁ hp1.1 t₂ hp2.1 hfeq
    have hFindMem : ∀ {α : Type} (L : List α) (p : α → Bool) (x : α),
        L.find? p = some x → x ∈ L ∧ p x = true := by
      intro α L p x
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.find?_cons]
        cases hphd : p hd
        · intro h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩
        · intro h; injection h with h'; subst h'; exact ⟨List.mem_cons_self, hphd⟩
    have hSecTrisOfTab : ∀ t ∈ T_ab, sectorTris (zhTetFinset t \ {a, b}) = emitLk t := by
      intro t ht
      have his : (T_ab.find? (fun t' => decide (zhTetFinset t' \ {a, b} = zhTetFinset t \ {a, b}))).isSome = true :=
        List.find?_isSome.mpr ⟨t, ht, decide_eq_true rfl⟩
      obtain ⟨t', ht'_find⟩ := Option.isSome_iff_exists.mp his
      obtain ⟨ht'_mem, ht'_eq⟩ := hFindMem T_ab _ t' ht'_find
      have htt' : t' = t := hTabInj t' ht'_mem t ht (of_decide_eq_true ht'_eq)
      subst htt'
      dsimp [sectorTris]; rw [ht'_find]
    have hLkTrisEq :
        (((M.tets.flatMap (kstEmitTets M u c)).filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})) = lkEdges_ab.flatMap sectorTris := by
      rw [List.filter_flatMap, List.map_flatMap]
      have hDropNonTab : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
          (∀ t ∈ L, t ∈ M.tets) →
          L.flatMap emitLk =
            (L.filter (fun t => decide (b ∈ zhTetFinset t ∧ a ∈ zhTetFinset t))).flatMap emitLk := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons t tl ih =>
          intro hsub
          have htM : t ∈ M.tets := hsub t List.mem_cons_self
          have htl := ih (fun t' ht' => hsub t' (List.mem_cons_of_mem _ ht'))
          by_cases hba : b ∈ zhTetFinset t ∧ a ∈ zhTetFinset t
          · simp [hba, List.flatMap_cons, htl]
          · have hemit0 : emitLk t = [] := by
              dsimp [emitLk]
              rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
              intro τ hτ
              simp only [decide_eq_true_eq]
              intro hz_τ
              have hsub_z := hSuppEmit t htM τ hτ z hz_τ
              rw [hSuppZ, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub_z
              exact hba ⟨hsub_z.2, hsub_z.1⟩
            simp [hba, List.flatMap_cons, hemit0, htl]
      calc M.tets.flatMap emitLk
          = T_ab.flatMap emitLk := hDropNonTab M.tets (fun _ h => h)
        _ = (T_ab.map (fun t => zhTetFinset t \ {a, b})).flatMap sectorTris := by
            rw [List.flatMap_map]
            apply List.flatMap_congr
            intro t ht
            exact (hSecTrisOfTab t ht).symm
        _ = lkEdges_ab.flatMap sectorTris := by rw [← hLkEdgesEq]
    
    refine ⟨W_ab, lkEdges_ab, W_sp, R_sub, h₀, σ, ψ, ρ, sectorTris,
      hNodup_ab, hEdges, hConnW, hReg2, hWsp_sub, hRsub_mem,
      hne_σh, hne_ψh, hne_ρh, hinj_σ, hinj_ψ, hinj_ρ, hne_σψ, hne_σρ, hne_ψρ,
      hLkTrisEq, ?_⟩
    intro S hS
    have hS_tab : S ∈ T_ab.map (fun t => zhTetFinset t \ {a, b}) := hLkEdgesEq ▸ hS
    obtain ⟨t, ht_tab, hS_def⟩ := List.mem_map.mp hS_tab
    have hsec_eq : sectorTris S = emitLk t := by rw [← hS_def]; exact hSecTrisOfTab t ht_tab
    have htp := hTabProps t ht_tab
    obtain ⟨p, q, hpq, hS_pq⟩ := Finset.card_eq_two.mp (hEdges S hS).1
    have hpW : p ∈ W_ab := (hEdges S hS).2 (by rw [hS_pq]; simp)
    have hqW : q ∈ W_ab := (hEdges S hS).2 (by rw [hS_pq]; simp)
    obtain ⟨hp_na, hp_nb, _⟩ := hWabProps p hpW
    obtain ⟨hq_na, hq_nb, _⟩ := hWabProps q hqW
    have hs_eq : zhTetFinset t = {a, b, p, q} := by
      rw [← htp.2.2.2.2.2.2, hS_def, hS_pq]
    set A := (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _))
    set Bp := (List.finRange M.n).filter
      (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _))
    have hA_nd : A.Nodup := List.Nodup.filter _ (List.nodup_finRange M.n)
    have hBp_nd : Bp.Nodup := List.Nodup.filter _ (List.nodup_finRange M.n)
    have hA_pw : List.Pairwise (· < ·) A := List.Pairwise.filter _ (List.pairwise_lt_finRange M.n)
    have hBp_pw : List.Pairwise (· < ·) Bp := List.Pairwise.filter _ (List.pairwise_lt_finRange M.n)
    have hMemA : ∀ v : Fin M.n, v ∈ A.toFinset ↔ (v = a ∨ v = b ∨ v = p ∨ v = q) ∧ u v < c := by
      intro v
      simp only [A, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
      rw [hs_eq]
      exact ⟨fun h => by
        have hd := @of_decide_eq_true _ (Classical.propDecidable _) h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        exact hd,
        fun h => @decide_eq_true _ (Classical.propDecidable _) (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact h)⟩
    have hMemBp : ∀ v : Fin M.n, v ∈ Bp.toFinset ↔ (v = a ∨ v = b ∨ v = p ∨ v = q) ∧ c < u v := by
      intro v
      simp only [Bp, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
      rw [hs_eq]
      exact ⟨fun h => by
        have hd := @of_decide_eq_true _ (Classical.propDecidable _) h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        exact hd,
        fun h => @decide_eq_true _ (Classical.propDecidable _) (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact h)⟩
    have hNotWspOfLe : ∀ w : Fin M.n, ¬ (c < u w ∧ b < w) → w ∉ W_sp := by
      intro w hn hw_sp
      exact hn (@of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hw_sp).2)
    have hMemWspOfGt : ∀ w ∈ W_ab, c < u w → b < w → w ∈ W_sp := by
      intro w hw huw hbw
      exact Finset.mem_filter.mpr ⟨hw, @decide_eq_true _ (Classical.propDecidable _) ⟨huw, hbw⟩⟩
    have h22 : ∀ (x y : Fin M.n),
        x ≠ y → S = {x, y} → x ∈ W_ab → y ∈ W_ab → u x < c → c < u y →
        (∃ p' q' : Fin M.n, p' ≠ q' ∧ S = {p', q'} ∧ p' ∉ W_sp ∧ q' ∉ W_sp ∧ S ∉ R_sub ∧
          sectorTris S = [({h₀, ψ p', ψ q'} : Finset (Fin N_cut))]) ∨
        (∃ x' y' : Fin M.n, x' ≠ y' ∧ S = {x', y'} ∧ x' ∉ W_sp ∧ y' ∉ W_sp ∧ S ∈ R_sub ∧
          sectorTris S = [({h₀, ψ y', ρ S} : Finset (Fin N_cut)),
                          ({h₀, ρ S, ψ x'} : Finset (Fin N_cut))]) ∨
        (∃ y' r' : Fin M.n, y' ≠ r' ∧ S = {y', r'} ∧ y' ∈ W_sp ∧ r' ∉ W_sp ∧ S ∉ R_sub ∧
          (sectorTris S = [({h₀, σ y', ψ r'} : Finset (Fin N_cut)),
                           ({σ y', ψ r', ψ y'} : Finset (Fin N_cut))] ∨
           sectorTris S = [({σ y', ψ r', ψ y'} : Finset (Fin N_cut)),
                           ({h₀, σ y', ψ r'} : Finset (Fin N_cut))])) ∨
        (∃ y' x' : Fin M.n, y' ≠ x' ∧ S = {y', x'} ∧ y' ∈ W_sp ∧ x' ∉ W_sp ∧ S ∈ R_sub ∧
          sectorTris S = [({h₀, σ y', ψ x'} : Finset (Fin N_cut)),
                          ({σ y', ψ x', ρ S} : Finset (Fin N_cut)),
                          ({σ y', ψ y', ρ S} : Finset (Fin N_cut))]) := by
      intro x y hxy hS_xy hxW hyW hux huy
      obtain ⟨hx_na, hx_nb, _⟩ := hWabProps x hxW
      obtain ⟨hy_na, hy_nb, _⟩ := hWabProps y hyW
      have hx_nsp : x ∉ W_sp := hNotWspOfLe x (fun h => by linarith [h.1])
      have hRsub_iff : S ∈ R_sub ↔ (a < x ↔ b < y) := by
        simp only [R_sub, Finset.mem_filter, List.mem_toFinset]
        refine ⟨fun h => ?_, fun h => ⟨hS, @decide_eq_true _ (Classical.propDecidable _) ?_⟩⟩
        · obtain ⟨x', hx', y', hy', hux', huy', hiff⟩ :=
            @of_decide_eq_true _ (Classical.propDecidable _) h.2
          rw [hS_xy] at hx' hy'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          have hxx' : x' = x := by rcases hx' with rfl | rfl; rfl; linarith
          have hyy' : y' = y := by rcases hy' with rfl | rfl; linarith; rfl
          subst hxx' hyy'; exact hiff
        · rw [hS_xy]; exact ⟨x, by simp, y, by simp, hux, huy, h⟩
      have hA_tf : A.toFinset = {a, x} := by
        ext v; rw [hMemA]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hpq_xy : ({p, q} : Finset (Fin M.n)) = {x, y} := hS_pq.symm.trans hS_xy
        have hv_iff : (v = p ∨ v = q) ↔ (v = x ∨ v = y) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hpq_xy v
        rw [hv_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
          · exact Or.inl rfl
          · linarith
          · exact Or.inr rfl
          · linarith
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hua⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hux⟩
      have hBp_tf : Bp.toFinset = {b, y} := by
        ext v; rw [hMemBp]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hpq_xy : ({p, q} : Finset (Fin M.n)) = {x, y} := hS_pq.symm.trans hS_xy
        have hv_iff : (v = p ∨ v = q) ↔ (v = x ∨ v = y) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hpq_xy v
        rw [hv_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
          · linarith
          · exact Or.inl rfl
          · linarith
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hub⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huy⟩
      have hCut_xb := (hPsiLt x hxW hux).1
      have hCut_ay := (hPsiGt y hyW huy).1
      have hCut_xy := (hRhoPair S x y hS hS_xy hux huy).1
      have hOrig_y := (hSigmaSpec y huy).1
      rcases lt_or_gt_of_ne hx_na.symm with hax | hxa <;>
        rcases lt_or_gt_of_ne hy_nb.symm with hby | hyb
      · right; right; right
        have hy_sp : y ∈ W_sp := hMemWspOfGt y hyW huy hby
        have hSr : S ∈ R_sub := hRsub_iff.mpr ⟨fun _ => hby, fun _ => hax⟩
        refine ⟨y, x, hxy.symm, hS_xy.trans (Finset.pair_comm x y), hy_sp, hx_nsp, hSr, ?_⟩
        have hA_eq : A = [a, x] := hSorted2 A a x hA_nd hA_pw hax hA_tf
        have hBp_eq : Bp = [b, y] := hSorted2 Bp b y hBp_nd hBp_pw hby hBp_tf
        rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
        change (((match A, Bp with
          | [], [_, _, _, _] => _
          | [a₀, a₁, a₂], [b] => _
          | [a], [b₀, b₁, b₂] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).filter _).map _) = _
        rw [hA_eq, hBp_eq]; dsimp only
        rw [hCutIdx_ab, hCut_xb, hh₀_idx, hCut_ay, hCut_xy, hOrig_y]; dsimp only
        rw [hPrismB0 z (ψ x) h₀ (ψ y) (ρ S) (σ y) _
          (hCutNeZ hux hub (Or.inl hx_na) hCut_xb)
          (hOrigNeZ hh₀_idx)
          (hCutNeZ hua huy (Or.inr hy_nb) hCut_ay)
          (hCutNeZ hux huy (Or.inl hx_na) hCut_xy)
          (hOrigNeZ hOrig_y)]
        rw [hPerm3_bca (ψ x) h₀ (σ y), hPerm3_bac (ψ x) (σ y) (ρ S), hPerm3_cab (ψ y) (ρ S) (σ y)]
      · left
        have hy_nsp : y ∉ W_sp := hNotWspOfLe y (fun h => lt_asymm hyb h.2)
        have hSnr : S ∉ R_sub := fun hSr => lt_asymm hyb ((hRsub_iff.mp hSr).mp hax)
        refine ⟨x, y, hxy, hS_xy, hx_nsp, hy_nsp, hSnr, ?_⟩
        have hA_eq : A = [a, x] := hSorted2 A a x hA_nd hA_pw hax hA_tf
        have hBp_eq : Bp = [y, b] := hSorted2 Bp y b hBp_nd hBp_pw hyb (hBp_tf.trans (Finset.pair_comm b y))
        rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
        change (((match A, Bp with
          | [], [_, _, _, _] => _
          | [a₀, a₁, a₂], [b] => _
          | [a], [b₀, b₁, b₂] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).filter _).map _) = _
        rw [hA_eq, hBp_eq]; dsimp only
        rw [hCut_ay, hCut_xy, hOrig_y, hCutIdx_ab, hCut_xb, hh₀_idx]; dsimp only
        rw [hPrismT0 (ψ y) (ρ S) (σ y) z (ψ x) h₀ _
          (hCutNeZ hua huy (Or.inr hy_nb) hCut_ay)
          (hCutNeZ hux huy (Or.inl hx_na) hCut_xy)
          (hOrigNeZ hOrig_y)
          (hCutNeZ hux hub (Or.inl hx_na) hCut_xb)
          (hOrigNeZ hh₀_idx)]
        rw [hPerm3_cba (ψ y) (ψ x) h₀]
      · right; right; left
        have hy_sp : y ∈ W_sp := hMemWspOfGt y hyW huy hby
        have hSnr : S ∉ R_sub := fun hSr => lt_asymm hxa ((hRsub_iff.mp hSr).mpr hby)
        refine ⟨y, x, hxy.symm, hS_xy.trans (Finset.pair_comm x y), hy_sp, hx_nsp, hSnr, Or.inl ?_⟩
        have hA_eq : A = [x, a] := hSorted2 A x a hA_nd hA_pw hxa (hA_tf.trans (Finset.pair_comm a x))
        have hBp_eq : Bp = [b, y] := hSorted2 Bp b y hBp_nd hBp_pw hby hBp_tf
        rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
        change (((match A, Bp with
          | [], [_, _, _, _] => _
          | [a₀, a₁, a₂], [b] => _
          | [a], [b₀, b₁, b₂] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).filter _).map _) = _
        rw [hA_eq, hBp_eq]; dsimp only
        rw [hCut_xb, hCutIdx_ab, hh₀_idx, hCut_xy, hCut_ay, hOrig_y]; dsimp only
        rw [hPrismB1 (ψ x) z h₀ (ρ S) (ψ y) (σ y) _
          (hCutNeZ hux hub (Or.inl hx_na) hCut_xb)
          (hOrigNeZ hh₀_idx)
          (hCutNeZ hux huy (Or.inl hx_na) hCut_xy)
          (hCutNeZ hua huy (Or.inr hy_nb) hCut_ay)
          (hOrigNeZ hOrig_y)]
        rw [hPerm3_bca (ψ x) h₀ (σ y), hPerm3_bac (ψ x) (σ y) (ψ y)]
      · right; left
        have hy_nsp : y ∉ W_sp := hNotWspOfLe y (fun h => lt_asymm hyb h.2)
        have hSr : S ∈ R_sub := hRsub_iff.mpr ⟨fun h => False.elim (lt_asymm hxa h),
          fun h => False.elim (lt_asymm hyb h)⟩
        refine ⟨x, y, hxy, hS_xy, hx_nsp, hy_nsp, hSr, ?_⟩
        have hA_eq : A = [x, a] := hSorted2 A x a hA_nd hA_pw hxa (hA_tf.trans (Finset.pair_comm a x))
        have hBp_eq : Bp = [y, b] := hSorted2 Bp y b hBp_nd hBp_pw hyb (hBp_tf.trans (Finset.pair_comm b y))
        rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
        change (((match A, Bp with
          | [], [_, _, _, _] => _
          | [a₀, a₁, a₂], [b] => _
          | [a], [b₀, b₁, b₂] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).filter _).map _) = _
        rw [hA_eq, hBp_eq]; dsimp only
        rw [hCut_xy, hCut_ay, hOrig_y, hCut_xb, hCutIdx_ab, hh₀_idx]; dsimp only
        rw [hPrismT1 (ρ S) (ψ y) (σ y) (ψ x) z h₀ _
          (hCutNeZ hux huy (Or.inl hx_na) hCut_xy)
          (hCutNeZ hua huy (Or.inr hy_nb) hCut_ay)
          (hOrigNeZ hOrig_y)
          (hCutNeZ hux hub (Or.inl hx_na) hCut_xb)
          (hOrigNeZ hh₀_idx)]
        rw [hPerm3_cba (ρ S) (ψ y) h₀, hPerm3_cab (ρ S) (ψ x) h₀]
    rcases lt_or_gt_of_ne (hNe p) with hup_lt | hup_gt <;>
      rcases lt_or_gt_of_ne (hNe q) with huq_lt | huq_gt
    · 
      left
      have hp_nsp : p ∉ W_sp := hNotWspOfLe p (fun h => by linarith [h.1])
      have hq_nsp : q ∉ W_sp := hNotWspOfLe q (fun h => by linarith [h.1])
      have hSnr : S ∉ R_sub := by
        intro hSr
        obtain ⟨x', hx', y', hy', _, huy', _⟩ :=
          @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hSr).2
        rw [hS_pq] at hy'; simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with rfl | rfl <;> linarith
      refine ⟨p, q, hpq, hS_pq, hp_nsp, hq_nsp, hSnr, ?_⟩
      have hBp_tf : Bp.toFinset = {b} := by
        ext v; rw [hMemBp]; simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩ <;> try linarith
          rfl
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hub⟩
      have hA_tf : A.toFinset = {a, p, q} := by
        ext v; rw [hMemA]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
          · exact Or.inl rfl
          · linarith
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hua⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hup_lt⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huq_lt⟩
      have hBp_eq : Bp = [b] := hSorted1 Bp b hBp_nd hBp_tf
      have hA_len : A.length = 3 := by
        rw [← List.toFinset_card_of_nodup hA_nd, hA_tf,
            Finset.card_insert_of_notMem (by simp [hp_na.symm, hq_na.symm]),
            Finset.card_pair hpq]
      rcases hA_list : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩⟩
      · simp [hA_list] at hA_len
      · simp [hA_list] at hA_len
      · simp [hA_list] at hA_len
      · have ha_set : ({a₀, a₁, a₂} : Finset (Fin M.n)) = {a, p, q} := by
          rw [← hA_tf, hA_list]; simp
        have hCut_a : kstCutIdx M u c (a, b) = some z := hCutIdx_ab
        have hCut_p : kstCutIdx M u c (p, b) = some (ψ p) := (hPsiLt p hpW hup_lt).1
        have hCut_q : kstCutIdx M u c (q, b) = some (ψ q) := (hPsiLt q hqW huq_lt).1
        have hGetE : ∀ u' ∈ ({a₀, a₁, a₂} : Finset (Fin M.n)),
            ∃ e' : Fin N_cut, kstCutIdx M u c (u', b) = some e' ∧
              (u' = a → e' = z) ∧ (u' = p → e' = ψ p) ∧ (u' = q → e' = ψ q) := by
          intro u' hu'
          rw [ha_set] at hu'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with hu' | hu' | hu'
          · rw [hu']
            exact ⟨z, hCut_a, fun _ => rfl, fun h => False.elim (hp_na.symm h), fun h => False.elim (hq_na.symm h)⟩
          · rw [hu']
            exact ⟨ψ p, hCut_p, fun h => False.elim (hp_na h), fun _ => rfl, fun h => False.elim (hpq h)⟩
          · rw [hu']
            exact ⟨ψ q, hCut_q, fun h => False.elim (hq_na h), fun h => False.elim (hpq h.symm), fun _ => rfl⟩
        obtain ⟨e₀, he₀, he₀a, he₀p, he₀q⟩ := hGetE a₀ (by simp)
        obtain ⟨e₁, he₁, he₁a, he₁p, he₁q⟩ := hGetE a₁ (by simp)
        obtain ⟨e₂, he₂, he₂a, he₂p, he₂q⟩ := hGetE a₂ (by simp)
        have htet_set : ({e₀, e₁, e₂, h₀} : Finset (Fin N_cut)) = {z, h₀, ψ p, ψ q} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
          have ha_in : a ∈ ({a₀, a₁, a₂} : Finset (Fin M.n)) := by rw [ha_set]; simp
          have hp_in : p ∈ ({a₀, a₁, a₂} : Finset (Fin M.n)) := by rw [ha_set]; simp
          have hq_in : q ∈ ({a₀, a₁, a₂} : Finset (Fin M.n)) := by rw [ha_set]; simp
          have h0_in : a₀ ∈ ({a, p, q} : Finset (Fin M.n)) := by rw [← ha_set]; simp
          have h1_in : a₁ ∈ ({a, p, q} : Finset (Fin M.n)) := by rw [← ha_set]; simp
          have h2_in : a₂ ∈ ({a, p, q} : Finset (Fin M.n)) := by rw [← ha_set]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hp_in hq_in h0_in h1_in h2_in
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · rcases h0_in with h | h | h
              · exact Or.inl (he₀a h)
              · exact Or.inr (Or.inr (Or.inl (he₀p h)))
              · exact Or.inr (Or.inr (Or.inr (he₀q h)))
            · rcases h1_in with h | h | h
              · exact Or.inl (he₁a h)
              · exact Or.inr (Or.inr (Or.inl (he₁p h)))
              · exact Or.inr (Or.inr (Or.inr (he₁q h)))
            · rcases h2_in with h | h | h
              · exact Or.inl (he₂a h)
              · exact Or.inr (Or.inr (Or.inl (he₂p h)))
              · exact Or.inr (Or.inr (Or.inr (he₂q h)))
            · exact Or.inr (Or.inl rfl)
          · rintro (rfl | rfl | rfl | rfl)
            · rcases ha_in with h | h | h
              · exact Or.inl (he₀a h.symm).symm
              · exact Or.inr (Or.inl (he₁a h.symm).symm)
              · exact Or.inr (Or.inr (Or.inl (he₂a h.symm).symm))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · rcases hp_in with h | h | h
              · exact Or.inl (he₀p h.symm).symm
              · exact Or.inr (Or.inl (he₁p h.symm).symm)
              · exact Or.inr (Or.inr (Or.inl (he₂p h.symm).symm))
            · rcases hq_in with h | h | h
              · exact Or.inl (he₀q h.symm).symm
              · exact Or.inr (Or.inl (he₁q h.symm).symm)
              · exact Or.inr (Or.inr (Or.inl (he₂q h.symm).symm))
        rw [hsec_eq]
        dsimp [emitLk]
        unfold kstEmitTets
        dsimp only
        change (((match A, Bp with
          | [], [_, _, _, _] => _
          | [a₀, a₁, a₂], [b] => _
          | [a], [b₀, b₁, b₂] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).filter _).map _) = _
        rw [hA_list, hBp_eq]
        dsimp only
        rw [he₀, he₁, he₂, hh₀_idx]
        dsimp only
        let p_flt : (Fin N_cut × Fin N_cut × Fin N_cut × Fin N_cut) → Bool :=
          fun τ => decide (z ∈ zhTetFinset τ)
        have hz_in : p_flt (kstOrientFix (e₀, e₁, e₂, h₀)
            (decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                     kstInvCount4 a₀.val a₁.val a₂.val b.val % 2))) = true := by
          dsimp [p_flt]
          rw [hOrientFinset]
          change decide (z ∈ ({e₀, e₁, e₂, h₀} : Finset (Fin N_cut))) = true
          rw [htet_set]; simp
        change (([_].filter p_flt).map _) = _
        rw [List.filter_cons_of_pos hz_in, List.filter_nil]
        simp only [List.map_cons, List.map_nil, hOrientFinset]
        change [({e₀, e₁, e₂, h₀} : Finset (Fin N_cut)) \ {z}] = _
        rw [htet_set, hSdiff4_1 (hOrigNeZ hh₀_idx)
          (hCutNeZ hup_lt hub (Or.inl hp_na) hCut_p)
          (hCutNeZ huq_lt hub (Or.inl hq_na) hCut_q)]
        rfl
      · simp [hA_list] at hA_len
    · 
      rcases h22 p q hpq hS_pq hpW hqW hup_lt huq_gt with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · 
      rcases h22 q p hpq.symm (hS_pq.trans (Finset.pair_comm p q)) hqW hpW huq_lt hup_gt with
        h0 | h1 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · 
      have hSnr : S ∉ R_sub := by
        intro hSr
        obtain ⟨x', hx', _, _, hux', _, _⟩ :=
          @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hSr).2
        rw [hS_pq] at hx'; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl <;> linarith
      have hA_tf : A.toFinset = {a} := by
        ext v; rw [hMemA]; simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩ <;> try linarith
          rfl
        · rintro rfl; exact ⟨Or.inl rfl, hua⟩
      have hA_eq : A = [a] := hSorted1 A a hA_nd hA_tf
      have hOrd01 : ∃ y₀ y₁ : Fin M.n,
          y₀ < y₁ ∧ S = {y₀, y₁} ∧ y₀ ∈ W_ab ∧ y₁ ∈ W_ab ∧ c < u y₀ ∧ c < u y₁ := by
        rcases lt_or_gt_of_ne hpq with hpq_lt | hqp_lt
        · exact ⟨p, q, hpq_lt, hS_pq, hpW, hqW, hup_gt, huq_gt⟩
        · exact ⟨q, p, hqp_lt, hS_pq.trans (Finset.pair_comm p q), hqW, hpW, huq_gt, hup_gt⟩
      obtain ⟨y₀, y₁, hy01_lt, hS_y01, hy₀W, hy₁W, huy₀, huy₁⟩ := hOrd01
      have hy01_ne : y₀ ≠ y₁ := ne_of_lt hy01_lt
      obtain ⟨_, hy₀_nb, _⟩ := hWabProps y₀ hy₀W
      obtain ⟨_, hy₁_nb, _⟩ := hWabProps y₁ hy₁W
      have hBp_tf : Bp.toFinset = {b, y₀, y₁} := by
        ext v; rw [hMemBp]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hpq_y : ({p, q} : Finset (Fin M.n)) = {y₀, y₁} := hS_pq.symm.trans hS_y01
        have hv_iff : (v = p ∨ v = q) ↔ (v = y₀ ∨ v = y₁) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hpq_y v
        rw [hv_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
          · linarith
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hub⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), huy₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huy₁⟩
      have hCut_y0 := (hPsiGt y₀ hy₀W huy₀).1
      have hCut_y1 := (hPsiGt y₁ hy₁W huy₁).1
      have hOrig_y0 := (hSigmaSpec y₀ huy₀).1
      have hOrig_y1 := (hSigmaSpec y₁ huy₁).1
      rcases lt_or_gt_of_ne hy₀_nb.symm with hby₀ | hy₀b
      · 
        right; right; right; right
        have hy₀_sp : y₀ ∈ W_sp := hMemWspOfGt y₀ hy₀W huy₀ hby₀
        have hy₁_sp : y₁ ∈ W_sp := hMemWspOfGt y₁ hy₁W huy₁ (lt_trans hby₀ hy01_lt)
        refine ⟨y₀, y₁, hy01_ne, hS_y01, hy₀_sp, hy₁_sp, hSnr, ?_⟩
        have hBp_eq : Bp = [b, y₀, y₁] := hSorted3 Bp b y₀ y₁ hBp_nd hBp_pw hby₀ hy01_lt hBp_tf
        rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
        change (((match A, Bp with
          | [], [_, _, _, _] => _
          | [a₀, a₁, a₂], [b] => _
          | [a], [b₀, b₁, b₂] => _
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).filter _).map _) = _
        rw [hA_eq, hBp_eq]; dsimp only
        rw [hCutIdx_ab, hCut_y0, hCut_y1, hh₀_idx, hOrig_y0, hOrig_y1]; dsimp only
        rw [hPrismB0 z (ψ y₀) (ψ y₁) h₀ (σ y₀) (σ y₁) _
          (hCutNeZ hua huy₀ (Or.inr hy₀_nb) hCut_y0)
          (hCutNeZ hua huy₁ (Or.inr hy₁_nb) hCut_y1)
          (hOrigNeZ hh₀_idx)
          (hOrigNeZ hOrig_y0)
          (hOrigNeZ hOrig_y1)]
        rw [hPerm3_acb (ψ y₀) (σ y₁) (σ y₀)]; rfl
      · rcases lt_or_gt_of_ne hy₁_nb.symm with hby₁ | hy₁b
        · 
          right; right; left
          have hy₀_nsp : y₀ ∉ W_sp := hNotWspOfLe y₀ (fun h => lt_asymm hy₀b h.2)
          have hy₁_sp : y₁ ∈ W_sp := hMemWspOfGt y₁ hy₁W huy₁ hby₁
          refine ⟨y₁, y₀, hy01_ne.symm, hS_y01.trans (Finset.pair_comm y₀ y₁), hy₁_sp, hy₀_nsp, hSnr, Or.inr ?_⟩
          have hBp_eq : Bp = [y₀, b, y₁] :=
            hSorted3 Bp y₀ b y₁ hBp_nd hBp_pw hy₀b hby₁ (hBp_tf.trans (hPerm3_bac b y₀ y₁))
          rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
          change (((match A, Bp with
            | [], [_, _, _, _] => _
            | [a₀, a₁, a₂], [b] => _
            | [a], [b₀, b₁, b₂] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).filter _).map _) = _
          rw [hA_eq, hBp_eq]; dsimp only
          rw [hCut_y0, hCutIdx_ab, hCut_y1, hOrig_y0, hh₀_idx, hOrig_y1]; dsimp only
          rw [hPrismB1 (ψ y₀) z (ψ y₁) (σ y₀) h₀ (σ y₁) _
            (hCutNeZ hua huy₀ (Or.inr hy₀_nb) hCut_y0)
            (hCutNeZ hua huy₁ (Or.inr hy₁_nb) hCut_y1)
            (hOrigNeZ hOrig_y0)
            (hOrigNeZ hh₀_idx)
            (hOrigNeZ hOrig_y1)]
          rw [hPerm3_cab (ψ y₀) (ψ y₁) (σ y₁), hPerm3_cba (ψ y₀) (σ y₁) h₀]; rfl
        · 
          left
          have hy₀_nsp : y₀ ∉ W_sp := hNotWspOfLe y₀ (fun h => lt_asymm hy₀b h.2)
          have hy₁_nsp : y₁ ∉ W_sp := hNotWspOfLe y₁ (fun h => lt_asymm hy₁b h.2)
          refine ⟨y₀, y₁, hy01_ne, hS_y01, hy₀_nsp, hy₁_nsp, hSnr, ?_⟩
          have hBp_eq : Bp = [y₀, y₁, b] :=
            hSorted3 Bp y₀ y₁ b hBp_nd hBp_pw hy01_lt hy₁b (hBp_tf.trans (hPerm3_bca b y₀ y₁))
          rw [hsec_eq]; dsimp [emitLk]; unfold kstEmitTets; dsimp only
          change (((match A, Bp with
            | [], [_, _, _, _] => _
            | [a₀, a₁, a₂], [b] => _
            | [a], [b₀, b₁, b₂] => _
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).filter _).map _) = _
          rw [hA_eq, hBp_eq]; dsimp only
          rw [hCut_y0, hCut_y1, hCutIdx_ab, hOrig_y0, hOrig_y1, hh₀_idx]; dsimp only
          rw [hPrismB2 (ψ y₀) (ψ y₁) z (σ y₀) (σ y₁) h₀ _
            (hCutNeZ hua huy₀ (Or.inr hy₀_nb) hCut_y0)
            (hCutNeZ hua huy₁ (Or.inr hy₁_nb) hCut_y1)
            (hOrigNeZ hOrig_y0)
            (hOrigNeZ hOrig_y1)
            (hOrigNeZ hh₀_idx)]
          rw [hPerm3_cab (ψ y₀) (ψ y₁) h₀]; rfl
  intro M u c hFC1 hNe hIso
  dsimp only
  intro z hz_cut
  obtain ⟨W_ab, lkEdges_ab, W_sp, R_sub, h₀, σ, ψ, ρ, sectorTris,
    hNodup, hEdges, hConnW, hReg2, hWsp_sub, hRsub_mem,
    hne_σh, hne_ψh, hne_ρh, hinj_σ, hinj_ψ, hinj_ρ, hne_σψ, hne_σρ, hne_ψρ,
    hLkTrisEq, hArms⟩ := hWheelDecomp M u c hFC1 hNe hIso z hz_cut
  rw [hLkTrisEq]
  exact hWheelProps M.n (kstCutMan M u c).n W_ab lkEdges_ab W_sp R_sub h₀ σ ψ ρ sectorTris
    hNodup hEdges hConnW hReg2 hWsp_sub hRsub_mem
    hne_σh hne_ψh hne_ρh hinj_σ hinj_ψ hinj_ρ hne_σψ hne_σρ hne_ψρ hArms


theorem pecs_kst_cut_vert_links_fc1 : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsFC1CombMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      (M_cut.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ M_cut.tets, (zhTetFinset t').card = 4) →
      (∀ z : Fin M_cut.n, ∃ t' ∈ M_cut.tets, z ∈ zhTetFinset t') →
      (∀ f : Finset (Fin M_cut.n), f.card = 3 → (∃ t' ∈ M_cut.tets, f ⊆ zhTetFinset t') →
        (M_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (M_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) →
      (∀ t' ∈ M_cut.tets, ∃ t ∈ M.tets,
        π_cut '' zhSimplexCarrier M_cut.n (zhTetFinset t') ⊆
          zhSimplexCarrier M.n (zhTetFinset t)) →
      π_cut '' M_cut.bdryCarrier =
        {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} →
      (∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        ∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) →
      ∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        let lkTris := (M_cut.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {z})
        ((∀ f : Finset (Fin M_cut.n), M_cut.isBdryFace f → z ∉ f) →
          IsClosedCombSurf2 M_cut.n lkTris ∧
          IsSimpleGraphConn (surf2Verts M_cut.n lkTris) lkTris ∧
          ((surf2Verts M_cut.n lkTris).card : ℤ) - ((surf2Edges M_cut.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) →
          IsCombDisk2 M_cut.n lkTris ∧
          (∀ e : Finset (Fin M_cut.n),
            e ∈ surf2BdryEdges M_cut.n lkTris ↔ (e.card = 2 ∧ z ∉ e ∧ M_cut.isBdryFace (insert z e))) ∧
          M_cut.closedStar z ∩ M_cut.bdryCarrier =
            {w : Fin M_cut.n → ℝ | ∃ f : Finset (Fin M_cut.n),
              M_cut.isBdryFace f ∧ z ∈ f ∧ w ∈ zhSimplexCarrier M_cut.n f}) :=
by
  have hCombDiskCrit : ∀ (K : ZHCombMan3) (z : Fin K.n),
      (K.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ K.tets, (zhTetFinset t').card = 4) →
      (∀ y : Fin K.n, ∃ t' ∈ K.tets, y ∈ zhTetFinset t') →
      (∀ f : Finset (Fin K.n), f.card = 3 → (∃ t' ∈ K.tets, f ⊆ zhTetFinset t') →
        (K.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (K.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) →
      let lkTris := (K.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {z})
      (∀ e : Finset (Fin K.n),
        e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ z ∉ e ∧ K.isBdryFace (insert z e))) ∧
      ((∀ v ∈ surf2Verts K.n lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
          IsSimpleGraphConn lkVerts lkEdges) →
       IsSimpleGraphConn (surf2Verts K.n lkTris) lkTris →
       (surf2BdryEdges K.n lkTris).Nonempty →
       (∀ u₁ : Fin K.n, (∃ e ∈ surf2BdryEdges K.n lkTris, u₁ ∈ e) →
         ∀ u₂ : Fin K.n, (∃ e ∈ surf2BdryEdges K.n lkTris, u₂ ∈ e) →
           Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges K.n lkTris, x ∈ e ∧ y ∈ e) u₁ u₂) →
       ((surf2Verts K.n lkTris).card : ℤ) - ((surf2Edges K.n lkTris).card : ℤ) +
         (lkTris.length : ℤ) = 1 →
       IsCombDisk2 K.n lkTris) := by
    intro K z hNodup hCard4 hNoOrph hMult
    dsimp only
    set lkTris := (K.tets.filter (fun t' => decide (z ∈ zhTetFinset t'))).map
      (fun t' => zhTetFinset t' \ {z}) with hlkTris_def
    have hMemLk : ∀ f : Finset (Fin K.n),
        f ∈ lkTris ↔ ∃ t' ∈ K.tets, z ∈ zhTetFinset t' ∧ f = zhTetFinset t' \ {z} := by
      intro f
      simp only [hlkTris_def, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨t', ⟨ht', hz⟩, rfl⟩
        exact ⟨t', ht', hz, rfl⟩
      · rintro ⟨t', ht', hz, rfl⟩
        exact ⟨t', ⟨ht', hz⟩, rfl⟩
    have hLkNe : lkTris ≠ [] := by
      obtain ⟨t'₀, ht'₀, hz₀⟩ := hNoOrph z
      exact List.ne_nil_of_mem ((hMemLk (zhTetFinset t'₀ \ {z})).mpr ⟨t'₀, ht'₀, hz₀, rfl⟩)
    have hLkProps : ∀ f ∈ lkTris, f.card = 3 ∧ z ∉ f := by
      intro f hf
      obtain ⟨t', ht', hz_t', rfl⟩ := (hMemLk f).mp hf
      refine ⟨?_, ?_⟩
      · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hz_t', hCard4 t' ht']
      · simp
    have hLkNodup : lkTris.Nodup := by
      have hMapEq : lkTris.map (insert z) =
          (K.tets.map zhTetFinset).filter (fun S => decide (z ∈ S)) := by
        rw [hlkTris_def, List.map_map, List.filter_map]
        apply List.map_congr_left
        intro t' ht'
        simp only [List.mem_filter, decide_eq_true_eq] at ht'
        simp only [Function.comp_apply, Finset.sdiff_singleton_eq_erase, Finset.insert_erase ht'.2]
      have hNodupMap : (lkTris.map (insert z)).Nodup := by
        rw [hMapEq]
        exact hNodup.filter _
      exact List.Nodup.of_map (insert z) hNodupMap
    have hFilterTransfer : ∀ (e : Finset (Fin K.n)), z ∉ e →
        (lkTris.filter (fun f => decide (e ⊆ f))).length =
          (K.tets.filter (fun t' => decide (insert z e ⊆ zhTetFinset t'))).length := by
      intro e hz_e
      rw [hlkTris_def, List.filter_map, List.length_map, List.filter_filter]
      apply congrArg List.length
      apply congrArg (fun p => List.filter p K.tets)
      funext t'
      simp only [Function.comp_apply]
      have hiff : (e ⊆ zhTetFinset t' \ {z} ∧ z ∈ zhTetFinset t') ↔
          insert z e ⊆ zhTetFinset t' := by
        constructor
        · rintro ⟨he_sub, hz_t'⟩
          exact Finset.insert_subset_iff.mpr ⟨hz_t', he_sub.trans Finset.sdiff_subset⟩
        · intro hins
          rw [Finset.insert_subset_iff] at hins
          refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hins.2 hx, ?_⟩, hins.1⟩
          simp only [Finset.mem_singleton]
          rintro rfl
          exact hz_e hx
      by_cases hR : insert z e ⊆ zhTetFinset t'
      · have hL := hiff.mpr hR
        simp [hR, hL.1, hL.2]
      · by_cases hA : e ⊆ zhTetFinset t' \ {z}
        · have hB : z ∉ zhTetFinset t' := fun hB => hR (hiff.mp ⟨hA, hB⟩)
          simp [hR, hA, hB]
        · simp [hR, hA]
    have hEdgeMult : ∀ e ∈ surf2Edges K.n lkTris,
        (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (lkTris.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨he_card, f, hf_lk, he_sub_f⟩
      have hz_e : z ∉ e := fun hz => (hLkProps f hf_lk).2 (he_sub_f hz)
      obtain ⟨t', ht', hz_t', rfl⟩ := (hMemLk f).mp hf_lk
      have hcard3 : (insert z e).card = 3 := by
        rw [Finset.card_insert_of_notMem hz_e, he_card]
      have hex : ∃ t₀ ∈ K.tets, insert z e ⊆ zhTetFinset t₀ :=
        ⟨t', ht', Finset.insert_subset_iff.mpr ⟨hz_t', he_sub_f.trans Finset.sdiff_subset⟩⟩
      rw [hFilterTransfer e hz_e]
      exact hMult (insert z e) hcard3 hex
    have hBdryIff : ∀ e : Finset (Fin K.n),
        e ∈ surf2BdryEdges K.n lkTris ↔ (e.card = 2 ∧ z ∉ e ∧ K.isBdryFace (insert z e)) := by
      intro e
      constructor
      · intro he_bdry
        simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_bdry
        rcases he_bdry with ⟨⟨he_card, f, hf_lk, he_sub_f⟩, hlen1⟩
        have hz_e : z ∉ e := fun hz => (hLkProps f hf_lk).2 (he_sub_f hz)
        refine ⟨he_card, hz_e, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hz_e, he_card]
        · rw [← hFilterTransfer e hz_e]
          exact hlen1
      · rintro ⟨he_card, hz_e, _, hlen1⟩
        have hne : K.tets.filter (fun t' => decide (insert z e ⊆ zhTetFinset t')) ≠ [] := by
          intro hnil
          rw [hnil] at hlen1
          contradiction
        obtain ⟨t'₀, ht'₀_mem⟩ := List.exists_mem_of_ne_nil _ hne
        simp only [List.mem_filter, decide_eq_true_eq] at ht'₀_mem
        rcases ht'₀_mem with ⟨ht'₀, hins⟩
        rw [Finset.insert_subset_iff] at hins
        have hf₀_lk : zhTetFinset t'₀ \ {z} ∈ lkTris :=
          (hMemLk _).mpr ⟨t'₀, ht'₀, hins.1, rfl⟩
        have he_sub : e ⊆ zhTetFinset t'₀ \ {z} := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨hins.2 hx, ?_⟩
          simp only [Finset.mem_singleton]
          rintro rfl
          exact hz_e hx
        simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨he_card, zhTetFinset t'₀ \ {z}, hf₀_lk, he_sub⟩, ?_⟩
        rw [hFilterTransfer e hz_e]
        exact hlen1
    refine ⟨hBdryIff, ?_⟩
    intro hVConn hConn2D hBdryNe hBdryConn hEuler
    refine ⟨hLkNe, hLkNodup, fun f hf => (hLkProps f hf).1, hEdgeMult, ?_,
      hConn2D, hBdryNe, hBdryConn, hEuler⟩
    intro v hv
    have hConn1 := hVConn v hv
    dsimp only at hConn1 ⊢
    set lkEdges := (lkTris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) with hlkEdges_def
    set lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s) with hlkVerts_def
    have hMemLkE : ∀ s : Finset (Fin K.n),
        s ∈ lkEdges ↔ ∃ f ∈ lkTris, v ∈ f ∧ s = f \ {v} := by
      intro s
      simp only [hlkEdges_def, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨f, ⟨hf, hv_f⟩, rfl⟩
        exact ⟨f, hf, hv_f, rfl⟩
      · rintro ⟨f, hf, hv_f, rfl⟩
        exact ⟨f, ⟨hf, hv_f⟩, rfl⟩
    have hLkEdgesNodup : lkEdges.Nodup := by
      have hMapEq : lkEdges.map (insert v) = lkTris.filter (fun f => decide (v ∈ f)) := by
        rw [hlkEdges_def, List.map_map]
        conv_rhs => rw [← List.map_id (lkTris.filter (fun f => decide (v ∈ f)))]
        apply List.map_congr_left
        intro f hf
        simp only [List.mem_filter, decide_eq_true_eq] at hf
        simp only [Function.comp_apply, id_eq, Finset.sdiff_singleton_eq_erase,
          Finset.insert_erase hf.2]
      have hNodupMap : (lkEdges.map (insert v)).Nodup := by
        rw [hMapEq]
        exact hLkNodup.filter _
      exact List.Nodup.of_map (insert v) hNodupMap
    have hLkEProps : ∀ s ∈ lkEdges, s.card = 2 ∧ v ∉ s ∧ s ⊆ lkVerts := by
      intro s hs
      obtain ⟨f, hf_lk, hv_f, rfl⟩ := (hMemLkE s).mp hs
      refine ⟨?_, by simp, ?_⟩
      · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_f, (hLkProps f hf_lk).1]
      · intro q hq
        simp only [hlkVerts_def, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f \ {v}, hs, hq⟩
    have hDegEq : ∀ u : Fin K.n, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (lkTris.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).length := by
      intro u hu_ne
      rw [hlkEdges_def, List.filter_map, List.length_map, List.filter_filter]
      apply congrArg List.length
      apply congrArg (fun p => List.filter p lkTris)
      funext f
      simp only [Function.comp_apply]
      have hiff : (u ∈ f \ {v} ∧ v ∈ f) ↔ ({v, u} : Finset (Fin K.n)) ⊆ f := by
        constructor
        · rintro ⟨hu_sdiff, hv_f⟩
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hv_f, (Finset.mem_sdiff.mp hu_sdiff).1⟩
        · intro hsub
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
          refine ⟨Finset.mem_sdiff.mpr ⟨hsub.2, ?_⟩, hsub.1⟩
          simp only [Finset.mem_singleton]
          exact hu_ne
      by_cases hR : ({v, u} : Finset (Fin K.n)) ⊆ f
      · have hL := hiff.mpr hR
        simp [hR, hL.1, hL.2]
      · by_cases hA : u ∈ f \ {v}
        · have hB : v ∉ f := fun hB => hR (hiff.mp ⟨hA, hB⟩)
          simp [hR, hA, hB]
        · simp [hR, hA]
    have hVertDeg : ∀ u ∈ lkVerts,
        ((lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
         (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ↔
         ({v, u} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n lkTris) := by
      intro u hu
      simp only [hlkVerts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨s₀, hs₀, hu_s₀⟩
      have hu_ne : u ≠ v := fun heq => (hLkEProps s₀ hs₀).2.1 (heq ▸ hu_s₀)
      obtain ⟨f₀, hf₀_lk, hv_f₀, rfl⟩ := (hMemLkE s₀).mp hs₀
      have hvu_edge : ({v, u} : Finset (Fin K.n)) ∈ surf2Edges K.n lkTris := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.card_pair hu_ne.symm, f₀, hf₀_lk, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hv_f₀, (Finset.mem_sdiff.mp hu_s₀).1⟩
      refine ⟨?_, ?_⟩
      · rw [hDegEq u hu_ne]
        exact hEdgeMult {v, u} hvu_edge
      · rw [hDegEq u hu_ne]
        simp only [surf2BdryEdges, Finset.mem_filter]
        exact ⟨fun h1 => ⟨hvu_edge, h1⟩, fun h => h.2⟩
    refine ⟨hConn1, ?_, ?_⟩
    · rintro ⟨e₀, he₀_bdry, hv_e₀⟩
      refine ⟨?_, fun u hu => (hVertDeg u hu).1⟩
      set deg : Fin K.n → ℕ := fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length
      set D₁ := lkVerts.filter (fun u => deg u = 1)
      set D₂ := lkVerts.filter (fun u => ¬ deg u = 1)
      have hD₁_pos : 1 ≤ D₁.card := by
        have he₀_edge : e₀ ∈ surf2Edges K.n lkTris := (Finset.mem_filter.mp he₀_bdry).1
        have he₀_len1 : (lkTris.filter (fun f => decide (e₀ ⊆ f))).length = 1 :=
          (Finset.mem_filter.mp he₀_bdry).2
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀_edge
        rcases he₀_edge with ⟨he₀_card, f₀, hf₀_lk, he₀_f₀⟩
        have herase_card : (e₀.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hv_e₀, he₀_card]
        obtain ⟨q₀, hq₀_er⟩ := Finset.card_pos.mp (by omega : 0 < (e₀.erase v).card)
        have hq₀_ne : q₀ ≠ v := (Finset.mem_erase.mp hq₀_er).1
        have hq₀_e₀ : q₀ ∈ e₀ := (Finset.mem_erase.mp hq₀_er).2
        have hpair_eq : ({v, q₀} : Finset (Fin K.n)) = e₀ := by
          apply Finset.eq_of_subset_of_card_le
          · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hv_e₀, hq₀_e₀⟩
          · rw [he₀_card, Finset.card_pair hq₀_ne.symm]
        have hq₀_V : q₀ ∈ lkVerts := by
          simp only [hlkVerts_def, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨f₀ \ {v}, (hMemLkE _).mpr ⟨f₀, hf₀_lk, he₀_f₀ hv_e₀, rfl⟩, ?_⟩
          refine Finset.mem_sdiff.mpr ⟨he₀_f₀ hq₀_e₀, ?_⟩
          simp only [Finset.mem_singleton]
          exact hq₀_ne
        have hq₀_D₁ : q₀ ∈ D₁ := by
          simp only [D₁, Finset.mem_filter]
          refine ⟨hq₀_V, ?_⟩
          dsimp only [deg]
          rw [hDegEq q₀ hq₀_ne, hpair_eq]
          exact he₀_len1
        exact Finset.one_le_card.mpr ⟨q₀, hq₀_D₁⟩
      have hPartCard : D₁.card + D₂.card = lkVerts.card := by
        have h := Finset.sum_filter_add_sum_filter_not lkVerts (fun u => deg u = 1) (fun _ => 1)
        simpa only [D₁, D₂, Finset.sum_const, smul_eq_mul, Nat.mul_one] using h
      have hHandshake : D₁.card + 2 * D₂.card = 2 * lkEdges.length := by
        let E_set := lkEdges.toFinset
        have hDegCard : ∀ u : Fin K.n, deg u = (E_set.filter (fun s => u ∈ s)).card := by
          intro u
          dsimp only [deg]
          rw [← List.toFinset_card_of_nodup (hLkEdgesNodup.filter _)]
          congr 1
          ext s
          simp [E_set]
        have hSumLHS : ∑ u ∈ lkVerts, deg u = D₁.card + 2 * D₂.card := by
          rw [← Finset.sum_filter_add_sum_filter_not lkVerts (fun u => deg u = 1) deg]
          have hS1 : ∑ u ∈ D₁, deg u = D₁.card := by
            trans (∑ _u ∈ D₁, 1)
            · apply Finset.sum_congr rfl
              intro u hu
              exact (Finset.mem_filter.mp hu).2
            · simp
          have hS2 : ∑ u ∈ D₂, deg u = 2 * D₂.card := by
            trans (∑ _u ∈ D₂, 2)
            · apply Finset.sum_congr rfl
              intro u hu
              have hu_V := (Finset.mem_filter.mp hu).1
              have hu_ne1 := (Finset.mem_filter.mp hu).2
              rcases (hVertDeg u hu_V).1 with h1 | h2
              · exact False.elim (hu_ne1 h1)
              · exact h2
            · simp [Nat.mul_comm]
          rw [hS1, hS2]
        have hSumRHS : ∑ u ∈ lkVerts, deg u = 2 * lkEdges.length := by
          calc ∑ u ∈ lkVerts, deg u
              = ∑ u ∈ lkVerts, (E_set.filter (fun s => u ∈ s)).card := by
                  apply Finset.sum_congr rfl; intro u _; exact hDegCard u
            _ = ∑ u ∈ lkVerts, ∑ s ∈ E_set, (if u ∈ s then 1 else 0) := by
                  apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
            _ = ∑ s ∈ E_set, ∑ u ∈ lkVerts, (if u ∈ s then 1 else 0) := Finset.sum_comm
            _ = ∑ s ∈ E_set, (lkVerts.filter (fun u => u ∈ s)).card := by
                  apply Finset.sum_congr rfl; intro s _; rw [← Finset.card_filter]
            _ = ∑ _s ∈ E_set, 2 := by
                  apply Finset.sum_congr rfl
                  intro s hs
                  have hs_lk : s ∈ lkEdges := List.mem_toFinset.mp hs
                  have hs_props := hLkEProps s hs_lk
                  have hfilt : lkVerts.filter (fun u => u ∈ s) = s := by
                    ext u
                    simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun hu => ⟨hs_props.2.2 hu, hu⟩⟩
                  rw [hfilt, hs_props.1]
            _ = 2 * lkEdges.length := by
                  simp only [Finset.sum_const, smul_eq_mul, E_set,
                    List.toFinset_card_of_nodup hLkEdgesNodup, Nat.mul_comm]
        omega
      have hCross : ∀ {a b : Fin K.n},
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
          ∀ (S : Finset (Fin K.n)), a ∈ S → b ∉ S →
            ∃ s ∈ lkEdges, ∃ x ∈ s, ∃ y ∈ s, x ∈ S ∧ y ∉ S := by
        intro a b hwalk
        induction hwalk with
        | refl =>
            intro S ha hb
            exact False.elim (hb ha)
        | @tail mid dst _hprev hstep ih =>
            intro S ha hdst
            by_cases hmid : mid ∈ S
            · rcases hstep with ⟨s, hs, hmid_s, hdst_s⟩
              exact ⟨s, hs, mid, hmid_s, dst, hdst_s, hmid, hdst⟩
            · exact ih S ha hmid
      let E_set := lkEdges.toFinset
      have hFrontier : ∀ (k : ℕ) (S : Finset (Fin K.n)),
          S ⊆ lkVerts → S.Nonempty → (lkVerts \ S).card = k →
          k ≤ (E_set.filter (fun s => ¬ s ⊆ S)).card := by
        intro k
        induction k with
        | zero =>
            intro S _ _ _
            exact Nat.zero_le _
        | succ m ih =>
            intro S hS_sub hS_ne hcard
            obtain ⟨x₀, hx₀_S⟩ := hS_ne
            obtain ⟨y₀, hy₀_diff⟩ := Finset.card_pos.mp (by omega : 0 < (lkVerts \ S).card)
            have hy₀_V : y₀ ∈ lkVerts := (Finset.mem_sdiff.mp hy₀_diff).1
            have hy₀_notS : y₀ ∉ S := (Finset.mem_sdiff.mp hy₀_diff).2
            obtain ⟨s_star, hs_star, a_star, ha_s, b_star, hb_s, ha_S, hb_notS⟩ :=
              hCross (hConn1.2 x₀ (hS_sub hx₀_S) y₀ hy₀_V) S hx₀_S hy₀_notS
            have hb_V : b_star ∈ lkVerts := (hLkEProps s_star hs_star).2.2 hb_s
            let S' := insert b_star S
            have hS'_sub : S' ⊆ lkVerts := Finset.insert_subset_iff.mpr ⟨hb_V, hS_sub⟩
            have hS'_ne : S'.Nonempty := ⟨b_star, Finset.mem_insert_self _ _⟩
            have hDiffEq : lkVerts \ S' = (lkVerts \ S).erase b_star := by
              ext u
              simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              constructor
              · rintro ⟨hu_V, hu_ne_b, hu_notS⟩
                exact ⟨hu_ne_b, hu_V, hu_notS⟩
              · rintro ⟨hu_ne_b, hu_V, hu_notS⟩
                exact ⟨hu_V, hu_ne_b, hu_notS⟩
            have hb_diff : b_star ∈ lkVerts \ S := Finset.mem_sdiff.mpr ⟨hb_V, hb_notS⟩
            have hm_card : (lkVerts \ S').card = m := by
              rw [hDiffEq, Finset.card_erase_of_mem hb_diff, hcard]
              rfl
            have hIH := ih S' hS'_sub hS'_ne hm_card
            have hab_ne : a_star ≠ b_star := by
              rintro rfl
              exact hb_notS ha_S
            have hs_eq : s_star = {a_star, b_star} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                exact ⟨ha_s, hb_s⟩
              · rw [(hLkEProps s_star hs_star).1, Finset.card_pair hab_ne]
            have hs_sub_S' : s_star ⊆ S' := by
              rw [hs_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨Finset.mem_insert_of_mem ha_S, Finset.mem_insert_self _ _⟩
            have hs_not_F' : s_star ∉ E_set.filter (fun s => ¬ s ⊆ S') := by
              simp only [Finset.mem_filter, not_and, Classical.not_not]
              intro _
              exact hs_sub_S'
            have hins_sub : insert s_star (E_set.filter (fun s => ¬ s ⊆ S')) ⊆
                E_set.filter (fun s => ¬ s ⊆ S) := by
              rw [Finset.insert_subset_iff]
              refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_star, fun hsub => hb_notS (hsub hb_s)⟩, ?_⟩
              intro s hs_F'
              simp only [Finset.mem_filter] at hs_F' ⊢
              exact ⟨hs_F'.1, fun hsub => hs_F'.2 (hsub.trans (Finset.subset_insert _ _))⟩
            have hcard_ins := Finset.card_le_card hins_sub
            rw [Finset.card_insert_of_notMem hs_not_F'] at hcard_ins
            omega
      have hV_le : lkVerts.card ≤ lkEdges.length + 1 := by
        obtain ⟨q₀, hq₀_V⟩ := hConn1.1
        have hsub0 : ({q₀} : Finset (Fin K.n)) ⊆ lkVerts := Finset.singleton_subset_iff.mpr hq₀_V
        have hne0 : ({q₀} : Finset (Fin K.n)).Nonempty := Finset.singleton_nonempty q₀
        have hcard0 : (lkVerts \ {q₀}).card = lkVerts.card - 1 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hq₀_V]
        have hF0 := hFrontier (lkVerts.card - 1) {q₀} hsub0 hne0 hcard0
        have hE_le : (E_set.filter (fun s => ¬ s ⊆ {q₀})).card ≤ lkEdges.length := by
          calc (E_set.filter (fun s => ¬ s ⊆ {q₀})).card
              ≤ E_set.card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = lkEdges.length := List.toFinset_card_of_nodup hLkEdgesNodup
        have hpos : 1 ≤ lkVerts.card := Finset.one_le_card.mpr ⟨q₀, hq₀_V⟩
        omega
      omega
    · intro hNoBdry u hu
      rcases (hVertDeg u hu).1 with h1 | h2
      · have hbdry := (hVertDeg u hu).2.mp h1
        exact False.elim (hNoBdry ⟨{v, u}, hbdry, Finset.mem_insert_self v {u}⟩)
      · exact h2
  intro M u c hFC1 hNe hIso
  dsimp only
  intro hNodup_cut hCard4_cut hNoOrph_cut hMult_cut _hRef_cut hBdry_cut hCutIsBdry z hz_cut
  have ⟨_, hNodup_M, hCard4_M, _, _, _, _⟩ := hFC1
  obtain ⟨f₀, hf₀_bdry, hz_f₀⟩ := hCutIsBdry z hz_cut
  refine ⟨?_, ?_⟩
  · intro hNoBdry
    exact False.elim (hNoBdry f₀ hf₀_bdry hz_f₀)
  · intro _
    obtain ⟨hBdryEdgesIff, hDiskCrit⟩ :=
      hCombDiskCrit (kstCutMan M u c) z hNodup_cut hCard4_cut hNoOrph_cut hMult_cut
    obtain ⟨hVConn, hConn2D, hBdryNe, hBdryConn⟩ :=
      pecs_kst_cut_vert_link_conn_and_rim M u c hFC1 hNe hIso z hz_cut
    have hEuler :=
      pecs_kst_cut_vert_link_wheel_euler M u c hFC1 hNe hIso z hz_cut
    have hStarBdry :=
      pecs_kst_cut_vert_closed_star_bdry M u c hNodup_M hCard4_M hNe hIso hBdry_cut z hz_cut
    exact ⟨hDiskCrit hVConn hConn2D hBdryNe hBdryConn hEuler, hBdryEdgesIff, hStarBdry⟩

