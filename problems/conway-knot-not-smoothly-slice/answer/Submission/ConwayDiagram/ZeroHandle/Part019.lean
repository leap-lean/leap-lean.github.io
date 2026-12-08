import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_sd_tiefree_carrier_and_linear_maps : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₀ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      let K₁ := zhSdLoopMan K₀
      let ι_sd := zhSdInclusion K₀
      let Ψ_sd := zhSdPsi K₀
      Continuous Ψ_sd ∧
      Set.MapsTo ι_sd K₁.carrier K₀.carrier ∧
      Set.MapsTo Ψ_sd K₀.carrier K₁.carrier ∧
      (∀ w ∈ K₁.carrier, Ψ_sd (ι_sd w) = w) ∧
      (∀ z ∈ K₀.carrier, ι_sd (Ψ_sd z) = z) ∧
      (∀ w : Fin K₁.n → ℝ, K₀.baseMap (ι_sd w) = K₁.baseMap w) ∧
      (∀ u : Fin K₁.n, ∀ w : Fin K₁.n → ℝ,
        K₀.starGeom (zhSdAnchor K₀ u) (ι_sd w) = K₁.starGeom u w) ∧
      (∀ q ∈ K₁.tets, ∃ t ∈ K₀.tets,
        ι_sd '' (simplexCarrier K₁.n (tetFinset q)) ⊆ simplexCarrier K₀.n (tetFinset t)) ∧
      (∀ u : Fin K₁.n, Set.MapsTo ι_sd (K₁.closedStar u) (K₀.closedStar (zhSdAnchor K₀ u))) :=
by
  
  have hSwap34 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, d, c} : Finset α) = {a, b, c, d} := by
    intro α _ a b c d
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hSwap23 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, c, b, d} : Finset α) = {a, b, c, d} := by
    intro α _ a b c d
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hSwap12 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({b, a, c, d} : Finset α) = {a, b, c, d} := by
    intro α _ a b c d
    ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hMem24 : ∀ {α : Type} (q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ q₁₀ q₁₁ q₁₂
      q₁₃ q₁₄ q₁₅ q₁₆ q₁₇ q₁₈ q₁₉ q₂₀ q₂₁ q₂₂ q₂₃ q₂₄ : α) (P : α → Prop),
      (∀ q ∈ [q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q₁₀, q₁₁, q₁₂,
              q₁₃, q₁₄, q₁₅, q₁₆, q₁₇, q₁₈, q₁₉, q₂₀, q₂₁, q₂₂, q₂₃, q₂₄], P q) →
      P q₁ ∧ P q₂ ∧ P q₃ ∧ P q₄ ∧ P q₅ ∧ P q₆ ∧
      P q₇ ∧ P q₈ ∧ P q₉ ∧ P q₁₀ ∧ P q₁₁ ∧ P q₁₂ ∧
      P q₁₃ ∧ P q₁₄ ∧ P q₁₅ ∧ P q₁₆ ∧ P q₁₇ ∧ P q₁₈ ∧
      P q₁₉ ∧ P q₂₀ ∧ P q₂₁ ∧ P q₂₂ ∧ P q₂₃ ∧ P q₂₄ := by
    intro α q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ q₉ q₁₀ q₁₁ q₁₂
      q₁₃ q₁₄ q₁₅ q₁₆ q₁₇ q₁₈ q₁₉ q₂₀ q₂₁ q₂₂ q₂₃ q₂₄ P hAll
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hAll
    exact hAll

  intro N_base M_carr M_bdry K₀ hValid₀
  let D₀ : CombMan3 := zhToDummyCombMan K₀
  let K₁ : ZHLoopMan3 N_base := zhSdLoopMan K₀
  let ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := zhSdInclusion K₀
  let Ψ_sd : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ) := zhSdPsi K₀
  have hCard4₀ : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := hValid₀.2.2.1
  have hSimpNe : ∀ u : Fin K₁.n, (sdSimplexDef D₀ u).Nonempty :=
    fun u => (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2.1
  have hι_apply : ∀ (w : Fin K₁.n → ℝ) (i : Fin K₀.n),
      ι_sd w i = ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i :=
    fun _ _ => rfl

  
  have hCont_Ψ : Continuous Ψ_sd := by
    refine continuous_pi (fun u => ?_)
    let s : Finset (Fin K₀.n) := sdSimplexDef D₀ u
    have hs : s.Nonempty := hSimpNe u
    have h_inf : Continuous (fun z : Fin K₀.n → ℝ => s.inf' hs z) :=
      Continuous.finset_inf'_apply hs (fun i _ => continuous_apply i)
    have h_out : Continuous (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) := by
      by_cases h : (Finset.univ \ s).Nonempty
      · have h_eq : (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) =
            (fun z => max (0 : ℝ) ((Finset.univ \ s).sup' h z)) := by
          funext z
          simp only [sdOutMax, h, ↓reduceDIte]
        rw [h_eq]
        exact continuous_const.max (Continuous.finset_sup'_apply h (fun j _ => continuous_apply j))
      · have h_eq : (fun z : Fin K₀.n → ℝ => sdOutMax K₀.n s z) = fun _ => (0 : ℝ) := by
          funext z
          simp only [sdOutMax, h, ↓reduceDIte]
        rw [h_eq]
        exact continuous_const
    change Continuous (fun z : Fin K₀.n → ℝ =>
      (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K₀.n s z))
    exact continuous_const.mul (continuous_const.max (h_inf.sub h_out))

  
  have hBaryLin : ∀ {M : Type} [AddCommMonoid M] [Module ℝ M]
      (V : Fin K₀.n → M) (w : Fin K₁.n → ℝ),
      (∑ i : Fin K₀.n, (ι_sd w i) • V i) =
      ∑ v : Fin K₁.n, (w v) • (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef D₀ v) i • V i) := by
    intro M _ _ V w
    calc (∑ i : Fin K₀.n, (ι_sd w i) • V i)
        = ∑ i : Fin K₀.n,
            (∑ v : Fin K₁.n, w v * simpBarycenter K₀.n (sdSimplexDef D₀ v) i) • V i := rfl
      _ = ∑ i : Fin K₀.n, ∑ v : Fin K₁.n,
            (w v) • (simpBarycenter K₀.n (sdSimplexDef D₀ v) i • V i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl (fun v _ => mul_smul _ _ _)
      _ = ∑ v : Fin K₁.n, ∑ i : Fin K₀.n,
            (w v) • (simpBarycenter K₀.n (sdSimplexDef D₀ v) i • V i) := Finset.sum_comm
      _ = ∑ v : Fin K₁.n,
            (w v) • (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef D₀ v) i • V i) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.smul_sum]
  have hBase_ι : ∀ w : Fin K₁.n → ℝ, K₀.baseMap (ι_sd w) = K₁.baseMap w :=
    fun w => hBaryLin K₀.baseVert w
  have hStarGeom_ι : ∀ (u : Fin K₁.n) (w : Fin K₁.n → ℝ),
      K₀.starGeom (zhSdAnchor K₀ u) (ι_sd w) = K₁.starGeom u w :=
    fun u w => hBaryLin (K₀.starPos (zhSdAnchor K₀ u)) w

  
  have hBaryNonneg : ∀ (s : Finset (Fin K₀.n)) (i : Fin K₀.n),
      0 ≤ simpBarycenter K₀.n s i := by
    intro s i
    unfold simpBarycenter
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hBarySum : ∀ (s : Finset (Fin K₀.n)), s.Nonempty →
      (∑ i : Fin K₀.n, simpBarycenter K₀.n s i) = 1 := by
    intro s hs
    have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hne : (s.card : ℝ) ≠ 0 := ne_of_gt hpos
    unfold simpBarycenter
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div, div_self hne]
  have hMass : ∀ w : Fin K₁.n → ℝ, (∑ i : Fin K₀.n, ι_sd w i) = ∑ u : Fin K₁.n, w u := by
    intro w
    calc (∑ i : Fin K₀.n, ι_sd w i)
        = ∑ i : Fin K₀.n, ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i := rfl
      _ = ∑ u : Fin K₁.n, ∑ i : Fin K₀.n, w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i :=
          Finset.sum_comm
      _ = ∑ u : Fin K₁.n, w u * (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef D₀ u) i) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ u : Fin K₁.n, w u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [hBarySum (sdSimplexDef D₀ u) (hSimpNe u), mul_one]
  have hMkDef : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
      sdSimplexDef D₀ (sdMkInTet D₀ t ht s) = s := by
    intro t ht s hs hsub
    have hmem : s ∈ sdVertFinset D₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, t, ht, hsub⟩
    unfold sdSimplexDef sdMkInTet
    rw [dif_pos hmem, Equiv.symm_apply_apply]
  have hChainSub : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (x₀ x₁ x₂ x₃ : Fin K₀.n),
      x₀ ∈ tetFinset t → x₁ ∈ tetFinset t → x₂ ∈ tetFinset t → x₃ ∈ tetFinset t →
      let mk := sdMkInTet D₀ t ht
      (∀ u ∈ ({mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} : Finset (Fin K₁.n)),
        sdSimplexDef D₀ u ⊆ tetFinset t) ∧
      (∀ u ∈ ({mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂}} : Finset (Fin K₁.n)),
        sdSimplexDef D₀ u ⊆ tetFinset t) := by
    intro t ht x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ mk
    have hs1 : ({x₀} : Finset (Fin K₀.n)) ⊆ tetFinset t :=
      Finset.singleton_subset_iff.mpr hx₀
    have hs2 : ({x₀, x₁} : Finset (Fin K₀.n)) ⊆ tetFinset t :=
      Finset.insert_subset hx₀ (Finset.singleton_subset_iff.mpr hx₁)
    have hs3 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) ⊆ tetFinset t :=
      Finset.insert_subset hx₀ (Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hx₂))
    have hs4 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t :=
      Finset.insert_subset hx₀ (Finset.insert_subset hx₁
        (Finset.insert_subset hx₂ (Finset.singleton_subset_iff.mpr hx₃)))
    have h1 : sdSimplexDef D₀ (mk {x₀}) ⊆ tetFinset t := by
      rw [hMkDef t ht {x₀} (Finset.singleton_nonempty x₀) hs1]; exact hs1
    have h2 : sdSimplexDef D₀ (mk {x₀, x₁}) ⊆ tetFinset t := by
      rw [hMkDef t ht {x₀, x₁} (Finset.insert_nonempty _ _) hs2]; exact hs2
    have h3 : sdSimplexDef D₀ (mk {x₀, x₁, x₂}) ⊆ tetFinset t := by
      rw [hMkDef t ht {x₀, x₁, x₂} (Finset.insert_nonempty _ _) hs3]; exact hs3
    have h4 : sdSimplexDef D₀ (mk {x₀, x₁, x₂, x₃}) ⊆ tetFinset t := by
      rw [hMkDef t ht {x₀, x₁, x₂, x₃} (Finset.insert_nonempty _ _) hs4]; exact hs4
    refine ⟨?_, ?_⟩ <;>
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hSimp_ι_full : ∀ q ∈ K₁.tets, ∃ t ∈ K₀.tets,
      (∀ u ∈ tetFinset q, sdSimplexDef D₀ u ⊆ tetFinset t) ∧
      ι_sd '' (simplexCarrier K₁.n (tetFinset q)) ⊆ simplexCarrier K₀.n (tetFinset t) := by
    intro q hq
    change q ∈ sdTets D₀ at hq
    unfold sdTets at hq
    rcases List.mem_flatMap.mp hq with ⟨⟨t, ht⟩, _, hq_emit⟩
    have ha : t.1 ∈ tetFinset t := by simp [tetFinset]
    have hb : t.2.1 ∈ tetFinset t := by simp [tetFinset]
    have hc : t.2.2.1 ∈ tetFinset t := by simp [tetFinset]
    have hd : t.2.2.2 ∈ tetFinset t := by simp [tetFinset]
    have hq_sub : ∀ u ∈ tetFinset q, sdSimplexDef D₀ u ⊆ tetFinset t := by
      unfold sdTetEmit at hq_emit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_emit
      rcases hq_emit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hChainSub t ht _ _ _ _ ha hb hc hd).1
      · exact (hChainSub t ht _ _ _ _ ha hc hd hb).1
      · exact (hChainSub t ht _ _ _ _ ha hd hb hc).1
      · exact (hChainSub t ht _ _ _ _ hb ha hd hc).1
      · exact (hChainSub t ht _ _ _ _ hb hc ha hd).1
      · exact (hChainSub t ht _ _ _ _ hb hd hc ha).1
      · exact (hChainSub t ht _ _ _ _ hc ha hb hd).1
      · exact (hChainSub t ht _ _ _ _ hc hb hd ha).1
      · exact (hChainSub t ht _ _ _ _ hc hd ha hb).1
      · exact (hChainSub t ht _ _ _ _ hd ha hc hb).1
      · exact (hChainSub t ht _ _ _ _ hd hb ha hc).1
      · exact (hChainSub t ht _ _ _ _ hd hc hb ha).1
      · exact (hChainSub t ht _ _ _ _ ha hb hd hc).2
      · exact (hChainSub t ht _ _ _ _ ha hd hc hb).2
      · exact (hChainSub t ht _ _ _ _ ha hc hb hd).2
      · exact (hChainSub t ht _ _ _ _ hb ha hc hd).2
      · exact (hChainSub t ht _ _ _ _ hb hd ha hc).2
      · exact (hChainSub t ht _ _ _ _ hb hc hd ha).2
      · exact (hChainSub t ht _ _ _ _ hc ha hd hb).2
      · exact (hChainSub t ht _ _ _ _ hc hd hb ha).2
      · exact (hChainSub t ht _ _ _ _ hc hb ha hd).2
      · exact (hChainSub t ht _ _ _ _ hd ha hb hc).2
      · exact (hChainSub t ht _ _ _ _ hd hc ha hb).2
      · exact (hChainSub t ht _ _ _ _ hd hb hc ha).2
    refine ⟨t, ht, hq_sub, ?_⟩
    rintro z ⟨w, ⟨hw_nonneg, hw_sum, hw_supp⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hι_apply]
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nonneg u) (hBaryNonneg _ i))
    · rw [hMass w, hw_sum]
    · intro i hi
      rw [hι_apply]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hu : u ∈ tetFinset q
      · have hi_not : i ∉ sdSimplexDef D₀ u := fun his => hi (hq_sub u hu his)
        simp [simpBarycenter, hi_not]
      · rw [hw_supp u hu, zero_mul]
  have hSimp_ι : ∀ q ∈ K₁.tets, ∃ t ∈ K₀.tets,
      ι_sd '' (simplexCarrier K₁.n (tetFinset q)) ⊆ simplexCarrier K₀.n (tetFinset t) := by
    intro q hq
    obtain ⟨t, ht, _, hsub⟩ := hSimp_ι_full q hq
    exact ⟨t, ht, hsub⟩
  have hMaps_ι : Set.MapsTo ι_sd K₁.carrier K₀.carrier := by
    rintro w ⟨q, hq, hw⟩
    obtain ⟨t, ht, hsub⟩ := hSimp_ι q hq
    exact ⟨t, ht, hsub ⟨w, hw, rfl⟩⟩
  have hClosedStar_ι : ∀ u : Fin K₁.n,
      Set.MapsTo ι_sd (K₁.closedStar u) (K₀.closedStar (zhSdAnchor K₀ u)) := by
    rintro u w ⟨q, hq, hu_q, hw_q⟩
    obtain ⟨t, ht, hq_sub, hsub⟩ := hSimp_ι_full q hq
    have hv₀ : zhSdAnchor K₀ u ∈ sdSimplexDef D₀ u := by
      unfold zhSdAnchor
      exact Finset.min'_mem _ _
    exact ⟨t, ht, hq_sub u hu_q hv₀, hsub ⟨w, hw_q, rfl⟩⟩

  
  have hInjSimp : Function.Injective (sdSimplexDef D₀) :=
    Subtype.val_injective.comp (sdVertEquiv D₀).symm.injective
  have hChainMaster : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (x₀ x₁ x₂ x₃ : Fin K₀.n),
      [x₀, x₁, x₂, x₃].Nodup →
      ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t →
      let mk := sdMkInTet D₀ t ht
      let u₁ := mk {x₀}
      let u₂ := mk {x₀, x₁}
      let u₃ := mk {x₀, x₁, x₂}
      let u₄ := mk {x₀, x₁, x₂, x₃}
      [u₁, u₂, u₃, u₄].Nodup ∧
      (∀ w : Fin K₁.n → ℝ,
        (∀ u : Fin K₁.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) → w u = 0) →
        ι_sd w x₃ = w u₄ / 4 ∧
        ι_sd w x₂ = w u₃ / 3 + w u₄ / 4 ∧
        ι_sd w x₁ = w u₂ / 2 + w u₃ / 3 + w u₄ / 4 ∧
        ι_sd w x₀ = w u₁ + w u₂ / 2 + w u₃ / 3 + w u₄ / 4 ∧
        (∀ j : Fin K₀.n, j ∉ tetFinset t → ι_sd w j = 0)) ∧
      (∀ z : Fin K₀.n → ℝ,
        0 ≤ z x₃ → z x₃ ≤ z x₂ → z x₂ ≤ z x₁ → z x₁ ≤ z x₀ →
        (∀ j : Fin K₀.n, j ∉ tetFinset t → z j = 0) →
        Ψ_sd z u₁ = z x₀ - z x₁ ∧
        Ψ_sd z u₂ = 2 * (z x₁ - z x₂) ∧
        Ψ_sd z u₃ = 3 * (z x₂ - z x₃) ∧
        Ψ_sd z u₄ = 4 * z x₃ ∧
        (∀ u : Fin K₁.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) → Ψ_sd z u = 0) ∧
        ι_sd (Ψ_sd z) = z) := by
    intro t ht x₀ x₁ x₂ x₃ hnd hx_set mk u₁ u₂ u₃ u₄
    have h01 : x₀ ≠ x₁ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have h02 : x₀ ≠ x₂ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have h03 : x₀ ≠ x₃ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have hnd1 := (List.nodup_cons.mp hnd).2
    have h12 : x₁ ≠ x₂ := fun h => (List.nodup_cons.mp hnd1).1 (by simp [h])
    have h13 : x₁ ≠ x₃ := fun h => (List.nodup_cons.mp hnd1).1 (by simp [h])
    have hnd2 := (List.nodup_cons.mp hnd1).2
    have h23 : x₂ ≠ x₃ := fun h => (List.nodup_cons.mp hnd2).1 (by simp [h])
    let s₁ : Finset (Fin K₀.n) := {x₀}
    let s₂ : Finset (Fin K₀.n) := {x₀, x₁}
    let s₃ : Finset (Fin K₀.n) := {x₀, x₁, x₂}
    let s₄ : Finset (Fin K₀.n) := {x₀, x₁, x₂, x₃}
    have hc1 : s₁.card = 1 := Finset.card_singleton x₀
    have hc2 : s₂.card = 2 := by
      dsimp only [s₂]
      rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
    have hc3 : s₃.card = 3 := by
      dsimp only [s₃]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hc4 : s₄.card = 4 := by
      dsimp only [s₄]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hx3_1 : x₃ ∉ s₁ := by simp [s₁, h03.symm]
    have hx3_2 : x₃ ∉ s₂ := by simp [s₂, h03.symm, h13.symm]
    have hx3_3 : x₃ ∉ s₃ := by simp [s₃, h03.symm, h13.symm, h23.symm]
    have hx3_4 : x₃ ∈ s₄ := by simp [s₄]
    have hx2_1 : x₂ ∉ s₁ := by simp [s₁, h02.symm]
    have hx2_2 : x₂ ∉ s₂ := by simp [s₂, h02.symm, h12.symm]
    have hx2_3 : x₂ ∈ s₃ := by simp [s₃]
    have hx2_4 : x₂ ∈ s₄ := by simp [s₄]
    have hx1_1 : x₁ ∉ s₁ := by simp [s₁, h01.symm]
    have hx1_2 : x₁ ∈ s₂ := by simp [s₂]
    have hx1_3 : x₁ ∈ s₃ := by simp [s₃]
    have hx1_4 : x₁ ∈ s₄ := by simp [s₄]
    have hx0_1 : x₀ ∈ s₁ := by simp [s₁]
    have hx0_2 : x₀ ∈ s₂ := by simp [s₂]
    have hx0_3 : x₀ ∈ s₃ := by simp [s₃]
    have hx0_4 : x₀ ∈ s₄ := by simp [s₄]
    have hs4_sub : s₄ ⊆ tetFinset t := by rw [← hx_set]
    have hs1_sub : s₁ ⊆ tetFinset t :=
      Set.Subset.trans (Finset.singleton_subset_iff.mpr hx0_4) hs4_sub
    have hs2_sub : s₂ ⊆ tetFinset t :=
      Set.Subset.trans (Finset.insert_subset hx0_4 (Finset.singleton_subset_iff.mpr hx1_4)) hs4_sub
    have hs3_sub : s₃ ⊆ tetFinset t :=
      Set.Subset.trans (Finset.insert_subset hx0_4
        (Finset.insert_subset hx1_4 (Finset.singleton_subset_iff.mpr hx2_4))) hs4_sub
    have hu1_def : sdSimplexDef D₀ u₁ = s₁ := hMkDef t ht s₁ (Finset.singleton_nonempty x₀) hs1_sub
    have hu2_def : sdSimplexDef D₀ u₂ = s₂ := hMkDef t ht s₂ (Finset.insert_nonempty _ _) hs2_sub
    have hu3_def : sdSimplexDef D₀ u₃ = s₃ := hMkDef t ht s₃ (Finset.insert_nonempty _ _) hs3_sub
    have hu4_def : sdSimplexDef D₀ u₄ = s₄ := hMkDef t ht s₄ (Finset.insert_nonempty _ _) hs4_sub
    have hu12 : u₁ ≠ u₂ := fun h => by
      have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hu1_def, hu2_def, hc1, hc2] at this; omega
    have hu13 : u₁ ≠ u₃ := fun h => by
      have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hu1_def, hu3_def, hc1, hc3] at this; omega
    have hu14 : u₁ ≠ u₄ := fun h => by
      have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hu1_def, hu4_def, hc1, hc4] at this; omega
    have hu23 : u₂ ≠ u₃ := fun h => by
      have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hu2_def, hu3_def, hc2, hc3] at this; omega
    have hu24 : u₂ ≠ u₄ := fun h => by
      have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hu2_def, hu4_def, hc2, hc4] at this; omega
    have hu34 : u₃ ≠ u₄ := fun h => by
      have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hu3_def, hu4_def, hc3, hc4] at this; omega
    have hu_nodup : [u₁, u₂, u₃, u₄].Nodup := by
      simp [hu12, hu13, hu14, hu23, hu24, hu34]
    have hIotaExpand : ∀ (w : Fin K₁.n → ℝ),
        (∀ u : Fin K₁.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) → w u = 0) →
        ∀ i : Fin K₀.n,
          ι_sd w i =
            w u₁ * simpBarycenter K₀.n s₁ i +
            w u₂ * simpBarycenter K₀.n s₂ i +
            w u₃ * simpBarycenter K₀.n s₃ i +
            w u₄ * simpBarycenter K₀.n s₄ i := by
      intro w hw_supp i
      rw [hι_apply, ← Finset.sum_subset (Finset.subset_univ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)))
        (fun u _ hu => by rw [hw_supp u hu, zero_mul])]
      rw [Finset.sum_insert (by simp [hu12, hu13, hu14]),
          Finset.sum_insert (by simp [hu23, hu24]),
          Finset.sum_insert (by simp [hu34]),
          Finset.sum_singleton,
          hu1_def, hu2_def, hu3_def, hu4_def]
      ring
    have hIotaCoords : ∀ (w : Fin K₁.n → ℝ),
        (∀ u : Fin K₁.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) → w u = 0) →
        ι_sd w x₃ = w u₄ / 4 ∧
        ι_sd w x₂ = w u₃ / 3 + w u₄ / 4 ∧
        ι_sd w x₁ = w u₂ / 2 + w u₃ / 3 + w u₄ / 4 ∧
        ι_sd w x₀ = w u₁ + w u₂ / 2 + w u₃ / 3 + w u₄ / 4 ∧
        (∀ j : Fin K₀.n, j ∉ tetFinset t → ι_sd w j = 0) := by
      intro w hw_supp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hIotaExpand w hw_supp x₃]
        simp only [simpBarycenter, hx3_1, hx3_2, hx3_3, hx3_4, ↓reduceIte, hc4]
        push_cast; ring
      · rw [hIotaExpand w hw_supp x₂]
        simp only [simpBarycenter, hx2_1, hx2_2, hx2_3, hx2_4, ↓reduceIte, hc3, hc4]
        push_cast; ring
      · rw [hIotaExpand w hw_supp x₁]
        simp only [simpBarycenter, hx1_1, hx1_2, hx1_3, hx1_4, ↓reduceIte, hc2, hc3, hc4]
        push_cast; ring
      · rw [hIotaExpand w hw_supp x₀]
        simp only [simpBarycenter, hx0_1, hx0_2, hx0_3, hx0_4, ↓reduceIte, hc1, hc2, hc3, hc4]
        push_cast; ring
      · intro j hj
        rw [hIotaExpand w hw_supp j]
        have hj4 : j ∉ s₄ := by dsimp only [s₄]; rwa [hx_set]
        have hj1 : j ∉ s₁ := fun h => hj (hs1_sub h)
        have hj2 : j ∉ s₂ := fun h => hj (hs2_sub h)
        have hj3 : j ∉ s₃ := fun h => hj (hs3_sub h)
        simp only [simpBarycenter, hj1, hj2, hj3, hj4, ↓reduceIte, mul_zero, add_zero]
    refine ⟨hu_nodup, hIotaCoords, ?_⟩
    intro z hz3 hz32 hz21 hz10 hz_out
    have hz2 : 0 ≤ z x₂ := le_trans hz3 hz32
    have hz1 : 0 ≤ z x₁ := le_trans hz2 hz21
    have hz31 : z x₃ ≤ z x₁ := le_trans hz32 hz21
    have hz30 : z x₃ ≤ z x₀ := le_trans hz31 hz10
    have hz20 : z x₂ ≤ z x₀ := le_trans hz21 hz10
    have hj_cases : ∀ j : Fin K₀.n, j = x₀ ∨ j = x₁ ∨ j = x₂ ∨ j = x₃ ∨ z j = 0 := by
      intro j
      by_cases hj : j ∈ tetFinset t
      · rw [← hx_set] at hj
        simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hz_out j hj))))
    have hOutNonneg : ∀ s : Finset (Fin K₀.n), 0 ≤ sdOutMax K₀.n s z := by
      intro s
      unfold sdOutMax
      split_ifs with h
      · exact le_max_left 0 _
      · exact le_rfl
    have hLeOut : ∀ (s : Finset (Fin K₀.n)) (j : Fin K₀.n),
        j ∉ s → z j ≤ sdOutMax K₀.n s z := by
      intro s j hj
      have hj_mem : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hne : (Finset.univ \ s).Nonempty := ⟨j, hj_mem⟩
      unfold sdOutMax
      rw [dif_pos hne]
      exact le_trans (Finset.le_sup' z hj_mem) (le_max_right 0 _)
    have hOutLe : ∀ (s : Finset (Fin K₀.n)) (α : ℝ),
        0 ≤ α → (∀ j : Fin K₀.n, j ∉ s → z j ≤ α) → sdOutMax K₀.n s z ≤ α := by
      intro s α hα hj_le
      unfold sdOutMax
      split_ifs with h
      · exact max_le hα (Finset.sup'_le h z (fun j hj => hj_le j (Finset.mem_sdiff.mp hj).2))
      · exact hα
    have hPsiAt : ∀ (u : Fin K₁.n) (s : Finset (Fin K₀.n)) (a b : ℝ),
        sdSimplexDef D₀ u = s →
        (sdSimplexDef D₀ u).inf' (hSimpNe u) z = a →
        sdOutMax K₀.n s z = b →
        b ≤ a →
        Ψ_sd z u = (s.card : ℝ) * (a - b) := by
      intro u s a b hu_s h_inf h_out hba
      change ((sdSimplexDef D₀ u).card : ℝ) *
        max (0 : ℝ) ((sdSimplexDef D₀ u).inf' (hSimpNe u) z -
          sdOutMax K₀.n (sdSimplexDef D₀ u) z) = (s.card : ℝ) * (a - b)
      rw [h_inf, hu_s, h_out, max_eq_right (sub_nonneg.mpr hba)]
    have hPsi1 : Ψ_sd z u₁ = z x₀ - z x₁ := by
      have h_inf : (sdSimplexDef D₀ u₁).inf' (hSimpNe u₁) z = z x₀ := by
        apply le_antisymm
        · exact Finset.inf'_le z (by rw [hu1_def]; exact hx0_1)
        · refine Finset.le_inf' (hSimpNe u₁) z (fun i hi => ?_)
          rw [hu1_def] at hi
          simp only [s₁, Finset.mem_singleton] at hi
          subst hi; exact le_rfl
      have h_out : sdOutMax K₀.n s₁ z = z x₁ := by
        apply le_antisymm
        · refine hOutLe s₁ (z x₁) hz1 (fun j hj => ?_)
          have hj0 : j ≠ x₀ := by simpa [s₁] using hj
          rcases hj_cases j with rfl | rfl | rfl | rfl | hjz
          · exact absurd rfl hj0
          · exact le_rfl
          · exact hz21
          · exact hz31
          · rw [hjz]; exact hz1
        · exact hLeOut s₁ x₁ hx1_1
      rw [hPsiAt u₁ s₁ (z x₀) (z x₁) hu1_def h_inf h_out hz10, hc1]
      push_cast; ring
    have hPsi2 : Ψ_sd z u₂ = 2 * (z x₁ - z x₂) := by
      have h_inf : (sdSimplexDef D₀ u₂).inf' (hSimpNe u₂) z = z x₁ := by
        apply le_antisymm
        · exact Finset.inf'_le z (by rw [hu2_def]; exact hx1_2)
        · refine Finset.le_inf' (hSimpNe u₂) z (fun i hi => ?_)
          rw [hu2_def] at hi
          simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact hz10
          · exact le_rfl
      have h_out : sdOutMax K₀.n s₂ z = z x₂ := by
        apply le_antisymm
        · refine hOutLe s₂ (z x₂) hz2 (fun j hj => ?_)
          simp only [s₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rcases hj_cases j with rfl | rfl | rfl | rfl | hjz
          · exact absurd rfl hj.1
          · exact absurd rfl hj.2
          · exact le_rfl
          · exact hz32
          · rw [hjz]; exact hz2
        · exact hLeOut s₂ x₂ hx2_2
      rw [hPsiAt u₂ s₂ (z x₁) (z x₂) hu2_def h_inf h_out hz21, hc2]
      push_cast; ring
    have hPsi3 : Ψ_sd z u₃ = 3 * (z x₂ - z x₃) := by
      have h_inf : (sdSimplexDef D₀ u₃).inf' (hSimpNe u₃) z = z x₂ := by
        apply le_antisymm
        · exact Finset.inf'_le z (by rw [hu3_def]; exact hx2_3)
        · refine Finset.le_inf' (hSimpNe u₃) z (fun i hi => ?_)
          rw [hu3_def] at hi
          simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · exact hz20
          · exact hz21
          · exact le_rfl
      have h_out : sdOutMax K₀.n s₃ z = z x₃ := by
        apply le_antisymm
        · refine hOutLe s₃ (z x₃) hz3 (fun j hj => ?_)
          simp only [s₃, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rcases hj_cases j with rfl | rfl | rfl | rfl | hjz
          · exact absurd rfl hj.1
          · exact absurd rfl hj.2.1
          · exact absurd rfl hj.2.2
          · exact le_rfl
          · rw [hjz]; exact hz3
        · exact hLeOut s₃ x₃ hx3_3
      rw [hPsiAt u₃ s₃ (z x₂) (z x₃) hu3_def h_inf h_out hz32, hc3]
      push_cast; ring
    have hPsi4 : Ψ_sd z u₄ = 4 * z x₃ := by
      have h_inf : (sdSimplexDef D₀ u₄).inf' (hSimpNe u₄) z = z x₃ := by
        apply le_antisymm
        · exact Finset.inf'_le z (by rw [hu4_def]; exact hx3_4)
        · refine Finset.le_inf' (hSimpNe u₄) z (fun i hi => ?_)
          rw [hu4_def] at hi
          simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · exact hz30
          · exact hz31
          · exact hz32
          · exact le_rfl
      have h_out : sdOutMax K₀.n s₄ z = 0 := by
        apply le_antisymm
        · exact hOutLe s₄ 0 le_rfl (fun j hj => le_of_eq (hz_out j (by rwa [← hx_set])))
        · exact hOutNonneg s₄
      rw [hPsiAt u₄ s₄ (z x₃) 0 hu4_def h_inf h_out hz3, hc4]
      push_cast; ring
    have hPsiOff : ∀ u : Fin K₁.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) → Ψ_sd z u = 0 := by
      intro u hu_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
      rcases hu_not with ⟨hne1, hne2, hne3, hne4⟩
      let s : Finset (Fin K₀.n) := sdSimplexDef D₀ u
      have hs : s.Nonempty := hSimpNe u
      have hs_ne1 : s ≠ s₁ := fun h => hne1 (hInjSimp (h.trans hu1_def.symm))
      have hs_ne2 : s ≠ s₂ := fun h => hne2 (hInjSimp (h.trans hu2_def.symm))
      have hs_ne3 : s ≠ s₃ := fun h => hne3 (hInjSimp (h.trans hu3_def.symm))
      have hs_ne4 : s ≠ s₄ := fun h => hne4 (hInjSimp (h.trans hu4_def.symm))
      have h_le : s.inf' hs z ≤ sdOutMax K₀.n s z := by
        by_cases hsub4 : s ⊆ s₄
        · by_cases hx3s : x₃ ∈ s
          · by_cases hx0s : x₀ ∈ s
            · by_cases hx1s : x₁ ∈ s
              · by_cases hx2s : x₂ ∈ s
                · exfalso
                  apply hs_ne4
                  apply Finset.Subset.antisymm hsub4
                  intro y hy
                  simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl | rfl <;> assumption
                · exact le_trans (Finset.inf'_le z hx3s) (le_trans hz32 (hLeOut s x₂ hx2s))
              · exact le_trans (Finset.inf'_le z hx3s) (le_trans hz31 (hLeOut s x₁ hx1s))
            · exact le_trans (Finset.inf'_le z hx3s) (le_trans hz30 (hLeOut s x₀ hx0s))
          · by_cases hx2s : x₂ ∈ s
            · by_cases hx0s : x₀ ∈ s
              · by_cases hx1s : x₁ ∈ s
                · exfalso
                  apply hs_ne3
                  apply Finset.Subset.antisymm
                  · intro y hy
                    have hy4 := hsub4 hy
                    simp only [s₄, s₃, Finset.mem_insert, Finset.mem_singleton] at hy4 ⊢
                    rcases hy4 with rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)
                    · exact absurd hy hx3s
                  · intro y hy
                    simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl | rfl <;> assumption
                · exact le_trans (Finset.inf'_le z hx2s) (le_trans hz21 (hLeOut s x₁ hx1s))
              · exact le_trans (Finset.inf'_le z hx2s) (le_trans hz20 (hLeOut s x₀ hx0s))
            · by_cases hx1s : x₁ ∈ s
              · by_cases hx0s : x₀ ∈ s
                · exfalso
                  apply hs_ne2
                  apply Finset.Subset.antisymm
                  · intro y hy
                    have hy4 := hsub4 hy
                    simp only [s₄, s₂, Finset.mem_insert, Finset.mem_singleton] at hy4 ⊢
                    rcases hy4 with rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact absurd hy hx2s
                    · exact absurd hy hx3s
                  · intro y hy
                    simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl <;> assumption
                · exact le_trans (Finset.inf'_le z hx1s) (le_trans hz10 (hLeOut s x₀ hx0s))
              · exfalso
                apply hs_ne1
                apply Finset.Subset.antisymm
                · intro y hy
                  have hy4 := hsub4 hy
                  simp only [s₄, s₁, Finset.mem_insert, Finset.mem_singleton] at hy4 ⊢
                  rcases hy4 with rfl | rfl | rfl | rfl
                  · rfl
                  · exact absurd hy hx1s
                  · exact absurd hy hx2s
                  · exact absurd hy hx3s
                · obtain ⟨y₀, hy₀⟩ := hs
                  have hy4 := hsub4 hy₀
                  simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hy4
                  have hy₀_eq : y₀ = x₀ := by
                    rcases hy4 with rfl | rfl | rfl | rfl
                    · rfl
                    · exact absurd hy₀ hx1s
                    · exact absurd hy₀ hx2s
                    · exact absurd hy₀ hx3s
                  dsimp only [s₁]
                  rw [← hy₀_eq]
                  exact Finset.singleton_subset_iff.mpr hy₀
        · obtain ⟨j, hjs, hj_not4⟩ := Finset.not_subset.mp hsub4
          have hjz : z j = 0 := hz_out j (by rwa [← hx_set])
          calc s.inf' hs z ≤ z j := Finset.inf'_le z hjs
            _ = 0 := hjz
            _ ≤ sdOutMax K₀.n s z := hOutNonneg s
      change (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K₀.n s z) = 0
      rw [max_eq_left (sub_nonpos.mpr h_le), mul_zero]
    obtain ⟨hc_x3, hc_x2, hc_x1, hc_x0, hc_out⟩ := hIotaCoords (Ψ_sd z) hPsiOff
    have hRight : ι_sd (Ψ_sd z) = z := by
      funext i
      by_cases hi : i ∈ tetFinset t
      · rw [← hx_set] at hi
        simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [hc_x0, hPsi1, hPsi2, hPsi3, hPsi4]; ring
        · rw [hc_x1, hPsi2, hPsi3, hPsi4]; ring
        · rw [hc_x2, hPsi3, hPsi4]; ring
        · rw [hc_x3, hPsi4]; ring
      · rw [hc_out i hi, hz_out i hi]
    exact ⟨hPsi1, hPsi2, hPsi3, hPsi4, hPsiOff, hRight⟩

  
  have hTetPermAndSort : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      let mk := sdMkInTet D₀ t ht
      (∀ q ∈ sdTetEmit D₀ t ht,
        ∃ x₀ x₁ x₂ x₃ : Fin K₀.n,
          [x₀, x₁, x₂, x₃].Nodup ∧
          ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
          tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}}) ∧
      (∀ z : Fin K₀.n → ℝ,
        ∃ (x₀ x₁ x₂ x₃ : Fin K₀.n) (q : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          q ∈ sdTetEmit D₀ t ht ∧
          [x₀, x₁, x₂, x₃].Nodup ∧
          ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
          tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} ∧
          z x₃ ≤ z x₂ ∧ z x₂ ≤ z x₁ ∧ z x₁ ≤ z x₀) := by
    intro t ht mk
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    have hNodup_of_set : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t →
        [x₀, x₁, x₂, x₃].Nodup := by
      intro x₀ x₁ x₂ x₃ hset
      have hcard4 : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)).card = 4 := by
        rw [hset]; exact hCard4₀ t ht
      have hle_23 : ({x₂, x₃} : Finset (Fin K₀.n)).card ≤ 2 := by
        calc (insert x₂ ({x₃} : Finset (Fin K₀.n))).card
            ≤ ({x₃} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le x₂ {x₃}
          _ = 2 := by rw [Finset.card_singleton]
      have hle_123 : ({x₁, x₂, x₃} : Finset (Fin K₀.n)).card ≤ 3 := by
        calc (insert x₁ ({x₂, x₃} : Finset (Fin K₀.n))).card
            ≤ ({x₂, x₃} : Finset (Fin K₀.n)).card + 1 := Finset.card_insert_le x₁ {x₂, x₃}
          _ ≤ 3 := by omega
      have hx0_not : x₀ ∉ ({x₁, x₂, x₃} : Finset (Fin K₀.n)) := by
        intro hmem
        have heq : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = {x₁, x₂, x₃} :=
          Finset.insert_eq_of_mem hmem
        rw [heq] at hcard4; omega
      have hcard3 : ({x₁, x₂, x₃} : Finset (Fin K₀.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem hx0_not] at hcard4; omega
      have hx1_not : x₁ ∉ ({x₂, x₃} : Finset (Fin K₀.n)) := by
        intro hmem
        have heq : ({x₁, x₂, x₃} : Finset (Fin K₀.n)) = {x₂, x₃} :=
          Finset.insert_eq_of_mem hmem
        rw [heq] at hcard3; omega
      have hcard2 : ({x₂, x₃} : Finset (Fin K₀.n)).card = 2 := by
        rw [Finset.card_insert_of_notMem hx1_not] at hcard3; omega
      have hx2_not : x₂ ∉ ({x₃} : Finset (Fin K₀.n)) := by
        intro hmem
        have heq : ({x₂, x₃} : Finset (Fin K₀.n)) = {x₃} := Finset.insert_eq_of_mem hmem
        rw [heq, Finset.card_singleton] at hcard2; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx0_not hx1_not hx2_not
      simp [hx0_not.1, hx0_not.2.1, hx0_not.2.2, hx1_not.1, hx1_not.2, hx2_not]
    have hOdFin : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
        tetFinset (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂}) =
          {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} :=
      fun x₀ x₁ x₂ x₃ => hSwap34 (mk {x₀}) (mk {x₀, x₁}) (mk {x₀, x₁, x₂}) (mk {x₀, x₁, x₂, x₃})
    have hs_abcd : ({a, b, c, d} : Finset (Fin K₀.n)) = tetFinset t := rfl
    have hs_abdc : ({a, b, d, c} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 a b c d).trans hs_abcd
    have hs_acbd : ({a, c, b, d} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 a b c d).trans hs_abcd
    have hs_acdb : ({a, c, d, b} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 a c b d).trans hs_acbd
    have hs_adcb : ({a, d, c, b} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 a c d b).trans hs_acdb
    have hs_adbc : ({a, d, b, c} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 a d c b).trans hs_adcb
    have hs_bacd : ({b, a, c, d} : Finset (Fin K₀.n)) = tetFinset t := (hSwap12 a b c d).trans hs_abcd
    have hs_badc : ({b, a, d, c} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 b a c d).trans hs_bacd
    have hs_bcad : ({b, c, a, d} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 b a c d).trans hs_bacd
    have hs_bcda : ({b, c, d, a} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 b c a d).trans hs_bcad
    have hs_bdca : ({b, d, c, a} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 b c d a).trans hs_bcda
    have hs_bdac : ({b, d, a, c} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 b d c a).trans hs_bdca
    have hs_cabd : ({c, a, b, d} : Finset (Fin K₀.n)) = tetFinset t := (hSwap12 a c b d).trans hs_acbd
    have hs_cadb : ({c, a, d, b} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 c a b d).trans hs_cabd
    have hs_cbad : ({c, b, a, d} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 c a b d).trans hs_cabd
    have hs_cbda : ({c, b, d, a} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 c b a d).trans hs_cbad
    have hs_cdba : ({c, d, b, a} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 c b d a).trans hs_cbda
    have hs_cdab : ({c, d, a, b} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 c d b a).trans hs_cdba
    have hs_dacb : ({d, a, c, b} : Finset (Fin K₀.n)) = tetFinset t := (hSwap12 a d c b).trans hs_adcb
    have hs_dabc : ({d, a, b, c} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 d a c b).trans hs_dacb
    have hs_dcab : ({d, c, a, b} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 d a c b).trans hs_dacb
    have hs_dcba : ({d, c, b, a} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 d c a b).trans hs_dcab
    have hs_dbca : ({d, b, c, a} : Finset (Fin K₀.n)) = tetFinset t := (hSwap23 d c b a).trans hs_dcba
    have hs_dbac : ({d, b, a, c} : Finset (Fin K₀.n)) = tetFinset t := (hSwap34 d b c a).trans hs_dbca
    let ValidPerm (x₀ x₁ x₂ x₃ : Fin K₀.n) : Prop :=
      ∃ q ∈ sdTetEmit D₀ t ht,
        [x₀, x₁, x₂, x₃].Nodup ∧
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
        tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}}
    have hPerm_of_ev : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
        (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}) ∈ sdTetEmit D₀ t ht →
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t →
        ValidPerm x₀ x₁ x₂ x₃ :=
      fun x₀ x₁ x₂ x₃ hmem hset => ⟨_, hmem, hNodup_of_set x₀ x₁ x₂ x₃ hset, hset, rfl⟩
    have hPerm_of_od : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
        (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂}) ∈ sdTetEmit D₀ t ht →
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t →
        ValidPerm x₀ x₁ x₂ x₃ :=
      fun x₀ x₁ x₂ x₃ hmem hset => ⟨_, hmem, hNodup_of_set x₀ x₁ x₂ x₃ hset, hset, hOdFin x₀ x₁ x₂ x₃⟩
    obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12,
        hm13, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hm23, hm24⟩ :=
      hMem24
        (mk {a}, mk {a, b}, mk {a, b, c}, mk {a, b, c, d})
        (mk {a}, mk {a, c}, mk {a, c, d}, mk {a, c, d, b})
        (mk {a}, mk {a, d}, mk {a, d, b}, mk {a, d, b, c})
        (mk {b}, mk {b, a}, mk {b, a, d}, mk {b, a, d, c})
        (mk {b}, mk {b, c}, mk {b, c, a}, mk {b, c, a, d})
        (mk {b}, mk {b, d}, mk {b, d, c}, mk {b, d, c, a})
        (mk {c}, mk {c, a}, mk {c, a, b}, mk {c, a, b, d})
        (mk {c}, mk {c, b}, mk {c, b, d}, mk {c, b, d, a})
        (mk {c}, mk {c, d}, mk {c, d, a}, mk {c, d, a, b})
        (mk {d}, mk {d, a}, mk {d, a, c}, mk {d, a, c, b})
        (mk {d}, mk {d, b}, mk {d, b, a}, mk {d, b, a, c})
        (mk {d}, mk {d, c}, mk {d, c, b}, mk {d, c, b, a})
        (mk {a}, mk {a, b}, mk {a, b, d, c}, mk {a, b, d})
        (mk {a}, mk {a, d}, mk {a, d, c, b}, mk {a, d, c})
        (mk {a}, mk {a, c}, mk {a, c, b, d}, mk {a, c, b})
        (mk {b}, mk {b, a}, mk {b, a, c, d}, mk {b, a, c})
        (mk {b}, mk {b, d}, mk {b, d, a, c}, mk {b, d, a})
        (mk {b}, mk {b, c}, mk {b, c, d, a}, mk {b, c, d})
        (mk {c}, mk {c, a}, mk {c, a, d, b}, mk {c, a, d})
        (mk {c}, mk {c, d}, mk {c, d, b, a}, mk {c, d, b})
        (mk {c}, mk {c, b}, mk {c, b, a, d}, mk {c, b, a})
        (mk {d}, mk {d, a}, mk {d, a, b, c}, mk {d, a, b})
        (mk {d}, mk {d, c}, mk {d, c, a, b}, mk {d, c, a})
        (mk {d}, mk {d, b}, mk {d, b, c, a}, mk {d, b, c})
        (fun q => q ∈ sdTetEmit D₀ t ht) (fun _ h => h)
    have hp_abcd : ValidPerm a b c d := hPerm_of_ev a b c d hm1 hs_abcd
    have hp_acdb : ValidPerm a c d b := hPerm_of_ev a c d b hm2 hs_acdb
    have hp_adbc : ValidPerm a d b c := hPerm_of_ev a d b c hm3 hs_adbc
    have hp_badc : ValidPerm b a d c := hPerm_of_ev b a d c hm4 hs_badc
    have hp_bcad : ValidPerm b c a d := hPerm_of_ev b c a d hm5 hs_bcad
    have hp_bdca : ValidPerm b d c a := hPerm_of_ev b d c a hm6 hs_bdca
    have hp_cabd : ValidPerm c a b d := hPerm_of_ev c a b d hm7 hs_cabd
    have hp_cbda : ValidPerm c b d a := hPerm_of_ev c b d a hm8 hs_cbda
    have hp_cdab : ValidPerm c d a b := hPerm_of_ev c d a b hm9 hs_cdab
    have hp_dacb : ValidPerm d a c b := hPerm_of_ev d a c b hm10 hs_dacb
    have hp_dbac : ValidPerm d b a c := hPerm_of_ev d b a c hm11 hs_dbac
    have hp_dcba : ValidPerm d c b a := hPerm_of_ev d c b a hm12 hs_dcba
    have hp_abdc : ValidPerm a b d c := hPerm_of_od a b d c hm13 hs_abdc
    have hp_adcb : ValidPerm a d c b := hPerm_of_od a d c b hm14 hs_adcb
    have hp_acbd : ValidPerm a c b d := hPerm_of_od a c b d hm15 hs_acbd
    have hp_bacd : ValidPerm b a c d := hPerm_of_od b a c d hm16 hs_bacd
    have hp_bdac : ValidPerm b d a c := hPerm_of_od b d a c hm17 hs_bdac
    have hp_bcda : ValidPerm b c d a := hPerm_of_od b c d a hm18 hs_bcda
    have hp_cadb : ValidPerm c a d b := hPerm_of_od c a d b hm19 hs_cadb
    have hp_cdba : ValidPerm c d b a := hPerm_of_od c d b a hm20 hs_cdba
    have hp_cbad : ValidPerm c b a d := hPerm_of_od c b a d hm21 hs_cbad
    have hp_dabc : ValidPerm d a b c := hPerm_of_od d a b c hm22 hs_dabc
    have hp_dcab : ValidPerm d c a b := hPerm_of_od d c a b hm23 hs_dcab
    have hp_dbca : ValidPerm d b c a := hPerm_of_od d b c a hm24 hs_dbca
    refine ⟨?_, ?_⟩
    · intro q hq_emit
      unfold sdTetEmit at hq_emit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_emit
      rcases hq_emit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a, b, c, d, hNodup_of_set a b c d hs_abcd, hs_abcd, rfl⟩
      · exact ⟨a, c, d, b, hNodup_of_set a c d b hs_acdb, hs_acdb, rfl⟩
      · exact ⟨a, d, b, c, hNodup_of_set a d b c hs_adbc, hs_adbc, rfl⟩
      · exact ⟨b, a, d, c, hNodup_of_set b a d c hs_badc, hs_badc, rfl⟩
      · exact ⟨b, c, a, d, hNodup_of_set b c a d hs_bcad, hs_bcad, rfl⟩
      · exact ⟨b, d, c, a, hNodup_of_set b d c a hs_bdca, hs_bdca, rfl⟩
      · exact ⟨c, a, b, d, hNodup_of_set c a b d hs_cabd, hs_cabd, rfl⟩
      · exact ⟨c, b, d, a, hNodup_of_set c b d a hs_cbda, hs_cbda, rfl⟩
      · exact ⟨c, d, a, b, hNodup_of_set c d a b hs_cdab, hs_cdab, rfl⟩
      · exact ⟨d, a, c, b, hNodup_of_set d a c b hs_dacb, hs_dacb, rfl⟩
      · exact ⟨d, b, a, c, hNodup_of_set d b a c hs_dbac, hs_dbac, rfl⟩
      · exact ⟨d, c, b, a, hNodup_of_set d c b a hs_dcba, hs_dcba, rfl⟩
      · exact ⟨a, b, d, c, hNodup_of_set a b d c hs_abdc, hs_abdc, hOdFin a b d c⟩
      · exact ⟨a, d, c, b, hNodup_of_set a d c b hs_adcb, hs_adcb, hOdFin a d c b⟩
      · exact ⟨a, c, b, d, hNodup_of_set a c b d hs_acbd, hs_acbd, hOdFin a c b d⟩
      · exact ⟨b, a, c, d, hNodup_of_set b a c d hs_bacd, hs_bacd, hOdFin b a c d⟩
      · exact ⟨b, d, a, c, hNodup_of_set b d a c hs_bdac, hs_bdac, hOdFin b d a c⟩
      · exact ⟨b, c, d, a, hNodup_of_set b c d a hs_bcda, hs_bcda, hOdFin b c d a⟩
      · exact ⟨c, a, d, b, hNodup_of_set c a d b hs_cadb, hs_cadb, hOdFin c a d b⟩
      · exact ⟨c, d, b, a, hNodup_of_set c d b a hs_cdba, hs_cdba, hOdFin c d b a⟩
      · exact ⟨c, b, a, d, hNodup_of_set c b a d hs_cbad, hs_cbad, hOdFin c b a d⟩
      · exact ⟨d, a, b, c, hNodup_of_set d a b c hs_dabc, hs_dabc, hOdFin d a b c⟩
      · exact ⟨d, c, a, b, hNodup_of_set d c a b hs_dcab, hs_dcab, hOdFin d c a b⟩
      · exact ⟨d, b, c, a, hNodup_of_set d b c a hs_dbca, hs_dbca, hOdFin d b c a⟩
    · intro z
      have hSortTail : ∀ u₀ u₁ u₂ u₃ : Fin K₀.n,
          z u₁ ≤ z u₀ → z u₂ ≤ z u₀ → z u₃ ≤ z u₀ →
          ValidPerm u₀ u₁ u₂ u₃ → ValidPerm u₀ u₁ u₃ u₂ →
          ValidPerm u₀ u₂ u₁ u₃ → ValidPerm u₀ u₂ u₃ u₁ →
          ValidPerm u₀ u₃ u₁ u₂ → ValidPerm u₀ u₃ u₂ u₁ →
          ∃ (x₀ x₁ x₂ x₃ : Fin K₀.n) (q : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
            q ∈ sdTetEmit D₀ t ht ∧
            [x₀, x₁, x₂, x₃].Nodup ∧
            ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t ∧
            tetFinset q = {mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃}} ∧
            z x₃ ≤ z x₂ ∧ z x₂ ≤ z x₁ ∧ z x₁ ≤ z x₀ := by
        intro u₀ u₁ u₂ u₃ h10 h20 h30 hp123 hp132 hp213 hp231 hp312 hp321
        rcases le_total (z u₂) (z u₁) with h21 | h12'
        · rcases le_total (z u₃) (z u₂) with h32 | h23'
          · obtain ⟨q, hq, hnd, hset, hqset⟩ := hp123
            exact ⟨u₀, u₁, u₂, u₃, q, hq, hnd, hset, hqset, h32, h21, h10⟩
          · rcases le_total (z u₃) (z u₁) with h31 | h13'
            · obtain ⟨q, hq, hnd, hset, hqset⟩ := hp132
              exact ⟨u₀, u₁, u₃, u₂, q, hq, hnd, hset, hqset, h23', h31, h10⟩
            · obtain ⟨q, hq, hnd, hset, hqset⟩ := hp312
              exact ⟨u₀, u₃, u₁, u₂, q, hq, hnd, hset, hqset, h21, h13', h30⟩
        · rcases le_total (z u₃) (z u₁) with h31 | h13'
          · obtain ⟨q, hq, hnd, hset, hqset⟩ := hp213
            exact ⟨u₀, u₂, u₁, u₃, q, hq, hnd, hset, hqset, h31, h12', h20⟩
          · rcases le_total (z u₃) (z u₂) with h32 | h23'
            · obtain ⟨q, hq, hnd, hset, hqset⟩ := hp231
              exact ⟨u₀, u₂, u₃, u₁, q, hq, hnd, hset, hqset, h13', h32, h20⟩
            · obtain ⟨q, hq, hnd, hset, hqset⟩ := hp321
              exact ⟨u₀, u₃, u₂, u₁, q, hq, hnd, hset, hqset, h12', h23', h30⟩
      rcases le_total (max (z c) (z d)) (max (z a) (z b)) with hcd_ab | hab_cd
      · rcases le_total (z b) (z a) with hba | hab'
        · have hcd_a : max (z c) (z d) ≤ z a := by rwa [max_eq_left hba] at hcd_ab
          exact hSortTail a b c d hba (le_trans (le_max_left _ _) hcd_a)
            (le_trans (le_max_right _ _) hcd_a)
            hp_abcd hp_abdc hp_acbd hp_acdb hp_adbc hp_adcb
        · have hcd_b : max (z c) (z d) ≤ z b := by rwa [max_eq_right hab'] at hcd_ab
          exact hSortTail b a c d hab' (le_trans (le_max_left _ _) hcd_b)
            (le_trans (le_max_right _ _) hcd_b)
            hp_bacd hp_badc hp_bcad hp_bcda hp_bdac hp_bdca
      · rcases le_total (z d) (z c) with hdc | hcd'
        · have hab_c : max (z a) (z b) ≤ z c := by rwa [max_eq_left hdc] at hab_cd
          exact hSortTail c a b d (le_trans (le_max_left _ _) hab_c)
            (le_trans (le_max_right _ _) hab_c) hdc
            hp_cabd hp_cadb hp_cbad hp_cbda hp_cdab hp_cdba
        · have hab_d : max (z a) (z b) ≤ z d := by rwa [max_eq_right hcd'] at hab_cd
          exact hSortTail d a b c (le_trans (le_max_left _ _) hab_d)
            (le_trans (le_max_right _ _) hab_d) hcd'
            hp_dabc hp_dacb hp_dbac hp_dbca hp_dcab hp_dcba

  
  have hRightAndMaps : ∀ z ∈ K₀.carrier, Ψ_sd z ∈ K₁.carrier ∧ ι_sd (Ψ_sd z) = z := by
    rintro z ⟨t, ht, hz_nonneg, hz_sum, hz_supp⟩
    obtain ⟨x₀, x₁, x₂, x₃, q, hq_emit, hnd, hx_set, hq_fin, hz32, hz21, hz10⟩ :=
      (hTetPermAndSort t ht).2 z
    obtain ⟨_, _, hPsiEval⟩ := hChainMaster t ht x₀ x₁ x₂ x₃ hnd hx_set
    obtain ⟨_, _, _, _, hPsiOff, hRight⟩ :=
      hPsiEval z (hz_nonneg x₃) hz32 hz21 hz10 hz_supp
    have hq_tets : q ∈ K₁.tets :=
      List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hq_emit⟩
    refine ⟨⟨q, hq_tets, ?_, ?_, ?_⟩, hRight⟩
    · intro u
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_left 0 _)
    · rw [← hMass (Ψ_sd z), hRight, hz_sum]
    · intro u hu
      rw [hq_fin] at hu
      exact hPsiOff u hu
  have hMaps_Ψ : Set.MapsTo Ψ_sd K₀.carrier K₁.carrier :=
    fun z hz => (hRightAndMaps z hz).1
  have hRight_ιΨ : ∀ z ∈ K₀.carrier, ι_sd (Ψ_sd z) = z :=
    fun z hz => (hRightAndMaps z hz).2
  have hLeft_Ψι : ∀ w ∈ K₁.carrier, Ψ_sd (ι_sd w) = w := by
    rintro w ⟨q, hq_tets, hw_nonneg, _, hw_supp⟩
    change q ∈ sdTets D₀ at hq_tets
    unfold sdTets at hq_tets
    rcases List.mem_flatMap.mp hq_tets with ⟨⟨t, ht⟩, _, hq_emit⟩
    obtain ⟨x₀, x₁, x₂, x₃, hnd, hx_set, hq_fin⟩ := (hTetPermAndSort t ht).1 q hq_emit
    obtain ⟨_, hIotaCoords, hPsiEval⟩ := hChainMaster t ht x₀ x₁ x₂ x₃ hnd hx_set
    let mk := sdMkInTet D₀ t ht
    let u₁ : Fin K₁.n := mk {x₀}
    let u₂ : Fin K₁.n := mk {x₀, x₁}
    let u₃ : Fin K₁.n := mk {x₀, x₁, x₂}
    let u₄ : Fin K₁.n := mk {x₀, x₁, x₂, x₃}
    have hw_supp' : ∀ u : Fin K₁.n, u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) → w u = 0 :=
      fun u hu => hw_supp u (by rwa [hq_fin])
    obtain ⟨hz3_eq, hz2_eq, hz1_eq, hz0_eq, hz_out⟩ := hIotaCoords w hw_supp'
    have hw1 : 0 ≤ w u₁ := hw_nonneg u₁
    have hw2 : 0 ≤ w u₂ := hw_nonneg u₂
    have hw3 : 0 ≤ w u₃ := hw_nonneg u₃
    have hw4 : 0 ≤ w u₄ := hw_nonneg u₄
    have hz3 : 0 ≤ ι_sd w x₃ := by
      rw [hz3_eq]; exact div_nonneg hw4 (by norm_num)
    have hz32 : ι_sd w x₃ ≤ ι_sd w x₂ := by
      rw [hz3_eq, hz2_eq]; exact le_add_of_nonneg_left (div_nonneg hw3 (by norm_num))
    have hz21 : ι_sd w x₂ ≤ ι_sd w x₁ := by
      rw [hz2_eq, hz1_eq, add_assoc]; exact le_add_of_nonneg_left (div_nonneg hw2 (by norm_num))
    have hz10 : ι_sd w x₁ ≤ ι_sd w x₀ := by
      rw [hz1_eq, hz0_eq]
      simp only [add_assoc]
      exact le_add_of_nonneg_left hw1
    obtain ⟨hP1, hP2, hP3, hP4, hPOff, _⟩ := hPsiEval (ι_sd w) hz3 hz32 hz21 hz10 hz_out
    funext u
    by_cases hu : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hP1, hz0_eq, hz1_eq]; ring
      · rw [hP2, hz1_eq, hz2_eq]; ring
      · rw [hP3, hz2_eq, hz3_eq]; ring
      · rw [hP4, hz3_eq]; ring
    · rw [hPOff u hu, hw_supp' u hu]

  exact ⟨hCont_Ψ, hMaps_ι, hMaps_Ψ, hLeft_Ψι, hRight_ιΨ,
    hBase_ι, hStarGeom_ι, hSimp_ι, hClosedStar_ι⟩


theorem zh_sd_oriented_face_cancel_and_face_bdry : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₀ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      let K₁ := zhSdLoopMan K₀
      let ι_sd := zhSdInclusion K₀
      (∀ q₁ ∈ K₁.tets, ∀ q₂ ∈ K₁.tets, q₁ ≠ q₂ → ∀ a b c : Fin K₁.n,
        ¬ (zhTetHasOrientedFace q₁ a b c = true ∧ zhTetHasOrientedFace q₂ a b c = true)) ∧
      (∀ F : Finset (Fin K₁.n), F.card = 3 → K₁.isSimplexOf F →
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 1 ∨
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2) ∧
      (∀ w ∈ K₁.carrier, ι_sd w ∈ K₀.bdryCarrier ↔ w ∈ K₁.bdryCarrier) :=
by
  
  let evNatList : List (ℕ × ℕ × ℕ × ℕ) :=
    [(0,1,2,3), (0,2,3,1), (0,3,1,2), (1,0,3,2), (1,2,0,3), (1,3,2,0),
     (2,0,1,3), (2,1,3,0), (2,3,0,1), (3,0,2,1), (3,1,0,2), (3,2,1,0)]
  let odNatList : List (ℕ × ℕ × ℕ × ℕ) :=
    [(0,1,3,2), (0,3,2,1), (0,2,1,3), (1,0,2,3), (1,3,0,2), (1,2,3,0),
     (2,0,3,1), (2,3,1,0), (2,1,0,3), (3,0,1,2), (3,2,0,1), (3,1,2,0)]
  let permNatList : List (ℕ × ℕ × ℕ × ℕ) := evNatList ++ odNatList
  let bit4 (i : ℕ) : ℕ :=
    match i with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | _ => 8
  let mP₁ (p : ℕ × ℕ × ℕ × ℕ) : ℕ := bit4 p.1
  let mP₂ (p : ℕ × ℕ × ℕ × ℕ) : ℕ := bit4 p.1 + bit4 p.2.1
  let mP₃ (p : ℕ × ℕ × ℕ × ℕ) : ℕ := bit4 p.1 + bit4 p.2.1 + bit4 p.2.2.1
  let mP₄ (p : ℕ × ℕ × ℕ × ℕ) : ℕ := bit4 p.1 + bit4 p.2.1 + bit4 p.2.2.1 + bit4 p.2.2.2
  let eqP (p q : ℕ × ℕ × ℕ × ℕ) : Bool :=
    Nat.beq p.1 q.1 && Nat.beq p.2.1 q.2.1 && Nat.beq p.2.2.1 q.2.2.1 && Nat.beq p.2.2.2 q.2.2.2
  let cyc3Nat (x y z a b c : ℕ) : Bool :=
    (Nat.beq a x && Nat.beq b y && Nat.beq c z) ||
    (Nat.beq a y && Nat.beq b z && Nat.beq c x) ||
    (Nat.beq a z && Nat.beq b x && Nat.beq c y)
  let ori4Nat (q : ℕ × ℕ × ℕ × ℕ) (a b c : ℕ) : Bool :=
    cyc3Nat q.2.1 q.2.2.1 q.2.2.2 a b c ||
    cyc3Nat q.1 q.2.2.2 q.2.2.1 a b c ||
    cyc3Nat q.1 q.2.1 q.2.2.2 a b c ||
    cyc3Nat q.1 q.2.2.1 q.2.1 a b c

  have hBeqFalse : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

  have hEqP_iff : ∀ p q : ℕ × ℕ × ℕ × ℕ, eqP p q = true ↔ p = q := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    simp [eqP, Nat.beq_eq, and_assoc]

  
  have hPermProps : ∀ p ∈ permNatList,
      p.1 ≤ 3 ∧ p.2.1 ≤ 3 ∧ p.2.2.1 ≤ 3 ∧ p.2.2.2 ≤ 3 ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 ∧
      mP₄ p = 15 := by
    have hB : permNatList.all (fun p =>
        Nat.ble p.1 3 && Nat.ble p.2.1 3 && Nat.ble p.2.2.1 3 && Nat.ble p.2.2.2 3 &&
        !Nat.beq p.1 p.2.1 && !Nat.beq p.1 p.2.2.1 && !Nat.beq p.1 p.2.2.2 &&
        !Nat.beq p.2.1 p.2.2.1 && !Nat.beq p.2.1 p.2.2.2 && !Nat.beq p.2.2.1 p.2.2.2 &&
        Nat.beq (mP₄ p) 15) = true := rfl
    intro p hp
    have h := List.all_eq_true.mp hB p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, hBeqFalse, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hm4⟩
    exact ⟨h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, hm4⟩

  have hEvInj : ∀ p₁ ∈ evNatList, ∀ p₂ ∈ evNatList,
      ((mP₂ p₁ = mP₂ p₂ ∧ mP₃ p₁ = mP₃ p₂) ∨
       (mP₁ p₁ = mP₁ p₂ ∧ mP₃ p₁ = mP₃ p₂) ∨
       (mP₁ p₁ = mP₁ p₂ ∧ mP₂ p₁ = mP₂ p₂)) → p₁ = p₂ := by
    have hB : evNatList.all (fun p₁ => evNatList.all (fun p₂ =>
        !((Nat.beq (mP₂ p₁) (mP₂ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₂ p₁) (mP₂ p₂))) || eqP p₁ p₂)) = true := rfl
    intro p₁ hp₁ p₂ hp₂ hOr
    have h := List.all_eq_true.mp (List.all_eq_true.mp hB p₁ hp₁) p₂ hp₂
    rw [Bool.or_eq_true, Bool.not_eq_true', hEqP_iff] at h
    rcases h with hFalse | hEq
    · exfalso
      have hTrue : ((Nat.beq (mP₂ p₁) (mP₂ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₂ p₁) (mP₂ p₂))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
        rcases hOr with h23 | h13 | h12
        · exact Or.inl (Or.inl h23)
        · exact Or.inl (Or.inr h13)
        · exact Or.inr h12
      rw [hTrue] at hFalse
      exact Bool.false_ne_true hFalse.symm
    · exact hEq

  have hOdInj : ∀ p₁ ∈ odNatList, ∀ p₂ ∈ odNatList,
      ((mP₂ p₁ = mP₂ p₂ ∧ mP₃ p₁ = mP₃ p₂) ∨
       (mP₁ p₁ = mP₁ p₂ ∧ mP₃ p₁ = mP₃ p₂) ∨
       (mP₁ p₁ = mP₁ p₂ ∧ mP₂ p₁ = mP₂ p₂)) → p₁ = p₂ := by
    have hB : odNatList.all (fun p₁ => odNatList.all (fun p₂ =>
        !((Nat.beq (mP₂ p₁) (mP₂ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₂ p₁) (mP₂ p₂))) || eqP p₁ p₂)) = true := rfl
    intro p₁ hp₁ p₂ hp₂ hOr
    have h := List.all_eq_true.mp (List.all_eq_true.mp hB p₁ hp₁) p₂ hp₂
    rw [Bool.or_eq_true, Bool.not_eq_true', hEqP_iff] at h
    rcases h with hFalse | hEq
    · exfalso
      have hTrue : ((Nat.beq (mP₂ p₁) (mP₂ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₃ p₁) (mP₃ p₂)) ||
          (Nat.beq (mP₁ p₁) (mP₁ p₂) && Nat.beq (mP₂ p₁) (mP₂ p₂))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
        rcases hOr with h23 | h13 | h12
        · exact Or.inl (Or.inl h23)
        · exact Or.inl (Or.inr h13)
        · exact Or.inr h12
      rw [hTrue] at hFalse
      exact Bool.false_ne_true hFalse.symm
    · exact hEq

  let idx4 : List ℕ := [0, 1, 2, 3]
  have hChain123Count : ∀ i₀ ∈ idx4, ∀ i₁ ∈ idx4, ∀ i₂ ∈ idx4,
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (permNatList.filter (fun p =>
        Nat.beq (mP₁ p) (bit4 i₀) &&
        Nat.beq (mP₂ p) (bit4 i₀ + bit4 i₁) &&
        Nat.beq (mP₃ p) (bit4 i₀ + bit4 i₁ + bit4 i₂))).length = 1 := by
    have hB : idx4.all (fun i₀ => idx4.all (fun i₁ => idx4.all (fun i₂ =>
        !(!Nat.beq i₀ i₁ && !Nat.beq i₀ i₂ && !Nat.beq i₁ i₂) ||
        Nat.beq (permNatList.filter (fun p =>
          Nat.beq (mP₁ p) (bit4 i₀) &&
          Nat.beq (mP₂ p) (bit4 i₀ + bit4 i₁) &&
          Nat.beq (mP₃ p) (bit4 i₀ + bit4 i₁ + bit4 i₂))).length 1))) = true := rfl
    intro i₀ hi₀ i₁ hi₁ i₂ hi₂ h01 h02 h12
    have hInst := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hB i₀ hi₀) i₁ hi₁) i₂ hi₂
    have hDist : (!Nat.beq i₀ i₁ && !Nat.beq i₀ i₂ && !Nat.beq i₁ i₂) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', hBeqFalse]
      exact ⟨⟨h01, h02⟩, h12⟩
    rw [hDist] at hInst
    simpa [Nat.beq_eq] using hInst

  have hDeg234Count : ∀ p₀ ∈ permNatList,
      (permNatList.filter (fun p =>
        Nat.beq (mP₂ p) (mP₂ p₀) && Nat.beq (mP₃ p) (mP₃ p₀))).length = 2 := by
    have hB : permNatList.all (fun p₀ =>
        Nat.beq (permNatList.filter (fun p =>
          Nat.beq (mP₂ p) (mP₂ p₀) && Nat.beq (mP₃ p) (mP₃ p₀))).length 2) = true := rfl
    intro p₀ hp₀
    simpa [Nat.beq_eq] using List.all_eq_true.mp hB p₀ hp₀

  have hDeg134Count : ∀ p₀ ∈ permNatList,
      (permNatList.filter (fun p =>
        Nat.beq (mP₁ p) (mP₁ p₀) && Nat.beq (mP₃ p) (mP₃ p₀))).length = 2 := by
    have hB : permNatList.all (fun p₀ =>
        Nat.beq (permNatList.filter (fun p =>
          Nat.beq (mP₁ p) (mP₁ p₀) && Nat.beq (mP₃ p) (mP₃ p₀))).length 2) = true := rfl
    intro p₀ hp₀
    simpa [Nat.beq_eq] using List.all_eq_true.mp hB p₀ hp₀

  have hDeg124Count : ∀ p₀ ∈ permNatList,
      (permNatList.filter (fun p =>
        Nat.beq (mP₁ p) (mP₁ p₀) && Nat.beq (mP₂ p) (mP₂ p₀))).length = 2 := by
    have hB : permNatList.all (fun p₀ =>
        Nat.beq (permNatList.filter (fun p =>
          Nat.beq (mP₁ p) (mP₁ p₀) && Nat.beq (mP₂ p) (mP₂ p₀))).length 2) = true := rfl
    intro p₀ hp₀
    simpa [Nat.beq_eq] using List.all_eq_true.mp hB p₀ hp₀

  have hEvOri : ∀ p ∈ evNatList, ori4Nat (0, 1, 2, 3) p.1 p.2.2.1 p.2.1 = true := by
    have hB : evNatList.all (fun p => ori4Nat (0, 1, 2, 3) p.1 p.2.2.1 p.2.1) = true := rfl
    exact List.all_eq_true.mp hB

  have hOdOri : ∀ p ∈ odNatList, ori4Nat (0, 1, 2, 3) p.1 p.2.1 p.2.2.1 = true := by
    have hB : odNatList.all (fun p => ori4Nat (0, 1, 2, 3) p.1 p.2.1 p.2.2.1) = true := rfl
    exact List.all_eq_true.mp hB

  let rks : List ℕ := [1, 2, 3, 4]
  have hRkSep : ∀ ra ∈ rks, ∀ rb ∈ rks, ∀ rc ∈ rks,
      ¬ (ori4Nat (1, 2, 3, 4) ra rb rc = true ∧ ori4Nat (1, 2, 4, 3) ra rb rc = true) ∧
      ((ori4Nat (1, 2, 3, 4) ra rb rc = true ∨ ori4Nat (1, 2, 4, 3) ra rb rc = true) →
       ((ra = 2 ∨ rb = 2 ∨ rc = 2) ∧ (ra = 3 ∨ rb = 3 ∨ rc = 3) ∧ (ra = 4 ∨ rb = 4 ∨ rc = 4)) ∨
       ((ra = 1 ∨ rb = 1 ∨ rc = 1) ∧ (ra = 3 ∨ rb = 3 ∨ rc = 3) ∧ (ra = 4 ∨ rb = 4 ∨ rc = 4)) ∨
       ((ra = 1 ∨ rb = 1 ∨ rc = 1) ∧ (ra = 2 ∨ rb = 2 ∨ rc = 2) ∧ (ra = 4 ∨ rb = 4 ∨ rc = 4)) ∨
       ((ra = 1 ∨ rb = 1 ∨ rc = 1) ∧ (ra = 2 ∨ rb = 2 ∨ rc = 2) ∧ (ra = 3 ∨ rb = 3 ∨ rc = 3))) := by
    have hB : rks.all (fun ra => rks.all (fun rb => rks.all (fun rc =>
        !(ori4Nat (1, 2, 3, 4) ra rb rc && ori4Nat (1, 2, 4, 3) ra rb rc) &&
        (!(ori4Nat (1, 2, 3, 4) ra rb rc || ori4Nat (1, 2, 4, 3) ra rb rc) ||
         (((Nat.beq ra 2 || Nat.beq rb 2 || Nat.beq rc 2) &&
           (Nat.beq ra 3 || Nat.beq rb 3 || Nat.beq rc 3) &&
           (Nat.beq ra 4 || Nat.beq rb 4 || Nat.beq rc 4)) ||
          ((Nat.beq ra 1 || Nat.beq rb 1 || Nat.beq rc 1) &&
           (Nat.beq ra 3 || Nat.beq rb 3 || Nat.beq rc 3) &&
           (Nat.beq ra 4 || Nat.beq rb 4 || Nat.beq rc 4)) ||
          ((Nat.beq ra 1 || Nat.beq rb 1 || Nat.beq rc 1) &&
           (Nat.beq ra 2 || Nat.beq rb 2 || Nat.beq rc 2) &&
           (Nat.beq ra 4 || Nat.beq rb 4 || Nat.beq rc 4)) ||
          ((Nat.beq ra 1 || Nat.beq rb 1 || Nat.beq rc 1) &&
           (Nat.beq ra 2 || Nat.beq rb 2 || Nat.beq rc 2) &&
           (Nat.beq ra 3 || Nat.beq rb 3 || Nat.beq rc 3))))))) = true := rfl
    intro ra hra rb hrb rc hrc
    have hInst := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hB ra hra) rb hrb) rc hrc
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hInst
    rcases hInst with ⟨hNo, hImp⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2] at hNo
      exact Bool.false_ne_true hNo.symm
    · intro hSome
      have hOrTrue : (ori4Nat (1, 2, 3, 4) ra rb rc || ori4Nat (1, 2, 4, 3) ra rb rc) = true := by
        rcases hSome with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hOrTrue] at hImp
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        Nat.beq_eq, or_assoc, and_assoc] at hImp
      exact hImp

  let I4 : Finset ℕ := {0, 1, 2, 3}
  let maskSet (S : Finset ℕ) : ℕ :=
    (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) +
    (if 2 ∈ S then 4 else 0) + (if 3 ∈ S then 8 else 0)
  have hMemI4 : ∀ x : ℕ, x ∈ I4 ↔ x ≤ 3 := by
    intro x
    simp only [I4, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hMaskInsert : ∀ (A : Finset ℕ) (x : ℕ), x ≤ 3 → x ∉ A →
      maskSet (insert x A) = bit4 x + maskSet A := by
    intro A x hx hxA
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
      simp [maskSet, bit4, hxA] <;> omega
  have hMaskEq_iff : ∀ A B : Finset ℕ, A ⊆ I4 → B ⊆ I4 → (maskSet A = maskSet B ↔ A = B) := by
    intro A B hA hB
    constructor
    · intro hEq
      have h0 : 0 ∈ A ↔ 0 ∈ B := by
        by_cases hA0 : 0 ∈ A <;> by_cases hB0 : 0 ∈ B <;> simp only [hA0, hB0]
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA0, hB0, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA0, hB0, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
      have h1 : 1 ∈ A ↔ 1 ∈ B := by
        by_cases hA1 : 1 ∈ A <;> by_cases hB1 : 1 ∈ B <;> simp only [hA1, hB1]
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA1, hB1, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA1, hB1, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
      have h2 : 2 ∈ A ↔ 2 ∈ B := by
        by_cases hA2 : 2 ∈ A <;> by_cases hB2 : 2 ∈ B <;> simp only [hA2, hB2]
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA2, hB2, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA2, hB2, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
      have h3 : 3 ∈ A ↔ 3 ∈ B := by
        by_cases hA3 : 3 ∈ A <;> by_cases hB3 : 3 ∈ B <;> simp only [hA3, hB3]
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA3, hB3, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
        · exfalso; dsimp only [maskSet] at hEq
          simp only [hA3, hB3, ↓reduceIte] at hEq; split_ifs at hEq <;> omega
      ext x
      constructor <;> intro hx
      · have hxle : x ≤ 3 := (hMemI4 x).mp (hA hx)
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
        · exact h0.mp hx
        · exact h1.mp hx
        · exact h2.mp hx
        · exact h3.mp hx
      · have hxle : x ≤ 3 := (hMemI4 x).mp (hB hx)
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
        · exact h0.mpr hx
        · exact h1.mpr hx
        · exact h2.mpr hx
        · exact h3.mpr hx
    · rintro rfl; rfl

  let P₁ (p : ℕ × ℕ × ℕ × ℕ) : Finset ℕ := {p.1}
  let P₂ (p : ℕ × ℕ × ℕ × ℕ) : Finset ℕ := {p.1, p.2.1}
  let P₃ (p : ℕ × ℕ × ℕ × ℕ) : Finset ℕ := {p.1, p.2.1, p.2.2.1}
  let P₄ (p : ℕ × ℕ × ℕ × ℕ) : Finset ℕ := {p.1, p.2.1, p.2.2.1, p.2.2.2}
  have hP_props : ∀ p ∈ permNatList,
      P₁ p ⊆ I4 ∧ P₂ p ⊆ I4 ∧ P₃ p ⊆ I4 ∧ P₄ p = I4 ∧
      P₁ p ⊆ P₂ p ∧ P₂ p ⊆ P₃ p ∧ P₃ p ⊆ P₄ p ∧
      (P₁ p).card = 1 ∧ (P₂ p).card = 2 ∧ (P₃ p).card = 3 ∧ (P₄ p).card = 4 ∧
      maskSet (P₁ p) = mP₁ p ∧ maskSet (P₂ p) = mP₂ p ∧ maskSet (P₃ p) = mP₃ p := by
    intro p hp
    obtain ⟨h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, hm4⟩ := hPermProps p hp
    have hSub4 : P₄ p ⊆ I4 := by
      intro x hx
      simp only [P₄, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hMemI4]
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hSub12 : P₁ p ⊆ P₂ p := by
      intro x hx; simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      exact Or.inl hx
    have hSub23 : P₂ p ⊆ P₃ p := by
      intro x hx; simp only [P₂, P₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hSub34 : P₃ p ⊆ P₄ p := by
      intro x hx; simp only [P₃, P₄, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hm1 : maskSet (P₁ p) = mP₁ p := by
      change maskSet (insert p.1 ∅) = bit4 p.1
      rw [hMaskInsert ∅ p.1 h0 (Finset.notMem_empty _)]
      simp [maskSet]
    have hm2 : maskSet (P₂ p) = mP₂ p := by
      have hEq : P₂ p = insert p.2.1 {p.1} := by ext x; simp [P₂, or_comm]
      rw [hEq, hMaskInsert {p.1} p.2.1 h1 (by simp [h01.symm]), hm1]
      dsimp [mP₁, mP₂]; omega
    have hm3 : maskSet (P₃ p) = mP₃ p := by
      have hEq : P₃ p = insert p.2.2.1 (P₂ p) := by
        ext x; simp only [P₂, P₃, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hEq, hMaskInsert (P₂ p) p.2.2.1 h2 (by simp [P₂, h02.symm, h12.symm]), hm2]
      dsimp [mP₂, mP₃]; omega
    have hm4' : maskSet (P₄ p) = maskSet I4 := by
      have hEq : P₄ p = insert p.2.2.2 (P₃ p) := by
        ext x; simp only [P₃, P₄, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hI4_mask : maskSet I4 = 15 := by decide
      rw [hEq, hMaskInsert (P₃ p) p.2.2.2 h3 (by simp [P₃, h03.symm, h13.symm, h23.symm]),
        hm3, hI4_mask, ← hm4]
      dsimp [mP₃, mP₄]; omega
    have hP4_eq : P₄ p = I4 := (hMaskEq_iff (P₄ p) I4 hSub4 Finset.Subset.rfl).mp hm4'
    have hc1 : (P₁ p).card = 1 := Finset.card_singleton p.1
    have hc2 : (P₂ p).card = 2 := Finset.card_pair h01
    have hc3 : (P₃ p).card = 3 := by
      have hEq : P₃ p = insert p.2.2.1 (P₂ p) := by
        ext x; simp only [P₂, P₃, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hEq, Finset.card_insert_of_notMem (by simp [P₂, h02.symm, h12.symm]), hc2]
    have hc4 : (P₄ p).card = 4 := by
      rw [hP4_eq]; decide
    exact ⟨hSub12.trans (hSub23.trans (hSub34.trans hSub4)),
      hSub23.trans (hSub34.trans hSub4), hSub34.trans hSub4, hP4_eq,
      hSub12, hSub23, hSub34, hc1, hc2, hc3, hc4, hm1, hm2, hm3⟩

  
  intro N_base M_carr M_bdry K₀ hValid₀
  dsimp only
  let D₀ : CombMan3 := zhToDummyCombMan K₀
  let K₁ : ZHLoopMan3 N_base := zhSdLoopMan K₀
  let ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := zhSdInclusion K₀
  rcases hValid₀ with ⟨_, hNodup₀, hCard4₀, _, hOri₀, _, hFaceDeg₀, _, _, _, _, _⟩

  
  let rk (u : Fin K₁.n) : ℕ := (sdSimplexDef D₀ u).card
  have hSimpInj : Function.Injective (sdSimplexDef D₀) :=
    Subtype.val_injective.comp (sdVertEquiv D₀).symm.injective
  have hSimpProps : ∀ u : Fin K₁.n,
      (sdSimplexDef D₀ u).Nonempty ∧ ∃ t ∈ K₀.tets, sdSimplexDef D₀ u ⊆ tetFinset t := by
    intro u
    exact (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2
  have hMkSimp : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
      sdSimplexDef D₀ (sdMkInTet D₀ t ht s) = s := by
    intro t ht s hs_ne hs_sub
    have hs_mem : s ∈ sdVertFinset D₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
    simp only [sdMkInTet, sdSimplexDef, hs_mem, ↓reduceDIte, Equiv.symm_apply_apply]

  
  let tetIdx (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (i : ℕ) : Fin K₀.n :=
    match i with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2.1
    | _ => t.2.2.2
  have hImageI4 : ∀ t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
      Finset.image (tetIdx t) I4 = tetFinset t := by
    intro t
    ext v
    simp only [I4, tetFinset, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [tetIdx]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
  have hTetIdxInjOn : ∀ t ∈ K₀.tets, Set.InjOn (tetIdx t) ↑I4 := by
    intro t ht
    apply Finset.injOn_of_card_image_eq
    rw [hImageI4 t, hCard4₀ t ht]
    decide
  have hImageEq_iff : ∀ t ∈ K₀.tets, ∀ A B : Finset ℕ, A ⊆ I4 → B ⊆ I4 →
      (Finset.image (tetIdx t) A = Finset.image (tetIdx t) B ↔ A = B) := by
    intro t ht A B hA hB
    have hInj := hTetIdxInjOn t ht
    constructor
    · intro hEq
      ext i
      constructor <;> intro hi
      · have hmem : tetIdx t i ∈ Finset.image (tetIdx t) B :=
          hEq ▸ Finset.mem_image_of_mem (tetIdx t) hi
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hmem
        exact hInj (hA hi) (hB hj) hij.symm ▸ hj
      · have hmem : tetIdx t i ∈ Finset.image (tetIdx t) A :=
          hEq.symm ▸ Finset.mem_image_of_mem (tetIdx t) hi
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hmem
        exact hInj (hB hi) (hA hj) hij.symm ▸ hj
    · rintro rfl; rfl

  
  let u₁ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) : Fin K₁.n :=
    sdMkInTet D₀ t ht {tetIdx t p.1}
  let u₂ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) : Fin K₁.n :=
    sdMkInTet D₀ t ht {tetIdx t p.1, tetIdx t p.2.1}
  let u₃ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) : Fin K₁.n :=
    sdMkInTet D₀ t ht {tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1}
  let u₄ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) : Fin K₁.n :=
    sdMkInTet D₀ t ht {tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1, tetIdx t p.2.2.2}
  let emitEv (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) :=
    (u₁ t ht p, u₂ t ht p, u₃ t ht p, u₄ t ht p)
  let emitOd (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) :=
    (u₁ t ht p, u₂ t ht p, u₄ t ht p, u₃ t ht p)
  let chainSet (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
      (p : ℕ × ℕ × ℕ × ℕ) : Finset (Fin K₁.n) :=
    {u₁ t ht p, u₂ t ht p, u₃ t ht p, u₄ t ht p}
  have hEmitEq : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets),
      sdTetEmit D₀ t ht = evNatList.map (emitEv t ht) ++ odNatList.map (emitOd t ht) :=
    fun _ _ => rfl

  have hU_props : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets),
      ∀ p ∈ permNatList,
        sdSimplexDef D₀ (u₁ t ht p) = Finset.image (tetIdx t) (P₁ p) ∧
        sdSimplexDef D₀ (u₂ t ht p) = Finset.image (tetIdx t) (P₂ p) ∧
        sdSimplexDef D₀ (u₃ t ht p) = Finset.image (tetIdx t) (P₃ p) ∧
        sdSimplexDef D₀ (u₄ t ht p) = tetFinset t ∧
        rk (u₁ t ht p) = 1 ∧ rk (u₂ t ht p) = 2 ∧ rk (u₃ t ht p) = 3 ∧ rk (u₄ t ht p) = 4 := by
    intro t ht p hp
    obtain ⟨hS1, hS2, hS3, hP4, _, _, _, hc1, hc2, hc3, hc4, _, _, _⟩ := hP_props p hp
    have hInj := hTetIdxInjOn t ht
    have hIm1 : ({tetIdx t p.1} : Finset (Fin K₀.n)) = Finset.image (tetIdx t) (P₁ p) := by
      simp [P₁]
    have hIm2 : ({tetIdx t p.1, tetIdx t p.2.1} : Finset (Fin K₀.n)) =
        Finset.image (tetIdx t) (P₂ p) := by
      simp [P₂]
    have hIm3 : ({tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1} : Finset (Fin K₀.n)) =
        Finset.image (tetIdx t) (P₃ p) := by
      simp [P₃]
    have hIm4 : ({tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1, tetIdx t p.2.2.2} :
        Finset (Fin K₀.n)) = tetFinset t := by
      calc ({tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1, tetIdx t p.2.2.2} : Finset (Fin K₀.n))
          = Finset.image (tetIdx t) (P₄ p) := by simp [P₄]
        _ = Finset.image (tetIdx t) I4 := by rw [hP4]
        _ = tetFinset t := hImageI4 t
    have hSub1 : Finset.image (tetIdx t) (P₁ p) ⊆ tetFinset t :=
      hImageI4 t ▸ Finset.image_subset_image hS1
    have hSub2 : Finset.image (tetIdx t) (P₂ p) ⊆ tetFinset t :=
      hImageI4 t ▸ Finset.image_subset_image hS2
    have hSub3 : Finset.image (tetIdx t) (P₃ p) ⊆ tetFinset t :=
      hImageI4 t ▸ Finset.image_subset_image hS3
    have hCardIm1 : (Finset.image (tetIdx t) (P₁ p)).card = 1 := by
      rw [Finset.card_image_of_injOn (hInj.mono hS1), hc1]
    have hCardIm2 : (Finset.image (tetIdx t) (P₂ p)).card = 2 := by
      rw [Finset.card_image_of_injOn (hInj.mono hS2), hc2]
    have hCardIm3 : (Finset.image (tetIdx t) (P₃ p)).card = 3 := by
      rw [Finset.card_image_of_injOn (hInj.mono hS3), hc3]
    have hSimp1 : sdSimplexDef D₀ (u₁ t ht p) = Finset.image (tetIdx t) (P₁ p) := by
      dsimp only [u₁]; rw [hIm1]
      exact hMkSimp t ht _ (Finset.card_pos.mp (by omega)) hSub1
    have hSimp2 : sdSimplexDef D₀ (u₂ t ht p) = Finset.image (tetIdx t) (P₂ p) := by
      dsimp only [u₂]; rw [hIm2]
      exact hMkSimp t ht _ (Finset.card_pos.mp (by omega)) hSub2
    have hSimp3 : sdSimplexDef D₀ (u₃ t ht p) = Finset.image (tetIdx t) (P₃ p) := by
      dsimp only [u₃]; rw [hIm3]
      exact hMkSimp t ht _ (Finset.card_pos.mp (by omega)) hSub3
    have hSimp4 : sdSimplexDef D₀ (u₄ t ht p) = tetFinset t := by
      dsimp only [u₄]; rw [hIm4]
      exact hMkSimp t ht _ (Finset.card_pos.mp (by have := hCard4₀ t ht; omega)) Finset.Subset.rfl
    refine ⟨hSimp1, hSimp2, hSimp3, hSimp4, ?_, ?_, ?_, ?_⟩
    · dsimp only [rk]; rw [hSimp1, hCardIm1]
    · dsimp only [rk]; rw [hSimp2, hCardIm2]
    · dsimp only [rk]; rw [hSimp3, hCardIm3]
    · dsimp only [rk]; rw [hSimp4, hCard4₀ t ht]

  
  
  
  have hCycPushFromNat : ∀ {n : ℕ} (g : ℕ → Fin n) (x y z a b c : ℕ),
      cyc3Nat x y z a b c = true →
      zhEvenCycle3 (g x) (g y) (g z) (g a) (g b) (g c) = true := by
    intro n g x y z a b c h
    simp only [cyc3Nat, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [zhEvenCycle3, decide_eq_true_eq]
    rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp
  have hOriPushFromNat : ∀ {n : ℕ} (g : ℕ → Fin n) (q : ℕ × ℕ × ℕ × ℕ) (a b c : ℕ),
      ori4Nat q a b c = true →
      zhTetHasOrientedFace (g q.1, g q.2.1, g q.2.2.1, g q.2.2.2) (g a) (g b) (g c) = true := by
    intro n g q a b c h
    simp only [ori4Nat, Bool.or_eq_true] at h
    simp only [zhTetHasOrientedFace, Bool.or_eq_true]
    rcases h with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (hCycPushFromNat g _ _ _ _ _ _ h1)))
    · exact Or.inl (Or.inl (Or.inr (hCycPushFromNat g _ _ _ _ _ _ h2)))
    · exact Or.inl (Or.inr (hCycPushFromNat g _ _ _ _ _ _ h3))
    · exact Or.inr (hCycPushFromNat g _ _ _ _ _ _ h4)
  have hCycPushToNat : ∀ {n : ℕ} (g : Fin n → ℕ) (x y z a b c : Fin n),
      zhEvenCycle3 x y z a b c = true →
      (a ∈ ({x, y, z} : Finset (Fin n)) ∧
       b ∈ ({x, y, z} : Finset (Fin n)) ∧
       c ∈ ({x, y, z} : Finset (Fin n))) ∧
      cyc3Nat (g x) (g y) (g z) (g a) (g b) (g c) = true := by
    intro n g x y z a b c h
    simp only [zhEvenCycle3, decide_eq_true_eq] at h
    simp only [cyc3Nat, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  have hOriPushToNat : ∀ {n : ℕ} (g : Fin n → ℕ) (q : Fin n × Fin n × Fin n × Fin n) (a b c : Fin n),
      zhTetHasOrientedFace q a b c = true →
      (a ∈ tetFinset q ∧ b ∈ tetFinset q ∧ c ∈ tetFinset q) ∧
      ori4Nat (g q.1, g q.2.1, g q.2.2.1, g q.2.2.2) (g a) (g b) (g c) = true := by
    intro n g q a b c h
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at h
    simp only [ori4Nat, Bool.or_eq_true]
    rcases h with ((h1 | h2) | h3) | h4
    · obtain ⟨⟨ha, hb, hc⟩, hcNat⟩ := hCycPushToNat g _ _ _ _ _ _ h1
      refine ⟨⟨?_, ?_, ?_⟩, Or.inl (Or.inl (Or.inl hcNat))⟩ <;>
        (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢; tauto)
    · obtain ⟨⟨ha, hb, hc⟩, hcNat⟩ := hCycPushToNat g _ _ _ _ _ _ h2
      refine ⟨⟨?_, ?_, ?_⟩, Or.inl (Or.inl (Or.inr hcNat))⟩ <;>
        (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢; tauto)
    · obtain ⟨⟨ha, hb, hc⟩, hcNat⟩ := hCycPushToNat g _ _ _ _ _ _ h3
      refine ⟨⟨?_, ?_, ?_⟩, Or.inl (Or.inr hcNat)⟩ <;>
        (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢; tauto)
    · obtain ⟨⟨ha, hb, hc⟩, hcNat⟩ := hCycPushToNat g _ _ _ _ _ _ h4
      refine ⟨⟨?_, ?_, ?_⟩, Or.inr hcNat⟩ <;>
        (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢; tauto)

  have hTetFinsetEv : ∀ t ht p, tetFinset (emitEv t ht p) = chainSet t ht p := by
    intro t ht p
    ext w
    simp only [tetFinset, emitEv, chainSet, Finset.mem_insert, Finset.mem_singleton]

  have hTetFinsetOd : ∀ t ht p, tetFinset (emitOd t ht p) = chainSet t ht p := by
    intro t ht p
    ext w
    simp only [tetFinset, emitOd, chainSet, Finset.mem_insert, Finset.mem_singleton]
    tauto

  have hPart1 : ∀ q₁ ∈ K₁.tets, ∀ q₂ ∈ K₁.tets, q₁ ≠ q₂ → ∀ a b c : Fin K₁.n,
      ¬ (zhTetHasOrientedFace q₁ a b c = true ∧ zhTetHasOrientedFace q₂ a b c = true) := by
    rintro q₁ hq₁ q₂ hq₂ hq_ne a b c ⟨hOri₁, hOri₂⟩
    obtain ⟨⟨t₁, ht₁⟩, _, hq₁_emit⟩ := List.mem_flatMap.mp hq₁
    obtain ⟨⟨t₂, ht₂⟩, _, hq₂_emit⟩ := List.mem_flatMap.mp hq₂
    dsimp only at hq₁_emit hq₂_emit
    change q₁ ∈ sdTetEmit D₀ t₁ ht₁ at hq₁_emit
    change q₂ ∈ sdTetEmit D₀ t₂ ht₂ at hq₂_emit
    rw [hEmitEq t₁ ht₁, List.mem_append] at hq₁_emit
    rw [hEmitEq t₂ ht₂, List.mem_append] at hq₂_emit
    obtain ⟨⟨ha₁, hb₁, hc₁⟩, hNat₁⟩ := hOriPushToNat rk q₁ a b c hOri₁
    obtain ⟨⟨ha₂, hb₂, hc₂⟩, hNat₂⟩ := hOriPushToNat rk q₂ a b c hOri₂
    have hex₁ : ∃ p₁ ∈ permNatList, tetFinset q₁ = chainSet t₁ ht₁ p₁ ∧
        ((p₁ ∈ evNatList ∧ q₁ = emitEv t₁ ht₁ p₁ ∧ ori4Nat (1, 2, 3, 4) (rk a) (rk b) (rk c) = true) ∨
         (p₁ ∈ odNatList ∧ q₁ = emitOd t₁ ht₁ p₁ ∧ ori4Nat (1, 2, 4, 3) (rk a) (rk b) (rk c) = true)) := by
      rcases hq₁_emit with hEv | hOd
      · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hEv
        have hp₁_perm : p₁ ∈ permNatList := List.mem_append_left _ hp₁
        obtain ⟨_, _, _, _, hr1, hr2, hr3, hr4⟩ := hU_props t₁ ht₁ p₁ hp₁_perm
        dsimp only [emitEv] at hNat₁
        rw [hr1, hr2, hr3, hr4] at hNat₁
        exact ⟨p₁, hp₁_perm, rfl, Or.inl ⟨hp₁, rfl, hNat₁⟩⟩
      · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hOd
        have hp₁_perm : p₁ ∈ permNatList := List.mem_append_right _ hp₁
        obtain ⟨_, _, _, _, hr1, hr2, hr3, hr4⟩ := hU_props t₁ ht₁ p₁ hp₁_perm
        dsimp only [emitOd] at hNat₁
        rw [hr1, hr2, hr3, hr4] at hNat₁
        exact ⟨p₁, hp₁_perm, hTetFinsetOd t₁ ht₁ p₁, Or.inr ⟨hp₁, rfl, hNat₁⟩⟩
    have hex₂ : ∃ p₂ ∈ permNatList, tetFinset q₂ = chainSet t₂ ht₂ p₂ ∧
        ((p₂ ∈ evNatList ∧ q₂ = emitEv t₂ ht₂ p₂ ∧ ori4Nat (1, 2, 3, 4) (rk a) (rk b) (rk c) = true) ∨
         (p₂ ∈ odNatList ∧ q₂ = emitOd t₂ ht₂ p₂ ∧ ori4Nat (1, 2, 4, 3) (rk a) (rk b) (rk c) = true)) := by
      rcases hq₂_emit with hEv | hOd
      · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hEv
        have hp₂_perm : p₂ ∈ permNatList := List.mem_append_left _ hp₂
        obtain ⟨_, _, _, _, hr1, hr2, hr3, hr4⟩ := hU_props t₂ ht₂ p₂ hp₂_perm
        dsimp only [emitEv] at hNat₂
        rw [hr1, hr2, hr3, hr4] at hNat₂
        exact ⟨p₂, hp₂_perm, rfl, Or.inl ⟨hp₂, rfl, hNat₂⟩⟩
      · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hOd
        have hp₂_perm : p₂ ∈ permNatList := List.mem_append_right _ hp₂
        obtain ⟨_, _, _, _, hr1, hr2, hr3, hr4⟩ := hU_props t₂ ht₂ p₂ hp₂_perm
        dsimp only [emitOd] at hNat₂
        rw [hr1, hr2, hr3, hr4] at hNat₂
        exact ⟨p₂, hp₂_perm, hTetFinsetOd t₂ ht₂ p₂, Or.inr ⟨hp₂, rfl, hNat₂⟩⟩
    obtain ⟨p₁, hp₁_perm, hTF₁, hBr₁⟩ := hex₁
    obtain ⟨p₂, hp₂_perm, hTF₂, hBr₂⟩ := hex₂
    obtain ⟨hS1₁, hS2₁, hS3₁, hS4₁, hrk1₁, hrk2₁, hrk3₁, hrk4₁⟩ := hU_props t₁ ht₁ p₁ hp₁_perm
    obtain ⟨hS1₂, hS2₂, hS3₂, hS4₂, hrk1₂, hrk2₂, hrk3₂, hrk4₂⟩ := hU_props t₂ ht₂ p₂ hp₂_perm
    have hRkMem : ∀ w ∈ chainSet t₁ ht₁ p₁, rk w ∈ rks := by
      intro w hw
      simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [hrk1₁]; simp [rks]
      · rw [hrk2₁]; simp [rks]
      · rw [hrk3₁]; simp [rks]
      · rw [hrk4₁]; simp [rks]
    have hra : rk a ∈ rks := hRkMem a (hTF₁ ▸ ha₁)
    have hrb : rk b ∈ rks := hRkMem b (hTF₁ ▸ hb₁)
    have hrc : rk c ∈ rks := hRkMem c (hTF₁ ▸ hc₁)
    obtain ⟨hNoBoth, hImpTriples⟩ := hRkSep (rk a) hra (rk b) hrb (rk c) hrc
    have hSamePar : (p₁ ∈ evNatList ∧ p₂ ∈ evNatList ∧
        q₁ = emitEv t₁ ht₁ p₁ ∧ q₂ = emitEv t₂ ht₂ p₂) ∨
        (p₁ ∈ odNatList ∧ p₂ ∈ odNatList ∧
        q₁ = emitOd t₁ ht₁ p₁ ∧ q₂ = emitOd t₂ ht₂ p₂) := by
      rcases hBr₁ with ⟨hp₁_ev, hq₁_eq, hO1⟩ | ⟨hp₁_od, hq₁_eq, hO1⟩ <;>
        rcases hBr₂ with ⟨hp₂_ev, hq₂_eq, hO2⟩ | ⟨hp₂_od, hq₂_eq, hO2⟩
      · exact Or.inl ⟨hp₁_ev, hp₂_ev, hq₁_eq, hq₂_eq⟩
      · exact absurd ⟨hO1, hO2⟩ hNoBoth
      · exact absurd ⟨hO2, hO1⟩ hNoBoth
      · exact Or.inr ⟨hp₁_od, hp₂_od, hq₁_eq, hq₂_eq⟩
    have hSomeOri : ori4Nat (1, 2, 3, 4) (rk a) (rk b) (rk c) = true ∨
        ori4Nat (1, 2, 4, 3) (rk a) (rk b) (rk c) = true := by
      rcases hBr₁ with ⟨_, _, hO⟩ | ⟨_, _, hO⟩
      · exact Or.inl hO
      · exact Or.inr hO
    have hTriples := hImpTriples hSomeOri
    have hMatchRk : ∀ r : ℕ, (rk a = r ∨ rk b = r ∨ rk c = r) →
        ∃ w : Fin K₁.n, w ∈ chainSet t₁ ht₁ p₁ ∧ w ∈ chainSet t₂ ht₂ p₂ ∧ rk w = r := by
      intro r hr
      rcases hr with hr | hr | hr
      · exact ⟨a, hTF₁ ▸ ha₁, hTF₂ ▸ ha₂, hr⟩
      · exact ⟨b, hTF₁ ▸ hb₁, hTF₂ ▸ hb₂, hr⟩
      · exact ⟨c, hTF₁ ▸ hc₁, hTF₂ ▸ hc₂, hr⟩
    have hEqSimp1 : (rk a = 1 ∨ rk b = 1 ∨ rk c = 1) →
        Finset.image (tetIdx t₁) (P₁ p₁) = Finset.image (tetIdx t₂) (P₁ p₂) := by
      intro h1
      obtain ⟨w, hw₁, hw₂, hrw⟩ := hMatchRk 1 h1
      simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      have hw_u₁ : w = u₁ t₁ ht₁ p₁ := by
        rcases hw₁ with h | h | h | h
        · exact h
        · exfalso; rw [h, hrk2₁] at hrw; omega
        · exfalso; rw [h, hrk3₁] at hrw; omega
        · exfalso; rw [h, hrk4₁] at hrw; omega
      have hw_v₁ : w = u₁ t₂ ht₂ p₂ := by
        rcases hw₂ with h | h | h | h
        · exact h
        · exfalso; rw [h, hrk2₂] at hrw; omega
        · exfalso; rw [h, hrk3₂] at hrw; omega
        · exfalso; rw [h, hrk4₂] at hrw; omega
      rw [← hS1₁, ← hw_u₁, hw_v₁, hS1₂]
    have hEqSimp2 : (rk a = 2 ∨ rk b = 2 ∨ rk c = 2) →
        Finset.image (tetIdx t₁) (P₂ p₁) = Finset.image (tetIdx t₂) (P₂ p₂) := by
      intro h2
      obtain ⟨w, hw₁, hw₂, hrw⟩ := hMatchRk 2 h2
      simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      have hw_u₂ : w = u₂ t₁ ht₁ p₁ := by
        rcases hw₁ with h | h | h | h
        · exfalso; rw [h, hrk1₁] at hrw; omega
        · exact h
        · exfalso; rw [h, hrk3₁] at hrw; omega
        · exfalso; rw [h, hrk4₁] at hrw; omega
      have hw_v₂ : w = u₂ t₂ ht₂ p₂ := by
        rcases hw₂ with h | h | h | h
        · exfalso; rw [h, hrk1₂] at hrw; omega
        · exact h
        · exfalso; rw [h, hrk3₂] at hrw; omega
        · exfalso; rw [h, hrk4₂] at hrw; omega
      rw [← hS2₁, ← hw_u₂, hw_v₂, hS2₂]
    have hEqSimp3 : (rk a = 3 ∨ rk b = 3 ∨ rk c = 3) →
        Finset.image (tetIdx t₁) (P₃ p₁) = Finset.image (tetIdx t₂) (P₃ p₂) := by
      intro h3
      obtain ⟨w, hw₁, hw₂, hrw⟩ := hMatchRk 3 h3
      simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      have hw_u₃ : w = u₃ t₁ ht₁ p₁ := by
        rcases hw₁ with h | h | h | h
        · exfalso; rw [h, hrk1₁] at hrw; omega
        · exfalso; rw [h, hrk2₁] at hrw; omega
        · exact h
        · exfalso; rw [h, hrk4₁] at hrw; omega
      have hw_v₃ : w = u₃ t₂ ht₂ p₂ := by
        rcases hw₂ with h | h | h | h
        · exfalso; rw [h, hrk1₂] at hrw; omega
        · exfalso; rw [h, hrk2₂] at hrw; omega
        · exact h
        · exfalso; rw [h, hrk4₂] at hrw; omega
      rw [← hS3₁, ← hw_u₃, hw_v₃, hS3₂]
    have hEqSimp4 : (rk a = 4 ∨ rk b = 4 ∨ rk c = 4) → tetFinset t₁ = tetFinset t₂ := by
      intro h4
      obtain ⟨w, hw₁, hw₂, hrw⟩ := hMatchRk 4 h4
      simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      have hw_u₄ : w = u₄ t₁ ht₁ p₁ := by
        rcases hw₁ with h | h | h | h
        · exfalso; rw [h, hrk1₁] at hrw; omega
        · exfalso; rw [h, hrk2₁] at hrw; omega
        · exfalso; rw [h, hrk3₁] at hrw; omega
        · exact h
      have hw_v₄ : w = u₄ t₂ ht₂ p₂ := by
        rcases hw₂ with h | h | h | h
        · exfalso; rw [h, hrk1₂] at hrw; omega
        · exfalso; rw [h, hrk2₂] at hrw; omega
        · exfalso; rw [h, hrk3₂] at hrw; omega
        · exact h
      rw [← hS4₁, ← hw_u₄, hw_v₄, hS4₂]
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      obtain ⟨hSub1₁, hSub2₁, hSub3₁, _, _, _, _, _, _, _, _, hm1₁, hm2₁, hm3₁⟩ := hP_props p₁ hp₁_perm
      obtain ⟨hSub1₂, hSub2₂, hSub3₂, _, _, _, _, _, _, _, _, hm1₂, hm2₂, hm3₂⟩ := hP_props p₂ hp₂_perm
      have hmEq1 : (rk a = 1 ∨ rk b = 1 ∨ rk c = 1) → mP₁ p₁ = mP₁ p₂ := by
        intro h1
        have hP := (hImageEq_iff t₁ ht₁ _ _ hSub1₁ hSub1₂).mp (hEqSimp1 h1)
        rw [← hm1₁, ← hm1₂, hP]
      have hmEq2 : (rk a = 2 ∨ rk b = 2 ∨ rk c = 2) → mP₂ p₁ = mP₂ p₂ := by
        intro h2
        have hP := (hImageEq_iff t₁ ht₁ _ _ hSub2₁ hSub2₂).mp (hEqSimp2 h2)
        rw [← hm2₁, ← hm2₂, hP]
      have hmEq3 : (rk a = 3 ∨ rk b = 3 ∨ rk c = 3) → mP₃ p₁ = mP₃ p₂ := by
        intro h3
        have hP := (hImageEq_iff t₁ ht₁ _ _ hSub3₁ hSub3₂).mp (hEqSimp3 h3)
        rw [← hm3₁, ← hm3₂, hP]
      have hTwoMasks : (mP₂ p₁ = mP₂ p₂ ∧ mP₃ p₁ = mP₃ p₂) ∨
          (mP₁ p₁ = mP₁ p₂ ∧ mP₃ p₁ = mP₃ p₂) ∨
          (mP₁ p₁ = mP₁ p₂ ∧ mP₂ p₁ = mP₂ p₂) := by
        rcases hTriples with ⟨h2, h3, _⟩ | ⟨h1, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨hmEq2 h2, hmEq3 h3⟩
        · exact Or.inr (Or.inl ⟨hmEq1 h1, hmEq3 h3⟩)
        · exact Or.inr (Or.inr ⟨hmEq1 h1, hmEq2 h2⟩)
        · exact Or.inr (Or.inr ⟨hmEq1 h1, hmEq2 h2⟩)
      rcases hSamePar with ⟨hp₁_ev, hp₂_ev, hq₁_eq, hq₂_eq⟩ | ⟨hp₁_od, hp₂_od, hq₁_eq, hq₂_eq⟩
      · have hp_eq : p₁ = p₂ := hEvInj p₁ hp₁_ev p₂ hp₂_ev hTwoMasks
        exact hq_ne (by rw [hq₁_eq, hq₂_eq, hp_eq])
      · have hp_eq : p₁ = p₂ := hOdInj p₁ hp₁_od p₂ hp₂_od hTwoMasks
        exact hq_ne (by rw [hq₁_eq, hq₂_eq, hp_eq])
    · have hNo4 : ¬ (rk a = 4 ∨ rk b = 4 ∨ rk c = 4) := by
        intro h4
        exact ht_eq (List.inj_on_of_nodup_map hNodup₀ ht₁ ht₂ (hEqSimp4 h4))
      have h123 : (rk a = 1 ∨ rk b = 1 ∨ rk c = 1) ∧
          (rk a = 2 ∨ rk b = 2 ∨ rk c = 2) ∧
          (rk a = 3 ∨ rk b = 3 ∨ rk c = 3) := by
        rcases hTriples with ⟨_, _, h4⟩ | ⟨_, _, h4⟩ | ⟨_, _, h4⟩ | ⟨h1, h2, h3⟩
        · exact absurd h4 hNo4
        · exact absurd h4 hNo4
        · exact absurd h4 hNo4
        · exact ⟨h1, h2, h3⟩
      let x₀ := tetIdx t₁ p₁.1; let x₁ := tetIdx t₁ p₁.2.1; let x₂ := tetIdx t₁ p₁.2.2.1
      let y₀ := tetIdx t₂ p₂.1; let y₁ := tetIdx t₂ p₂.2.1; let y₂ := tetIdx t₂ p₂.2.2.1
      obtain ⟨hp1_0, hp1_1, hp1_2, _, hp1_01, hp1_02, _, hp1_12, _, _, _⟩ := hPermProps p₁ hp₁_perm
      have hInj₁ := hTetIdxInjOn t₁ ht₁
      have hx01 : x₀ ≠ x₁ := fun h => hp1_01 (hInj₁ ((hMemI4 _).mpr hp1_0) ((hMemI4 _).mpr hp1_1) h)
      have hx02 : x₀ ≠ x₂ := fun h => hp1_02 (hInj₁ ((hMemI4 _).mpr hp1_0) ((hMemI4 _).mpr hp1_2) h)
      have hx12 : x₁ ≠ x₂ := fun h => hp1_12 (hInj₁ ((hMemI4 _).mpr hp1_1) ((hMemI4 _).mpr hp1_2) h)
      have hSet1 : ({x₀} : Finset (Fin K₀.n)) = {y₀} := by
        simpa [P₁, x₀, y₀] using hEqSimp1 h123.1
      have hSet2 : ({x₀, x₁} : Finset (Fin K₀.n)) = {y₀, y₁} := by
        simpa [P₂, x₀, x₁, y₀, y₁] using hEqSimp2 h123.2.1
      have hSet3 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) = {y₀, y₁, y₂} := by
        simpa [P₃, x₀, x₁, x₂, y₀, y₁, y₂] using hEqSimp3 h123.2.2
      have hxy0 : x₀ = y₀ := Finset.singleton_injective hSet1
      have hxy1 : x₁ = y₁ := by
        have hmem : x₁ ∈ ({y₀, y₁} : Finset (Fin K₀.n)) := hSet2 ▸ by simp
        rw [← hxy0, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hx01.symm
      have hxy2 : x₂ = y₂ := by
        have hmem : x₂ ∈ ({y₀, y₁, y₂} : Finset (Fin K₀.n)) := hSet3 ▸ by simp
        rw [← hxy0, ← hxy1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd h.symm hx02
        · exact absurd h.symm hx12
        · exact h
      rcases hSamePar with ⟨hp₁_ev, hp₂_ev, _, _⟩ | ⟨hp₁_od, hp₂_od, _, _⟩
      · have hPar₁ : zhTetHasOrientedFace t₁ x₀ x₂ x₁ = true :=
          hOriPushFromNat (tetIdx t₁) (0, 1, 2, 3) p₁.1 p₁.2.2.1 p₁.2.1 (hEvOri p₁ hp₁_ev)
        have hPar₂ : zhTetHasOrientedFace t₂ y₀ y₂ y₁ = true :=
          hOriPushFromNat (tetIdx t₂) (0, 1, 2, 3) p₂.1 p₂.2.2.1 p₂.2.1 (hEvOri p₂ hp₂_ev)
        rw [← hxy0, ← hxy1, ← hxy2] at hPar₂
        exact hOri₀ t₁ ht₁ t₂ ht₂ ht_eq x₀ x₂ x₁ ⟨hPar₁, hPar₂⟩
      · have hPar₁ : zhTetHasOrientedFace t₁ x₀ x₁ x₂ = true :=
          hOriPushFromNat (tetIdx t₁) (0, 1, 2, 3) p₁.1 p₁.2.1 p₁.2.2.1 (hOdOri p₁ hp₁_od)
        have hPar₂ : zhTetHasOrientedFace t₂ y₀ y₁ y₂ = true :=
          hOriPushFromNat (tetIdx t₂) (0, 1, 2, 3) p₂.1 p₂.2.1 p₂.2.2.1 (hOdOri p₂ hp₂_od)
        rw [← hxy0, ← hxy1, ← hxy2] at hPar₂
        exact hOri₀ t₁ ht₁ t₂ ht₂ ht_eq x₀ x₁ x₂ ⟨hPar₁, hPar₂⟩

  
  
  
  have hMapEmit : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets),
      (sdTetEmit D₀ t ht).map tetFinset = permNatList.map (chainSet t ht) := by
    intro t ht
    rw [hEmitEq t ht, List.map_append, List.map_map, List.map_map]
    dsimp only [permNatList]
    rw [List.map_append]
    have h1 : evNatList.map (tetFinset ∘ emitEv t ht) = evNatList.map (chainSet t ht) :=
      List.map_congr_left (fun p _ => hTetFinsetEv t ht p)
    have h2 : odNatList.map (tetFinset ∘ emitOd t ht) = odNatList.map (chainSet t ht) :=
      List.map_congr_left (fun p _ => hTetFinsetOd t ht p)
    rw [h1, h2]

  have hFilterDecomp : ∀ F : Finset (Fin K₁.n),
      (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length =
      (D₀.tets.attach.map (fun x =>
        (permNatList.filter (fun p => decide (F ⊆ chainSet x.1 x.2 p))).length)).sum := by
    intro F
    change ((D₀.tets.attach.flatMap (fun x => sdTetEmit D₀ x.1 x.2)).filter
      (fun q => decide (F ⊆ tetFinset q))).length = _
    rw [List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    rintro ⟨t, ht⟩ _
    let predS : Finset (Fin K₁.n) → Bool := fun S => decide (F ⊆ S)
    calc ((sdTetEmit D₀ t ht).filter (predS ∘ tetFinset)).length
        = (((sdTetEmit D₀ t ht).filter (predS ∘ tetFinset)).map tetFinset).length :=
          (List.length_map _).symm
      _ = (((sdTetEmit D₀ t ht).map tetFinset).filter predS).length := by
          rw [← List.filter_map]
      _ = ((permNatList.map (chainSet t ht)).filter predS).length := by
          rw [hMapEmit t ht]
      _ = (((permNatList.filter (predS ∘ chainSet t ht)).map (chainSet t ht))).length := by
          rw [List.filter_map]
      _ = (permNatList.filter (fun p => decide (F ⊆ chainSet t ht p))).length :=
          List.length_map _

  have hSumZero : ∀ {α : Type} (L : List α) (g : α → ℕ),
      (∀ x ∈ L, g x = 0) → (L.map g).sum = 0 := by
    intro α L g hZero
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hZero hd (by simp), ih (fun x hx => hZero x (List.mem_cons_of_mem hd hx))]

  have hSumSpike : ∀ {α : Type} (L : List α) (x₀ : α) (g : α → ℕ),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x ≠ x₀ → g x = 0) → (L.map g).sum = g x₀ := by
    intro α L x₀ g hNodup hx₀ hZero
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      obtain ⟨hhd_not_mem, htl_nodup⟩ := List.nodup_cons.mp hNodup
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx₀ with rfl | hx₀_tl
      · rw [hSumZero tl g (fun y hy => hZero y (List.mem_cons_of_mem _ hy)
          (fun hEq => hhd_not_mem (hEq ▸ hy))), Nat.add_zero]
      · have hhd_ne : hd ≠ x₀ := fun hEq => hhd_not_mem (hEq ▸ hx₀_tl)
        rw [hZero hd (by simp) hhd_ne, zero_add]
        exact ih htl_nodup hx₀_tl (fun y hy hne => hZero y (List.mem_cons_of_mem hd hy) hne)

  have hSumIndFilter : ∀ {α : Type} (L : List α) (P : α → Bool),
      (L.map (fun x => if P x then 1 else 0)).sum = (L.filter P).length := by
    intro α L P
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hP : P hd <;> simp [ih, Nat.add_comm]

  have hPmapEqMap : ∀ {α β : Type} (L : List α) (P : α → Prop) (f : α → β)
      (H : ∀ a ∈ L, P a), List.pmap (fun a _ => f a) L H = L.map f := by
    intro α β L P f H
    induction L with
    | nil => rfl
    | cons hd tl ih => simp only [List.pmap, List.map_cons, ih]

  
  have hDegChain123 : ∀ (v₁ v₂ v₃ : Fin K₁.n),
      rk v₁ = 1 → rk v₂ = 2 → rk v₃ = 3 →
      sdSimplexDef D₀ v₁ ⊆ sdSimplexDef D₀ v₂ →
      sdSimplexDef D₀ v₂ ⊆ sdSimplexDef D₀ v₃ →
      (K₁.tets.filter (fun q => decide (({v₁, v₂, v₃} : Finset (Fin K₁.n)) ⊆ tetFinset q))).length =
      (K₀.tets.filter (fun t => decide (sdSimplexDef D₀ v₃ ⊆ tetFinset t))).length := by
    intro v₁ v₂ v₃ hr1 hr2 hr3 h12 h23
    let F : Finset (Fin K₁.n) := {v₁, v₂, v₃}
    let s₁ := sdSimplexDef D₀ v₁
    let s₂ := sdSimplexDef D₀ v₂
    let s₃ := sdSimplexDef D₀ v₃
    rw [hFilterDecomp F]
    have hLocal : ∀ x : {t // t ∈ D₀.tets},
        (permNatList.filter (fun p => decide (F ⊆ chainSet x.1 x.2 p))).length =
        if decide (s₃ ⊆ tetFinset x.1) then 1 else 0 := by
      rintro ⟨t, ht⟩
      by_cases hs₃_sub : s₃ ⊆ tetFinset t
      · simp only [decide_eq_true hs₃_sub, ↓reduceIte]
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, s₁ = {x₀} := Finset.card_eq_one.mp hr1
        have hNot21 : ¬ (s₂ ⊆ {x₀}) := by
          intro h; have := Finset.card_le_card h; simp only [Finset.card_singleton] at this
          have hc2 : s₂.card = 2 := hr2; omega
        obtain ⟨x₁, hx₁_mem, hx₁_not⟩ := Finset.not_subset.mp hNot21
        have hx₀₁_ne : x₀ ≠ x₁ := fun h => hx₁_not (by simp [h])
        have hs₂_eq : s₂ = {x₀, x₁} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact h12 (by change z ∈ s₁; rw [hx₀]; simp)
            · exact hx₁_mem
          · rw [Finset.card_pair hx₀₁_ne]; exact le_of_eq hr2
        have hNot32 : ¬ (s₃ ⊆ {x₀, x₁}) := by
          intro h; have := Finset.card_le_card h
          rw [Finset.card_pair hx₀₁_ne] at this
          have hc3 : s₃.card = 3 := hr3; omega
        obtain ⟨x₂, hx₂_mem, hx₂_not⟩ := Finset.not_subset.mp hNot32
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_not
        rcases hx₂_not with ⟨hx₂₀, hx₂₁⟩
        have hs₃_eq : s₃ = {x₀, x₁, x₂} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact h23 (by change z ∈ s₂; rw [hs₂_eq]; simp)
            · exact h23 hx₁_mem
            · exact hx₂_mem
          · have hcard3 : ({x₀, x₁, x₂} : Finset (Fin K₀.n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hx₀₁_ne, Ne.symm hx₂₀]),
                Finset.card_pair (Ne.symm hx₂₁)]
            rw [hcard3]; exact le_of_eq hr3
        have hx₀_in : x₀ ∈ Finset.image (tetIdx t) I4 :=
          hImageI4 t ▸ hs₃_sub (hs₃_eq ▸ by simp)
        have hx₁_in : x₁ ∈ Finset.image (tetIdx t) I4 :=
          hImageI4 t ▸ hs₃_sub (hs₃_eq ▸ by simp)
        have hx₂_in : x₂ ∈ Finset.image (tetIdx t) I4 :=
          hImageI4 t ▸ hs₃_sub (hs₃_eq ▸ by simp)
        obtain ⟨i₀, hi₀_I4, hfi₀⟩ := Finset.mem_image.mp hx₀_in
        obtain ⟨i₁, hi₁_I4, hfi₁⟩ := Finset.mem_image.mp hx₁_in
        obtain ⟨i₂, hi₂_I4, hfi₂⟩ := Finset.mem_image.mp hx₂_in
        have hi₀_le : i₀ ≤ 3 := (hMemI4 i₀).mp hi₀_I4
        have hi₁_le : i₁ ≤ 3 := (hMemI4 i₁).mp hi₁_I4
        have hi₂_le : i₂ ≤ 3 := (hMemI4 i₂).mp hi₂_I4
        have hi₀₁ : i₀ ≠ i₁ := fun h => hx₀₁_ne (by rw [← hfi₀, ← hfi₁, h])
        have hi₀₂ : i₀ ≠ i₂ := fun h => Ne.symm hx₂₀ (by rw [← hfi₀, ← hfi₂, h])
        have hi₁₂ : i₁ ≠ i₂ := fun h => Ne.symm hx₂₁ (by rw [← hfi₁, ← hfi₂, h])
        have hMaskQ1 : maskSet {i₀} = bit4 i₀ := by
          change maskSet (insert i₀ ∅) = bit4 i₀
          rw [hMaskInsert ∅ i₀ hi₀_le (Finset.notMem_empty _)]; simp [maskSet]
        have hMaskQ2 : maskSet {i₀, i₁} = bit4 i₀ + bit4 i₁ := by
          rw [hMaskInsert {i₁} i₀ hi₀_le (by simp [hi₀₁]),
            show maskSet {i₁} = bit4 i₁ from by
              change maskSet (insert i₁ ∅) = bit4 i₁
              rw [hMaskInsert ∅ i₁ hi₁_le (Finset.notMem_empty _)]; simp [maskSet]]
        have hMaskQ3 : maskSet {i₀, i₁, i₂} = bit4 i₀ + bit4 i₁ + bit4 i₂ := by
          have hEqQ3 : ({i₀, i₁, i₂} : Finset ℕ) = insert i₂ {i₀, i₁} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hEqQ3, hMaskInsert {i₀, i₁} i₂ hi₂_le (by simp [hi₀₂.symm, hi₁₂.symm]), hMaskQ2]
          omega
        have hSubQ1 : ({i₀} : Finset ℕ) ⊆ I4 := Finset.singleton_subset_iff.mpr hi₀_I4
        have hSubQ2 : ({i₀, i₁} : Finset ℕ) ⊆ I4 :=
          Finset.insert_subset_iff.mpr ⟨hi₀_I4, Finset.singleton_subset_iff.mpr hi₁_I4⟩
        have hSubQ3 : ({i₀, i₁, i₂} : Finset ℕ) ⊆ I4 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hFilterEq : permNatList.filter (fun p => decide (F ⊆ chainSet t ht p)) =
            permNatList.filter (fun p =>
              Nat.beq (mP₁ p) (bit4 i₀) &&
              Nat.beq (mP₂ p) (bit4 i₀ + bit4 i₁) &&
              Nat.beq (mP₃ p) (bit4 i₀ + bit4 i₁ + bit4 i₂)) := by
          apply List.filter_congr
          intro p hp
          obtain ⟨hSubP1, hSubP2, hSubP3, _, _, _, _, _, _, _, _, hmP1, hmP2, hmP3⟩ := hP_props p hp
          obtain ⟨hU1, hU2, hU3, _, hrU1, hrU2, hrU3, hrU4⟩ := hU_props t ht p hp
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq]
          constructor
          · intro hSubF
            have hv1 : v₁ ∈ chainSet t ht p := hSubF (by simp [F])
            have hv2 : v₂ ∈ chainSet t ht p := hSubF (by simp [F])
            have hv3 : v₃ ∈ chainSet t ht p := hSubF (by simp [F])
            simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2 hv3
            have heq1 : v₁ = u₁ t ht p := by
              rcases hv1 with h | h | h | h
              · exact h
              · exfalso; have h' := congrArg rk h; rw [hr1, hrU2] at h'; omega
              · exfalso; have h' := congrArg rk h; rw [hr1, hrU3] at h'; omega
              · exfalso; have h' := congrArg rk h; rw [hr1, hrU4] at h'; omega
            have heq2 : v₂ = u₂ t ht p := by
              rcases hv2 with h | h | h | h
              · exfalso; have h' := congrArg rk h; rw [hr2, hrU1] at h'; omega
              · exact h
              · exfalso; have h' := congrArg rk h; rw [hr2, hrU3] at h'; omega
              · exfalso; have h' := congrArg rk h; rw [hr2, hrU4] at h'; omega
            have heq3 : v₃ = u₃ t ht p := by
              rcases hv3 with h | h | h | h
              · exfalso; have h' := congrArg rk h; rw [hr3, hrU1] at h'; omega
              · exfalso; have h' := congrArg rk h; rw [hr3, hrU2] at h'; omega
              · exact h
              · exfalso; have h' := congrArg rk h; rw [hr3, hrU4] at h'; omega
            have hIm1 : Finset.image (tetIdx t) (P₁ p) = Finset.image (tetIdx t) {i₀} := by
              rw [← hU1, ← heq1, show sdSimplexDef D₀ v₁ = s₁ from rfl, hx₀, ← hfi₀]; simp
            have hIm2 : Finset.image (tetIdx t) (P₂ p) = Finset.image (tetIdx t) {i₀, i₁} := by
              rw [← hU2, ← heq2, show sdSimplexDef D₀ v₂ = s₂ from rfl, hs₂_eq, ← hfi₀, ← hfi₁]
              simp
            have hIm3 : Finset.image (tetIdx t) (P₃ p) = Finset.image (tetIdx t) {i₀, i₁, i₂} := by
              rw [← hU3, ← heq3, show sdSimplexDef D₀ v₃ = s₃ from rfl, hs₃_eq,
                ← hfi₀, ← hfi₁, ← hfi₂]; simp
            have hP1 := (hImageEq_iff t ht _ _ hSubP1 hSubQ1).mp hIm1
            have hP2 := (hImageEq_iff t ht _ _ hSubP2 hSubQ2).mp hIm2
            have hP3 := (hImageEq_iff t ht _ _ hSubP3 hSubQ3).mp hIm3
            exact ⟨⟨by rw [← hmP1, hP1, hMaskQ1], by rw [← hmP2, hP2, hMaskQ2]⟩,
              by rw [← hmP3, hP3, hMaskQ3]⟩
          · rintro ⟨⟨hm1_eq, hm2_eq⟩, hm3_eq⟩
            have hP1 : P₁ p = {i₀} :=
              (hMaskEq_iff _ _ hSubP1 hSubQ1).mp (by rw [hmP1, hMaskQ1, hm1_eq])
            have hP2 : P₂ p = {i₀, i₁} :=
              (hMaskEq_iff _ _ hSubP2 hSubQ2).mp (by rw [hmP2, hMaskQ2, hm2_eq])
            have hP3 : P₃ p = {i₀, i₁, i₂} :=
              (hMaskEq_iff _ _ hSubP3 hSubQ3).mp (by rw [hmP3, hMaskQ3, hm3_eq])
            have hv1 : v₁ = u₁ t ht p := hSimpInj (by
              rw [hU1, hP1, show sdSimplexDef D₀ v₁ = s₁ from rfl, hx₀, ← hfi₀]; simp)
            have hv2 : v₂ = u₂ t ht p := hSimpInj (by
              rw [hU2, hP2, show sdSimplexDef D₀ v₂ = s₂ from rfl, hs₂_eq, ← hfi₀, ← hfi₁]; simp)
            have hv3 : v₃ = u₃ t ht p := hSimpInj (by
              rw [hU3, hP3, show sdSimplexDef D₀ v₃ = s₃ from rfl, hs₃_eq, ← hfi₀, ← hfi₁, ← hfi₂]
              simp)
            intro w hw
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [chainSet, Finset.mem_insert, Finset.mem_singleton]
            rcases hw with rfl | rfl | rfl
            · exact Or.inl hv1
            · exact Or.inr (Or.inl hv2)
            · exact Or.inr (Or.inr (Or.inl hv3))
        rw [hFilterEq]
        have hi₀_idx : i₀ ∈ idx4 := by
          rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3) with rfl | rfl | rfl | rfl <;>
            simp [idx4]
        have hi₁_idx : i₁ ∈ idx4 := by
          rcases (by omega : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3) with rfl | rfl | rfl | rfl <;>
            simp [idx4]
        have hi₂_idx : i₂ ∈ idx4 := by
          rcases (by omega : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3) with rfl | rfl | rfl | rfl <;>
            simp [idx4]
        exact hChain123Count i₀ hi₀_idx i₁ hi₁_idx i₂ hi₂_idx hi₀₁ hi₀₂ hi₁₂
      · simp only [decide_eq_false hs₃_sub, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp
        simp only [decide_eq_true_eq]
        intro hSubF
        apply hs₃_sub
        have hv₃ : v₃ ∈ chainSet t ht p := hSubF (by simp [F])
        obtain ⟨hU1, hU2, hU3, hU4, _, _, _, _⟩ := hU_props t ht p hp
        obtain ⟨hSubP1, hSubP2, hSubP3, _, _, _, _, _, _, _, _, _, _, _⟩ := hP_props p hp
        simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hv₃
        rcases hv₃ with h | h | h | h
        · change sdSimplexDef D₀ v₃ ⊆ _; rw [h, hU1, ← hImageI4 t]; exact Finset.image_subset_image hSubP1
        · change sdSimplexDef D₀ v₃ ⊆ _; rw [h, hU2, ← hImageI4 t]; exact Finset.image_subset_image hSubP2
        · change sdSimplexDef D₀ v₃ ⊆ _; rw [h, hU3, ← hImageI4 t]; exact Finset.image_subset_image hSubP3
        · change sdSimplexDef D₀ v₃ ⊆ _; rw [h, hU4]
    have hMapEq : D₀.tets.attach.map (fun x =>
        (permNatList.filter (fun p => decide (F ⊆ chainSet x.1 x.2 p))).length) =
        D₀.tets.map (fun t => if decide (s₃ ⊆ tetFinset t) then 1 else 0) := by
      calc D₀.tets.attach.map (fun x =>
            (permNatList.filter (fun p => decide (F ⊆ chainSet x.1 x.2 p))).length)
          = D₀.tets.attach.map (fun x => if decide (s₃ ⊆ tetFinset x.1) then 1 else 0) :=
            List.map_congr_left (fun x _ => hLocal x)
        _ = D₀.tets.map (fun t => if decide (s₃ ⊆ tetFinset t) then 1 else 0) := by
            rw [List.map_attach_eq_pmap]
            exact hPmapEqMap D₀.tets _ (fun t => if decide (s₃ ⊆ tetFinset t) then 1 else 0) _
    rw [hMapEq]
    exact hSumIndFilter K₀.tets (fun t => decide (s₃ ⊆ tetFinset t))

  
  have hSubsets3Of4 : ∀ {α : Type} [DecidableEq α] (a b c d : α) (F : Finset α),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      F.card = 3 → F ⊆ {a, b, c, d} →
      F = {b, c, d} ∨ F = {a, c, d} ∨ F = {a, b, d} ∨ F = {a, b, c} := by
    intro α _ a b c d F hab hac had hbc hbd hcd hcard hsub
    have hc_bcd : ({b, c, d} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have hc_acd : ({a, c, d} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
    have hc_abd : ({a, b, d} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
    have hc_abc : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    by_cases ha : a ∈ F
    · by_cases hb : b ∈ F
      · by_cases hc : c ∈ F
        · right; right; right
          exact (Finset.eq_of_subset_of_card_le
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption)
            (by rw [hcard, hc_abc])).symm
        · right; right; left
          exact Finset.eq_of_subset_of_card_le
            (by intro z hz; have hz4 := hsub hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
                rcases hz4 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd hz hc
                · exact Or.inr (Or.inr rfl))
            (by rw [hcard, hc_abd])
      · right; left
        exact Finset.eq_of_subset_of_card_le
          (by intro z hz; have hz4 := hsub hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
              rcases hz4 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hz hb
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl))
          (by rw [hcard, hc_acd])
    · left
      exact Finset.eq_of_subset_of_card_le
        (by intro z hz; have hz4 := hsub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact absurd hz ha
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl))
        (by rw [hcard, hc_bcd])

  
  have hClassifyFace : ∀ (F : Finset (Fin K₁.n)) (q₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      F.card = 3 → q₀ ∈ K₁.tets → F ⊆ tetFinset q₀ →
      ((K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2) ∨
      (∃ v₁ v₂ v₃ : Fin K₁.n,
        F = {v₁, v₂, v₃} ∧ rk v₁ = 1 ∧ rk v₂ = 2 ∧ rk v₃ = 3 ∧
        sdSimplexDef D₀ v₁ ⊆ sdSimplexDef D₀ v₂ ∧
        sdSimplexDef D₀ v₂ ⊆ sdSimplexDef D₀ v₃ ∧
        K₀.isSimplexOf (sdSimplexDef D₀ v₃) ∧
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length =
          (K₀.tets.filter (fun t => decide (sdSimplexDef D₀ v₃ ⊆ tetFinset t))).length) := by
    intro F q₀ hF_card hq₀ hF_sub
    obtain ⟨⟨t₀, ht₀⟩, ht₀_att, hq₀_emit⟩ := List.mem_flatMap.mp hq₀
    dsimp only at hq₀_emit
    change q₀ ∈ sdTetEmit D₀ t₀ ht₀ at hq₀_emit
    have hTF_mem : tetFinset q₀ ∈ permNatList.map (chainSet t₀ ht₀) := by
      rw [← hMapEmit t₀ ht₀]; exact List.mem_map_of_mem hq₀_emit
    obtain ⟨p₀, hp₀, hTF_eq⟩ := List.mem_map.mp hTF_mem
    rw [← hTF_eq] at hF_sub
    obtain ⟨hS1₀, hS2₀, hS3₀, hS4₀, hr1₀, hr2₀, hr3₀, hr4₀⟩ := hU_props t₀ ht₀ p₀ hp₀
    obtain ⟨hSubP1₀, hSubP2₀, hSubP3₀, _, hP12₀, hP23₀, _, _, _, _, _, hmP1₀, hmP2₀, hmP3₀⟩ :=
      hP_props p₀ hp₀
    let u10 := u₁ t₀ ht₀ p₀; let u20 := u₂ t₀ ht₀ p₀
    let u30 := u₃ t₀ ht₀ p₀; let u40 := u₄ t₀ ht₀ p₀
    have hF_sub' : F ⊆ {u10, u20, u30, u40} := hF_sub
    have hu12 : u10 ≠ u20 := fun h => by have h' := congrArg rk h; rw [hr1₀, hr2₀] at h'; omega
    have hu13 : u10 ≠ u30 := fun h => by have h' := congrArg rk h; rw [hr1₀, hr3₀] at h'; omega
    have hu14 : u10 ≠ u40 := fun h => by have h' := congrArg rk h; rw [hr1₀, hr4₀] at h'; omega
    have hu23 : u20 ≠ u30 := fun h => by have h' := congrArg rk h; rw [hr2₀, hr3₀] at h'; omega
    have hu24 : u20 ≠ u40 := fun h => by have h' := congrArg rk h; rw [hr2₀, hr4₀] at h'; omega
    have hu34 : u30 ≠ u40 := fun h => by have h' := congrArg rk h; rw [hr3₀, hr4₀] at h'; omega
    have hNodupAtt : D₀.tets.attach.Nodup :=
      List.nodup_attach.mpr (List.Nodup.of_map tetFinset hNodup₀)
    have hSpikeAtT0 : u40 ∈ F →
        (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length =
        (permNatList.filter (fun p => decide (F ⊆ chainSet t₀ ht₀ p))).length := by
      intro hu4_F
      rw [hFilterDecomp F]
      refine hSumSpike D₀.tets.attach ⟨t₀, ht₀⟩ _ hNodupAtt ht₀_att ?_
      rintro ⟨t, ht⟩ _ hne
      have ht_ne : t ≠ t₀ := fun h => hne (Subtype.ext h)
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      simp only [decide_eq_true_eq]
      intro hSub
      have hu4_in : u40 ∈ chainSet t ht p := hSub hu4_F
      obtain ⟨_, _, _, hS4, hr1, hr2, hr3, _⟩ := hU_props t ht p hp
      simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hu4_in
      have hu4_eq : u40 = u₄ t ht p := by
        rcases hu4_in with h | h | h | h
        · exfalso; have h' := congrArg rk h; rw [hr4₀, hr1] at h'; omega
        · exfalso; have h' := congrArg rk h; rw [hr4₀, hr2] at h'; omega
        · exfalso; have h' := congrArg rk h; rw [hr4₀, hr3] at h'; omega
        · exact h
      have hTF_same : tetFinset t₀ = tetFinset t := by
        dsimp only [u40] at hu4_eq
        rw [← hS4₀, ← hS4, hu4_eq]
      exact ht_ne (List.inj_on_of_nodup_map hNodup₀ ht ht₀ hTF_same.symm)
    have hMatchInT0 : ∀ p ∈ permNatList,
        u₄ t₀ ht₀ p = u40 ∧
        (u10 ∈ chainSet t₀ ht₀ p ↔ mP₁ p = mP₁ p₀) ∧
        (u20 ∈ chainSet t₀ ht₀ p ↔ mP₂ p = mP₂ p₀) ∧
        (u30 ∈ chainSet t₀ ht₀ p ↔ mP₃ p = mP₃ p₀) := by
      intro p hp
      obtain ⟨hS1, hS2, hS3, hS4, hr1, hr2, hr3, hr4⟩ := hU_props t₀ ht₀ p hp
      obtain ⟨hSubP1, hSubP2, hSubP3, _, _, _, _, _, _, _, _, hmP1, hmP2, hmP3⟩ := hP_props p hp
      have h4_eq : u₄ t₀ ht₀ p = u40 := hSimpInj (by rw [hS4, hS4₀])
      have h1_iff : u10 ∈ chainSet t₀ ht₀ p ↔ mP₁ p = mP₁ p₀ := by
        constructor
        · intro hmem
          simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hmem
          have heq : u10 = u₁ t₀ ht₀ p := by
            rcases hmem with h | h | h | h
            · exact h
            · exfalso; have h' := congrArg rk h; rw [hr1₀, hr2] at h'; omega
            · exfalso; have h' := congrArg rk h; rw [hr1₀, hr3] at h'; omega
            · exfalso; have h' := congrArg rk h; rw [hr1₀, hr4] at h'; omega
          have hP := (hImageEq_iff t₀ ht₀ _ _ hSubP1 hSubP1₀).mp
            (by dsimp only [u10] at heq; rw [← hS1, ← hS1₀, heq])
          rw [← hmP1, ← hmP1₀, hP]
        · intro hm
          have hP := (hMaskEq_iff _ _ hSubP1 hSubP1₀).mp (by rw [hmP1, hmP1₀, hm])
          have heq : u10 = u₁ t₀ ht₀ p := hSimpInj (by rw [hS1₀, hS1, hP])
          simp [chainSet, heq]
      have h2_iff : u20 ∈ chainSet t₀ ht₀ p ↔ mP₂ p = mP₂ p₀ := by
        constructor
        · intro hmem
          simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hmem
          have heq : u20 = u₂ t₀ ht₀ p := by
            rcases hmem with h | h | h | h
            · exfalso; have h' := congrArg rk h; rw [hr2₀, hr1] at h'; omega
            · exact h
            · exfalso; have h' := congrArg rk h; rw [hr2₀, hr3] at h'; omega
            · exfalso; have h' := congrArg rk h; rw [hr2₀, hr4] at h'; omega
          have hP := (hImageEq_iff t₀ ht₀ _ _ hSubP2 hSubP2₀).mp
            (by dsimp only [u20] at heq; rw [← hS2, ← hS2₀, heq])
          rw [← hmP2, ← hmP2₀, hP]
        · intro hm
          have hP := (hMaskEq_iff _ _ hSubP2 hSubP2₀).mp (by rw [hmP2, hmP2₀, hm])
          have heq : u20 = u₂ t₀ ht₀ p := hSimpInj (by rw [hS2₀, hS2, hP])
          simp [chainSet, heq]
      have h3_iff : u30 ∈ chainSet t₀ ht₀ p ↔ mP₃ p = mP₃ p₀ := by
        constructor
        · intro hmem
          simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hmem
          have heq : u30 = u₃ t₀ ht₀ p := by
            rcases hmem with h | h | h | h
            · exfalso; have h' := congrArg rk h; rw [hr3₀, hr1] at h'; omega
            · exfalso; have h' := congrArg rk h; rw [hr3₀, hr2] at h'; omega
            · exact h
            · exfalso; have h' := congrArg rk h; rw [hr3₀, hr4] at h'; omega
          have hP := (hImageEq_iff t₀ ht₀ _ _ hSubP3 hSubP3₀).mp
            (by dsimp only [u30] at heq; rw [← hS3, ← hS3₀, heq])
          rw [← hmP3, ← hmP3₀, hP]
        · intro hm
          have hP := (hMaskEq_iff _ _ hSubP3 hSubP3₀).mp (by rw [hmP3, hmP3₀, hm])
          have heq : u30 = u₃ t₀ ht₀ p := hSimpInj (by rw [hS3₀, hS3, hP])
          simp [chainSet, heq]
      exact ⟨h4_eq, h1_iff, h2_iff, h3_iff⟩
    rcases hSubsets3Of4 u10 u20 u30 u40 F hu12 hu13 hu14 hu23 hu24 hu34 hF_card hF_sub' with
      rfl | rfl | rfl | rfl
    · left
      rw [hSpikeAtT0 (by simp)]
      have hCon : permNatList.filter (fun p =>
          decide (({u20, u30, u40} : Finset (Fin K₁.n)) ⊆ chainSet t₀ ht₀ p)) =
          permNatList.filter (fun p => Nat.beq (mP₂ p) (mP₂ p₀) && Nat.beq (mP₃ p) (mP₃ p₀)) := by
        apply List.filter_congr
        intro p hp
        obtain ⟨h4_eq, _, h2_iff, h3_iff⟩ := hMatchInT0 p hp
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        rw [h2_iff, h3_iff]
        have hu4_mem : u40 ∈ chainSet t₀ ht₀ p := by simp [chainSet, h4_eq]
        exact ⟨fun ⟨h2, h3, _⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨h2, h3, hu4_mem⟩⟩
      rw [hCon]
      exact hDeg234Count p₀ hp₀
    · left
      rw [hSpikeAtT0 (by simp)]
      have hCon : permNatList.filter (fun p =>
          decide (({u10, u30, u40} : Finset (Fin K₁.n)) ⊆ chainSet t₀ ht₀ p)) =
          permNatList.filter (fun p => Nat.beq (mP₁ p) (mP₁ p₀) && Nat.beq (mP₃ p) (mP₃ p₀)) := by
        apply List.filter_congr
        intro p hp
        obtain ⟨h4_eq, h1_iff, _, h3_iff⟩ := hMatchInT0 p hp
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        rw [h1_iff, h3_iff]
        have hu4_mem : u40 ∈ chainSet t₀ ht₀ p := by simp [chainSet, h4_eq]
        exact ⟨fun ⟨h1, h3, _⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h3, hu4_mem⟩⟩
      rw [hCon]
      exact hDeg134Count p₀ hp₀
    · left
      rw [hSpikeAtT0 (by simp)]
      have hCon : permNatList.filter (fun p =>
          decide (({u10, u20, u40} : Finset (Fin K₁.n)) ⊆ chainSet t₀ ht₀ p)) =
          permNatList.filter (fun p => Nat.beq (mP₁ p) (mP₁ p₀) && Nat.beq (mP₂ p) (mP₂ p₀)) := by
        apply List.filter_congr
        intro p hp
        obtain ⟨h4_eq, h1_iff, h2_iff, _⟩ := hMatchInT0 p hp
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        rw [h1_iff, h2_iff]
        have hu4_mem : u40 ∈ chainSet t₀ ht₀ p := by simp [chainSet, h4_eq]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hu4_mem⟩⟩
      rw [hCon]
      exact hDeg124Count p₀ hp₀
    · right
      have hSub12 : sdSimplexDef D₀ u10 ⊆ sdSimplexDef D₀ u20 := by
        rw [hS1₀, hS2₀]; exact Finset.image_subset_image hP12₀
      have hSub23 : sdSimplexDef D₀ u20 ⊆ sdSimplexDef D₀ u30 := by
        rw [hS2₀, hS3₀]; exact Finset.image_subset_image hP23₀
      have hSimp3 : K₀.isSimplexOf (sdSimplexDef D₀ u30) := by
        refine ⟨(hSimpProps u30).1, t₀, ht₀, ?_⟩
        rw [hS3₀, ← hImageI4 t₀]
        exact Finset.image_subset_image hSubP3₀
      exact ⟨u10, u20, u30, rfl, hr1₀, hr2₀, hr3₀, hSub12, hSub23, hSimp3,
        hDegChain123 u10 u20 u30 hr1₀ hr2₀ hr3₀ hSub12 hSub23⟩

  have hPart2 : ∀ F : Finset (Fin K₁.n), F.card = 3 → K₁.isSimplexOf F →
      (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 1 ∨
      (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length = 2 := by
    rintro F hF_card ⟨_, q₀, hq₀, hF_sub⟩
    rcases hClassifyFace F q₀ hF_card hq₀ hF_sub with hLen2 |
      ⟨v₁, v₂, v₃, _, _, _, hr3, _, _, hSimp3, hLenEq⟩
    · exact Or.inr hLen2
    · rw [hLenEq]
      exact hFaceDeg₀ (sdSimplexDef D₀ v₃) hr3 hSimp3

  have hBdryChain : ∀ F : Finset (Fin K₁.n), K₁.isBdryFace F ↔
      ∃ v₁ v₂ v₃ : Fin K₁.n,
        F = {v₁, v₂, v₃} ∧ rk v₁ = 1 ∧ rk v₂ = 2 ∧ rk v₃ = 3 ∧
        sdSimplexDef D₀ v₁ ⊆ sdSimplexDef D₀ v₂ ∧
        sdSimplexDef D₀ v₂ ⊆ sdSimplexDef D₀ v₃ ∧
        K₀.isBdryFace (sdSimplexDef D₀ v₃) := by
    intro F
    constructor
    · rintro ⟨hF_card, hLen1⟩
      have hPos : 0 < (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length := by omega
      obtain ⟨q₀, hq₀, hF_sub_dec⟩ := List.length_filter_pos_iff.mp hPos
      have hF_sub : F ⊆ tetFinset q₀ := of_decide_eq_true hF_sub_dec
      rcases hClassifyFace F q₀ hF_card hq₀ hF_sub with hLen2 |
        ⟨v₁, v₂, v₃, hF_eq, hr1, hr2, hr3, h12, h23, _, hLenEq⟩
      · omega
      · rw [hLen1] at hLenEq
        exact ⟨v₁, v₂, v₃, hF_eq, hr1, hr2, hr3, h12, h23, ⟨hr3, hLenEq.symm⟩⟩
    · rintro ⟨v₁, v₂, v₃, rfl, hr1, hr2, hr3, h12, h23, ⟨hs₃_card, hs₃_len1⟩⟩
      have hv12 : v₁ ≠ v₂ := fun h => by have h' := congrArg rk h; rw [hr1, hr2] at h'; omega
      have hv13 : v₁ ≠ v₃ := fun h => by have h' := congrArg rk h; rw [hr1, hr3] at h'; omega
      have hv23 : v₂ ≠ v₃ := fun h => by have h' := congrArg rk h; rw [hr2, hr3] at h'; omega
      have hCard3 : ({v₁, v₂, v₃} : Finset (Fin K₁.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
      refine ⟨hCard3, ?_⟩
      rw [hDegChain123 v₁ v₂ v₃ hr1 hr2 hr3 h12 h23]
      exact hs₃_len1

  
  
  
  have hBaryProps : ∀ u : Fin K₁.n,
      (∀ i : Fin K₀.n, 0 ≤ simpBarycenter K₀.n (sdSimplexDef D₀ u) i) ∧
      (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef D₀ u) i = 1) := by
    intro u
    let s := sdSimplexDef D₀ u
    have hs : s.Nonempty := (hSimpProps u).1
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    constructor
    · intro i
      dsimp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hs_pos)
      · exact le_rfl
    · dsimp only [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div, div_self (ne_of_gt hs_pos)]

  have hPart3 : ∀ w ∈ K₁.carrier, ι_sd w ∈ K₀.bdryCarrier ↔ w ∈ K₁.bdryCarrier := by
    rintro w ⟨q₀, hq₀, hw_nn, hw_sum, hw_supp⟩
    have hι_nn : ∀ i : Fin K₀.n, 0 ≤ ι_sd w i := by
      intro i
      change 0 ≤ ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nn u) ((hBaryProps u).1 i))
    have hι_sum : ∑ i : Fin K₀.n, ι_sd w i = 1 := by
      change ∑ i : Fin K₀.n, ∑ u : Fin K₁.n,
        w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i = 1
      rw [Finset.sum_comm]
      calc ∑ u : Fin K₁.n, ∑ i : Fin K₀.n, w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i
          = ∑ u : Fin K₁.n, w u * (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef D₀ u) i) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [← Finset.mul_sum]
        _ = ∑ u : Fin K₁.n, w u * 1 := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [(hBaryProps u).2]
        _ = ∑ u : Fin K₁.n, w u := by simp
        _ = 1 := hw_sum
    have hι_pos_of_supp : ∀ (u : Fin K₁.n) (i : Fin K₀.n),
        w u ≠ 0 → i ∈ sdSimplexDef D₀ u → 0 < ι_sd w i := by
      intro u i hwu_ne hi
      have hwu_pos : 0 < w u := lt_of_le_of_ne (hw_nn u) (Ne.symm hwu_ne)
      have hs_pos : (0 : ℝ) < ((sdSimplexDef D₀ u).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
      have hbary_pos : 0 < simpBarycenter K₀.n (sdSimplexDef D₀ u) i := by
        simp only [simpBarycenter, hi, ↓reduceIte]
        exact div_pos zero_lt_one hs_pos
      have hterm_pos : 0 < w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i :=
        mul_pos hwu_pos hbary_pos
      have hle : w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i ≤ ι_sd w i := by
        change w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i ≤
          ∑ v : Fin K₁.n, w v * simpBarycenter K₀.n (sdSimplexDef D₀ v) i
        exact Finset.single_le_sum
          (fun v _ => mul_nonneg (hw_nn v) ((hBaryProps v).1 i))
          (Finset.mem_univ u)
      exact lt_of_lt_of_le hterm_pos hle
    constructor
    · rintro ⟨f, hf_bdry, _, _, hι_supp⟩
      have ⟨hf_card3, hf_len1⟩ := hf_bdry
      have hPos_f : 0 < (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by omega
      obtain ⟨t_f, ht_f, hf_sub_dec⟩ := List.length_filter_pos_iff.mp hPos_f
      have hf_sub : f ⊆ tetFinset t_f := of_decide_eq_true hf_sub_dec
      have hw_sub_f : ∀ u : Fin K₁.n, w u ≠ 0 → sdSimplexDef D₀ u ⊆ f := by
        intro u hwu i hi
        by_contra hi_not_f
        have h0 : ι_sd w i = 0 := hι_supp i hi_not_f
        linarith [hι_pos_of_supp u i hwu hi]
      obtain ⟨⟨t₀, ht₀⟩, _, hq₀_emit⟩ := List.mem_flatMap.mp hq₀
      dsimp only at hq₀_emit
      change q₀ ∈ sdTetEmit D₀ t₀ ht₀ at hq₀_emit
      have hTF_mem : tetFinset q₀ ∈ permNatList.map (chainSet t₀ ht₀) := by
        rw [← hMapEmit t₀ ht₀]; exact List.mem_map_of_mem hq₀_emit
      obtain ⟨p₀, hp₀, hTF_eq⟩ := List.mem_map.mp hTF_mem
      have hTF_eq' : tetFinset q₀ = chainSet t₀ ht₀ p₀ := hTF_eq.symm
      obtain ⟨hS1₀, hS2₀, hS3₀, _, hr1₀, hr2₀, hr3₀, hr4₀⟩ := hU_props t₀ ht₀ p₀ hp₀
      obtain ⟨_, _, _, _, hP12₀, hP23₀, _, _, _, _, _, _, _, _⟩ := hP_props p₀ hp₀
      let u10 := u₁ t₀ ht₀ p₀; let u20 := u₂ t₀ ht₀ p₀
      let u30 := u₃ t₀ ht₀ p₀; let u40 := u₄ t₀ ht₀ p₀
      have hSub12₀ : sdSimplexDef D₀ u10 ⊆ sdSimplexDef D₀ u20 := by
        rw [hS1₀, hS2₀]; exact Finset.image_subset_image hP12₀
      have hSub23₀ : sdSimplexDef D₀ u20 ⊆ sdSimplexDef D₀ u30 := by
        rw [hS2₀, hS3₀]; exact Finset.image_subset_image hP23₀
      have hw₄ : w u40 = 0 := by
        by_contra hw₄_ne
        have hle := Finset.card_le_card (hw_sub_f u40 hw₄_ne)
        have hc4 : (sdSimplexDef D₀ u40).card = 4 := hr4₀
        omega
      let u_f : Fin K₁.n := sdMkInTet D₀ t_f ht_f f
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      have hSimp_uf : sdSimplexDef D₀ u_f = f := hMkSimp t_f ht_f f hf_ne hf_sub
      have hrk_uf : rk u_f = 3 := by dsimp only [rk]; rw [hSimp_uf, hf_card3]
      by_cases hw₃ : w u30 = 0
      · by_cases hw₂ : w u20 = 0
        · have hw₁_ne : w u10 ≠ 0 := by
            intro hw₁_zero
            have hAllZero : ∀ u : Fin K₁.n, w u = 0 := by
              intro u
              by_cases hu : u ∈ tetFinset q₀
              · rw [hTF_eq'] at hu
                simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl
                · exact hw₁_zero
                · exact hw₂
                · exact hw₃
                · exact hw₄
              · exact hw_supp u hu
            have hSum0 : ∑ u : Fin K₁.n, w u = 0 :=
              Finset.sum_eq_zero (fun u _ => hAllZero u)
            linarith [hw_sum]
          have hs₁_sub_f : sdSimplexDef D₀ u10 ⊆ f := hw_sub_f u10 hw₁_ne
          have hNotSub : ¬ (f ⊆ sdSimplexDef D₀ u10) := by
            intro h; have hle := Finset.card_le_card h
            have hc1 : (sdSimplexDef D₀ u10).card = 1 := hr1₀
            omega
          obtain ⟨v_mid, hv_f, hv_not⟩ := Finset.not_subset.mp hNotSub
          let s₂' : Finset (Fin K₀.n) := insert v_mid (sdSimplexDef D₀ u10)
          have hs₂'_card : s₂'.card = 2 := by
            dsimp only [s₂']
            rw [Finset.card_insert_of_notMem hv_not]
            have hc1 : (sdSimplexDef D₀ u10).card = 1 := hr1₀
            omega
          have hs₂'_sub_f : s₂' ⊆ f := Finset.insert_subset_iff.mpr ⟨hv_f, hs₁_sub_f⟩
          let u₂' : Fin K₁.n := sdMkInTet D₀ t_f ht_f s₂'
          have hSimp_u2' : sdSimplexDef D₀ u₂' = s₂' :=
            hMkSimp t_f ht_f s₂' (Finset.card_pos.mp (by omega)) (hs₂'_sub_f.trans hf_sub)
          have hrk_u2' : rk u₂' = 2 := by dsimp only [rk]; rw [hSimp_u2', hs₂'_card]
          let F : Finset (Fin K₁.n) := {u10, u₂', u_f}
          have hBdryF : K₁.isBdryFace F :=
            (hBdryChain F).mpr ⟨u10, u₂', u_f, rfl, hr1₀, hrk_u2', hrk_uf,
              by rw [hSimp_u2']; exact Finset.subset_insert _ _,
              by rw [hSimp_u2', hSimp_uf]; exact hs₂'_sub_f,
              by rw [hSimp_uf]; exact hf_bdry⟩
          refine ⟨F, hBdryF, hw_nn, hw_sum, ?_⟩
          intro u hu_not_F
          by_cases hu : u ∈ tetFinset q₀
          · rw [hTF_eq'] at hu
            simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact absurd (by simp [F, u10]) hu_not_F
            · exact hw₂
            · exact hw₃
            · exact hw₄
          · exact hw_supp u hu
        · have hs₂_sub_f : sdSimplexDef D₀ u20 ⊆ f := hw_sub_f u20 hw₂
          let F : Finset (Fin K₁.n) := {u10, u20, u_f}
          have hBdryF : K₁.isBdryFace F :=
            (hBdryChain F).mpr ⟨u10, u20, u_f, rfl, hr1₀, hr2₀, hrk_uf, hSub12₀,
              by rw [hSimp_uf]; exact hs₂_sub_f,
              by rw [hSimp_uf]; exact hf_bdry⟩
          refine ⟨F, hBdryF, hw_nn, hw_sum, ?_⟩
          intro u hu_not_F
          by_cases hu : u ∈ tetFinset q₀
          · rw [hTF_eq'] at hu
            simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact absurd (by simp [F, u10]) hu_not_F
            · exact absurd (by simp [F, u20]) hu_not_F
            · exact hw₃
            · exact hw₄
          · exact hw_supp u hu
      · have hs₃_sub_f : sdSimplexDef D₀ u30 ⊆ f := hw_sub_f u30 hw₃
        have hs₃_eq_f : sdSimplexDef D₀ u30 = f :=
          Finset.eq_of_subset_of_card_le hs₃_sub_f (by
            have hc3 : (sdSimplexDef D₀ u30).card = 3 := hr3₀; omega)
        let F : Finset (Fin K₁.n) := {u10, u20, u30}
        have hBdryF : K₁.isBdryFace F :=
          (hBdryChain F).mpr ⟨u10, u20, u30, rfl, hr1₀, hr2₀, hr3₀, hSub12₀, hSub23₀,
            hs₃_eq_f ▸ hf_bdry⟩
        refine ⟨F, hBdryF, hw_nn, hw_sum, ?_⟩
        intro u hu_not_F
        by_cases hu : u ∈ tetFinset q₀
        · rw [hTF_eq'] at hu
          simp only [chainSet, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact absurd (by simp [F, u10]) hu_not_F
          · exact absurd (by simp [F, u20]) hu_not_F
          · exact absurd (by simp [F, u30]) hu_not_F
          · exact hw₄
        · exact hw_supp u hu
    · rintro ⟨F, hBdryF, _, _, hwF_supp⟩
      obtain ⟨v₁, v₂, v₃, rfl, _, _, _, h12, h23, hBdry3⟩ := (hBdryChain F).mp hBdryF
      refine ⟨sdSimplexDef D₀ v₃, hBdry3, hι_nn, hι_sum, ?_⟩
      intro i hi_not
      change ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (sdSimplexDef D₀ u) i = 0
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hu : u ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n))
      · have hi_not_u : i ∉ sdSimplexDef D₀ u := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact fun hi => hi_not (h23 (h12 hi))
          · exact fun hi => hi_not (h23 hi)
          · exact hi_not
        simp only [simpBarycenter, hi_not_u, ↓reduceIte, mul_zero]
      · rw [hwF_supp u hu, zero_mul]

  exact ⟨hPart1, hPart2, hPart3⟩


theorem zh_sd_edge_links_six_rank_pairs : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₀ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      let K₁ := zhSdLoopMan K₀
      ∀ E : Finset (Fin K₁.n), E.card = 2 → K₁.isSimplexOf E →
        let lkEdges := (K₁.tets.filter (fun q => decide (E ⊆ tetFinset q))).map (fun q => tetFinset q \ E)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  
  
  
  have hSub1_of_sub2 : ∀ {α : Type} [DecidableEq α] {v₀ v₁ : α} {s : Finset α},
      s ⊆ {v₀, v₁} → s.card = 1 → s = {v₀} ∨ s = {v₁} := by
    intro α _ v₀ v₁ s hsub hcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hx : x ∈ ({v₀, v₁} : Finset α) := hsub (Finset.mem_singleton_self x)
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (congrArg singleton (Finset.mem_singleton.mp hx'))

  have hSub2_of_sub3 : ∀ {α : Type} [DecidableEq α] {v₀ v₁ v₂ : α},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      ∀ {s : Finset α}, s ⊆ {v₀, v₁, v₂} → s.card = 2 →
      s = {v₀, v₁} ∨ s = {v₁, v₂} ∨ s = {v₂, v₀} := by
    intro α _ v₀ v₁ v₂ h01 h02 h12 s hsub hcard
    by_cases h0 : v₀ ∈ s <;> by_cases h1 : v₁ ∈ s <;> by_cases h2 : v₂ ∈ s
    · exfalso
      have h3 : ({v₀, v₁, v₂} : Finset α) ⊆ s := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc3 : ({v₀, v₁, v₂} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      have hle := Finset.card_le_card h3; omega
    · left
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [hcard, Finset.card_pair h01])).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · right; right
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [hcard, Finset.card_pair h02.symm])).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exfalso
      have hs1 : s ⊆ {v₀} := fun x hx => by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact Finset.mem_singleton_self _
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact False.elim (h1 hx)
          · rw [Finset.mem_singleton.mp hx''] at hx; exact False.elim (h2 hx)
      have hle := Finset.card_le_card hs1; rw [Finset.card_singleton] at hle; omega
    · right; left
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_)
        (by rw [hcard, Finset.card_pair h12])).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exfalso
      have hs1 : s ⊆ {v₁} := fun x hx => by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact False.elim (h0 hx)
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hx''] at hx; exact False.elim (h2 hx)
      have hle := Finset.card_le_card hs1; rw [Finset.card_singleton] at hle; omega
    · exfalso
      have hs1 : s ⊆ {v₂} := fun x hx => by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact False.elim (h0 hx)
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact False.elim (h1 hx)
          · exact hx''
      have hle := Finset.card_le_card hs1; rw [Finset.card_singleton] at hle; omega
    · exfalso
      have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact h0 hx
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact h1 hx
          · rw [Finset.mem_singleton.mp hx''] at hx; exact h2 hx
      rw [hs0] at hcard; simp at hcard

  have hPeelChain4 : ∀ {α : Type} [DecidableEq α] (s₁ s₂ s₃ s₄ : Finset α),
      s₁.card = 1 → s₂.card = 2 → s₃.card = 3 → s₄.card = 4 →
      s₁ ⊆ s₂ → s₂ ⊆ s₃ → s₃ ⊆ s₄ →
      ∃ x₀ x₁ x₂ x₃ : α,
        x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        s₁ = {x₀} ∧ s₂ = {x₀, x₁} ∧ s₃ = {x₀, x₁, x₂} ∧ s₄ = {x₀, x₁, x₂, x₃} := by
    intro α _ s₁ s₂ s₃ s₄ hc1 hc2 hc3 hc4 h12 h23 h34
    obtain ⟨x₀, hs₁_eq⟩ := Finset.card_eq_one.mp hc1
    have hc21 : (s₂ \ s₁).card = 1 := by rw [Finset.card_sdiff_of_subset h12, hc2, hc1]
    obtain ⟨x₁, hs₂₁_eq⟩ := Finset.card_eq_one.mp hc21
    have hx1_not1 : x₁ ∉ s₁ := (Finset.mem_sdiff.mp (by rw [hs₂₁_eq]; simp)).2
    have hx01 : x₀ ≠ x₁ := fun h => hx1_not1 (by rw [hs₁_eq, h]; simp)
    have hs₂_eq : s₂ = {x₀, x₁} := by
      calc s₂ = (s₂ \ s₁) ∪ s₁ := (Finset.sdiff_union_of_subset h12).symm
        _ = {x₁} ∪ {x₀} := by rw [hs₂₁_eq, hs₁_eq]
        _ = {x₀, x₁} := by ext z; simp [or_comm]
    have hc32 : (s₃ \ s₂).card = 1 := by rw [Finset.card_sdiff_of_subset h23, hc3, hc2]
    obtain ⟨x₂, hs₃₂_eq⟩ := Finset.card_eq_one.mp hc32
    have hx2_not2 : x₂ ∉ s₂ := (Finset.mem_sdiff.mp (by rw [hs₃₂_eq]; simp)).2
    have hx02 : x₀ ≠ x₂ := fun h => hx2_not2 (by rw [hs₂_eq, ← h]; simp)
    have hx12 : x₁ ≠ x₂ := fun h => hx2_not2 (by rw [hs₂_eq, ← h]; simp)
    have hs₃_eq : s₃ = {x₀, x₁, x₂} := by
      calc s₃ = (s₃ \ s₂) ∪ s₂ := (Finset.sdiff_union_of_subset h23).symm
        _ = {x₂} ∪ {x₀, x₁} := by rw [hs₃₂_eq, hs₂_eq]
        _ = {x₀, x₁, x₂} := by ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hc43 : (s₄ \ s₃).card = 1 := by rw [Finset.card_sdiff_of_subset h34, hc4, hc3]
    obtain ⟨x₃, hs₄₃_eq⟩ := Finset.card_eq_one.mp hc43
    have hx3_not3 : x₃ ∉ s₃ := (Finset.mem_sdiff.mp (by rw [hs₄₃_eq]; simp)).2
    have hx03 : x₀ ≠ x₃ := fun h => hx3_not3 (by rw [hs₃_eq, ← h]; simp)
    have hx13 : x₁ ≠ x₃ := fun h => hx3_not3 (by rw [hs₃_eq, ← h]; simp)
    have hx23 : x₂ ≠ x₃ := fun h => hx3_not3 (by rw [hs₃_eq, ← h]; simp)
    have hs₄_eq : s₄ = {x₀, x₁, x₂, x₃} := by
      calc s₄ = (s₄ \ s₃) ∪ s₃ := (Finset.sdiff_union_of_subset h34).symm
        _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hs₄₃_eq, hs₃_eq]
        _ = {x₀, x₁, x₂, x₃} := by ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨x₀, x₁, x₂, x₃, hx01, hx02, hx03, hx12, hx13, hx23, hs₁_eq, hs₂_eq, hs₃_eq, hs₄_eq⟩

  
  have hSubPair12_3 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({a, b} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hSubPair13_3 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({a, c} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hSubPair23_3 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({b, c} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hSubPair31_3 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({c, a} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hSubTriple124_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α), ({a, b, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hSubTriple123_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α), ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hSubPair13_4 : ∀ {α : Type} [DecidableEq α] (a b c d : α), ({a, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hUnionPairSing : ∀ {α : Type} [DecidableEq α] (x y v : α), ({x, y} : Finset α) ∪ {v} = {v, x, y} := by
    intro α _ x y v; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hQuadSdiffGen : ∀ {α : Type} [DecidableEq α] (p q x y : α),
      p ≠ x → p ≠ y → q ≠ x → q ≠ y →
      ({p, q, x, y} : Finset α) \ {x, y} = {p, q} := by
    intro α _ p q x y hpx hpy hqx hqy
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hn (Or.inl rfl))
      · exact False.elim (hn (Or.inr rfl))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rintro (h | h); exact hpx h; exact hpy h⟩
      · exact ⟨Or.inr (Or.inl rfl), by rintro (h | h); exact hqx h; exact hqy h⟩

  have hQuad34 : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ →
      ({u₃, u₄} : Finset α) ⊆ {u₁, u₂, u₃, u₄} ∧ ({u₁, u₂, u₃, u₄} : Finset α) \ {u₃, u₄} = {u₁, u₂} := by
    intro α _ u₁ u₂ u₃ u₄ h13 h14 h23 h24
    refine ⟨fun z hz => ?_, hQuadSdiffGen u₁ u₂ u₃ u₄ h13 h14 h23 h24⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

  have hNodup3OfNe : ∀ {α : Type} {x₀ x₁ x₂ : α},
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ → [x₀, x₁, x₂].Nodup := by
    intro α x₀ x₁ x₂ h01 h02 h12
    simp [h01, h02, h12]

  have hNodup4OfNe : ∀ {α : Type} {x₀ x₁ x₂ x₃ : α},
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      [x₀, x₁, x₂, x₃].Nodup := by
    intro α x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
    simp [h01, h02, h03, h12, h13, h23]

  have hNodup6OfNe : ∀ {α : Type} {x₀ x₁ x₂ x₃ x₄ x₅ : α},
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₀ ≠ x₄ → x₀ ≠ x₅ →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₁ ≠ x₅ →
      x₂ ≠ x₃ → x₂ ≠ x₄ → x₂ ≠ x₅ →
      x₃ ≠ x₄ → x₃ ≠ x₅ → x₄ ≠ x₅ →
      [x₀, x₁, x₂, x₃, x₄, x₅].Nodup := by
    intro α x₀ x₁ x₂ x₃ x₄ x₅ h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    simp [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

  have hQuad24 : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      u₁ ≠ u₂ → u₁ ≠ u₄ → u₃ ≠ u₂ → u₃ ≠ u₄ →
      ({u₂, u₄} : Finset α) ⊆ {u₁, u₂, u₃, u₄} ∧ ({u₁, u₂, u₃, u₄} : Finset α) \ {u₂, u₄} = {u₁, u₃} := by
    intro α _ u₁ u₂ u₃ u₄ h12 h14 h32 h34
    have hEq : ({u₁, u₂, u₃, u₄} : Finset α) = {u₁, u₃, u₂, u₄} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [hEq]
    exact ⟨(hQuad34 u₁ u₃ u₂ u₄ h12 h14 h32 h34).1, hQuadSdiffGen u₁ u₃ u₂ u₄ h12 h14 h32 h34⟩

  have hQuad14 : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      u₂ ≠ u₁ → u₂ ≠ u₄ → u₃ ≠ u₁ → u₃ ≠ u₄ →
      ({u₁, u₄} : Finset α) ⊆ {u₁, u₂, u₃, u₄} ∧ ({u₁, u₂, u₃, u₄} : Finset α) \ {u₁, u₄} = {u₂, u₃} := by
    intro α _ u₁ u₂ u₃ u₄ h21 h24 h31 h34
    have hEq : ({u₁, u₂, u₃, u₄} : Finset α) = {u₂, u₃, u₁, u₄} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
    rw [hEq]
    exact ⟨(hQuad34 u₂ u₃ u₁ u₄ h21 h24 h31 h34).1, hQuadSdiffGen u₂ u₃ u₁ u₄ h21 h24 h31 h34⟩

  have hQuad13 : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      u₂ ≠ u₁ → u₂ ≠ u₃ → u₄ ≠ u₁ → u₄ ≠ u₃ →
      ({u₁, u₃} : Finset α) ⊆ {u₁, u₂, u₃, u₄} ∧ ({u₁, u₂, u₃, u₄} : Finset α) \ {u₁, u₃} = {u₂, u₄} := by
    intro α _ u₁ u₂ u₃ u₄ h21 h23 h41 h43
    have hEq : ({u₁, u₂, u₃, u₄} : Finset α) = {u₂, u₄, u₁, u₃} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
    rw [hEq]
    exact ⟨(hQuad34 u₂ u₄ u₁ u₃ h21 h23 h41 h43).1, hQuadSdiffGen u₂ u₄ u₁ u₃ h21 h23 h41 h43⟩

  have hQuad23 : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₄ ≠ u₂ → u₄ ≠ u₃ →
      ({u₂, u₃} : Finset α) ⊆ {u₁, u₂, u₃, u₄} ∧ ({u₁, u₂, u₃, u₄} : Finset α) \ {u₂, u₃} = {u₁, u₄} := by
    intro α _ u₁ u₂ u₃ u₄ h12 h13 h42 h43
    have hEq : ({u₁, u₂, u₃, u₄} : Finset α) = {u₁, u₄, u₂, u₃} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    rw [hEq]
    exact ⟨(hQuad34 u₁ u₄ u₂ u₃ h12 h13 h42 h43).1, hQuadSdiffGen u₁ u₄ u₂ u₃ h12 h13 h42 h43⟩

  have hQuad12 : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      u₃ ≠ u₁ → u₃ ≠ u₂ → u₄ ≠ u₁ → u₄ ≠ u₂ →
      ({u₁, u₂} : Finset α) ⊆ {u₁, u₂, u₃, u₄} ∧ ({u₁, u₂, u₃, u₄} : Finset α) \ {u₁, u₂} = {u₃, u₄} := by
    intro α _ u₁ u₂ u₃ u₄ h31 h32 h41 h42
    have hEq : ({u₁, u₂, u₃, u₄} : Finset α) = {u₃, u₄, u₁, u₂} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rw [hEq]
    exact ⟨(hQuad34 u₃ u₄ u₁ u₂ h31 h32 h41 h42).1, hQuadSdiffGen u₃ u₄ u₁ u₂ h31 h32 h41 h42⟩

  have hSdiffNodup : ∀ {α β : Type} [DecidableEq α] (f : β → Finset α)
      (L : List β) (E₀ : Finset α),
      (L.map f).Nodup →
      ((L.filter (fun q => decide (E₀ ⊆ f q))).map (fun q => f q \ E₀)).Nodup := by
    intro α β _ f L E₀ hNod
    have hEq : (L.filter (fun q => decide (E₀ ⊆ f q))).map (fun q => f q \ E₀) =
        ((L.map f).filter (fun Q => decide (E₀ ⊆ Q))).map (fun Q => Q \ E₀) := by
      rw [List.filter_map, List.map_map]; rfl
    rw [hEq]
    refine (hNod.filter _).map_on ?_
    intro Q₁ hQ₁ Q₂ hQ₂ hEqSdiff
    have hSub₁ : E₀ ⊆ Q₁ := of_decide_eq_true (List.mem_filter.mp hQ₁).2
    have hSub₂ : E₀ ⊆ Q₂ := of_decide_eq_true (List.mem_filter.mp hQ₂).2
    calc Q₁ = (Q₁ \ E₀) ∪ E₀ := (Finset.sdiff_union_of_subset hSub₁).symm
      _ = (Q₂ \ E₀) ∪ E₀ := by rw [hEqSdiff]
      _ = Q₂ := Finset.sdiff_union_of_subset hSub₂

  have hFilterLenCard : ∀ {α : Type} [DecidableEq α] (L : List α) (hNod : L.Nodup)
      (p : α → Prop) [DecidablePred p],
      (L.filter (fun x => decide (p x))).length = (L.toFinset.filter p).card := by
    intro α _ L hNod p _
    rw [(List.toFinset_card_of_nodup (hNod.filter _)).symm]
    congr 1; ext x; simp

  have hTetSupLenCard : ∀ {n : ℕ} (tets : List (Fin n × Fin n × Fin n × Fin n))
      (hNod : (tets.map tetFinset).Nodup) (f : Finset (Fin n)),
      (tets.filter (fun t => decide (f ⊆ tetFinset t))).length =
        ((tets.map tetFinset).toFinset.filter (fun Q => f ⊆ Q)).card := by
    intro n tets hNod f
    have h1 : ((tets.map tetFinset).filter (fun Q => decide (f ⊆ Q))).length =
        (tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [← h1]
    exact hFilterLenCard (tets.map tetFinset) hNod (fun Q => f ⊆ Q)

  have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSym x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hSym _ _ hbc) ih

  have hConnOfHub : ∀ {n : ℕ} (verts : Finset (Fin n)) (edges : List (Finset (Fin n)))
      (u₀ : Fin n), u₀ ∈ verts →
      (∀ v ∈ verts, Relation.ReflTransGen (fun a b => ∃ c ∈ edges, a ∈ c ∧ b ∈ c) u₀ v) →
      IsSimpleGraphConn verts edges := by
    intro n verts edges u₀ hu₀ hReach
    refine ⟨⟨u₀, hu₀⟩, fun u hu v hv => ?_⟩
    have hSym : ∀ x y : Fin n,
        (∃ c ∈ edges, x ∈ c ∧ y ∈ c) → (∃ c ∈ edges, y ∈ c ∧ x ∈ c) :=
      fun _ _ ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩
    exact Relation.ReflTransGen.trans (hSymmRTG hSym u₀ u (hReach u hu)) (hReach v hv)

  have hDegC6Rot : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ x₄ x₅ : α),
      [x₀, x₁, x₂, x₃, x₄, x₅].Nodup →
      (({({x₀, x₁} : Finset α), {x₁, x₂}, {x₂, x₃}, {x₃, x₄}, {x₄, x₅}, {x₅, x₀}} :
          Finset (Finset α)).filter (fun e => x₀ ∈ e)).card = 2 := by
    intro α _ x₀ x₁ x₂ x₃ x₄ x₅ hNod
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, and_true] at hNod
    rcases hNod with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨_, _, _, h15⟩, _, _, _⟩
    have hEq : (({({x₀, x₁} : Finset α), {x₁, x₂}, {x₂, x₃}, {x₃, x₄}, {x₄, x₅}, {x₅, x₀}} :
        Finset (Finset α)).filter (fun e => x₀ ∈ e)) = {{x₀, x₁}, {x₅, x₀}} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩
        · left; rfl
        · simp [h01, h02] at hx
        · simp [h02, h03] at hx
        · simp [h03, h04] at hx
        · simp [h04, h05] at hx
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
    rw [hEq, Finset.card_pair]
    intro hPair
    have hmem : x₁ ∈ ({x₅, x₀} : Finset α) := by rw [← hPair]; simp
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact h15 rfl
    · exact h01 (Finset.mem_singleton.mp hmem').symm

  have hGraphC6 : ∀ {n : ℕ} (edges : List (Finset (Fin n)))
      (a₀ b₀ a₁ b₁ a₂ b₂ : Fin n),
      edges.Nodup →
      [a₀, b₀, a₁, b₁, a₂, b₂].Nodup →
      edges.toFinset = {{a₀, b₀}, {b₀, a₁}, {a₁, b₁}, {b₁, a₂}, {a₂, b₂}, {b₂, a₀}} →
      let verts := Finset.univ.filter (fun u => ∃ s ∈ edges, u ∈ s)
      IsSimpleGraphConn verts edges ∧
      ∀ u ∈ verts, (edges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro n edges a₀ b₀ a₁ b₁ a₂ b₂ hEdNod hV6 hEdSet verts
    have hMemEd : ∀ e : Finset (Fin n), e ∈ edges ↔ e ∈ edges.toFinset :=
      fun e => List.mem_toFinset.symm
    have hVertsEq : verts = {a₀, b₀, a₁, b₁, a₂, b₂} := by
      ext u
      simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and, hMemEd, hEdSet,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl | rfl | rfl | rfl | rfl, hu⟩ <;>
          (simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> simp)
      · intro hu
        rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu]
        · exact ⟨{a₀, b₀}, by simp, by simp⟩
        · exact ⟨{a₀, b₀}, by simp, by simp⟩
        · exact ⟨{b₀, a₁}, by simp, by simp⟩
        · exact ⟨{a₁, b₁}, by simp, by simp⟩
        · exact ⟨{b₁, a₂}, by simp, by simp⟩
        · exact ⟨{a₂, b₂}, by simp, by simp⟩
    have hStep : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) ∈ edges.toFinset →
        Relation.ReflTransGen (fun a b => ∃ c ∈ edges, a ∈ c ∧ b ∈ c) x y :=
      fun x y hxy => Relation.ReflTransGen.single ⟨{x, y}, List.mem_toFinset.mp hxy, by simp, by simp⟩
    have hStepRev : ∀ x y : Fin n, ({y, x} : Finset (Fin n)) ∈ edges.toFinset →
        Relation.ReflTransGen (fun a b => ∃ c ∈ edges, a ∈ c ∧ b ∈ c) x y :=
      fun x y hyx => Relation.ReflTransGen.single ⟨{y, x}, List.mem_toFinset.mp hyx, by simp, by simp⟩
    have hConn : IsSimpleGraphConn verts edges := by
      refine hConnOfHub verts edges a₀ (by rw [hVertsEq]; simp) ?_
      intro u hu
      rw [hVertsEq] at hu
      have h0b0 := hStep a₀ b₀ (by rw [hEdSet]; simp)
      have hb01 := hStep b₀ a₁ (by rw [hEdSet]; simp)
      have h1b1 := hStep a₁ b₁ (by rw [hEdSet]; simp)
      have h0b2 := hStepRev a₀ b₂ (by rw [hEdSet]; simp)
      have hb22 := hStepRev b₂ a₂ (by rw [hEdSet]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu | hu
      · rw [hu]
      · rw [hu]; exact h0b0
      · rw [hu]; exact h0b0.trans hb01
      · rw [hu]; exact (h0b0.trans hb01).trans h1b1
      · rw [hu]; exact h0b2.trans hb22
      · rw [hu]; exact h0b2
    refine ⟨hConn, fun u hu => ?_⟩
    rw [hFilterLenCard edges hEdNod (fun s => u ∈ s), hEdSet]
    rw [hVertsEq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    have hRot6Set : ∀ {α : Type} [DecidableEq α] (e₀ e₁ e₂ e₃ e₄ e₅ : α),
        ({e₀, e₁, e₂, e₃, e₄, e₅} : Finset α) = {e₁, e₂, e₃, e₄, e₅, e₀} := by
      intro α _ e₀ e₁ e₂ e₃ e₄ e₅
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl rfl
    have hRot6Nod : ∀ {α : Type} (x₀ x₁ x₂ x₃ x₄ x₅ : α),
        [x₀, x₁, x₂, x₃, x₄, x₅].Nodup → [x₁, x₂, x₃, x₄, x₅, x₀].Nodup := by
      intro α x₀ x₁ x₂ x₃ x₄ x₅ hN
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true] at hN
      rcases hN with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
      exact hNodup6OfNe h12 h13 h14 h15 (Ne.symm h01) h23 h24 h25 (Ne.symm h02)
        h34 h35 (Ne.symm h03) h45 (Ne.symm h04) (Ne.symm h05)
    have hNod1 := hRot6Nod a₀ b₀ a₁ b₁ a₂ b₂ hV6
    have hNod2 := hRot6Nod b₀ a₁ b₁ a₂ b₂ a₀ hNod1
    have hNod3 := hRot6Nod a₁ b₁ a₂ b₂ a₀ b₀ hNod2
    have hNod4 := hRot6Nod b₁ a₂ b₂ a₀ b₀ a₁ hNod3
    have hNod5 := hRot6Nod a₂ b₂ a₀ b₀ a₁ b₁ hNod4
    have hS1 := hRot6Set ({a₀, b₀} : Finset (Fin n)) {b₀, a₁} {a₁, b₁} {b₁, a₂} {a₂, b₂} {b₂, a₀}
    have hS2 := hRot6Set ({b₀, a₁} : Finset (Fin n)) {a₁, b₁} {b₁, a₂} {a₂, b₂} {b₂, a₀} {a₀, b₀}
    have hS3 := hRot6Set ({a₁, b₁} : Finset (Fin n)) {b₁, a₂} {a₂, b₂} {b₂, a₀} {a₀, b₀} {b₀, a₁}
    have hS4 := hRot6Set ({b₁, a₂} : Finset (Fin n)) {a₂, b₂} {b₂, a₀} {a₀, b₀} {b₀, a₁} {a₁, b₁}
    have hS5 := hRot6Set ({a₂, b₂} : Finset (Fin n)) {b₂, a₀} {a₀, b₀} {b₀, a₁} {a₁, b₁} {b₁, a₂}
    rcases hu with hu | hu | hu | hu | hu | hu
    · rw [hu]; exact hDegC6Rot a₀ b₀ a₁ b₁ a₂ b₂ hV6
    · rw [hu, hS1]; exact hDegC6Rot b₀ a₁ b₁ a₂ b₂ a₀ hNod1
    · rw [hu, hS1, hS2]; exact hDegC6Rot a₁ b₁ a₂ b₂ a₀ b₀ hNod2
    · rw [hu, hS1, hS2, hS3]; exact hDegC6Rot b₁ a₂ b₂ a₀ b₀ a₁ hNod3
    · rw [hu, hS1, hS2, hS3, hS4]; exact hDegC6Rot a₂ b₂ a₀ b₀ a₁ b₁ hNod4
    · rw [hu, hS1, hS2, hS3, hS4, hS5]; exact hDegC6Rot b₂ a₀ b₀ a₁ b₁ a₂ hNod5

  have hGraphK22 : ∀ {n : ℕ} (edges : List (Finset (Fin n))) (A₀ A₁ B₀ B₁ : Fin n),
      edges.Nodup →
      [A₀, A₁, B₀, B₁].Nodup →
      edges.toFinset = {{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} →
      let verts := Finset.univ.filter (fun u => ∃ s ∈ edges, u ∈ s)
      IsSimpleGraphConn verts edges ∧
      ∀ u ∈ verts, (edges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro n edges A₀ A₁ B₀ B₁ hEdNod hV4 hEdSet verts
    have hMemEd : ∀ e : Finset (Fin n), e ∈ edges ↔ e ∈ edges.toFinset :=
      fun e => List.mem_toFinset.symm
    have hVertsEq : verts = {A₀, A₁, B₀, B₁} := by
      ext u
      simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and, hMemEd, hEdSet,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl | rfl | rfl, hu⟩ <;>
          (simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> simp)
      · intro hu
        rcases hu with hu | hu | hu | hu <;> rw [hu]
        · exact ⟨{A₀, B₀}, by simp, by simp⟩
        · exact ⟨{A₁, B₀}, by simp, by simp⟩
        · exact ⟨{A₀, B₀}, by simp, by simp⟩
        · exact ⟨{A₀, B₁}, by simp, by simp⟩
    have hStep : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) ∈ edges.toFinset →
        Relation.ReflTransGen (fun a b => ∃ c ∈ edges, a ∈ c ∧ b ∈ c) x y :=
      fun x y hxy => Relation.ReflTransGen.single ⟨{x, y}, List.mem_toFinset.mp hxy, by simp, by simp⟩
    have hStepRev : ∀ x y : Fin n, ({y, x} : Finset (Fin n)) ∈ edges.toFinset →
        Relation.ReflTransGen (fun a b => ∃ c ∈ edges, a ∈ c ∧ b ∈ c) x y :=
      fun x y hyx => Relation.ReflTransGen.single ⟨{y, x}, List.mem_toFinset.mp hyx, by simp, by simp⟩
    have hConn : IsSimpleGraphConn verts edges := by
      refine hConnOfHub verts edges A₀ (by rw [hVertsEq]; simp) ?_
      intro u hu
      rw [hVertsEq] at hu
      have h0B0 := hStep A₀ B₀ (by rw [hEdSet]; simp)
      have h0B1 := hStep A₀ B₁ (by rw [hEdSet]; simp)
      have hB01 := hStepRev B₀ A₁ (by rw [hEdSet]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu
      · rw [hu]
      · rw [hu]; exact h0B0.trans hB01
      · rw [hu]; exact h0B0
      · rw [hu]; exact h0B1
    have hDegK22Head : ∀ (x₀ x₁ y₀ y₁ : Fin n), [x₀, x₁, y₀, y₁].Nodup →
        (({({x₀, y₀} : Finset (Fin n)), {x₀, y₁}, {x₁, y₀}, {x₁, y₁}} :
            Finset (Finset (Fin n))).filter (fun e => x₀ ∈ e)).card = 2 := by
      intro x₀ x₁ y₀ y₁ hN
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true] at hN
      rcases hN with ⟨⟨hx01, hx0y0, hx0y1⟩, ⟨_, _⟩, hy01⟩
      have hF : (({({x₀, y₀} : Finset (Fin n)), {x₀, y₁}, {x₁, y₀}, {x₁, y₁}} :
          Finset (Finset (Fin n))).filter (fun e => x₀ ∈ e)) = {{x₀, y₀}, {x₀, y₁}} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
          · left; rfl
          · right; rfl
          · simp [hx01, hx0y0] at hx
          · simp [hx01, hx0y1] at hx
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr (Or.inl rfl), by simp⟩
      rw [hF, Finset.card_pair]
      intro hPair
      have hm : y₀ ∈ ({x₀, y₁} : Finset (Fin n)) := by rw [← hPair]; simp
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hx0y0 rfl
      · exact hy01 (Finset.mem_singleton.mp hm')
    refine ⟨hConn, fun u hu => ?_⟩
    rw [hFilterLenCard edges hEdNod (fun s => u ∈ s), hEdSet]
    rw [hVertsEq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, not_false_eq_true, and_true] at hV4
    rcases hV4 with ⟨⟨hA01, hA0B0, hA0B1⟩, ⟨hA1B0, hA1B1⟩, hB01⟩
    have hN0 : [A₀, A₁, B₀, B₁].Nodup :=
      hNodup4OfNe hA01 hA0B0 hA0B1 hA1B0 hA1B1 hB01
    have hN1 : [A₁, A₀, B₀, B₁].Nodup :=
      hNodup4OfNe (Ne.symm hA01) hA1B0 hA1B1 hA0B0 hA0B1 hB01
    have hN2 : [B₀, B₁, A₀, A₁].Nodup :=
      hNodup4OfNe hB01 (Ne.symm hA0B0) (Ne.symm hA1B0) (Ne.symm hA0B1) (Ne.symm hA1B1) hA01
    have hN3 : [B₁, B₀, A₀, A₁].Nodup :=
      hNodup4OfNe (Ne.symm hB01) (Ne.symm hA0B1) (Ne.symm hA1B1) (Ne.symm hA0B0) (Ne.symm hA1B0) hA01
    have hK1 : ({{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} : Finset (Finset (Fin n))) =
        {{A₁, B₀}, {A₁, B₁}, {A₀, B₀}, {A₀, B₁}} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    have hK2 : ({{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} : Finset (Finset (Fin n))) =
        {{B₀, A₀}, {B₀, A₁}, {B₁, A₀}, {B₁, A₁}} := by
      ext e
      rw [Finset.pair_comm B₀ A₀, Finset.pair_comm B₀ A₁, Finset.pair_comm B₁ A₀, Finset.pair_comm B₁ A₁]
      simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hK3 : ({{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} : Finset (Finset (Fin n))) =
        {{B₁, A₀}, {B₁, A₁}, {B₀, A₀}, {B₀, A₁}} := by
      ext e
      rw [Finset.pair_comm B₀ A₀, Finset.pair_comm B₀ A₁, Finset.pair_comm B₁ A₀, Finset.pair_comm B₁ A₁]
      simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
    rcases hu with hu | hu | hu | hu
    · rw [hu]; exact hDegK22Head A₀ A₁ B₀ B₁ hN0
    · rw [hu, hK1]; exact hDegK22Head A₁ A₀ B₀ B₁ hN1
    · rw [hu, hK2]; exact hDegK22Head B₀ B₁ A₀ A₁ hN2
    · rw [hu, hK3]; exact hDegK22Head B₁ B₀ A₀ A₁ hN3

  have hGraphP3 : ∀ {n : ℕ} (edges : List (Finset (Fin n))) (A₀ A₁ B₀ : Fin n),
      edges.Nodup →
      [A₀, A₁, B₀].Nodup →
      edges.toFinset = {{A₀, B₀}, {A₁, B₀}} →
      let verts := Finset.univ.filter (fun u => ∃ s ∈ edges, u ∈ s)
      IsSimpleGraphConn verts edges ∧
      (verts.filter (fun u => (edges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      ∀ u ∈ verts, (edges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (edges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro n edges A₀ A₁ B₀ hEdNod hV3 hEdSet verts
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, not_false_eq_true, and_true] at hV3
    rcases hV3 with ⟨⟨hA01, hA0B⟩, hA1B⟩
    have hMemEd : ∀ e : Finset (Fin n), e ∈ edges ↔ e ∈ edges.toFinset :=
      fun e => List.mem_toFinset.symm
    have hVertsEq : verts = {A₀, A₁, B₀} := by
      ext u
      simp only [verts, Finset.mem_filter, Finset.mem_univ, true_and, hMemEd, hEdSet,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s, rfl | rfl, hu⟩ <;>
          (simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> simp)
      · intro hu
        rcases hu with hu | hu | hu <;> rw [hu]
        · exact ⟨{A₀, B₀}, by simp, by simp⟩
        · exact ⟨{A₁, B₀}, by simp, by simp⟩
        · exact ⟨{A₀, B₀}, by simp, by simp⟩
    have hConn : IsSimpleGraphConn verts edges := by
      refine hConnOfHub verts edges B₀ (by rw [hVertsEq]; simp) ?_
      intro u hu
      rw [hVertsEq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu]
        exact Relation.ReflTransGen.single
          ⟨{A₀, B₀}, List.mem_toFinset.mp (by rw [hEdSet]; simp), by simp, by simp⟩
      · rw [hu]
        exact Relation.ReflTransGen.single
          ⟨{A₁, B₀}, List.mem_toFinset.mp (by rw [hEdSet]; simp), by simp, by simp⟩
      · rw [hu]
    have hDegA0 : (edges.filter (fun s => decide (A₀ ∈ s))).length = 1 := by
      rw [hFilterLenCard edges hEdNod (fun s => A₀ ∈ s), hEdSet]
      have hF : (({({A₀, B₀} : Finset (Fin n)), {A₁, B₀}} : Finset (Finset (Fin n))).filter
          (fun s => A₀ ∈ s)) = {{A₀, B₀}} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · simp [hA01, hA0B] at hx
        · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
      rw [hF, Finset.card_singleton]
    have hDegA1 : (edges.filter (fun s => decide (A₁ ∈ s))).length = 1 := by
      rw [hFilterLenCard edges hEdNod (fun s => A₁ ∈ s), hEdSet]
      have hF : (({({A₀, B₀} : Finset (Fin n)), {A₁, B₀}} : Finset (Finset (Fin n))).filter
          (fun s => A₁ ∈ s)) = {{A₁, B₀}} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · simp [Ne.symm hA01, hA1B] at hx
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp⟩
      rw [hF, Finset.card_singleton]
    have hDegB0 : (edges.filter (fun s => decide (B₀ ∈ s))).length = 2 := by
      rw [hFilterLenCard edges hEdNod (fun s => B₀ ∈ s), hEdSet]
      have hF : (({({A₀, B₀} : Finset (Fin n)), {A₁, B₀}} : Finset (Finset (Fin n))).filter
          (fun s => B₀ ∈ s)) = {{A₀, B₀}, {A₁, B₀}} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr rfl, by simp⟩
      rw [hF, Finset.card_pair]
      intro hPair
      have hm : A₀ ∈ ({A₁, B₀} : Finset (Fin n)) := by rw [← hPair]; simp
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hA01 rfl
      · exact hA0B (Finset.mem_singleton.mp hm')
    have hFilt1 : verts.filter (fun u => (edges.filter (fun s => decide (u ∈ s))).length = 1) =
        {A₀, A₁} := by
      ext u
      rw [Finset.mem_filter, hVertsEq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu | hu | hu, hlen⟩ <;> rw [hu] at hlen ⊢
        · left; rfl
        · right; rfl
        · rw [hDegB0] at hlen; omega
      · rintro (hu | hu) <;> rw [hu]
        · exact ⟨Or.inl rfl, hDegA0⟩
        · exact ⟨Or.inr (Or.inl rfl), hDegA1⟩
    refine ⟨hConn, by rw [hFilt1, Finset.card_pair hA01], fun u hu => ?_⟩
    rw [hVertsEq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu <;> rw [hu]
    · exact Or.inl hDegA0
    · exact Or.inl hDegA1
    · exact Or.inr hDegB0

  have hSwapTetFinset : ∀ {α : Type} [DecidableEq α] (u₁ u₂ u₃ u₄ : α),
      ({u₁, u₂, u₄, u₃} : Finset α) = {u₁, u₂, u₃, u₄} := by
    intro α _ u₁ u₂ u₃ u₄
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  
  
  
  
  intro N_base M_carr M_bdry K₀ hValid₀ K₁
  let D₀ : CombMan3 := zhToDummyCombMan K₀
  have hNodup0 : (K₀.tets.map tetFinset).Nodup := hValid₀.2.1
  have hCard4_0 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := hValid₀.2.2.1
  have hFaceDeg0 := hValid₀.2.2.2.2.2.2.1
  have hEdgeLk0 := hValid₀.2.2.2.2.2.2.2.1

  have hSimpInj : Function.Injective (sdSimplexDef D₀) :=
    fun _ _ h => (sdVertEquiv D₀).symm.injective (Subtype.ext h)
  have hSimpMem : ∀ u : Fin K₁.n, K₀.isSimplexOf (sdSimplexDef D₀ u) :=
    fun u => (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2
  let sdVertMk : ∀ (s : Finset (Fin K₀.n)), K₀.isSimplexOf s → Fin K₁.n :=
    fun s hs => sdVertEquiv D₀ ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  have hSimpMk : ∀ (s : Finset (Fin K₀.n)) (hs : K₀.isSimplexOf s),
      sdSimplexDef D₀ (sdVertMk s hs) = s := by
    intro s hs; dsimp [sdSimplexDef, sdVertMk]; rw [Equiv.symm_apply_apply]
  have hMkInTet : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
      sdSimplexDef D₀ (sdMkInTet D₀ t ht s) = s := by
    intro t ht s hne hsub
    have hs : s ∈ sdVertFinset D₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne, t, ht, hsub⟩
    dsimp [sdMkInTet, sdSimplexDef]
    simp only [hs, ↓reduceDIte, Equiv.symm_apply_apply]

  let permFin4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3), (0,2,3,1), (0,3,1,2),
     (1,0,3,2), (1,2,0,3), (1,3,2,0),
     (2,0,1,3), (2,1,3,0), (2,3,0,1),
     (3,0,2,1), (3,1,0,2), (3,2,1,0),
     (0,1,3,2), (0,3,2,1), (0,2,1,3),
     (1,0,2,3), (1,3,0,2), (1,2,3,0),
     (2,0,3,1), (2,3,1,0), (2,1,0,3),
     (3,0,1,2), (3,2,0,1), (3,1,2,0)]
  have hPermNodup : permFin4.Nodup := by decide
  have hPermMem : ∀ (i₀ i₁ i₂ i₃ : Fin 4),
      (i₀, i₁, i₂, i₃) ∈ permFin4 ↔
        (i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃) := by
    intro i₀ i₁ i₂ i₃
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide
  have hPermEq : ∀ p ∈ permFin4, ∀ q ∈ permFin4,
      p.1 = q.1 →
      (p.2.1 = q.1 ∨ p.2.1 = q.2.1) →
      (p.2.2.1 = q.1 ∨ p.2.2.1 = q.2.1 ∨ p.2.2.1 = q.2.2.1) →
      p = q := by
    decide
  have hPermCover : ∀ p ∈ permFin4, ∀ i : Fin 4,
      i = p.1 ∨ i = p.2.1 ∨ i = p.2.2.1 ∨ i = p.2.2.2 := by
    intro p hp i
    rcases (hPermMem p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp with ⟨h01, h02, h03, h12, h13, h23⟩
    have hc4 : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
    have hUniv : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ hc4
    have hi : i ∈ ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4)) := by
      rw [hUniv]; exact Finset.mem_univ i
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

  let tetIdx : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Fin 4 → Fin K₀.n :=
    fun t i => match i with
      | ⟨0, _⟩ => t.1
      | ⟨1, _⟩ => t.2.1
      | ⟨2, _⟩ => t.2.2.1
      | ⟨3, _⟩ => t.2.2.2
  have hTetIdxImg : ∀ t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
      Finset.univ.image (tetIdx t) = tetFinset t := by
    intro t
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, tetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [tetIdx]
    · intro hx
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hTetIdxInj : ∀ t ∈ K₀.tets, Function.Injective (tetIdx t) := by
    intro t ht i j hij
    by_contra hne
    have hSub : Finset.univ.image (tetIdx t) ⊆ (Finset.univ.erase i).image (tetIdx t) := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases hki : k = i
      · rw [hki, hij]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
      · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
    have hle1 : (Finset.univ.image (tetIdx t)).card ≤ ((Finset.univ.erase i).image (tetIdx t)).card :=
      Finset.card_le_card hSub
    have hle2 : ((Finset.univ.erase i).image (tetIdx t)).card ≤ (Finset.univ.erase i).card :=
      Finset.card_image_le
    have hcErase : (Finset.univ.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; rfl
    rw [hTetIdxImg t, hCard4_0 t ht] at hle1
    omega

  let chainOfPerm : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Finset (Fin K₁.n) :=
    fun t ht p =>
      let mk := sdMkInTet D₀ t ht
      let g := tetIdx t
      {mk {g p.1}, mk {g p.1, g p.2.1}, mk {g p.1, g p.2.1, g p.2.2.1},
       mk {g p.1, g p.2.1, g p.2.2.1, g p.2.2.2}}

  have hEmitMapEq : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      (sdTetEmit D₀ t ht).map tetFinset = permFin4.map (chainOfPerm t ht) := by
    intro t ht
    have hOdSwap : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
        tetFinset (sdMkInTet D₀ t ht {x₀}, sdMkInTet D₀ t ht {x₀, x₁},
                   sdMkInTet D₀ t ht {x₀, x₁, x₂, x₃}, sdMkInTet D₀ t ht {x₀, x₁, x₂}) =
        ({sdMkInTet D₀ t ht {x₀}, sdMkInTet D₀ t ht {x₀, x₁},
          sdMkInTet D₀ t ht {x₀, x₁, x₂}, sdMkInTet D₀ t ht {x₀, x₁, x₂, x₃}} : Finset (Fin K₁.n)) :=
      fun x₀ x₁ x₂ x₃ => hSwapTetFinset _ _ _ _
    dsimp only [sdTetEmit, permFin4, chainOfPerm, tetIdx, List.map]
    simp only [hOdSwap]
    rfl

  have hChainProps : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin 4 × Fin 4 × Fin 4 × Fin 4), p ∈ permFin4 →
      let mk := sdMkInTet D₀ t ht
      let g := tetIdx t
      sdSimplexDef D₀ (mk {g p.1}) = {g p.1} ∧
      sdSimplexDef D₀ (mk {g p.1, g p.2.1}) = {g p.1, g p.2.1} ∧
      sdSimplexDef D₀ (mk {g p.1, g p.2.1, g p.2.2.1}) = {g p.1, g p.2.1, g p.2.2.1} ∧
      sdSimplexDef D₀ (mk {g p.1, g p.2.1, g p.2.2.1, g p.2.2.2}) = tetFinset t ∧
      ({g p.1} : Finset (Fin K₀.n)).card = 1 ∧
      ({g p.1, g p.2.1} : Finset (Fin K₀.n)).card = 2 ∧
      ({g p.1, g p.2.1, g p.2.2.1} : Finset (Fin K₀.n)).card = 3 := by
    intro t ht p hp mk g
    have hInj := hTetIdxInj t ht
    have hNe := (hPermMem p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp
    rcases hNe with ⟨h01, h02, h03, h12, h13, h23⟩
    have hMemTet : ∀ i : Fin 4, g i ∈ tetFinset t := by
      intro i; rw [← hTetIdxImg t]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hS4Eq : ({g p.1, g p.2.1, g p.2.2.1, g p.2.2.2} : Finset (Fin K₀.n)) = tetFinset t := by
      rw [← hTetIdxImg t]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        rcases hx with hx | hx | hx | hx <;> rw [hx]
        · exact ⟨p.1, rfl⟩
        · exact ⟨p.2.1, rfl⟩
        · exact ⟨p.2.2.1, rfl⟩
        · exact ⟨p.2.2.2, rfl⟩
      · rintro ⟨i, rfl⟩
        dsimp only [g]
        rcases hPermCover p hp i with hi | hi | hi | hi <;> rw [hi] <;> simp
    refine ⟨hMkInTet t ht _ (Finset.singleton_nonempty _)
        (Finset.singleton_subset_iff.mpr (hMemTet p.1)),
      hMkInTet t ht _ (Finset.insert_nonempty _ _)
        (Finset.insert_subset_iff.mpr ⟨hMemTet p.1, Finset.singleton_subset_iff.mpr (hMemTet p.2.1)⟩),
      hMkInTet t ht _ (Finset.insert_nonempty _ _)
        (Finset.insert_subset_iff.mpr ⟨hMemTet p.1,
          Finset.insert_subset_iff.mpr ⟨hMemTet p.2.1, Finset.singleton_subset_iff.mpr (hMemTet p.2.2.1)⟩⟩),
      by rw [hMkInTet t ht _ (Finset.insert_nonempty _ _) (le_of_eq hS4Eq), hS4Eq],
      Finset.card_singleton _,
      Finset.card_pair (hInj.ne h01),
      ?_⟩
    have hg01 : g p.1 ≠ g p.2.1 := hInj.ne h01
    have hg02 : g p.1 ≠ g p.2.2.1 := hInj.ne h02
    have hg12 : g p.2.1 ≠ g p.2.2.1 := hInj.ne h12
    rw [Finset.card_insert_of_notMem (by simp [hg01, hg02]), Finset.card_pair hg12]

  have hNodup1 : (K₁.tets.map tetFinset).Nodup := by
    change ((K₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit D₀ t ht)).map tetFinset).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      rw [hEmitMapEq t ht]
      refine hPermNodup.map_on ?_
      intro p hp q hq hEqChain
      have hInj := hTetIdxInj t ht
      obtain ⟨hp1, hp2, hp3, hp4, hpc1, hpc2, hpc3⟩ := hChainProps t ht p hp
      obtain ⟨hq1, hq2, hq3, hq4, hqc1, hqc2, hqc3⟩ := hChainProps t ht q hq
      have hpc4 : (tetFinset t).card = 4 := hCard4_0 t ht
      have hm1 : sdMkInTet D₀ t ht {tetIdx t p.1} ∈ chainOfPerm t ht q := by
        rw [← hEqChain]; dsimp [chainOfPerm]; simp
      have hm2 : sdMkInTet D₀ t ht {tetIdx t p.1, tetIdx t p.2.1} ∈ chainOfPerm t ht q := by
        rw [← hEqChain]; dsimp [chainOfPerm]; simp
      have hm3 : sdMkInTet D₀ t ht {tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1} ∈
          chainOfPerm t ht q := by
        rw [← hEqChain]; dsimp [chainOfPerm]; simp
      dsimp only [chainOfPerm] at hm1 hm2 hm3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
      have heqS1 : ({tetIdx t p.1} : Finset (Fin K₀.n)) = {tetIdx t q.1} := by
        rcases hm1 with h | h | h | h
        · have := congrArg (sdSimplexDef D₀) h; rwa [hp1, hq1] at this
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp1, hq2, hpc1, hqc2] at this; omega
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp1, hq3, hpc1, hqc3] at this; omega
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp1, hq4, hpc1, hpc4] at this; omega
      have heqS2 : ({tetIdx t p.1, tetIdx t p.2.1} : Finset (Fin K₀.n)) =
          {tetIdx t q.1, tetIdx t q.2.1} := by
        rcases hm2 with h | h | h | h
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp2, hq1, hpc2, hqc1] at this; omega
        · have := congrArg (sdSimplexDef D₀) h; rwa [hp2, hq2] at this
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp2, hq3, hpc2, hqc3] at this; omega
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp2, hq4, hpc2, hpc4] at this; omega
      have heqS3 : ({tetIdx t p.1, tetIdx t p.2.1, tetIdx t p.2.2.1} : Finset (Fin K₀.n)) =
          {tetIdx t q.1, tetIdx t q.2.1, tetIdx t q.2.2.1} := by
        rcases hm3 with h | h | h | h
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp3, hq1, hpc3, hqc1] at this; omega
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp3, hq2, hpc3, hqc2] at this; omega
        · have := congrArg (sdSimplexDef D₀) h; rwa [hp3, hq3] at this
        · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
          rw [hp3, hq4, hpc3, hpc4] at this; omega
      have hpq1 : p.1 = q.1 := hInj (Finset.singleton_injective heqS1)
      have hpq2 : p.2.1 = q.1 ∨ p.2.1 = q.2.1 := by
        have hm : tetIdx t p.2.1 ∈ ({tetIdx t q.1, tetIdx t q.2.1} : Finset (Fin K₀.n)) := by
          rw [← heqS2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Or.inl (hInj h)
        · exact Or.inr (hInj h)
      have hpq3 : p.2.2.1 = q.1 ∨ p.2.2.1 = q.2.1 ∨ p.2.2.1 = q.2.2.1 := by
        have hm : tetIdx t p.2.2.1 ∈
            ({tetIdx t q.1, tetIdx t q.2.1, tetIdx t q.2.2.1} : Finset (Fin K₀.n)) := by
          rw [← heqS3]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Or.inl (hInj h)
        · exact Or.inr (Or.inl (hInj h))
        · exact Or.inr (Or.inr (hInj h))
      exact hPermEq p hp q hq hpq1 hpq2 hpq3
    · refine (List.nodup_attach.mpr (List.Nodup.of_map tetFinset hNodup0)).pairwise_of_forall_ne ?_
      rintro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hne
      have hne_val : t₁ ≠ t₂ := fun h => hne (Subtype.ext h)
      have hne_tet : tetFinset t₁ ≠ tetFinset t₂ := fun hEqTet =>
        hne_val ((List.nodup_map_iff_inj_on (List.Nodup.of_map tetFinset hNodup0)).mp hNodup0
          t₁ ht₁ t₂ ht₂ hEqTet)
      change List.Disjoint ((sdTetEmit D₀ t₁ ht₁).map tetFinset)
        ((sdTetEmit D₀ t₂ ht₂).map tetFinset)
      rw [List.disjoint_left]
      intro Q hQ₁ hQ₂
      rw [hEmitMapEq t₁ ht₁] at hQ₁
      rw [hEmitMapEq t₂ ht₂] at hQ₂
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hQ₁
      obtain ⟨p₂, hp₂, hEqQ⟩ := List.mem_map.mp hQ₂
      obtain ⟨hp1_1, hp1_2, hp1_3, hp1_4, hpc1_1, hpc1_2, hpc1_3⟩ := hChainProps t₁ ht₁ p₁ hp₁
      obtain ⟨hp2_1, hp2_2, hp2_3, hp2_4, hpc2_1, hpc2_2, hpc2_3⟩ := hChainProps t₂ ht₂ p₂ hp₂
      have hm4 : sdMkInTet D₀ t₂ ht₂
          {tetIdx t₂ p₂.1, tetIdx t₂ p₂.2.1, tetIdx t₂ p₂.2.2.1, tetIdx t₂ p₂.2.2.2} ∈
          chainOfPerm t₁ ht₁ p₁ := by
        rw [← hEqQ]; dsimp [chainOfPerm]; simp
      dsimp only [chainOfPerm] at hm4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
      have hcard4_2 : (tetFinset t₂).card = 4 := hCard4_0 t₂ ht₂
      rcases hm4 with h | h | h | h
      · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
        rw [hp2_4, hp1_1, hcard4_2, hpc1_1] at this; omega
      · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
        rw [hp2_4, hp1_2, hcard4_2, hpc1_2] at this; omega
      · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
        rw [hp2_4, hp1_3, hcard4_2, hpc1_3] at this; omega
      · have := congrArg (sdSimplexDef D₀) h
        rw [hp2_4, hp1_4] at this
        exact hne_tet this.symm

  let IsTetFlag : Finset (Fin K₁.n) → Prop := fun Q =>
    ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
      Q = {u₁, u₂, u₃, u₄} ∧
      (sdSimplexDef D₀ u₁).card = 1 ∧
      (sdSimplexDef D₀ u₂).card = 2 ∧
      (sdSimplexDef D₀ u₃).card = 3 ∧
      (sdSimplexDef D₀ u₄).card = 4 ∧
      sdSimplexDef D₀ u₁ ⊆ sdSimplexDef D₀ u₂ ∧
      sdSimplexDef D₀ u₂ ⊆ sdSimplexDef D₀ u₃ ∧
      sdSimplexDef D₀ u₃ ⊆ sdSimplexDef D₀ u₄ ∧
      ∃ t ∈ K₀.tets, sdSimplexDef D₀ u₄ = tetFinset t

  have hTetFlagIff : ∀ Q : Finset (Fin K₁.n), Q ∈ K₁.tets.map tetFinset ↔ IsTetFlag Q := by
    intro Q
    constructor
    · intro hQ
      change Q ∈ (K₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit D₀ t ht)).map tetFinset at hQ
      rw [List.map_flatMap, List.mem_flatMap] at hQ
      obtain ⟨⟨t, ht⟩, _, hQt⟩ := hQ
      rw [hEmitMapEq t ht, List.mem_map] at hQt
      obtain ⟨p, hp, rfl⟩ := hQt
      obtain ⟨hs1, hs2, hs3, hs4, hc1, hc2, hc3⟩ := hChainProps t ht p hp
      let mk := sdMkInTet D₀ t ht
      let g := tetIdx t
      refine ⟨mk {g p.1}, mk {g p.1, g p.2.1}, mk {g p.1, g p.2.1, g p.2.2.1},
        mk {g p.1, g p.2.1, g p.2.2.1, g p.2.2.2}, rfl,
        by rw [hs1]; exact hc1,
        by rw [hs2]; exact hc2,
        by rw [hs3]; exact hc3,
        by rw [hs4]; exact hCard4_0 t ht,
        by rw [hs1, hs2]; exact Finset.singleton_subset_iff.mpr (by simp),
        by rw [hs2, hs3]; exact hSubPair12_3 _ _ _,
        by rw [hs3, hs4]; intro x hx
           rw [← hTetIdxImg t]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
           rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        t, ht, hs4⟩
    · rintro ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, t, ht, hs4⟩
      obtain ⟨x₀, x₁, x₂, x₃, hx01, hx02, hx03, hx12, hx13, hx23, hs₁_eq, hs₂_eq, hs₃_eq, hs₄_eq⟩ :=
        hPeelChain4 (sdSimplexDef D₀ u₁) (sdSimplexDef D₀ u₂)
          (sdSimplexDef D₀ u₃) (sdSimplexDef D₀ u₄) hc1 hc2 hc3 hc4 h12 h23 h34
      have hMem4 : ∀ x ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)), ∃ i : Fin 4, tetIdx t i = x := by
        intro x hx
        have hx' : x ∈ Finset.univ.image (tetIdx t) := by
          rw [hTetIdxImg t, ← hs4, hs₄_eq]; exact hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
        exact ⟨i, rfl⟩
      obtain ⟨i₀, hi₀⟩ := hMem4 x₀ (by simp)
      obtain ⟨i₁, hi₁⟩ := hMem4 x₁ (by simp)
      obtain ⟨i₂, hi₂⟩ := hMem4 x₂ (by simp)
      obtain ⟨i₃, hi₃⟩ := hMem4 x₃ (by simp)
      have hp_mem : (i₀, i₁, i₂, i₃) ∈ permFin4 := by
        rw [hPermMem]
        exact ⟨fun h => hx01 (by rw [← hi₀, ← hi₁, h]),
          fun h => hx02 (by rw [← hi₀, ← hi₂, h]),
          fun h => hx03 (by rw [← hi₀, ← hi₃, h]),
          fun h => hx12 (by rw [← hi₁, ← hi₂, h]),
          fun h => hx13 (by rw [← hi₁, ← hi₃, h]),
          fun h => hx23 (by rw [← hi₂, ← hi₃, h])⟩
      obtain ⟨hm1, hm2, hm3, hm4, _, _, _⟩ := hChainProps t ht (i₀, i₁, i₂, i₃) hp_mem
      have hu1_eq : u₁ = sdMkInTet D₀ t ht {tetIdx t i₀} :=
        hSimpInj (by rw [hm1, hi₀]; exact hs₁_eq)
      have hu2_eq : u₂ = sdMkInTet D₀ t ht {tetIdx t i₀, tetIdx t i₁} :=
        hSimpInj (by rw [hm2, hi₀, hi₁]; exact hs₂_eq)
      have hu3_eq : u₃ = sdMkInTet D₀ t ht {tetIdx t i₀, tetIdx t i₁, tetIdx t i₂} :=
        hSimpInj (by rw [hm3, hi₀, hi₁, hi₂]; exact hs₃_eq)
      have hu4_eq : u₄ = sdMkInTet D₀ t ht
          {tetIdx t i₀, tetIdx t i₁, tetIdx t i₂, tetIdx t i₃} :=
        hSimpInj (by rw [hm4]; exact hs4)
      change {u₁, u₂, u₃, u₄} ∈
        (K₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit D₀ t ht)).map tetFinset
      rw [List.map_flatMap, List.mem_flatMap]
      refine ⟨⟨t, ht⟩, List.mem_attach _ _, ?_⟩
      rw [hEmitMapEq t ht, List.mem_map]
      refine ⟨(i₀, i₁, i₂, i₃), hp_mem, ?_⟩
      dsimp [chainOfPerm]
      rw [← hu1_eq, ← hu2_eq, ← hu3_eq, ← hu4_eq]

  have hCardNeVert : ∀ {x y : Fin K₁.n},
      (sdSimplexDef D₀ x).card ≠ (sdSimplexDef D₀ y).card → x ≠ y :=
    fun hne heq => hne (heq ▸ rfl)

  have hMem3Eq : ∀ {u v₁ v₂ v₃ : Fin K₁.n},
      (sdSimplexDef D₀ v₁).card = 1 → (sdSimplexDef D₀ v₂).card = 2 →
      (sdSimplexDef D₀ v₃).card = 3 →
      u ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) →
      (sdSimplexDef D₀ u).card ≠ 4 ∧
      ((sdSimplexDef D₀ u).card = 2 → v₂ = u) ∧
      ((sdSimplexDef D₀ u).card = 3 → v₃ = u) := by
    intro u v₁ v₂ v₃ hc1 hc2 hc3 hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)
    · refine ⟨fun hc => ?_, fun _ => h.symm, fun hc => ?_⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)
    · refine ⟨fun hc => ?_, fun hc => ?_, fun _ => h.symm⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)

  have hMem4Eq : ∀ {u v₁ v₂ v₃ v₄ : Fin K₁.n},
      (sdSimplexDef D₀ v₁).card = 1 → (sdSimplexDef D₀ v₂).card = 2 →
      (sdSimplexDef D₀ v₃).card = 3 → (sdSimplexDef D₀ v₄).card = 4 →
      u ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) →
      ((sdSimplexDef D₀ u).card = 1 → v₁ = u) ∧
      ((sdSimplexDef D₀ u).card = 2 → v₂ = u) ∧
      ((sdSimplexDef D₀ u).card = 3 → v₃ = u) ∧
      ((sdSimplexDef D₀ u).card = 4 → v₄ = u) := by
    intro u v₁ v₂ v₃ v₄ hc1 hc2 hc3 hc4 hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · refine ⟨fun _ => h.symm, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)
    · refine ⟨fun hc => ?_, fun _ => h.symm, fun hc => ?_, fun hc => ?_⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)
    · refine ⟨fun hc => ?_, fun hc => ?_, fun _ => h.symm, fun hc => ?_⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)
    · refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun _ => h.symm⟩ <;>
        (have hce := congrArg (fun z => (sdSimplexDef D₀ z).card) h; omega)

  let IsBdryChain : Finset (Fin K₁.n) → Prop := fun F =>
    ∃ u₁ u₂ u₃ : Fin K₁.n,
      F = {u₁, u₂, u₃} ∧
      (sdSimplexDef D₀ u₁).card = 1 ∧
      (sdSimplexDef D₀ u₂).card = 2 ∧
      (sdSimplexDef D₀ u₃).card = 3 ∧
      sdSimplexDef D₀ u₁ ⊆ sdSimplexDef D₀ u₂ ∧
      sdSimplexDef D₀ u₂ ⊆ sdSimplexDef D₀ u₃ ∧
      K₀.isBdryFace (sdSimplexDef D₀ u₃)

  have hChain123Count : ∀ (u₁ u₂ u₃ : Fin K₁.n),
      (sdSimplexDef D₀ u₁).card = 1 →
      (sdSimplexDef D₀ u₂).card = 2 →
      (sdSimplexDef D₀ u₃).card = 3 →
      sdSimplexDef D₀ u₁ ⊆ sdSimplexDef D₀ u₂ →
      sdSimplexDef D₀ u₂ ⊆ sdSimplexDef D₀ u₃ →
      ((K₁.tets.map tetFinset).toFinset.filter (fun Q => ({u₁, u₂, u₃} : Finset (Fin K₁.n)) ⊆ Q)).card =
        ((K₀.tets.map tetFinset).toFinset.filter (fun S₄ => sdSimplexDef D₀ u₃ ⊆ S₄)).card := by
    intro u₁ u₂ u₃ hc1 hc2 hc3 h12 h23
    let F : Finset (Fin K₁.n) := {u₁, u₂, u₃}
    let L₁_set := (K₁.tets.map tetFinset).toFinset
    let L₀_set := (K₀.tets.map tetFinset).toFinset
    let φ : Finset (Fin K₀.n) → Finset (Fin K₁.n) := fun S₄ =>
      if hS : S₄ ∈ sdVertFinset D₀ then {u₁, u₂, u₃, sdVertEquiv D₀ ⟨S₄, hS⟩} else ∅
    have hTetInSdVert : ∀ t ∈ K₀.tets, tetFinset t ∈ sdVertFinset D₀ := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mp (by rw [hCard4_0 t ht]; omega), t, ht, Finset.Subset.refl _⟩
    have hImg : (L₀_set.filter (fun S₄ => sdSimplexDef D₀ u₃ ⊆ S₄)).image φ =
        L₁_set.filter (fun Q => F ⊆ Q) := by
      ext Q
      simp only [Finset.mem_image, Finset.mem_filter, L₁_set, L₀_set, List.mem_toFinset]
      constructor
      · rintro ⟨S₄, ⟨hS₄_mem, hs3_sub⟩, rfl⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS₄_mem
        have hS_mem := hTetInSdVert t ht
        let u₄ : Fin K₁.n := sdVertEquiv D₀ ⟨tetFinset t, hS_mem⟩
        have hu4_s : sdSimplexDef D₀ u₄ = tetFinset t := by
          dsimp [u₄, sdSimplexDef]; rw [Equiv.symm_apply_apply]
        simp only [φ, hS_mem, ↓reduceDIte]
        exact ⟨(hTetFlagIff _).mpr ⟨u₁, u₂, u₃, u₄, rfl,
          hc1, hc2, hc3, by rw [hu4_s]; exact hCard4_0 t ht,
          h12, h23, by rwa [hu4_s], t, ht, hu4_s⟩,
          hSubTriple123_4 u₁ u₂ u₃ u₄⟩
      · rintro ⟨hQ_mem, hF_sub⟩
        obtain ⟨v₁, v₂, v₃, v₄, rfl, hvc1, hvc2, hvc3, hvc4, _, _, hv34, t, ht, hvs4⟩ :=
          (hTetFlagIff Q).mp hQ_mem
        have hm1 : u₁ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := hF_sub (by simp [F])
        have hm2 : u₂ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := hF_sub (by simp [F])
        have hm3 : u₃ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := hF_sub (by simp [F])
        have hv1u : v₁ = u₁ := (hMem4Eq hvc1 hvc2 hvc3 hvc4 hm1).1 hc1
        have hv2u : v₂ = u₂ := (hMem4Eq hvc1 hvc2 hvc3 hvc4 hm2).2.1 hc2
        have hv3u : v₃ = u₃ := (hMem4Eq hvc1 hvc2 hvc3 hvc4 hm3).2.2.1 hc3
        subst hv1u; subst hv2u; subst hv3u
        have hS_mem := hTetInSdVert t ht
        have hv4_eq : v₄ = sdVertEquiv D₀ ⟨tetFinset t, hS_mem⟩ := by
          refine hSimpInj ?_
          dsimp [sdSimplexDef]; rw [Equiv.symm_apply_apply]; exact hvs4
        refine ⟨tetFinset t, ⟨List.mem_map_of_mem ht, by rwa [← hvs4]⟩, ?_⟩
        simp only [φ, hS_mem, ↓reduceDIte, hv4_eq]
    rw [← hImg]
    refine Finset.card_image_of_injOn ?_
    intro S₄ hS₄ S₄' hS₄' hEqPhi
    simp only [Finset.mem_coe, Finset.mem_filter, L₀_set, List.mem_toFinset] at hS₄ hS₄'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS₄.1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hS₄'.1
    have hSm := hTetInSdVert t ht
    have hSm' := hTetInSdVert t' ht'
    simp only [φ, hSm, hSm', ↓reduceDIte] at hEqPhi
    let w₄ : Fin K₁.n := sdVertEquiv D₀ ⟨tetFinset t, hSm⟩
    let w₄' : Fin K₁.n := sdVertEquiv D₀ ⟨tetFinset t', hSm'⟩
    have hw4_s : sdSimplexDef D₀ w₄ = tetFinset t := by
      dsimp [w₄, sdSimplexDef]; rw [Equiv.symm_apply_apply]
    have hw4'_s : sdSimplexDef D₀ w₄' = tetFinset t' := by
      dsimp [w₄', sdSimplexDef]; rw [Equiv.symm_apply_apply]
    have hm : w₄ ∈ ({u₁, u₂, u₃, w₄'} : Finset (Fin K₁.n)) := by
      change sdVertEquiv D₀ ⟨tetFinset t, hSm⟩ ∈ _
      rw [← hEqPhi]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hw4_s, hCard4_0 t ht, hc1] at this; omega
    · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hw4_s, hCard4_0 t ht, hc2] at this; omega
    · have := congrArg (fun u => (sdSimplexDef D₀ u).card) h
      rw [hw4_s, hCard4_0 t ht, hc3] at this; omega
    · have := congrArg (sdSimplexDef D₀) h
      rwa [hw4_s, hw4'_s] at this

  have hBdryFaceIff : ∀ F : Finset (Fin K₁.n), K₁.isBdryFace F ↔ IsBdryChain F := by
    intro F
    constructor
    · rintro ⟨hF_card, hF_len⟩
      have hPos : 0 < (K₁.tets.filter (fun q => decide (F ⊆ tetFinset q))).length := by omega
      obtain ⟨q₀, hq₀_mem⟩ := List.exists_mem_of_length_pos hPos
      rcases List.mem_filter.mp hq₀_mem with ⟨hq₀_tet, hF_sub_q₀⟩
      have hF_sub : F ⊆ tetFinset q₀ := of_decide_eq_true hF_sub_q₀
      obtain ⟨u₁, u₂, u₃, u₄, hq₀_eq, hc1, hc2, hc3, hc4, h12, h23, h34, t₀, ht₀, hs4⟩ :=
        (hTetFlagIff (tetFinset q₀)).mp (List.mem_map_of_mem hq₀_tet)
      rw [hq₀_eq] at hF_sub
      rw [hTetSupLenCard K₁.tets hNodup1 F] at hF_len
      by_cases h4 : u₄ ∈ F
      · exfalso
        have hNotAll3 : ¬ (u₁ ∈ F ∧ u₂ ∈ F ∧ u₃ ∈ F) := by
          rintro ⟨h1, h2, h3⟩
          have hSub4 : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) ⊆ F := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hq4 : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)).card = 4 := by
            have h12n : u₁ ≠ u₂ := hCardNeVert (by omega)
            have h13n : u₁ ≠ u₃ := hCardNeVert (by omega)
            have h14n : u₁ ≠ u₄ := hCardNeVert (by omega)
            have h23n : u₂ ≠ u₃ := hCardNeVert (by omega)
            have h24n : u₂ ≠ u₄ := hCardNeVert (by omega)
            have h34n : u₃ ≠ u₄ := hCardNeVert (by omega)
            rw [Finset.card_insert_of_notMem (by simp [h12n, h13n, h14n])]
            rw [Finset.card_insert_of_notMem (by simp [h23n, h24n])]
            rw [Finset.card_pair h34n]
          have hle := Finset.card_le_card hSub4
          omega
        obtain ⟨x₀, x₁, x₂, x₃, hx01, hx02, hx03, hx12, hx13, hx23, hs₁_eq, hs₂_eq, hs₃_eq, hs₄_eq⟩ :=
          hPeelChain4 (sdSimplexDef D₀ u₁) (sdSimplexDef D₀ u₂)
            (sdSimplexDef D₀ u₃) (sdSimplexDef D₀ u₄) hc1 hc2 hc3 hc4 h12 h23 h34
        have hTwoFlags : ∃ Q' : Finset (Fin K₁.n),
            IsTetFlag Q' ∧ F ⊆ Q' ∧ Q' ≠ {u₁, u₂, u₃, u₄} := by
          by_cases h1 : u₁ ∈ F
          · by_cases h2 : u₂ ∈ F
            · have h3 : u₃ ∉ F := fun h3 => hNotAll3 ⟨h1, h2, h3⟩
              let u₃' := sdMkInTet D₀ t₀ ht₀ {x₀, x₁, x₃}
              have hSub3' : ({x₀, x₁, x₃} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
                rw [← hs4, hs₄_eq]; exact hSubTriple124_4 x₀ x₁ x₂ x₃
              have hs3'_def : sdSimplexDef D₀ u₃' = {x₀, x₁, x₃} :=
                hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) hSub3'
              have hc3' : (sdSimplexDef D₀ u₃').card = 3 := by
                rw [hs3'_def, Finset.card_insert_of_notMem (by simp [hx01, hx03]), Finset.card_pair hx13]
              refine ⟨{u₁, u₂, u₃', u₄},
                ⟨u₁, u₂, u₃', u₄, rfl, hc1, hc2, hc3', hc4, h12,
                  by rw [hs₂_eq, hs3'_def]; exact hSubPair12_3 x₀ x₁ x₃,
                  by rw [hs3'_def]; exact le_trans hSub3' (le_of_eq hs4.symm),
                  t₀, ht₀, hs4⟩,
                fun z hz => ?_, ?_⟩
              · have hz4 := hF_sub hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
                rcases hz4 with hz4 | hz4 | hz4 | hz4 <;> rw [hz4] at hz ⊢
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact False.elim (h3 hz)
                · exact Or.inr (Or.inr (Or.inr rfl))
              · intro hEqQ
                have hm : u₃' ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
                have hu3_eq : u₃ = u₃' := (hMem4Eq hc1 hc2 hc3 hc4 hm).2.2.1 hc3'
                have hsEq : sdSimplexDef D₀ u₃' = sdSimplexDef D₀ u₃ := congrArg (sdSimplexDef D₀) hu3_eq.symm
                rw [hs3'_def, hs₃_eq] at hsEq
                have hx3_in : x₃ ∈ ({x₀, x₁, x₂} : Finset (Fin K₀.n)) := by rw [← hsEq]; simp
                simp [hx03.symm, hx13.symm, hx23.symm] at hx3_in
            · let u₂' := sdMkInTet D₀ t₀ ht₀ {x₀, x₂}
              have hSub2' : ({x₀, x₂} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
                rw [← hs4, hs₄_eq]; exact hSubPair13_4 x₀ x₁ x₂ x₃
              have hs2'_def : sdSimplexDef D₀ u₂' = {x₀, x₂} :=
                hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) hSub2'
              have hc2' : (sdSimplexDef D₀ u₂').card = 2 := by
                rw [hs2'_def, Finset.card_pair hx02]
              refine ⟨{u₁, u₂', u₃, u₄},
                ⟨u₁, u₂', u₃, u₄, rfl, hc1, hc2', hc3, hc4,
                  by rw [hs₁_eq, hs2'_def]; exact Finset.singleton_subset_iff.mpr (by simp),
                  by rw [hs2'_def, hs₃_eq]; exact hSubPair13_3 x₀ x₁ x₂,
                  h34, t₀, ht₀, hs4⟩,
                fun z hz => ?_, ?_⟩
              · have hz4 := hF_sub hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
                rcases hz4 with hz4 | hz4 | hz4 | hz4 <;> rw [hz4] at hz ⊢
                · exact Or.inl rfl
                · exact False.elim (h2 hz)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              · intro hEqQ
                have hm : u₂' ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
                have hu2_eq : u₂ = u₂' := (hMem4Eq hc1 hc2 hc3 hc4 hm).2.1 hc2'
                have hsEq : sdSimplexDef D₀ u₂' = sdSimplexDef D₀ u₂ := congrArg (sdSimplexDef D₀) hu2_eq.symm
                rw [hs2'_def, hs₂_eq] at hsEq
                have hx2_in : x₂ ∈ ({x₀, x₁} : Finset (Fin K₀.n)) := by rw [← hsEq]; simp
                simp [hx02.symm, hx12.symm] at hx2_in
          · let u₁' := sdMkInTet D₀ t₀ ht₀ {x₁}
            have hSub1' : ({x₁} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
              rw [← hs4, hs₄_eq]; simp
            have hs1'_def : sdSimplexDef D₀ u₁' = {x₁} :=
              hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _) hSub1'
            have hc1' : (sdSimplexDef D₀ u₁').card = 1 := by
              rw [hs1'_def, Finset.card_singleton]
            refine ⟨{u₁', u₂, u₃, u₄},
              ⟨u₁', u₂, u₃, u₄, rfl, hc1', hc2, hc3, hc4,
                by rw [hs1'_def, hs₂_eq]; simp,
                h23, h34, t₀, ht₀, hs4⟩,
              fun z hz => ?_, ?_⟩
            · have hz4 := hF_sub hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
              rcases hz4 with hz4 | hz4 | hz4 | hz4 <;> rw [hz4] at hz ⊢
              · exact False.elim (h1 hz)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            · intro hEqQ
              have hm : u₁' ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
              have hu1_eq : u₁ = u₁' := (hMem4Eq hc1 hc2 hc3 hc4 hm).1 hc1'
              have hsEq : sdSimplexDef D₀ u₁' = sdSimplexDef D₀ u₁ := congrArg (sdSimplexDef D₀) hu1_eq.symm
              rw [hs1'_def, hs₁_eq] at hsEq
              exact hx01 (Finset.singleton_injective hsEq).symm
        obtain ⟨Q', hQ'_flag, hF_sub_Q', hQ'_ne⟩ := hTwoFlags
        have hSubPair : ({{u₁, u₂, u₃, u₄}, Q'} : Finset (Finset (Fin K₁.n))) ⊆
            (K₁.tets.map tetFinset).toFinset.filter (fun Q => F ⊆ Q) := by
          intro Q hQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          simp only [Finset.mem_filter, List.mem_toFinset]
          rcases hQ with hQ | hQ <;> rw [hQ]
          · exact ⟨hq₀_eq ▸ List.mem_map_of_mem hq₀_tet, hF_sub⟩
          · exact ⟨(hTetFlagIff Q').mpr hQ'_flag, hF_sub_Q'⟩
        have hCardge2 : 2 ≤ ((K₁.tets.map tetFinset).toFinset.filter (fun Q => F ⊆ Q)).card := by
          calc 2 = ({{u₁, u₂, u₃, u₄}, Q'} : Finset (Finset (Fin K₁.n))).card :=
                (Finset.card_pair hQ'_ne.symm).symm
            _ ≤ _ := Finset.card_le_card hSubPair
        omega
      · have hF_sub3 : F ⊆ {u₁, u₂, u₃} := by
          intro z hz
          have hz4 := hF_sub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with hz4 | hz4 | hz4 | hz4 <;> rw [hz4] at hz ⊢
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (h4 hz)
        have hc_le3 : ({u₁, u₂, u₃} : Finset (Fin K₁.n)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        have hF_eq : F = {u₁, u₂, u₃} :=
          Finset.eq_of_subset_of_card_le hF_sub3 (by omega)
        refine ⟨u₁, u₂, u₃, hF_eq, hc1, hc2, hc3, h12, h23, hc3, ?_⟩
        rw [hTetSupLenCard K₀.tets hNodup0 (sdSimplexDef D₀ u₃)]
        rw [hF_eq, hChain123Count u₁ u₂ u₃ hc1 hc2 hc3 h12 h23] at hF_len
        exact hF_len
    · rintro ⟨u₁, u₂, u₃, rfl, hc1, hc2, hc3, h12, h23, _, hs3_len⟩
      have h12n : u₁ ≠ u₂ := hCardNeVert (by omega)
      have h13n : u₁ ≠ u₃ := hCardNeVert (by omega)
      have h23n : u₂ ≠ u₃ := hCardNeVert (by omega)
      have hcF : ({u₁, u₂, u₃} : Finset (Fin K₁.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12n, h13n]), Finset.card_pair h23n]
      refine ⟨hcF, ?_⟩
      rw [hTetSupLenCard K₁.tets hNodup1 {u₁, u₂, u₃},
          hChain123Count u₁ u₂ u₃ hc1 hc2 hc3 h12 h23,
          ← hTetSupLenCard K₀.tets hNodup0 (sdSimplexDef D₀ u₃)]
      exact hs3_len

  
  
  
  suffices hOrdered : ∀ (u_a u_b : Fin K₁.n),
      sdSimplexDef D₀ u_a ⊂ sdSimplexDef D₀ u_b →
      K₁.isSimplexOf {u_a, u_b} →
      let E : Finset (Fin K₁.n) := {u_a, u_b}
      let lkEdges := (K₁.tets.filter (fun q => decide (E ⊆ tetFinset q))).map (fun q => tetFinset q \ E)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) by
    intro E hE_card hE_simp
    obtain ⟨_, q₀, hq₀, hE_sub⟩ := id hE_simp
    obtain ⟨u₁, u₂, u₃, u₄, hq₀_eq, hc1, hc2, hc3, hc4, h12, h23, h34, _, _, _⟩ :=
      (hTetFlagIff (tetFinset q₀)).mp (List.mem_map_of_mem hq₀)
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hE_card
    have hx_mem : x ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hq₀_eq ▸ hE_sub (by simp)
    have hy_mem : y ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hq₀_eq ▸ hE_sub (by simp)
    have hChainOrder : ∀ a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)),
        ∀ b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)), a ≠ b →
        sdSimplexDef D₀ a ⊂ sdSimplexDef D₀ b ∨ sdSimplexDef D₀ b ⊂ sdSimplexDef D₀ a := by
      intro a ha b hb hab
      have hSubOfLt : ∀ v ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)),
          ∀ w ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)),
          (sdSimplexDef D₀ v).card < (sdSimplexDef D₀ w).card →
          sdSimplexDef D₀ v ⊂ sdSimplexDef D₀ w := by
        intro v hv w hw hlt
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => by rw [hEq] at hlt; omega⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
        rcases hv with hv | hv | hv | hv <;> rcases hw with hw | hw | hw | hw <;>
          (rw [hv, hw] at hlt ⊢; try (exfalso; omega))
        · exact h12
        · exact Finset.Subset.trans h12 h23
        · exact Finset.Subset.trans h12 (Finset.Subset.trans h23 h34)
        · exact h23
        · exact Finset.Subset.trans h23 h34
        · exact h34
      have hCardNe : (sdSimplexDef D₀ a).card ≠ (sdSimplexDef D₀ b).card := by
        intro hEqC
        have ha4 := hMem4Eq hc1 hc2 hc3 hc4 ha
        have hb4 := hMem4Eq hc1 hc2 hc3 hc4 hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha | ha
        · have hca : (sdSimplexDef D₀ a).card = 1 := by rw [ha]; exact hc1
          exact hab ((ha4.1 hca).symm.trans (hb4.1 (hEqC ▸ hca)))
        · have hca : (sdSimplexDef D₀ a).card = 2 := by rw [ha]; exact hc2
          exact hab ((ha4.2.1 hca).symm.trans (hb4.2.1 (hEqC ▸ hca)))
        · have hca : (sdSimplexDef D₀ a).card = 3 := by rw [ha]; exact hc3
          exact hab ((ha4.2.2.1 hca).symm.trans (hb4.2.2.1 (hEqC ▸ hca)))
        · have hca : (sdSimplexDef D₀ a).card = 4 := by rw [ha]; exact hc4
          exact hab ((ha4.2.2.2 hca).symm.trans (hb4.2.2.2 (hEqC ▸ hca)))
      rcases lt_or_gt_of_ne hCardNe with hlt | hgt
      · exact Or.inl (hSubOfLt a ha b hb hlt)
      · exact Or.inr (hSubOfLt b hb a ha hgt)
    rcases hChainOrder x hx_mem y hy_mem hxy with hxy_ssub | hyx_ssub
    · exact hOrdered x y hxy_ssub hE_simp
    · rw [Finset.pair_comm x y] at hE_simp ⊢
      exact hOrdered y x hyx_ssub hE_simp

  
  intro u_a u_b h_ssub hE_simp E lkEdges lkVerts
  set s_a := sdSimplexDef D₀ u_a
  set s_b := sdSimplexDef D₀ u_b
  have hsa_card_def : (sdSimplexDef D₀ u_a).card = s_a.card := rfl
  have hsb_card_def : (sdSimplexDef D₀ u_b).card = s_b.card := rfl
  have hab_sub : s_a ⊆ s_b := h_ssub.1
  have hab_card_lt : s_a.card < s_b.card := Finset.card_lt_card h_ssub
  obtain ⟨hs_a_ne, _⟩ := hSimpMem u_a
  obtain ⟨hs_b_ne, t₀, ht₀, hs_b_sub_t₀⟩ := hSimpMem u_b
  have hsa_pos : 0 < s_a.card := Finset.card_pos.mpr hs_a_ne
  have hsb_le4 : s_b.card ≤ 4 := by
    calc s_b.card ≤ (tetFinset t₀).card := Finset.card_le_card hs_b_sub_t₀
      _ = 4 := hCard4_0 t₀ ht₀
  have hLkNodup : lkEdges.Nodup := hSdiffNodup tetFinset K₁.tets E hNodup1
  have hEdSetMem : ∀ e₁ : Finset (Fin K₁.n),
      e₁ ∈ lkEdges.toFinset ↔ ∃ Q : Finset (Fin K₁.n), IsTetFlag Q ∧ E ⊆ Q ∧ e₁ = Q \ E := by
    intro e₁
    rw [List.mem_toFinset]
    simp only [lkEdges, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨q, ⟨hq_mem, hEq_sub⟩, h_sdiff⟩
      exact ⟨tetFinset q, (hTetFlagIff _).mp (List.mem_map_of_mem hq_mem),
        of_decide_eq_true hEq_sub, h_sdiff.symm⟩
    · rintro ⟨Q, hQ_flag, hE_sub_Q, rfl⟩
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp ((hTetFlagIff Q).mpr hQ_flag)
      exact ⟨q, ⟨hq_mem, decide_eq_true hE_sub_Q⟩, rfl⟩

  
  have hsb_cases : s_b.card = 4 ∨ s_b.card = 3 ∨ (s_a.card = 1 ∧ s_b.card = 2) := by omega
  rcases hsb_cases with hsb4 | hsb3 | ⟨hsa1, hsb2⟩
  · 
    
    
    have hsb_eq_t₀ : s_b = tetFinset t₀ :=
      Finset.eq_of_subset_of_card_le hs_b_sub_t₀ (by rw [hCard4_0 t₀ ht₀, hsb4])
    have hNotBdry : ¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F := by
      rintro ⟨F, hF_bdry, hE_sub_F⟩
      obtain ⟨v₁, v₂, v₃, rfl, hvc1, hvc2, hvc3, _, _, _⟩ := (hBdryFaceIff F).mp hF_bdry
      have hub_in : u_b ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := hE_sub_F (by simp [E])
      exact (hMem3Eq hvc1 hvc2 hvc3 hub_in).1 hsb4
    suffices hInt : IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 from
      ⟨hInt.1, fun hB => False.elim (hNotBdry hB), fun _ => hInt.2⟩
    let mk := sdMkInTet D₀ t₀ ht₀
    have hsa_cases : s_a.card = 3 ∨ s_a.card = 2 ∨ s_a.card = 1 := by omega
    rcases hsa_cases with hsa3 | hsa2 | hsa1
    · 
      obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hsa_eq⟩ := Finset.card_eq_three.mp hsa3
      let a₀ := mk {v₀}; let b₀ := mk {v₀, v₁}
      let a₁ := mk {v₁}; let b₁ := mk {v₁, v₂}
      let a₂ := mk {v₂}; let b₂ := mk {v₂, v₀}
      have hv_in : ∀ x ∈ ({v₀, v₁, v₂} : Finset (Fin K₀.n)), x ∈ tetFinset t₀ := by
        rw [← hsa_eq, ← hsb_eq_t₀]; exact fun x hx => hab_sub hx
      have hv0_t : v₀ ∈ tetFinset t₀ := hv_in v₀ (by simp)
      have hv1_t : v₁ ∈ tetFinset t₀ := hv_in v₁ (by simp)
      have hv2_t : v₂ ∈ tetFinset t₀ := hv_in v₂ (by simp)
      have ha0_s : sdSimplexDef D₀ a₀ = {v₀} :=
        hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hv0_t)
      have ha1_s : sdSimplexDef D₀ a₁ = {v₁} :=
        hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hv1_t)
      have ha2_s : sdSimplexDef D₀ a₂ = {v₂} :=
        hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hv2_t)
      have hb0_s : sdSimplexDef D₀ b₀ = {v₀, v₁} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hv0_t, Finset.singleton_subset_iff.mpr hv1_t⟩)
      have hb1_s : sdSimplexDef D₀ b₁ = {v₁, v₂} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hv1_t, Finset.singleton_subset_iff.mpr hv2_t⟩)
      have hb2_s : sdSimplexDef D₀ b₂ = {v₂, v₀} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hv2_t, Finset.singleton_subset_iff.mpr hv0_t⟩)
      have hca0 : (sdSimplexDef D₀ a₀).card = 1 := by rw [ha0_s]; simp
      have hca1 : (sdSimplexDef D₀ a₁).card = 1 := by rw [ha1_s]; simp
      have hca2 : (sdSimplexDef D₀ a₂).card = 1 := by rw [ha2_s]; simp
      have hcb0 : (sdSimplexDef D₀ b₀).card = 2 := by rw [hb0_s, Finset.card_pair hv01]
      have hcb1 : (sdSimplexDef D₀ b₁).card = 2 := by rw [hb1_s, Finset.card_pair hv12]
      have hcb2 : (sdSimplexDef D₀ b₂).card = 2 := by rw [hb2_s, Finset.card_pair hv02.symm]
      have hNod6 : [a₀, b₀, a₁, b₁, a₂, b₂].Nodup := by
        refine hNodup6OfNe
          (hCardNeVert (by omega))
          (fun h => hv01 (Finset.singleton_injective (by rw [← ha0_s, ← ha1_s, h])))
          (hCardNeVert (by omega))
          (fun h => hv02 (Finset.singleton_injective (by rw [← ha0_s, ← ha2_s, h])))
          (hCardNeVert (by omega))
          (hCardNeVert (by omega)) ?_ (hCardNeVert (by omega)) ?_
          (hCardNeVert (by omega))
          (fun h => hv12 (Finset.singleton_injective (by rw [← ha1_s, ← ha2_s, h])))
          (hCardNeVert (by omega))
          (hCardNeVert (by omega)) ?_
          (hCardNeVert (by omega))
        · intro h
          have hm : v₀ ∈ ({v₁, v₂} : Finset (Fin K₀.n)) := by rw [← hb1_s, ← h, hb0_s]; simp
          simp [hv01, hv02] at hm
        · intro h
          have hm : v₁ ∈ ({v₂, v₀} : Finset (Fin K₀.n)) := by rw [← hb2_s, ← h, hb0_s]; simp
          simp [hv12, hv01.symm] at hm
        · intro h
          have hm : v₁ ∈ ({v₂, v₀} : Finset (Fin K₀.n)) := by rw [← hb2_s, ← h, hb1_s]; simp
          simp [hv12, hv01.symm] at hm
      have hMakeFlag34 : ∀ (u₁ u₂ : Fin K₁.n),
          (sdSimplexDef D₀ u₁).card = 1 → (sdSimplexDef D₀ u₂).card = 2 →
          sdSimplexDef D₀ u₁ ⊆ sdSimplexDef D₀ u₂ → sdSimplexDef D₀ u₂ ⊆ s_a →
          ({u₁, u₂} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset := by
        intro u₁ u₂ hc1 hc2 h12 h2a
        have hQ := hQuad34 u₁ u₂ u_a u_b
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
        rw [hEdSetMem]
        exact ⟨{u₁, u₂, u_a, u_b},
          ⟨u₁, u₂, u_a, u_b, rfl, hc1, hc2, hsa3, hsb4, h12, h2a, hab_sub, t₀, ht₀, hsb_eq_t₀⟩,
          hQ.1, hQ.2.symm⟩
      have hEdEq : lkEdges.toFinset = {{a₀, b₀}, {b₀, a₁}, {a₁, b₁}, {b₁, a₂}, {a₂, b₂}, {b₂, a₀}} := by
        ext e₁
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he₁
          obtain ⟨Q, ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, _, _, _⟩, hE_sub, rfl⟩ :=
            (hEdSetMem e₁).mp he₁
          have hua_mem : u_a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hub_mem : u_b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hu3_eq : u₃ = u_a := (hMem4Eq hc1 hc2 hc3 hc4 hua_mem).2.2.1 hsa3
          have hu4_eq : u₄ = u_b := (hMem4Eq hc1 hc2 hc3 hc4 hub_mem).2.2.2 hsb4
          rw [hu3_eq] at h23 ⊢
          rw [hu4_eq]
          have hSdiff : ({u₁, u₂, u_a, u_b} : Finset (Fin K₁.n)) \ E = {u₁, u₂} :=
            (hQuad34 u₁ u₂ u_a u_b
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))).2
          rw [hSdiff]
          have hs2_sub : sdSimplexDef D₀ u₂ ⊆ {v₀, v₁, v₂} := hsa_eq ▸ h23
          rcases hSub2_of_sub3 hv01 hv02 hv12 hs2_sub hc2 with hs2 | hs2 | hs2
          · have hu2 : u₂ = b₀ := hSimpInj (hs2.trans hb0_s.symm)
            rcases hSub1_of_sub2 (hs2 ▸ h12) hc1 with hs1 | hs1
            · have hu1 : u₁ = a₀ := hSimpInj (hs1.trans ha0_s.symm)
              rw [hu1, hu2]; left; rfl
            · have hu1 : u₁ = a₁ := hSimpInj (hs1.trans ha1_s.symm)
              rw [hu1, hu2, Finset.pair_comm a₁ b₀]; right; left; rfl
          · have hu2 : u₂ = b₁ := hSimpInj (hs2.trans hb1_s.symm)
            rcases hSub1_of_sub2 (hs2 ▸ h12) hc1 with hs1 | hs1
            · have hu1 : u₁ = a₁ := hSimpInj (hs1.trans ha1_s.symm)
              rw [hu1, hu2]; right; right; left; rfl
            · have hu1 : u₁ = a₂ := hSimpInj (hs1.trans ha2_s.symm)
              rw [hu1, hu2, Finset.pair_comm a₂ b₁]; right; right; right; left; rfl
          · have hu2 : u₂ = b₂ := hSimpInj (hs2.trans hb2_s.symm)
            rcases hSub1_of_sub2 (hs2 ▸ h12) hc1 with hs1 | hs1
            · have hu1 : u₁ = a₂ := hSimpInj (hs1.trans ha2_s.symm)
              rw [hu1, hu2]; right; right; right; right; left; rfl
            · have hu1 : u₁ = a₀ := hSimpInj (hs1.trans ha0_s.symm)
              rw [hu1, hu2, Finset.pair_comm a₀ b₂]; right; right; right; right; right; rfl
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hMakeFlag34 a₀ b₀ hca0 hcb0 (by rw [ha0_s, hb0_s]; simp)
              (by rw [hb0_s, hsa_eq]; exact hSubPair12_3 v₀ v₁ v₂)
          · rw [Finset.pair_comm b₀ a₁]
            exact hMakeFlag34 a₁ b₀ hca1 hcb0 (by rw [ha1_s, hb0_s]; simp)
              (by rw [hb0_s, hsa_eq]; exact hSubPair12_3 v₀ v₁ v₂)
          · exact hMakeFlag34 a₁ b₁ hca1 hcb1 (by rw [ha1_s, hb1_s]; simp)
              (by rw [hb1_s, hsa_eq]; exact hSubPair23_3 v₀ v₁ v₂)
          · rw [Finset.pair_comm b₁ a₂]
            exact hMakeFlag34 a₂ b₁ hca2 hcb1 (by rw [ha2_s, hb1_s]; simp)
              (by rw [hb1_s, hsa_eq]; exact hSubPair23_3 v₀ v₁ v₂)
          · exact hMakeFlag34 a₂ b₂ hca2 hcb2 (by rw [ha2_s, hb2_s]; simp)
              (by rw [hb2_s, hsa_eq]; exact hSubPair31_3 v₀ v₁ v₂)
          · rw [Finset.pair_comm b₂ a₀]
            exact hMakeFlag34 a₀ b₂ hca0 hcb2 (by rw [ha0_s, hb2_s]; simp)
              (by rw [hb2_s, hsa_eq]; exact hSubPair31_3 v₀ v₁ v₂)
      exact hGraphC6 lkEdges a₀ b₀ a₁ b₁ a₂ b₂ hLkNodup hNod6 hEdEq

    · 
      obtain ⟨v₀, v₁, hv01, hsa_eq⟩ := Finset.card_eq_two.mp hsa2
      have hdiff2 : (s_b \ s_a).card = 2 := by
        rw [Finset.card_sdiff_of_subset hab_sub, hsb4, hsa2]
      obtain ⟨w₀, w₁, hw01, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
      have hw0_sdiff : w₀ ∈ s_b \ s_a := by rw [hdiff_eq]; simp
      have hw1_sdiff : w₁ ∈ s_b \ s_a := by rw [hdiff_eq]; simp
      have hw0_not : w₀ ∉ s_a := (Finset.mem_sdiff.mp hw0_sdiff).2
      have hw1_not : w₁ ∉ s_a := (Finset.mem_sdiff.mp hw1_sdiff).2
      let A₀ := mk {v₀}; let A₁ := mk {v₁}
      let B₀ := mk (insert w₀ s_a); let B₁ := mk (insert w₁ s_a)
      have hA0_s : sdSimplexDef D₀ A₀ = {v₀} :=
        hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.mpr (hsb_eq_t₀ ▸ hab_sub (by rw [hsa_eq]; simp)))
      have hA1_s : sdSimplexDef D₀ A₁ = {v₁} :=
        hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.mpr (hsb_eq_t₀ ▸ hab_sub (by rw [hsa_eq]; simp)))
      have hB0_sub : insert w₀ s_a ⊆ s_b :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw0_sdiff).1, hab_sub⟩
      have hB1_sub : insert w₁ s_a ⊆ s_b :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw1_sdiff).1, hab_sub⟩
      have hB0_s : sdSimplexDef D₀ B₀ = insert w₀ s_a :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) (hsb_eq_t₀ ▸ hB0_sub)
      have hB1_s : sdSimplexDef D₀ B₁ = insert w₁ s_a :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) (hsb_eq_t₀ ▸ hB1_sub)
      have hcA0 : (sdSimplexDef D₀ A₀).card = 1 := by rw [hA0_s]; simp
      have hcA1 : (sdSimplexDef D₀ A₁).card = 1 := by rw [hA1_s]; simp
      have hcB0 : (sdSimplexDef D₀ B₀).card = 3 := by
        rw [hB0_s, Finset.card_insert_of_notMem hw0_not, hsa2]
      have hcB1 : (sdSimplexDef D₀ B₁).card = 3 := by
        rw [hB1_s, Finset.card_insert_of_notMem hw1_not, hsa2]
      have hNod4 : [A₀, A₁, B₀, B₁].Nodup := by
        refine hNodup4OfNe
          (fun h => hv01 (Finset.singleton_injective (by rw [← hA0_s, ← hA1_s, h])))
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
          (hCardNeVert (by omega)) (hCardNeVert (by omega)) ?_
        intro h
        have hm : w₀ ∈ insert w₁ s_a := by rw [← hB1_s, ← h, hB0_s]; simp
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hw01 rfl
        · exact hw0_not hm'
      have hMakeFlag24 : ∀ (u₁ u₃ : Fin K₁.n),
          (sdSimplexDef D₀ u₁).card = 1 → (sdSimplexDef D₀ u₃).card = 3 →
          sdSimplexDef D₀ u₁ ⊆ s_a → s_a ⊆ sdSimplexDef D₀ u₃ → sdSimplexDef D₀ u₃ ⊆ s_b →
          ({u₁, u₃} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset := by
        intro u₁ u₃ hc1 hc3 h1a ha3 h3b
        have hQ := hQuad24 u₁ u_a u₃ u_b
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
        rw [hEdSetMem]
        exact ⟨{u₁, u_a, u₃, u_b},
          ⟨u₁, u_a, u₃, u_b, rfl, hc1, hsa2, hc3, hsb4, h1a, ha3, h3b, t₀, ht₀, hsb_eq_t₀⟩,
          hQ.1, hQ.2.symm⟩
      have hEdEq : lkEdges.toFinset = {{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} := by
        ext e₁
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he₁
          obtain ⟨Q, ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, _, _, _⟩, hE_sub, rfl⟩ :=
            (hEdSetMem e₁).mp he₁
          have hua_mem : u_a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hub_mem : u_b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hu2_eq : u₂ = u_a := (hMem4Eq hc1 hc2 hc3 hc4 hua_mem).2.1 hsa2
          have hu4_eq : u₄ = u_b := (hMem4Eq hc1 hc2 hc3 hc4 hub_mem).2.2.2 hsb4
          have h1a : sdSimplexDef D₀ u₁ ⊆ s_a := by rw [hu2_eq] at h12; exact h12
          have ha3 : s_a ⊆ sdSimplexDef D₀ u₃ := by rw [hu2_eq] at h23; exact h23
          have h3b : sdSimplexDef D₀ u₃ ⊆ s_b := by rw [hu4_eq] at h34; exact h34
          rw [hu2_eq, hu4_eq]
          have hSdiff : ({u₁, u_a, u₃, u_b} : Finset (Fin K₁.n)) \ E = {u₁, u₃} :=
            (hQuad24 u₁ u_a u₃ u_b
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))).2
          rw [hSdiff]
          have hs1_or : u₁ = A₀ ∨ u₁ = A₁ := by
            rcases hSub1_of_sub2 (hsa_eq ▸ h1a) hc1 with hs1 | hs1
            · exact Or.inl (hSimpInj (hs1.trans hA0_s.symm))
            · exact Or.inr (hSimpInj (hs1.trans hA1_s.symm))
          have hc3a : (sdSimplexDef D₀ u₃ \ s_a).card = 1 := by
            rw [Finset.card_sdiff_of_subset ha3, hc3, hsa2]
          have hsub3a : sdSimplexDef D₀ u₃ \ s_a ⊆ {w₀, w₁} :=
            hdiff_eq ▸ Finset.sdiff_subset_sdiff h3b (Finset.Subset.refl _)
          have hs3_or : u₃ = B₀ ∨ u₃ = B₁ := by
            rcases hSub1_of_sub2 hsub3a hc3a with hs3a | hs3a
            · left; refine hSimpInj ?_
              rw [hB0_s]
              calc sdSimplexDef D₀ u₃ = (sdSimplexDef D₀ u₃ \ s_a) ∪ s_a :=
                    (Finset.sdiff_union_of_subset ha3).symm
                _ = {w₀} ∪ s_a := by rw [hs3a]
                _ = insert w₀ s_a := Finset.singleton_union w₀ s_a
            · right; refine hSimpInj ?_
              rw [hB1_s]
              calc sdSimplexDef D₀ u₃ = (sdSimplexDef D₀ u₃ \ s_a) ∪ s_a :=
                    (Finset.sdiff_union_of_subset ha3).symm
                _ = {w₁} ∪ s_a := by rw [hs3a]
                _ = insert w₁ s_a := Finset.singleton_union w₁ s_a
          rcases hs1_or with rfl | rfl <;> rcases hs3_or with rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact hMakeFlag24 A₀ B₀ hcA0 hcB0 (by rw [hA0_s, hsa_eq]; simp)
              (by rw [hB0_s]; exact Finset.subset_insert _ _) (hB0_s ▸ hB0_sub)
          · exact hMakeFlag24 A₀ B₁ hcA0 hcB1 (by rw [hA0_s, hsa_eq]; simp)
              (by rw [hB1_s]; exact Finset.subset_insert _ _) (hB1_s ▸ hB1_sub)
          · exact hMakeFlag24 A₁ B₀ hcA1 hcB0 (by rw [hA1_s, hsa_eq]; simp)
              (by rw [hB0_s]; exact Finset.subset_insert _ _) (hB0_s ▸ hB0_sub)
          · exact hMakeFlag24 A₁ B₁ hcA1 hcB1 (by rw [hA1_s, hsa_eq]; simp)
              (by rw [hB1_s]; exact Finset.subset_insert _ _) (hB1_s ▸ hB1_sub)
      exact hGraphK22 lkEdges A₀ A₁ B₀ B₁ hLkNodup hNod4 hEdEq

    · 
      obtain ⟨v₀, hsa_eq⟩ := Finset.card_eq_one.mp hsa1
      have hdiff3 : (s_b \ s_a).card = 3 := by
        rw [Finset.card_sdiff_of_subset hab_sub, hsb4, hsa1]
      obtain ⟨w₀, w₁, w₂, hw01, hw02, hw12, hdiff_eq⟩ := Finset.card_eq_three.mp hdiff3
      have hw_sdiff : ∀ x ∈ ({w₀, w₁, w₂} : Finset (Fin K₀.n)), x ∈ s_b \ s_a := by
        rw [← hdiff_eq]; exact fun x hx => hx
      have hv0_ne : ∀ x ∈ ({w₀, w₁, w₂} : Finset (Fin K₀.n)), v₀ ≠ x := by
        intro x hx hEq
        have hm := (Finset.mem_sdiff.mp (hw_sdiff x hx)).2
        rw [hsa_eq, ← hEq] at hm
        exact hm (Finset.mem_singleton_self v₀)
      have hv0_w0 : v₀ ≠ w₀ := hv0_ne w₀ (by simp)
      have hv0_w1 : v₀ ≠ w₁ := hv0_ne w₁ (by simp)
      have hv0_w2 : v₀ ≠ w₂ := hv0_ne w₂ (by simp)
      have hw_tet : ∀ x ∈ ({w₀, w₁, w₂} : Finset (Fin K₀.n)), x ∈ tetFinset t₀ :=
        fun x hx => hsb_eq_t₀ ▸ (Finset.mem_sdiff.mp (hw_sdiff x hx)).1
      have hv0_tet : v₀ ∈ tetFinset t₀ := hsb_eq_t₀ ▸ hab_sub (by rw [hsa_eq]; simp)
      have hw0_tet : w₀ ∈ tetFinset t₀ := hw_tet w₀ (by simp)
      have hw1_tet : w₁ ∈ tetFinset t₀ := hw_tet w₁ (by simp)
      have hw2_tet : w₂ ∈ tetFinset t₀ := hw_tet w₂ (by simp)
      let a₀ := mk {v₀, w₀}; let b₀ := mk {v₀, w₀, w₁}
      let a₁ := mk {v₀, w₁}; let b₁ := mk {v₀, w₁, w₂}
      let a₂ := mk {v₀, w₂}; let b₂ := mk {v₀, w₂, w₀}
      have ha0_s : sdSimplexDef D₀ a₀ = {v₀, w₀} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hv0_tet, Finset.singleton_subset_iff.mpr hw0_tet⟩)
      have ha1_s : sdSimplexDef D₀ a₁ = {v₀, w₁} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hv0_tet, Finset.singleton_subset_iff.mpr hw1_tet⟩)
      have ha2_s : sdSimplexDef D₀ a₂ = {v₀, w₂} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hv0_tet, Finset.singleton_subset_iff.mpr hw2_tet⟩)
      have hb0_tet : ({v₀, w₀, w₁} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ :=
        Finset.insert_subset_iff.mpr ⟨hv0_tet,
          Finset.insert_subset_iff.mpr ⟨hw0_tet, Finset.singleton_subset_iff.mpr hw1_tet⟩⟩
      have hb1_tet : ({v₀, w₁, w₂} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ :=
        Finset.insert_subset_iff.mpr ⟨hv0_tet,
          Finset.insert_subset_iff.mpr ⟨hw1_tet, Finset.singleton_subset_iff.mpr hw2_tet⟩⟩
      have hb2_tet : ({v₀, w₂, w₀} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ :=
        Finset.insert_subset_iff.mpr ⟨hv0_tet,
          Finset.insert_subset_iff.mpr ⟨hw2_tet, Finset.singleton_subset_iff.mpr hw0_tet⟩⟩
      have hb0_s : sdSimplexDef D₀ b₀ = {v₀, w₀, w₁} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) hb0_tet
      have hb1_s : sdSimplexDef D₀ b₁ = {v₀, w₁, w₂} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) hb1_tet
      have hb2_s : sdSimplexDef D₀ b₂ = {v₀, w₂, w₀} :=
        hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) hb2_tet
      have hca0 : (sdSimplexDef D₀ a₀).card = 2 := by rw [ha0_s, Finset.card_pair hv0_w0]
      have hca1 : (sdSimplexDef D₀ a₁).card = 2 := by rw [ha1_s, Finset.card_pair hv0_w1]
      have hca2 : (sdSimplexDef D₀ a₂).card = 2 := by rw [ha2_s, Finset.card_pair hv0_w2]
      have hcb0 : (sdSimplexDef D₀ b₀).card = 3 := by
        rw [hb0_s, Finset.card_insert_of_notMem (by simp [hv0_w0, hv0_w1]), Finset.card_pair hw01]
      have hcb1 : (sdSimplexDef D₀ b₁).card = 3 := by
        rw [hb1_s, Finset.card_insert_of_notMem (by simp [hv0_w1, hv0_w2]), Finset.card_pair hw12]
      have hcb2 : (sdSimplexDef D₀ b₂).card = 3 := by
        rw [hb2_s, Finset.card_insert_of_notMem (by simp [hv0_w2, hv0_w0]), Finset.card_pair hw02.symm]
      have hNod6 : [a₀, b₀, a₁, b₁, a₂, b₂].Nodup := by
        refine hNodup6OfNe
          (hCardNeVert (by omega)) ?_ (hCardNeVert (by omega)) ?_ (hCardNeVert (by omega))
          (hCardNeVert (by omega)) ?_ (hCardNeVert (by omega)) ?_
          (hCardNeVert (by omega)) ?_ (hCardNeVert (by omega))
          (hCardNeVert (by omega)) ?_
          (hCardNeVert (by omega))
        · intro h
          have hm : w₀ ∈ ({v₀, w₁} : Finset (Fin K₀.n)) := by rw [← ha1_s, ← h, ha0_s]; simp
          simp [hv0_w0.symm, hw01] at hm
        · intro h
          have hm : w₀ ∈ ({v₀, w₂} : Finset (Fin K₀.n)) := by rw [← ha2_s, ← h, ha0_s]; simp
          simp [hv0_w0.symm, hw02] at hm
        · intro h
          have hm : w₀ ∈ ({v₀, w₁, w₂} : Finset (Fin K₀.n)) := by rw [← hb1_s, ← h, hb0_s]; simp
          simp [hv0_w0.symm, hw01, hw02] at hm
        · intro h
          have hm : w₁ ∈ ({v₀, w₂, w₀} : Finset (Fin K₀.n)) := by rw [← hb2_s, ← h, hb0_s]; simp
          simp [hv0_w1.symm, hw12, hw01.symm] at hm
        · intro h
          have hm : w₁ ∈ ({v₀, w₂} : Finset (Fin K₀.n)) := by rw [← ha2_s, ← h, ha1_s]; simp
          simp [hv0_w1.symm, hw12] at hm
        · intro h
          have hm : w₁ ∈ ({v₀, w₂, w₀} : Finset (Fin K₀.n)) := by rw [← hb2_s, ← h, hb1_s]; simp
          simp [hv0_w1.symm, hw12, hw01.symm] at hm
      have hMakeFlag14 : ∀ (u₂ u₃ : Fin K₁.n),
          (sdSimplexDef D₀ u₂).card = 2 → (sdSimplexDef D₀ u₃).card = 3 →
          s_a ⊆ sdSimplexDef D₀ u₂ → sdSimplexDef D₀ u₂ ⊆ sdSimplexDef D₀ u₃ →
          sdSimplexDef D₀ u₃ ⊆ s_b →
          ({u₂, u₃} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset := by
        intro u₂ u₃ hc2 hc3 ha2 h23 h3b
        have hQ := hQuad14 u_a u₂ u₃ u_b
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
        rw [hEdSetMem]
        exact ⟨{u_a, u₂, u₃, u_b},
          ⟨u_a, u₂, u₃, u_b, rfl, hsa1, hc2, hc3, hsb4, ha2, h23, h3b, t₀, ht₀, hsb_eq_t₀⟩,
          hQ.1, hQ.2.symm⟩
      have hEdEq : lkEdges.toFinset = {{a₀, b₀}, {b₀, a₁}, {a₁, b₁}, {b₁, a₂}, {a₂, b₂}, {b₂, a₀}} := by
        ext e₁
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he₁
          obtain ⟨Q, ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, _, _, _⟩, hE_sub, rfl⟩ :=
            (hEdSetMem e₁).mp he₁
          have hua_mem : u_a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hub_mem : u_b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hu1_eq : u₁ = u_a := (hMem4Eq hc1 hc2 hc3 hc4 hua_mem).1 hsa1
          have hu4_eq : u₄ = u_b := (hMem4Eq hc1 hc2 hc3 hc4 hub_mem).2.2.2 hsb4
          have ha2 : s_a ⊆ sdSimplexDef D₀ u₂ := by rw [hu1_eq] at h12; exact h12
          have h3b : sdSimplexDef D₀ u₃ ⊆ s_b := by rw [hu4_eq] at h34; exact h34
          rw [hu1_eq, hu4_eq]
          have hSdiff : ({u_a, u₂, u₃, u_b} : Finset (Fin K₁.n)) \ E = {u₂, u₃} :=
            (hQuad14 u_a u₂ u₃ u_b
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))).2
          rw [hSdiff]
          let s₂' := sdSimplexDef D₀ u₂ \ s_a
          let s₃' := sdSimplexDef D₀ u₃ \ s_a
          have hc2' : s₂'.card = 1 := by rw [Finset.card_sdiff_of_subset ha2, hc2, hsa1]
          have hc3' : s₃'.card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.Subset.trans ha2 h23), hc3, hsa1]
          have h23' : s₂' ⊆ s₃' := Finset.sdiff_subset_sdiff h23 (Finset.Subset.refl _)
          have h3'sub : s₃' ⊆ {w₀, w₁, w₂} :=
            hdiff_eq ▸ Finset.sdiff_subset_sdiff h3b (Finset.Subset.refl _)
          have hs2_rec : ∀ x : Fin K₀.n, s₂' = {x} → sdSimplexDef D₀ u₂ = {v₀, x} := by
            intro x hx
            calc sdSimplexDef D₀ u₂ = s₂' ∪ s_a := (Finset.sdiff_union_of_subset ha2).symm
              _ = {x} ∪ {v₀} := by rw [hx, hsa_eq]
              _ = {v₀, x} := by rw [Finset.singleton_union, Finset.pair_comm]
          have hs3_rec : ∀ x y : Fin K₀.n, s₃' = {x, y} → sdSimplexDef D₀ u₃ = {v₀, x, y} := by
            intro x y hxy
            calc sdSimplexDef D₀ u₃ = s₃' ∪ s_a :=
                  (Finset.sdiff_union_of_subset (Finset.Subset.trans ha2 h23)).symm
              _ = {x, y} ∪ {v₀} := by rw [hxy, hsa_eq]
              _ = {v₀, x, y} := hUnionPairSing x y v₀
          rcases hSub2_of_sub3 hw01 hw02 hw12 h3'sub hc3' with hs3' | hs3' | hs3'
          · have hu3 : u₃ = b₀ := hSimpInj ((hs3_rec w₀ w₁ hs3').trans hb0_s.symm)
            rcases hSub1_of_sub2 (hs3' ▸ h23') hc2' with hs2' | hs2'
            · have hu2 : u₂ = a₀ := hSimpInj ((hs2_rec w₀ hs2').trans ha0_s.symm)
              rw [hu2, hu3]; left; rfl
            · have hu2 : u₂ = a₁ := hSimpInj ((hs2_rec w₁ hs2').trans ha1_s.symm)
              rw [hu2, hu3, Finset.pair_comm a₁ b₀]; right; left; rfl
          · have hu3 : u₃ = b₁ := hSimpInj ((hs3_rec w₁ w₂ hs3').trans hb1_s.symm)
            rcases hSub1_of_sub2 (hs3' ▸ h23') hc2' with hs2' | hs2'
            · have hu2 : u₂ = a₁ := hSimpInj ((hs2_rec w₁ hs2').trans ha1_s.symm)
              rw [hu2, hu3]; right; right; left; rfl
            · have hu2 : u₂ = a₂ := hSimpInj ((hs2_rec w₂ hs2').trans ha2_s.symm)
              rw [hu2, hu3, Finset.pair_comm a₂ b₁]; right; right; right; left; rfl
          · have hu3 : u₃ = b₂ := hSimpInj ((hs3_rec w₂ w₀ hs3').trans hb2_s.symm)
            rcases hSub1_of_sub2 (hs3' ▸ h23') hc2' with hs2' | hs2'
            · have hu2 : u₂ = a₂ := hSimpInj ((hs2_rec w₂ hs2').trans ha2_s.symm)
              rw [hu2, hu3]; right; right; right; right; left; rfl
            · have hu2 : u₂ = a₀ := hSimpInj ((hs2_rec w₀ hs2').trans ha0_s.symm)
              rw [hu2, hu3, Finset.pair_comm a₀ b₂]; right; right; right; right; right; rfl
        · have hb0_sub : sdSimplexDef D₀ b₀ ⊆ s_b := by rw [hb0_s, hsb_eq_t₀]; exact hb0_tet
          have hb1_sub : sdSimplexDef D₀ b₁ ⊆ s_b := by rw [hb1_s, hsb_eq_t₀]; exact hb1_tet
          have hb2_sub : sdSimplexDef D₀ b₂ ⊆ s_b := by rw [hb2_s, hsb_eq_t₀]; exact hb2_tet
          rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hMakeFlag14 a₀ b₀ hca0 hcb0 (by rw [hsa_eq, ha0_s]; simp)
              (by rw [ha0_s, hb0_s]; exact hSubPair12_3 v₀ w₀ w₁) hb0_sub
          · rw [Finset.pair_comm b₀ a₁]
            exact hMakeFlag14 a₁ b₀ hca1 hcb0 (by rw [hsa_eq, ha1_s]; simp)
              (by rw [ha1_s, hb0_s]; exact hSubPair13_3 v₀ w₀ w₁) hb0_sub
          · exact hMakeFlag14 a₁ b₁ hca1 hcb1 (by rw [hsa_eq, ha1_s]; simp)
              (by rw [ha1_s, hb1_s]; exact hSubPair12_3 v₀ w₁ w₂) hb1_sub
          · rw [Finset.pair_comm b₁ a₂]
            exact hMakeFlag14 a₂ b₁ hca2 hcb1 (by rw [hsa_eq, ha2_s]; simp)
              (by rw [ha2_s, hb1_s]; exact hSubPair13_3 v₀ w₁ w₂) hb1_sub
          · exact hMakeFlag14 a₂ b₂ hca2 hcb2 (by rw [hsa_eq, ha2_s]; simp)
              (by rw [ha2_s, hb2_s]; exact hSubPair12_3 v₀ w₂ w₀) hb2_sub
          · rw [Finset.pair_comm b₂ a₀]
            exact hMakeFlag14 a₀ b₂ hca0 hcb2 (by rw [hsa_eq, ha0_s]; simp)
              (by rw [ha0_s, hb2_s]; exact hSubPair13_3 v₀ w₂ w₀) hb2_sub
      exact hGraphC6 lkEdges a₀ b₀ a₁ b₁ a₂ b₂ hLkNodup hNod6 hEdEq

  · 
    
    
    let mk := sdMkInTet D₀ t₀ ht₀
    have hsa_12 : s_a.card = 1 ∨ s_a.card = 2 := by omega
    have hLowPair : ∃ (A₀ A₁ : Fin K₁.n),
        A₀ ≠ A₁ ∧
        (sdSimplexDef D₀ A₀).card < 4 ∧
        (sdSimplexDef D₀ A₁).card < 4 ∧
        (∀ S₄ ∈ (K₀.tets.map tetFinset).toFinset, s_b ⊆ S₄ →
          ∀ hS : K₀.isSimplexOf S₄,
            ({A₀, sdVertMk S₄ hS} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset ∧
            ({A₁, sdVertMk S₄ hS} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset) ∧
        (∀ e₁ ∈ lkEdges.toFinset, ∃ S₄ ∈ (K₀.tets.map tetFinset).toFinset,
          ∃ hS : K₀.isSimplexOf S₄, s_b ⊆ S₄ ∧
            (e₁ = {A₀, sdVertMk S₄ hS} ∨ e₁ = {A₁, sdVertMk S₄ hS})) ∧
        (K₀.isBdryFace s_b → ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) := by
      rcases hsa_12 with hsa1 | hsa2
      · 
        obtain ⟨v₀, hsa_eq⟩ := Finset.card_eq_one.mp hsa1
        have hdiff2 : (s_b \ s_a).card = 2 := by
          rw [Finset.card_sdiff_of_subset hab_sub, hsb3, hsa1]
        obtain ⟨w₀, w₁, hw01, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
        have hw0_sdiff : w₀ ∈ s_b \ s_a := by rw [hdiff_eq]; simp
        have hw1_sdiff : w₁ ∈ s_b \ s_a := by rw [hdiff_eq]; simp
        have hw0_not : w₀ ∉ s_a := (Finset.mem_sdiff.mp hw0_sdiff).2
        have hw1_not : w₁ ∉ s_a := (Finset.mem_sdiff.mp hw1_sdiff).2
        let A₀ := mk (insert w₀ s_a)
        let A₁ := mk (insert w₁ s_a)
        have hA0_sub : insert w₀ s_a ⊆ s_b :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw0_sdiff).1, hab_sub⟩
        have hA1_sub : insert w₁ s_a ⊆ s_b :=
          Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw1_sdiff).1, hab_sub⟩
        have hA0_s : sdSimplexDef D₀ A₀ = insert w₀ s_a :=
          hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) (Finset.Subset.trans hA0_sub hs_b_sub_t₀)
        have hA1_s : sdSimplexDef D₀ A₁ = insert w₁ s_a :=
          hMkInTet t₀ ht₀ _ (Finset.insert_nonempty _ _) (Finset.Subset.trans hA1_sub hs_b_sub_t₀)
        have hcA0 : (sdSimplexDef D₀ A₀).card = 2 := by
          rw [hA0_s, Finset.card_insert_of_notMem hw0_not, hsa1]
        have hcA1 : (sdSimplexDef D₀ A₁).card = 2 := by
          rw [hA1_s, Finset.card_insert_of_notMem hw1_not, hsa1]
        have hA01 : A₀ ≠ A₁ := by
          intro hEq
          have hm : w₀ ∈ insert w₁ s_a := by rw [← hA1_s, ← hEq, hA0_s]; simp
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact hw01 rfl
          · exact hw0_not hm'
        refine ⟨A₀, A₁, hA01, by omega, by omega, ?_, ?_, ?_⟩
        · intro S₄ hS₄ hsb_S₄ hS
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS₄)
          have hMkPair : ∀ A : Fin K₁.n, (sdSimplexDef D₀ A).card = 2 →
              s_a ⊆ sdSimplexDef D₀ A → sdSimplexDef D₀ A ⊆ s_b →
              ({A, sdVertMk (tetFinset t) hS} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset := by
            intro A hcA haA hAb
            have hc4_mk : (sdSimplexDef D₀ (sdVertMk (tetFinset t) hS)).card = 4 := by
              rw [hSimpMk _ hS]; exact hCard4_0 t ht
            have hQ := hQuad13 u_a A u_b (sdVertMk (tetFinset t) hS)
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
            rw [hEdSetMem]
            exact ⟨{u_a, A, u_b, sdVertMk (tetFinset t) hS},
              ⟨u_a, A, u_b, sdVertMk (tetFinset t) hS, rfl, hsa1, hcA, hsb3,
                hc4_mk, haA, hAb, by rw [hSimpMk _ hS]; exact hsb_S₄, t, ht, hSimpMk _ hS⟩,
              hQ.1, hQ.2.symm⟩
          exact ⟨hMkPair A₀ hcA0 (by rw [hA0_s]; exact Finset.subset_insert _ _) (hA0_s ▸ hA0_sub),
                 hMkPair A₁ hcA1 (by rw [hA1_s]; exact Finset.subset_insert _ _) (hA1_s ▸ hA1_sub)⟩
        · intro e₁ he₁
          obtain ⟨Q, ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, t, ht, hs4⟩, hE_sub, rfl⟩ :=
            (hEdSetMem e₁).mp he₁
          have hua_mem : u_a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hub_mem : u_b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hu1_eq : u₁ = u_a := (hMem4Eq hc1 hc2 hc3 hc4 hua_mem).1 hsa1
          have hu3_eq : u₃ = u_b := (hMem4Eq hc1 hc2 hc3 hc4 hub_mem).2.2.1 hsb3
          have ha2 : s_a ⊆ sdSimplexDef D₀ u₂ := by rw [hu1_eq] at h12; exact h12
          have h2b : sdSimplexDef D₀ u₂ ⊆ s_b := by rw [hu3_eq] at h23; exact h23
          have hb4 : s_b ⊆ sdSimplexDef D₀ u₄ := by rw [hu3_eq] at h34; exact h34
          rw [hu1_eq, hu3_eq]
          have hS : K₀.isSimplexOf (tetFinset t) :=
            ⟨Finset.card_pos.mp (by rw [hCard4_0 t ht]; omega), t, ht, Finset.Subset.refl _⟩
          have hu4_eq : u₄ = sdVertMk (tetFinset t) hS := hSimpInj (by rw [hSimpMk _ hS]; exact hs4)
          have hSdiff : ({u_a, u₂, u_b, u₄} : Finset (Fin K₁.n)) \ E = {u₂, u₄} :=
            (hQuad13 u_a u₂ u_b u₄
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))).2
          have hc2a : (sdSimplexDef D₀ u₂ \ s_a).card = 1 := by
            rw [Finset.card_sdiff_of_subset ha2, hc2, hsa1]
          have hsub2a : sdSimplexDef D₀ u₂ \ s_a ⊆ {w₀, w₁} :=
            hdiff_eq ▸ Finset.sdiff_subset_sdiff h2b (Finset.Subset.refl _)
          refine ⟨tetFinset t, List.mem_toFinset.mpr (List.mem_map_of_mem ht), hS, hs4 ▸ hb4, ?_⟩
          rw [hSdiff, hu4_eq]
          rcases hSub1_of_sub2 hsub2a hc2a with hs2a | hs2a
          · left; congr 1; refine hSimpInj ?_
            rw [hA0_s]
            calc sdSimplexDef D₀ u₂ = (sdSimplexDef D₀ u₂ \ s_a) ∪ s_a :=
                  (Finset.sdiff_union_of_subset ha2).symm
              _ = {w₀} ∪ s_a := by rw [hs2a]
              _ = insert w₀ s_a := Finset.singleton_union w₀ s_a
          · right; congr 1; refine hSimpInj ?_
            rw [hA1_s]
            calc sdSimplexDef D₀ u₂ = (sdSimplexDef D₀ u₂ \ s_a) ∪ s_a :=
                  (Finset.sdiff_union_of_subset ha2).symm
              _ = {w₁} ∪ s_a := by rw [hs2a]
              _ = insert w₁ s_a := Finset.singleton_union w₁ s_a
        · intro hBdry_sb
          exact ⟨{u_a, A₀, u_b}, (hBdryFaceIff _).mpr
            ⟨u_a, A₀, u_b, rfl, hsa1, hcA0, hsb3,
              by rw [hA0_s]; exact Finset.subset_insert _ _,
              hA0_s ▸ hA0_sub, hBdry_sb⟩,
            hSubPair13_3 u_a A₀ u_b⟩
      · 
        obtain ⟨v₀, v₁, hv01, hsa_eq⟩ := Finset.card_eq_two.mp hsa2
        let A₀ := mk {v₀}
        let A₁ := mk {v₁}
        have hA0_sub : ({v₀} : Finset (Fin K₀.n)) ⊆ s_a := by rw [hsa_eq]; simp
        have hA1_sub : ({v₁} : Finset (Fin K₀.n)) ⊆ s_a := by rw [hsa_eq]; simp
        have hA0_s : sdSimplexDef D₀ A₀ = {v₀} :=
          hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _)
            (Finset.Subset.trans hA0_sub (Finset.Subset.trans hab_sub hs_b_sub_t₀))
        have hA1_s : sdSimplexDef D₀ A₁ = {v₁} :=
          hMkInTet t₀ ht₀ _ (Finset.singleton_nonempty _)
            (Finset.Subset.trans hA1_sub (Finset.Subset.trans hab_sub hs_b_sub_t₀))
        have hcA0 : (sdSimplexDef D₀ A₀).card = 1 := by rw [hA0_s]; simp
        have hcA1 : (sdSimplexDef D₀ A₁).card = 1 := by rw [hA1_s]; simp
        have hA01 : A₀ ≠ A₁ := fun hEq =>
          hv01 (Finset.singleton_injective (by rw [← hA0_s, ← hA1_s, hEq]))
        refine ⟨A₀, A₁, hA01, by omega, by omega, ?_, ?_, ?_⟩
        · intro S₄ hS₄ hsb_S₄ hS
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS₄)
          have hMkPair : ∀ A : Fin K₁.n, (sdSimplexDef D₀ A).card = 1 →
              sdSimplexDef D₀ A ⊆ s_a →
              ({A, sdVertMk (tetFinset t) hS} : Finset (Fin K₁.n)) ∈ lkEdges.toFinset := by
            intro A hcA hAa
            have hc4_mk : (sdSimplexDef D₀ (sdVertMk (tetFinset t) hS)).card = 4 := by
              rw [hSimpMk _ hS]; exact hCard4_0 t ht
            have hQ := hQuad23 A u_a u_b (sdVertMk (tetFinset t) hS)
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
            rw [hEdSetMem]
            exact ⟨{A, u_a, u_b, sdVertMk (tetFinset t) hS},
              ⟨A, u_a, u_b, sdVertMk (tetFinset t) hS, rfl, hcA, hsa2, hsb3,
                hc4_mk, hAa, hab_sub, by rw [hSimpMk _ hS]; exact hsb_S₄, t, ht, hSimpMk _ hS⟩,
              hQ.1, hQ.2.symm⟩
          exact ⟨hMkPair A₀ hcA0 (hA0_s ▸ hA0_sub), hMkPair A₁ hcA1 (hA1_s ▸ hA1_sub)⟩
        · intro e₁ he₁
          obtain ⟨Q, ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, t, ht, hs4⟩, hE_sub, rfl⟩ :=
            (hEdSetMem e₁).mp he₁
          have hua_mem : u_a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hub_mem : u_b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
          have hu2_eq : u₂ = u_a := (hMem4Eq hc1 hc2 hc3 hc4 hua_mem).2.1 hsa2
          have hu3_eq : u₃ = u_b := (hMem4Eq hc1 hc2 hc3 hc4 hub_mem).2.2.1 hsb3
          have h1a : sdSimplexDef D₀ u₁ ⊆ s_a := by rw [hu2_eq] at h12; exact h12
          have hb4 : s_b ⊆ sdSimplexDef D₀ u₄ := by rw [hu3_eq] at h34; exact h34
          rw [hu2_eq, hu3_eq]
          have hS : K₀.isSimplexOf (tetFinset t) :=
            ⟨Finset.card_pos.mp (by rw [hCard4_0 t ht]; omega), t, ht, Finset.Subset.refl _⟩
          have hu4_eq : u₄ = sdVertMk (tetFinset t) hS := hSimpInj (by rw [hSimpMk _ hS]; exact hs4)
          have hSdiff : ({u₁, u_a, u_b, u₄} : Finset (Fin K₁.n)) \ E = {u₁, u₄} :=
            (hQuad23 u₁ u_a u_b u₄
              (hCardNeVert (by omega)) (hCardNeVert (by omega))
              (hCardNeVert (by omega)) (hCardNeVert (by omega))).2
          refine ⟨tetFinset t, List.mem_toFinset.mpr (List.mem_map_of_mem ht), hS, hs4 ▸ hb4, ?_⟩
          rw [hSdiff, hu4_eq]
          rcases hSub1_of_sub2 (hsa_eq ▸ h1a) hc1 with hs1 | hs1
          · left; congr 1; exact hSimpInj (hs1.trans hA0_s.symm)
          · right; congr 1; exact hSimpInj (hs1.trans hA1_s.symm)
        · intro hBdry_sb
          exact ⟨{A₀, u_a, u_b}, (hBdryFaceIff _).mpr
            ⟨A₀, u_a, u_b, rfl, hcA0, hsa2, hsb3, hA0_s ▸ hA0_sub, hab_sub, hBdry_sb⟩,
            hSubPair23_3 A₀ u_a u_b⟩

    obtain ⟨A₀, A₁, hA01, hcA0_lt4, hcA1_lt4, hLowFwd, hLowBwd, hBdryMpr⟩ := hLowPair
    have hBdryCodim1 : (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) ↔ K₀.isBdryFace s_b := by
      refine ⟨?_, hBdryMpr⟩
      rintro ⟨F, hF_bdry, hE_sub_F⟩
      obtain ⟨v₁, v₂, v₃, rfl, hvc1, hvc2, hvc3, _, _, hv3_bdry⟩ := (hBdryFaceIff F).mp hF_bdry
      have hub_in : u_b ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := hE_sub_F (by simp [E])
      have hv3_eq : v₃ = u_b := (hMem3Eq hvc1 hvc2 hvc3 hub_in).2.2 hsb3
      rw [hv3_eq] at hv3_bdry
      exact hv3_bdry
    let T_set := (K₀.tets.map tetFinset).toFinset.filter (fun S₄ => s_b ⊆ S₄)
    have hT_len : (K₀.tets.filter (fun t => decide (s_b ⊆ tetFinset t))).length = T_set.card :=
      hTetSupLenCard K₀.tets hNodup0 s_b
    rcases hFaceDeg0 s_b hsb3 (hSimpMem u_b) with hDeg1 | hDeg2
    · 
      have hBdry_sb : K₀.isBdryFace s_b := ⟨hsb3, hDeg1⟩
      have hBdryE : ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F := hBdryMpr hBdry_sb
      rw [hT_len] at hDeg1
      obtain ⟨S4_0, hT_eq⟩ := Finset.card_eq_one.mp hDeg1
      have hS4_0_mem : S4_0 ∈ T_set := by rw [hT_eq]; simp
      rcases Finset.mem_filter.mp hS4_0_mem with ⟨hS4_0_L₀, hsb_S4_0⟩
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS4_0_L₀)
      have hS₀ : K₀.isSimplexOf (tetFinset t₁) :=
        ⟨Finset.card_pos.mp (by rw [hCard4_0 t₁ ht₁]; omega), t₁, ht₁, Finset.Subset.refl _⟩
      let B₀ := sdVertMk (tetFinset t₁) hS₀
      have hcB₀ : (sdSimplexDef D₀ B₀).card = 4 := by dsimp [B₀]; rw [hSimpMk _ hS₀]; exact hCard4_0 t₁ ht₁
      have hNod3 : [A₀, A₁, B₀].Nodup :=
        hNodup3OfNe hA01 (hCardNeVert (by omega)) (hCardNeVert (by omega))
      have hEdEq : lkEdges.toFinset = {{A₀, B₀}, {A₁, B₀}} := by
        ext e₁
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he₁
          obtain ⟨S₄, hS₄_L₀, hS, hsb_S₄, hOr⟩ := hLowBwd e₁ he₁
          have hS₄_T : S₄ ∈ T_set := Finset.mem_filter.mpr ⟨hS₄_L₀, hsb_S₄⟩
          rw [hT_eq, Finset.mem_singleton] at hS₄_T
          subst hS₄_T
          exact hOr
        · have hBoth := hLowFwd (tetFinset t₁) hS4_0_L₀ hsb_S4_0 hS₀
          rintro (rfl | rfl)
          · exact hBoth.1
          · exact hBoth.2
      obtain ⟨hConn, hCard1, hDeg12⟩ := hGraphP3 lkEdges A₀ A₁ B₀ hLkNodup hNod3 hEdEq
      exact ⟨hConn, fun _ => ⟨hCard1, hDeg12⟩, fun hNB => False.elim (hNB hBdryE)⟩
    · 
      have hNotBdry_sb : ¬ K₀.isBdryFace s_b := by rintro ⟨_, h1⟩; omega
      have hNotBdryE : ¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F :=
        fun hB => hNotBdry_sb (hBdryCodim1.mp hB)
      rw [hT_len] at hDeg2
      obtain ⟨S4_0, S4_1, hS01, hT_eq⟩ := Finset.card_eq_two.mp hDeg2
      have hS4_0_mem : S4_0 ∈ T_set := by rw [hT_eq]; simp
      have hS4_1_mem : S4_1 ∈ T_set := by rw [hT_eq]; simp
      rcases Finset.mem_filter.mp hS4_0_mem with ⟨hS4_0_L₀, hsb_S4_0⟩
      rcases Finset.mem_filter.mp hS4_1_mem with ⟨hS4_1_L₀, hsb_S4_1⟩
      obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS4_0_L₀)
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS4_1_L₀)
      have hS₀ : K₀.isSimplexOf (tetFinset t₁) :=
        ⟨Finset.card_pos.mp (by rw [hCard4_0 t₁ ht₁]; omega), t₁, ht₁, Finset.Subset.refl _⟩
      have hS₁ : K₀.isSimplexOf (tetFinset t₂) :=
        ⟨Finset.card_pos.mp (by rw [hCard4_0 t₂ ht₂]; omega), t₂, ht₂, Finset.Subset.refl _⟩
      let B₀ := sdVertMk (tetFinset t₁) hS₀
      let B₁ := sdVertMk (tetFinset t₂) hS₁
      have hcB₀ : (sdSimplexDef D₀ B₀).card = 4 := by dsimp [B₀]; rw [hSimpMk _ hS₀]; exact hCard4_0 t₁ ht₁
      have hcB₁ : (sdSimplexDef D₀ B₁).card = 4 := by dsimp [B₁]; rw [hSimpMk _ hS₁]; exact hCard4_0 t₂ ht₂
      have hB01 : B₀ ≠ B₁ := fun hEq => hS01 (by
        have hce := congrArg (sdSimplexDef D₀) hEq
        dsimp [B₀, B₁] at hce
        rwa [hSimpMk _ hS₀, hSimpMk _ hS₁] at hce)
      have hNod4 : [A₀, A₁, B₀, B₁].Nodup :=
        hNodup4OfNe hA01 (hCardNeVert (by omega)) (hCardNeVert (by omega))
          (hCardNeVert (by omega)) (hCardNeVert (by omega)) hB01
      have hEdEq : lkEdges.toFinset = {{A₀, B₀}, {A₀, B₁}, {A₁, B₀}, {A₁, B₁}} := by
        ext e₁
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he₁
          obtain ⟨S₄, hS₄_L₀, hS, hsb_S₄, hOr⟩ := hLowBwd e₁ he₁
          have hS₄_T : S₄ ∈ T_set := Finset.mem_filter.mpr ⟨hS₄_L₀, hsb_S₄⟩
          rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hS₄_T
          rcases hS₄_T with rfl | rfl
          · rcases hOr with rfl | rfl
            · left; rfl
            · right; right; left; rfl
          · rcases hOr with rfl | rfl
            · right; left; rfl
            · right; right; right; rfl
        · have hBoth0 := hLowFwd (tetFinset t₁) hS4_0_L₀ hsb_S4_0 hS₀
          have hBoth1 := hLowFwd (tetFinset t₂) hS4_1_L₀ hsb_S4_1 hS₁
          rintro (rfl | rfl | rfl | rfl)
          · exact hBoth0.1
          · exact hBoth1.1
          · exact hBoth0.2
          · exact hBoth1.2
      obtain ⟨hConn, hDegAll2⟩ := hGraphK22 lkEdges A₀ A₁ B₀ B₁ hLkNodup hNod4 hEdEq
      exact ⟨hConn, fun hB => False.elim (hNotBdryE hB), fun _ => hDegAll2⟩

  · 
    
    
    let e₀ := s_b
    have he₀_simp : K₀.isSimplexOf e₀ := hSimpMem u_b
    have hBdryCodim2 : (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ E ⊆ F) ↔
        (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e₀ ⊆ f) := by
      constructor
      · rintro ⟨F, hF_bdry, hE_sub_F⟩
        obtain ⟨v₁, v₂, v₃, rfl, hvc1, hvc2, hvc3, _, hv23, hv3_bdry⟩ := (hBdryFaceIff F).mp hF_bdry
        have hub_in : u_b ∈ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := hE_sub_F (by simp [E])
        have hv2_eq : v₂ = u_b := (hMem3Eq hvc1 hvc2 hvc3 hub_in).2.1 hsb2
        rw [hv2_eq] at hv23
        exact ⟨sdSimplexDef D₀ v₃, hv3_bdry, hv23⟩
      · rintro ⟨f, hf_bdry, he₀_sub_f⟩
        have hf_pos : 0 < (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length := by
          rw [hf_bdry.2]; omega
        obtain ⟨t_f, ht_f_mem⟩ := List.exists_mem_of_length_pos hf_pos
        rcases List.mem_filter.mp ht_f_mem with ⟨ht_f, hf_sub_tf⟩
        have hf_simp : K₀.isSimplexOf f :=
          ⟨Finset.card_pos.mp (by rw [hf_bdry.1]; omega), t_f, ht_f, of_decide_eq_true hf_sub_tf⟩
        let u₃ := sdVertMk f hf_simp
        have hu3_s : sdSimplexDef D₀ u₃ = f := by dsimp [u₃]; exact hSimpMk f hf_simp
        exact ⟨{u_a, u_b, u₃}, (hBdryFaceIff _).mpr
          ⟨u_a, u_b, u₃, rfl, hsa1, hsb2, by rw [hu3_s]; exact hf_bdry.1,
            hab_sub, by rw [hu3_s]; exact he₀_sub_f, by rw [hu3_s]; exact hf_bdry⟩,
          hSubPair12_3 u_a u_b u₃⟩

    
    let lkEdges₀ := (K₀.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
    let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)
    obtain ⟨hConn₀, hBdryDeg₀, hIntDeg₀⟩ := hEdgeLk0 e₀ hsb2 he₀_simp
    have hLk₀Nodup : lkEdges₀.Nodup := hSdiffNodup tetFinset K₀.tets e₀ hNodup0
    let E₀_set := lkEdges₀.toFinset

    have hE₀Props : ∀ s₀ ∈ E₀_set,
        Disjoint s₀ e₀ ∧ s₀.card = 2 ∧ ∃ t ∈ K₀.tets, e₀ ∪ s₀ = tetFinset t := by
      intro s₀ hs₀
      rw [List.mem_toFinset] at hs₀
      obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hs₀
      rcases List.mem_filter.mp ht_filt with ⟨ht, he₀_dec⟩
      have he₀_sub : e₀ ⊆ tetFinset t := of_decide_eq_true he₀_dec
      refine ⟨Finset.sdiff_disjoint,
        by rw [Finset.card_sdiff_of_subset he₀_sub, hCard4_0 t ht, hsb2],
        t, ht, Finset.union_sdiff_of_subset he₀_sub⟩

    have hVert₀Props : ∀ w ∈ lkVerts₀,
        w ∉ e₀ ∧ ∃ t ∈ K₀.tets, insert w e₀ ⊆ tetFinset t := by
      intro w hw
      simp only [lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨s₀, hs₀_mem, hw_in_s₀⟩ := hw
      obtain ⟨hDisj, _, t, ht, hUnion⟩ := hE₀Props s₀ (List.mem_toFinset.mpr hs₀_mem)
      refine ⟨Finset.disjoint_left.mp hDisj hw_in_s₀, t, ht, ?_⟩
      rw [← hUnion]
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hw_in_s₀, Finset.subset_union_left⟩

    
    let cMap : Fin K₀.n → Fin K₁.n := fun w => sdMkInTet D₀ t₀ ht₀ (insert w e₀)
    let dMap : Finset (Fin K₀.n) → Fin K₁.n := fun s₀ => sdMkInTet D₀ t₀ ht₀ (e₀ ∪ s₀)

    have hcMapSimp : ∀ w ∈ lkVerts₀, sdSimplexDef D₀ (cMap w) = insert w e₀ ∧
        (sdSimplexDef D₀ (cMap w)).card = 3 := by
      intro w hw
      obtain ⟨hw_not, t, ht, hSub⟩ := hVert₀Props w hw
      have hs_mem : insert w e₀ ∈ sdVertFinset D₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, t, ht, hSub⟩
      have hDef : sdSimplexDef D₀ (cMap w) = insert w e₀ := by
        dsimp [cMap, sdMkInTet, sdSimplexDef]
        simp only [hs_mem, ↓reduceDIte, Equiv.symm_apply_apply]
      exact ⟨hDef, by rw [hDef, Finset.card_insert_of_notMem hw_not, hsb2]⟩

    have hdMapSimp : ∀ s₀ ∈ E₀_set, sdSimplexDef D₀ (dMap s₀) = e₀ ∪ s₀ ∧
        (sdSimplexDef D₀ (dMap s₀)).card = 4 := by
      intro s₀ hs₀
      obtain ⟨_, _, t, ht, hUnion⟩ := hE₀Props s₀ hs₀
      have hs_mem : e₀ ∪ s₀ ∈ sdVertFinset D₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.Nonempty.mono Finset.subset_union_left hs_b_ne, t, ht, le_of_eq hUnion⟩
      have hDef : sdSimplexDef D₀ (dMap s₀) = e₀ ∪ s₀ := by
        dsimp [dMap, sdMkInTet, sdSimplexDef]
        simp only [hs_mem, ↓reduceDIte, Equiv.symm_apply_apply]
      exact ⟨hDef, by rw [hDef, hUnion, hCard4_0 t ht]⟩

    have hcMapInj : Set.InjOn cMap ↑lkVerts₀ := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hDef₁ := (hcMapSimp w₁ hw₁).1
      have hDef₂ := (hcMapSimp w₂ hw₂).1
      have hw₁_not := (hVert₀Props w₁ hw₁).1
      have hInsEq : insert w₁ e₀ = insert w₂ e₀ := by rw [← hDef₁, ← hDef₂, hEq]
      have hm : w₁ ∈ insert w₂ e₀ := by rw [← hInsEq]; simp
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rfl
      · exact False.elim (hw₁_not hm')

    have hdMapInj : Set.InjOn dMap ↑E₀_set := by
      intro s₀₁ hs₁ s₀₂ hs₂ hEq
      have hDef₁ := (hdMapSimp s₀₁ hs₁).1
      have hDef₂ := (hdMapSimp s₀₂ hs₂).1
      have hDisj₁ := (hE₀Props s₀₁ hs₁).1
      have hDisj₂ := (hE₀Props s₀₂ hs₂).1
      have hUnEq : e₀ ∪ s₀₁ = e₀ ∪ s₀₂ := by rw [← hDef₁, ← hDef₂, hEq]
      calc s₀₁ = (s₀₁ ∪ e₀) \ e₀ := (Finset.union_sdiff_cancel_right hDisj₁).symm
        _ = (e₀ ∪ s₀₁) \ e₀ := by rw [Finset.union_comm]
        _ = (e₀ ∪ s₀₂) \ e₀ := by rw [hUnEq]
        _ = (s₀₂ ∪ e₀) \ e₀ := by rw [Finset.union_comm]
        _ = s₀₂ := Finset.union_sdiff_cancel_right hDisj₂

    have hcdNe : ∀ w ∈ lkVerts₀, ∀ s₀ ∈ E₀_set, cMap w ≠ dMap s₀ := by
      intro w hw s₀ hs₀ hEq
      have hc3 := (hcMapSimp w hw).2
      have hd4 := (hdMapSimp s₀ hs₀).2
      rw [hEq] at hc3; omega

    have hcdPairEq : ∀ w ∈ lkVerts₀, ∀ s₀ ∈ E₀_set, ∀ w' ∈ lkVerts₀, ∀ s₀' ∈ E₀_set,
        ({cMap w, dMap s₀} : Finset (Fin K₁.n)) = {cMap w', dMap s₀'} ↔ w = w' ∧ s₀ = s₀' := by
      intro w hw s₀ hs₀ w' hw' s₀' hs₀'
      constructor
      · intro hPair
        have hmw : cMap w ∈ ({cMap w', dMap s₀'} : Finset (Fin K₁.n)) := by rw [← hPair]; simp
        have hmd : dMap s₀ ∈ ({cMap w', dMap s₀'} : Finset (Fin K₁.n)) := by rw [← hPair]; simp
        have hw_eq : w = w' := by
          rcases Finset.mem_insert.mp hmw with h | h
          · exact hcMapInj hw hw' h
          · exact False.elim (hcdNe w hw s₀' hs₀' (Finset.mem_singleton.mp h))
        have hs_eq : s₀ = s₀' := by
          rcases Finset.mem_insert.mp hmd with h | h
          · exact False.elim (hcdNe w' hw' s₀ hs₀ h.symm)
          · exact hdMapInj hs₀ hs₀' (Finset.mem_singleton.mp h)
        exact ⟨hw_eq, hs_eq⟩
      · rintro ⟨rfl, rfl⟩; rfl

    have hMemVerts₀OfEdge : ∀ s₀ ∈ E₀_set, ∀ w ∈ s₀, w ∈ lkVerts₀ := by
      intro s₀ hs₀ w hw
      simp only [lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s₀, List.mem_toFinset.mp hs₀, hw⟩

    
    have hSubdivEdges : ∀ e₁ : Finset (Fin K₁.n),
        e₁ ∈ lkEdges.toFinset ↔ ∃ s₀ ∈ E₀_set, ∃ w ∈ s₀, e₁ = {cMap w, dMap s₀} := by
      intro e₁
      constructor
      · intro he₁
        obtain ⟨Q, ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hc4, h12, h23, h34, t, ht, hs4⟩, hE_sub, rfl⟩ :=
          (hEdSetMem e₁).mp he₁
        have hua_mem : u_a ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
        have hub_mem : u_b ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := hE_sub (by simp [E])
        have hu1_eq : u₁ = u_a := (hMem4Eq hc1 hc2 hc3 hc4 hua_mem).1 hsa1
        have hu2_eq : u₂ = u_b := (hMem4Eq hc1 hc2 hc3 hc4 hub_mem).2.1 hsb2
        have hb3 : e₀ ⊆ sdSimplexDef D₀ u₃ := by rw [hu2_eq] at h23; exact h23
        rw [hu1_eq, hu2_eq]
        have hSdiff : ({u_a, u_b, u₃, u₄} : Finset (Fin K₁.n)) \ E = {u₃, u₄} :=
          (hQuad12 u_a u_b u₃ u₄
            (hCardNeVert (by omega)) (hCardNeVert (by omega))
            (hCardNeVert (by omega)) (hCardNeVert (by omega))).2
        let s₀ := tetFinset t \ e₀
        have he₀_sub_t : e₀ ⊆ tetFinset t := hs4 ▸ Finset.Subset.trans hb3 h34
        have hs₀_mem : s₀ ∈ E₀_set := by
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true he₀_sub_t⟩, rfl⟩
        have hu4_eq : u₄ = dMap s₀ := by
          refine hSimpInj ?_
          rw [(hdMapSimp s₀ hs₀_mem).1, Finset.union_sdiff_of_subset he₀_sub_t]
          exact hs4
        have hc3e : (sdSimplexDef D₀ u₃ \ e₀).card = 1 := by
          rw [Finset.card_sdiff_of_subset hb3, hc3, hsb2]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc3e
        have hw_sdiff : w ∈ sdSimplexDef D₀ u₃ \ e₀ := by rw [hw_eq]; simp
        have hw_in_s₀ : w ∈ s₀ :=
          Finset.sdiff_subset_sdiff (hs4 ▸ h34) (Finset.Subset.refl _) hw_sdiff
        have hw_vert : w ∈ lkVerts₀ := hMemVerts₀OfEdge s₀ hs₀_mem w hw_in_s₀
        have hu3_eq : u₃ = cMap w := by
          refine hSimpInj ?_
          rw [(hcMapSimp w hw_vert).1]
          calc sdSimplexDef D₀ u₃ = (sdSimplexDef D₀ u₃ \ e₀) ∪ e₀ :=
                (Finset.sdiff_union_of_subset hb3).symm
            _ = {w} ∪ e₀ := by rw [hw_eq]
            _ = insert w e₀ := Finset.singleton_union w e₀
        exact ⟨s₀, hs₀_mem, w, hw_in_s₀, by rw [hSdiff, hu3_eq, hu4_eq]⟩
      · rintro ⟨s₀, hs₀_mem, w, hw_in_s₀, rfl⟩
        have hw_vert : w ∈ lkVerts₀ := hMemVerts₀OfEdge s₀ hs₀_mem w hw_in_s₀
        obtain ⟨_, _, t, ht, hUnion⟩ := hE₀Props s₀ hs₀_mem
        obtain ⟨hc_def, hc_card⟩ := hcMapSimp w hw_vert
        obtain ⟨hd_def, hd_card⟩ := hdMapSimp s₀ hs₀_mem
        have hQ := hQuad12 u_a u_b (cMap w) (dMap s₀)
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
          (hCardNeVert (by omega)) (hCardNeVert (by omega))
        rw [hEdSetMem]
        exact ⟨{u_a, u_b, cMap w, dMap s₀},
          ⟨u_a, u_b, cMap w, dMap s₀, rfl, hsa1, hsb2, hc_card, hd_card,
            hab_sub,
            by rw [hc_def]; exact Finset.subset_insert _ _,
            by rw [hc_def, hd_def]; exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_union_right _ hw_in_s₀, Finset.subset_union_left⟩,
            t, ht, hd_def.trans hUnion⟩,
          hQ.1, hQ.2.symm⟩

    have hVerts₁Iff : ∀ u : Fin K₁.n,
        u ∈ lkVerts ↔ (∃ w ∈ lkVerts₀, u = cMap w) ∨ (∃ s₀ ∈ E₀_set, u = dMap s₀) := by
      intro u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, ← List.mem_toFinset, hSubdivEdges]
      constructor
      · rintro ⟨_, ⟨s₀, hs₀, w, hw, rfl⟩, hu⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Or.inl ⟨w, hMemVerts₀OfEdge s₀ hs₀ w hw, rfl⟩
        · exact Or.inr ⟨s₀, hs₀, Finset.mem_singleton.mp hu'⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩)
        · simp only [lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨s₀, hs₀_list, hw_s₀⟩ := hw
          exact ⟨{cMap w, dMap s₀}, ⟨s₀, List.mem_toFinset.mpr hs₀_list, w, hw_s₀, rfl⟩, by simp⟩
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [(hE₀Props s₀ hs₀).2.1]; omega)
          exact ⟨{cMap w, dMap s₀}, ⟨s₀, hs₀, w, hw, rfl⟩, by simp⟩

    
    have hLiftPath : ∀ a b : Fin K₀.n,
        Relation.ReflTransGen (fun x y => ∃ s₀ ∈ lkEdges₀, x ∈ s₀ ∧ y ∈ s₀) a b →
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) (cMap a) (cMap b) := by
      intro a b hab
      refine Relation.ReflTransGen.head_induction_on hab Relation.ReflTransGen.refl ?_
      rintro x z ⟨s₀, hs₀_list, hx_s₀, hz_s₀⟩ _ ih
      have hs₀_set : s₀ ∈ E₀_set := List.mem_toFinset.mpr hs₀_list
      have he_x : {cMap x, dMap s₀} ∈ lkEdges :=
        List.mem_toFinset.mp ((hSubdivEdges _).mpr ⟨s₀, hs₀_set, x, hx_s₀, rfl⟩)
      have he_z : {cMap z, dMap s₀} ∈ lkEdges :=
        List.mem_toFinset.mp ((hSubdivEdges _).mpr ⟨s₀, hs₀_set, z, hz_s₀, rfl⟩)
      have hStep_xd : (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) (cMap x) (dMap s₀) :=
        ⟨{cMap x, dMap s₀}, he_x, by simp, by simp⟩
      have hStep_dz : (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) (dMap s₀) (cMap z) :=
        ⟨{cMap z, dMap s₀}, he_z, by simp, by simp⟩
      exact Relation.ReflTransGen.head hStep_xd (Relation.ReflTransGen.head hStep_dz ih)

    have hConn₁ : IsSimpleGraphConn lkVerts lkEdges := by
      obtain ⟨w₀, hw₀⟩ := hConn₀.1
      refine hConnOfHub lkVerts lkEdges (cMap w₀) ((hVerts₁Iff _).mpr (Or.inl ⟨w₀, hw₀, rfl⟩)) ?_
      intro u hu
      rcases (hVerts₁Iff u).mp hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
      · exact hLiftPath w₀ w (hConn₀.2 w₀ hw₀ w hw)
      · obtain ⟨w, hw_s₀⟩ := Finset.card_pos.mp (by rw [(hE₀Props s₀ hs₀).2.1]; omega)
        have hw : w ∈ lkVerts₀ := hMemVerts₀OfEdge s₀ hs₀ w hw_s₀
        have he_w : {cMap w, dMap s₀} ∈ lkEdges :=
          List.mem_toFinset.mp ((hSubdivEdges _).mpr ⟨s₀, hs₀, w, hw_s₀, rfl⟩)
        exact (hLiftPath w₀ w (hConn₀.2 w₀ hw₀ w hw)).tail ⟨{cMap w, dMap s₀}, he_w, by simp, by simp⟩

    
    have hDeg_dMap : ∀ s₀ ∈ E₀_set,
        (lkEdges.filter (fun s => decide (dMap s₀ ∈ s))).length = 2 := by
      intro s₀ hs₀
      rw [hFilterLenCard lkEdges hLkNodup (fun s => dMap s₀ ∈ s)]
      have hFiltEq : lkEdges.toFinset.filter (fun s => dMap s₀ ∈ s) =
          s₀.image (fun w => ({cMap w, dMap s₀} : Finset (Fin K₁.n))) := by
        ext e₁
        simp only [Finset.mem_filter, Finset.mem_image, hSubdivEdges]
        constructor
        · rintro ⟨⟨s₀', hs₀', w', hw', rfl⟩, hd_in⟩
          have hw'_v : w' ∈ lkVerts₀ := hMemVerts₀OfEdge s₀' hs₀' w' hw'
          rcases Finset.mem_insert.mp hd_in with hEq | hEq
          · exact False.elim (hcdNe w' hw'_v s₀ hs₀ hEq.symm)
          · have hs_eq : s₀ = s₀' := hdMapInj hs₀ hs₀' (Finset.mem_singleton.mp hEq)
            subst hs_eq
            exact ⟨w', hw', rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨s₀, hs₀, w, hw, rfl⟩, by simp⟩
      rw [hFiltEq, Finset.card_image_of_injOn]
      · exact (hE₀Props s₀ hs₀).2.1
      · intro w₁ hw₁ w₂ hw₂ hPair
        exact ((hcdPairEq w₁ (hMemVerts₀OfEdge s₀ hs₀ w₁ hw₁) s₀ hs₀
          w₂ (hMemVerts₀OfEdge s₀ hs₀ w₂ hw₂) s₀ hs₀).mp hPair).1

    have hDeg_cMap : ∀ w ∈ lkVerts₀,
        (lkEdges.filter (fun s => decide (cMap w ∈ s))).length =
          (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length := by
      intro w hw
      rw [hFilterLenCard lkEdges hLkNodup (fun s => cMap w ∈ s),
          hFilterLenCard lkEdges₀ hLk₀Nodup (fun s₀ => w ∈ s₀)]
      have hFiltEq : lkEdges.toFinset.filter (fun s => cMap w ∈ s) =
          (E₀_set.filter (fun s₀ => w ∈ s₀)).image
            (fun s₀ => ({cMap w, dMap s₀} : Finset (Fin K₁.n))) := by
        ext e₁
        simp only [Finset.mem_filter, Finset.mem_image, hSubdivEdges]
        constructor
        · rintro ⟨⟨s₀', hs₀', w', hw', rfl⟩, hc_in⟩
          have hw'_v : w' ∈ lkVerts₀ := hMemVerts₀OfEdge s₀' hs₀' w' hw'
          rcases Finset.mem_insert.mp hc_in with hEq | hEq
          · have hw_eq : w = w' := hcMapInj hw hw'_v hEq
            subst hw_eq
            exact ⟨s₀', ⟨hs₀', hw'⟩, rfl⟩
          · exact False.elim (hcdNe w hw s₀' hs₀' (Finset.mem_singleton.mp hEq))
        · rintro ⟨s₀, ⟨hs₀, hw_s₀⟩, rfl⟩
          exact ⟨⟨s₀, hs₀, w, hw_s₀, rfl⟩, by simp⟩
      rw [hFiltEq, Finset.card_image_of_injOn]
      intro s₀₁ hs₁ s₀₂ hs₂ hPair
      simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
      exact ((hcdPairEq w hw s₀₁ hs₁.1 w hw s₀₂ hs₂.1).mp hPair).2

    refine ⟨hConn₁, ?_, ?_⟩
    · intro hBdry₁
      obtain ⟨hCard₀_deg1, hAll₀_deg12⟩ := hBdryDeg₀ (hBdryCodim2.mp hBdry₁)
      refine ⟨?_, ?_⟩
      · have hFilt1Eq : lkVerts.filter (fun u =>
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
            (lkVerts₀.filter (fun w =>
              (lkEdges₀.filter (fun s₀ => decide (w ∈ s₀))).length = 1)).image cMap := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hu_v, hu_deg1⟩
            rcases (hVerts₁Iff u).mp hu_v with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
            · rw [hDeg_cMap w hw] at hu_deg1
              exact ⟨w, ⟨hw, hu_deg1⟩, rfl⟩
            · rw [hDeg_dMap s₀ hs₀] at hu_deg1; omega
          · rintro ⟨w, ⟨hw, hw_deg1⟩, rfl⟩
            exact ⟨(hVerts₁Iff _).mpr (Or.inl ⟨w, hw, rfl⟩), by rw [hDeg_cMap w hw]; exact hw_deg1⟩
        rw [hFilt1Eq, Finset.card_image_of_injOn, hCard₀_deg1]
        exact hcMapInj.mono (fun _ hw => (Finset.mem_filter.mp hw).1)
      · intro u hu
        rcases (hVerts₁Iff u).mp hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
        · rw [hDeg_cMap w hw]
          exact hAll₀_deg12 w hw
        · exact Or.inr (hDeg_dMap s₀ hs₀)
    · intro hNotBdry₁ u hu
      have hAll₀_2 := hIntDeg₀ (fun h₀ => hNotBdry₁ (hBdryCodim2.mpr h₀))
      rcases (hVerts₁Iff u).mp hu with ⟨w, hw, rfl⟩ | ⟨s₀, hs₀, rfl⟩
      · rw [hDeg_cMap w hw]
        exact hAll₀_2 w hw
      · exact hDeg_dMap s₀ hs₀

