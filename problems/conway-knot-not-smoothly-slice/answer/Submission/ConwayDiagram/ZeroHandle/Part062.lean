import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part057
import Submission.ConwayDiagram.ZeroHandle.Part061

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_sep_bicollared_surf_refinement_transfer : ∀ (N N' : ZHCombMan3)
      (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ))
      (S_fam' : Fin m → PBTCCombSurf2)
      (ι_fam' : (j : Fin m) → Fin (S_fam' j).n → Fin N'.n)
      (π_S : (j : Fin m) → (Fin (S_fam' j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSStarAffineMan3 N' →
      Set.InjOn π' N'.carrier →
      π' '' N'.carrier = N.carrier →
      π' '' N'.bdryCarrier = N.bdryCarrier →
      (∀ t' ∈ N'.tets, ∃ t ∈ N.tets, pecsTetRefinesPos π' t' t) →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∀ j : Fin m, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
        ∀ t ∈ N.tets, ∀ σ ⊆ zhTetFinset t, σ.Nonempty →
          ({z ∈ zhSimplexCarrier N.n σ | ∀ v ∈ σ, 0 < z v} ∩
            bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})).Nonempty →
          zhSimplexCarrier N.n σ ⊆ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})) →
      (∀ j : Fin m,
        IsPBTCClosedOrientSurf2 (S_fam' j) ∧
        IsPreconnected (S_fam' j).carrier ∧
        Function.Injective (ι_fam' j) ∧
        (∀ f' ∈ (S_fam' j).tris,
          ∃ t' ∈ N'.tets, (pbtcTriFinset f').image (ι_fam' j) ⊆ zhTetFinset t') ∧
        Set.InjOn (π_S j) (S_fam' j).carrier ∧
        π_S j '' (S_fam' j).carrier = (S_fam j).carrier ∧
        (∀ f' ∈ (S_fam' j).tris, ∃ f ∈ (S_fam j).tris,
          π_S j '' zhSimplexCarrier (S_fam' j).n (pbtcTriFinset f') ⊆
            zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) ∧
        (∀ u' : Fin (S_fam' j).n → ℝ,
          π' (pbtcPushLinear (ι_fam' j) u') = pbtcPushLinear (ι_fam j) (π_S j u'))) →
      ∃ (bic_fam' : (j : Fin m) → (Fin (S_fam' j).n → ℝ) × ℝ → (Fin N'.n → ℝ))
        (U_in' U_out' : Set (Fin N'.n → ℝ)),
        IsPECSSepBicollaredSurf N' (π' ⁻¹' B_in ∩ N'.carrier) (π' ⁻¹' B_out ∩ N'.carrier)
          m S_fam' ι_fam' bic_fam' U_in' U_out' ∧
        (∀ j : Fin m, ∀ q ∈ (S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          π' (bic_fam' j q) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) :=
by
  intro N N' π' B_in B_out m S_fam ι_fam bic_fam U_in U_out S_fam' ι_fam' π_S
    hAff_N hAff_N' hInj_π' hImg_π' hBdry_π' hRef_π' hSep_N hSubcomp hSurf'
  classical

  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hAddR3 : ∀ (x y : R3) (i : Fin 3), (x + y) i = x i + y i := fun _ _ _ => rfl
  have hSubR3 : ∀ (x y : R3) (i : Fin 3), (x - y) i = x i - y i := fun _ _ _ => rfl
  have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hInnerAdd : ∀ (u x y : R3), inner ℝ u (x + y) = inner ℝ u x + inner ℝ u y :=
    fun u x y => (innerSL ℝ u).map_add x y
  have hInnerSub : ∀ (u x y : R3), inner ℝ u (x - y) = inner ℝ u x - inner ℝ u y :=
    fun u x y => (innerSL ℝ u).map_sub x y
  have hCoordLeNorm : ∀ (x : R3) (i : Fin 3), |x i| ≤ ‖x‖ := by
    intro x i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

  
  have hSingleAt : ∀ {n : ℕ} (v i : Fin n),
      (Pi.single v (1 : ℝ) : Fin n → ℝ) i = if i = v then 1 else 0 := by
    intro n v i
    by_cases h : i = v <;> simp [h]
  have hSumSingle : ∀ {n : ℕ} (v : Fin n),
      ∑ i : Fin n, (Pi.single v (1 : ℝ) : Fin n → ℝ) i = 1 := by
    intro n v; simp
  have hPushLinear_sum : ∀ {a b : ℕ} (ι : Fin a → Fin b) (u : Fin a → ℝ),
      ∑ k : Fin b, pbtcPushLinear ι u k = ∑ i : Fin a, u i := by
    intro a b ι u
    dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∀ k : Fin b,
        (∑ i : Fin a, u i • (Pi.single (ι i) (1 : ℝ) : Fin b → ℝ)) k =
          ∑ i : Fin a, u i * (Pi.single (ι i) (1 : ℝ) : Fin b → ℝ) k := by
      intro k; simp [Finset.sum_apply]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hSumSingle, mul_one]
  have hSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, hSumSingle v, fun i hi => ?_⟩
    · rw [hSingleAt]; split_ifs <;> norm_num
    · rw [hSingleAt, ite_eq_right_iff]; intro h; exact absurd (h ▸ hv) hi
  have hSimpSub : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hsub h))⟩
  have hVecDecomp : ∀ {n : ℕ} (w : Fin n → ℝ),
      ∑ i : Fin n, w i • Pi.single i (1 : ℝ) = w := by
    intro n w
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hSimpCompact : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hBox : IsCompact (Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
           ⋂ i : Fin n, ⋂ (_ : i ∉ s), {w : Fin n → ℝ | w i = 0}) := by
        ext w; simp [zhSimplexCarrier]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
         (isClosed_iInter fun i => isClosed_iInter fun _ =>
           isClosed_eq (continuous_apply i) continuous_const))
    refine IsCompact.of_isClosed_subset hBox hCl ?_
    intro w hw i _
    exact ⟨hw.1 i, le_trans (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i))
      (le_of_eq hw.2.1)⟩
  have hUnionCompact : ∀ (n : ℕ) (L : List (Finset (Fin n))),
      IsCompact {w : Fin n → ℝ | ∃ s ∈ L, w ∈ zhSimplexCarrier n s} := by
    intro n L
    have hEq : {w : Fin n → ℝ | ∃ s ∈ L, w ∈ zhSimplexCarrier n s} =
        ⋃ s ∈ L.toFinset, zhSimplexCarrier n s := by
      ext w; simp
    rw [hEq]
    exact L.toFinset.finite_toSet.isCompact_biUnion (fun s _ => hSimpCompact n s)
  have hComp_N' : IsCompact N'.carrier := by
    have hEq : N'.carrier =
        {w : Fin N'.n → ℝ | ∃ s ∈ N'.tets.map zhTetFinset, w ∈ zhSimplexCarrier N'.n s} := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact hUnionCompact N'.n (N'.tets.map zhTetFinset)
  have hCl_N' : IsClosed N'.carrier := hComp_N'.isClosed
  have hComp_StarN : ∀ v : Fin N.n, IsCompact (N.closedStar v) := by
    intro v
    have hEq : N.closedStar v =
        {w : Fin N.n → ℝ |
          ∃ s ∈ (N.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map zhTetFinset,
            w ∈ zhSimplexCarrier N.n s} := by
      ext w
      simp only [ZHCombMan3.closedStar, Set.mem_ofPred_eq, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, hv, hw⟩; exact ⟨zhTetFinset t, ⟨t, ⟨ht, hv⟩, rfl⟩, hw⟩
      · rintro ⟨_, ⟨t, ⟨ht, hv⟩, rfl⟩, hw⟩; exact ⟨t, ht, hv, hw⟩
    rw [hEq]
    exact hUnionCompact N.n _
  have hBdrySub : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hw_f⟩
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos
      (by omega : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length)
    rw [List.mem_filter] at ht_mem
    exact ⟨t, ht_mem.1, hSimpSub (of_decide_eq_true ht_mem.2) hw_f⟩
  have hLe3 : ∀ {α : Type} [DecidableEq α] (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
    intro α _ x y z
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hCard3Dist : ∀ {α : Type} [DecidableEq α] {a b c : α},
      ({a, b, c} : Finset α).card = 3 → a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro α _ a b c h
    have hLe2 : ∀ x y : α, ({x, y} : Finset α).card ≤ 2 := fun x y =>
      le_trans (Finset.card_insert_le _ _) (by simp)
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have h1 : ({a, a, c} : Finset α) = {a, c} := by ext u; simp
      have h2 := hLe2 a c; rw [h1] at h; omega
    · have h1 : ({a, b, a} : Finset α) = {a, b} := by ext u; simp; tauto
      have h2 := hLe2 a b; rw [h1] at h; omega
    · have h1 : ({a, b, b} : Finset α) = {a, b} := by ext u; simp
      have h2 := hLe2 a b; rw [h1] at h; omega
  have hCard4Dist : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      ({a, b, c, d} : Finset α).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro α _ a b c d h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have h1 : ({a, a, c, d} : Finset α) = {a, c, d} := by ext u; simp
      have h2 := hLe3 a c d; rw [h1] at h; omega
    · have h1 : ({a, b, a, d} : Finset α) = {a, b, d} := by ext u; simp; tauto
      have h2 := hLe3 a b d; rw [h1] at h; omega
    · have h1 : ({a, b, c, a} : Finset α) = {a, b, c} := by ext u; simp; tauto
      have h2 := hLe3 a b c; rw [h1] at h; omega
    · have h1 : ({a, b, b, d} : Finset α) = {a, b, d} := by ext u; simp
      have h2 := hLe3 a b d; rw [h1] at h; omega
    · have h1 : ({a, b, c, b} : Finset α) = {a, b, c} := by ext u; simp; tauto
      have h2 := hLe3 a b c; rw [h1] at h; omega
    · have h1 : ({a, b, c, c} : Finset α) = {a, b, c} := by ext u; simp
      have h2 := hLe3 a b c; rw [h1] at h; omega

  
  have hMaps_π' : Set.MapsTo π' N'.carrier N.carrier :=
    fun w' hw' => hImg_π' ▸ ⟨w', hw', rfl⟩
  let f_carr : N'.carrier → N.carrier := fun w' => ⟨π' w'.1, hMaps_π' w'.2⟩
  have hCont_fcarr : Continuous f_carr :=
    (π'.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have hBij_fcarr : Function.Bijective f_carr := by
    refine ⟨fun u v huv => Subtype.ext (hInj_π' u.2 v.2 (congrArg Subtype.val huv)), ?_⟩
    rintro ⟨z, hz⟩
    rw [← hImg_π'] at hz
    rcases hz with ⟨w', hw', rfl⟩
    exact ⟨⟨w', hw'⟩, rfl⟩
  let e_carr : N'.carrier ≃ N.carrier := Equiv.ofBijective f_carr hBij_fcarr
  have : CompactSpace N'.carrier := isCompact_iff_compactSpace.mp hComp_N'
  have hCont_ecarr_symm : Continuous e_carr.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 hCont_fcarr
  let σ' : (Fin N.n → ℝ) → (Fin N'.n → ℝ) :=
    fun z => if hz : z ∈ N.carrier then (e_carr.symm ⟨z, hz⟩).1 else 0
  have hMaps_σ' : Set.MapsTo σ' N.carrier N'.carrier := by
    intro z hz; simp only [σ', hz, ↓reduceDIte]; exact (e_carr.symm ⟨z, hz⟩).2
  have hRight_σ' : ∀ z ∈ N.carrier, π' (σ' z) = z := by
    intro z hz; simp only [σ', hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_carr.apply_symm_apply ⟨z, hz⟩)
  have hLeft_σ' : ∀ w' ∈ N'.carrier, σ' (π' w') = w' := by
    intro w' hw'
    have hz : π' w' ∈ N.carrier := hMaps_π' hw'
    simp only [σ', hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_carr.symm_apply_apply ⟨w', hw'⟩)
  have hCont_σ' : ContinuousOn σ' N.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : N.carrier.domRestrict σ' = Subtype.val ∘ e_carr.symm := by
      funext ⟨z, hz⟩
      simp only [Set.domRestrict_apply, Function.comp_apply, σ', hz, ↓reduceDIte]
    rw [hEq]
    exact continuous_subtype_val.comp hCont_ecarr_symm
  have hMaps_σ'_int : Set.MapsTo σ' (N.carrier \ N.bdryCarrier) (N'.carrier \ N'.bdryCarrier) := by
    intro z ⟨hz_c, hz_nb⟩
    refine ⟨hMaps_σ' hz_c, fun hbd => hz_nb ?_⟩
    rw [← hBdry_π']
    exact ⟨σ' z, hbd, hRight_σ' z hz_c⟩

  let bic_fam' : (j : Fin m) → (Fin (S_fam' j).n → ℝ) × ℝ → (Fin N'.n → ℝ) :=
    fun j q => σ' (bic_fam j (π_S j q.1, q.2))
  let U_in' : Set (Fin N'.n → ℝ) := π' ⁻¹' U_in ∩ N'.carrier
  let U_out' : Set (Fin N'.n → ℝ) := π' ⁻¹' U_out ∩ N'.carrier

  have hMaps_πS : ∀ j : Fin m, Set.MapsTo (π_S j) (S_fam' j).carrier (S_fam j).carrier :=
    fun j u' hu' => (hSurf' j).2.2.2.2.2.1 ▸ ⟨u', hu', rfl⟩
  have hBic'_maps : ∀ j : Fin m,
      Set.MapsTo (bic_fam' j) ((S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)
        (N'.carrier \ N'.bdryCarrier) := by
    intro j q ⟨hu', hs⟩
    exact hMaps_σ'_int ((hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1 ⟨hMaps_πS j hu', hs⟩)
  have hBic'_π : ∀ j : Fin m, ∀ q ∈ (S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
      π' (bic_fam' j q) = bic_fam j (π_S j q.1, q.2) := by
    intro j q ⟨hu', hs⟩
    exact hRight_σ' _ (((hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1 ⟨hMaps_πS j hu', hs⟩).1)
  have hBic'_cont : ∀ j : Fin m,
      ContinuousOn (bic_fam' j) ((S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
    intro j
    have hProdCont : Continuous (fun q : (Fin (S_fam' j).n → ℝ) × ℝ => (π_S j q.1, q.2)) :=
      ((π_S j).continuous_of_finiteDimensional.comp continuous_fst).prodMk continuous_snd
    have hProdMaps : Set.MapsTo (fun q : (Fin (S_fam' j).n → ℝ) × ℝ => (π_S j q.1, q.2))
        ((S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
      fun _ ⟨hu', hs⟩ => ⟨hMaps_πS j hu', hs⟩
    have hBicMaps : Set.MapsTo (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) N.carrier :=
      fun _ hq => ((hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1 hq).1
    exact hCont_σ'.comp
      (((hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.1).comp hProdCont.continuousOn hProdMaps)
      (hBicMaps.comp hProdMaps)
  have hBic'_inj : ∀ j : Fin m,
      Set.InjOn (bic_fam' j) ((S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
    intro j q₁ hq₁ q₂ hq₂ heq
    have hπ_eq : bic_fam j (π_S j q₁.1, q₁.2) = bic_fam j (π_S j q₂.1, q₂.2) := by
      rw [← hBic'_π j q₁ hq₁, ← hBic'_π j q₂ hq₂, heq]
    have hpair_eq := (hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.1
      ⟨hMaps_πS j hq₁.1, hq₁.2⟩ ⟨hMaps_πS j hq₂.1, hq₂.2⟩ hπ_eq
    have hu'_eq : q₁.1 = q₂.1 :=
      (hSurf' j).2.2.2.2.1 hq₁.1 hq₂.1 (congrArg Prod.fst hpair_eq)
    have hs_eq : q₁.2 = q₂.2 := (Prod.ext_iff.mp hpair_eq).2
    exact Prod.ext hu'_eq hs_eq
  have hPush'_carr : ∀ j : Fin m, ∀ u' ∈ (S_fam' j).carrier,
      pbtcPushLinear (ι_fam' j) u' ∈ N'.carrier := by
    rintro j u' ⟨f', hf', hu'_f'⟩
    obtain ⟨t', ht', hsub_t'⟩ := (hSurf' j).2.2.2.1 f' hf'
    refine ⟨t', ht', ?_, ?_, ?_⟩
    · intro k
      dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg (fun i _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (hu'_f'.1 i) ?_
      rw [hSingleAt]; split_ifs <;> norm_num
    · rw [hPushLinear_sum, hu'_f'.2.1]
    · intro k hk
      dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ pbtcTriFinset f'
      · have hmem : ι_fam' j i ∈ zhTetFinset t' := hsub_t' (Finset.mem_image_of_mem _ hi)
        have hne : k ≠ ι_fam' j i := fun heq => hk (heq ▸ hmem)
        simp [hne]
      · rw [hu'_f'.2.2 i hi, zero_mul]
  have hBic'_zero : ∀ j : Fin m, ∀ u' ∈ (S_fam' j).carrier,
      bic_fam' j (u', 0) = pbtcPushLinear (ι_fam' j) u' := by
    intro j u' hu'
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hc1 : bic_fam' j (u', 0) ∈ N'.carrier := (hBic'_maps j ⟨hu', h0_mem⟩).1
    have hc2 : pbtcPushLinear (ι_fam' j) u' ∈ N'.carrier := hPush'_carr j u' hu'
    refine hInj_π' hc1 hc2 ?_
    rw [hBic'_π j (u', 0) ⟨hu', h0_mem⟩,
      (hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 (π_S j u') (hMaps_πS j hu'),
      (hSurf' j).2.2.2.2.2.2.2 u']
  have hBandPull : ∀ j : Fin m, ∀ J : Set ℝ, J ⊆ Set.Icc (-2 : ℝ) 2 →
      bic_fam' j '' ((S_fam' j).carrier ×ˢ J) =
        π' ⁻¹' (bic_fam j '' ((S_fam j).carrier ×ˢ J)) ∩ N'.carrier := by
    intro j J hJ
    ext w'
    constructor
    · rintro ⟨⟨u', s⟩, ⟨hu', hs⟩, rfl⟩
      exact ⟨⟨(π_S j u', s), ⟨hMaps_πS j hu', hs⟩, (hBic'_π j (u', s) ⟨hu', hJ hs⟩).symm⟩,
        (hBic'_maps j ⟨hu', hJ hs⟩).1⟩
    · rintro ⟨⟨⟨u, s⟩, ⟨hu, hs⟩, hπ_eq⟩, hw'_c⟩
      have hu_img : u ∈ π_S j '' (S_fam' j).carrier := by rwa [(hSurf' j).2.2.2.2.2.1]
      rcases hu_img with ⟨u', hu', rfl⟩
      refine ⟨(u', s), ⟨hu', hs⟩, ?_⟩
      refine hInj_π' (hBic'_maps j ⟨hu', hJ hs⟩).1 hw'_c ?_
      rw [hBic'_π j (u', s) ⟨hu', hJ hs⟩, hπ_eq]
  have hZeroPull : ∀ j : Fin m,
      pbtcPushLinear (ι_fam' j) '' (S_fam' j).carrier =
        π' ⁻¹' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) ∩ N'.carrier := by
    intro j
    have hL : pbtcPushLinear (ι_fam' j) '' (S_fam' j).carrier =
        bic_fam' j '' ((S_fam' j).carrier ×ˢ {(0 : ℝ)}) := by
      ext w'; constructor
      · rintro ⟨u', hu', rfl⟩; exact ⟨(u', 0), ⟨hu', rfl⟩, hBic'_zero j u' hu'⟩
      · rintro ⟨⟨u', s⟩, ⟨hu', rfl : s = 0⟩, rfl⟩
        exact ⟨u', hu', (hBic'_zero j u' hu').symm⟩
    have hR : pbtcPushLinear (ι_fam j) '' (S_fam j).carrier =
        bic_fam j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)}) := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(u, 0), ⟨hu, rfl⟩, (hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 u hu⟩
      · rintro ⟨⟨u, s⟩, ⟨hu, rfl : s = 0⟩, rfl⟩
        exact ⟨u, hu, ((hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 u hu).symm⟩
    rw [hL, hR]
    exact hBandPull j {(0 : ℝ)} (fun s hs => by rw [Set.mem_singleton_iff.mp hs]; norm_num)

  
  have hHalfInt : ∀ (K : PolyCell3) (x₀ x n : R3) (c : ℝ),
      x₀ ∈ interior (polyCellSet K) →
      x ∈ polyCellSet K →
      n ≠ 0 →
      inner ℝ n x < c →
      (interior (polyCellSet ((n, c) :: K))).Nonempty := by
    intro K x₀ x n c hx₀ hx hn hlt
    obtain ⟨r, hr_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hball_K : Metric.ball x₀ r ⊆ polyCellSet K := hball_int.trans interior_subset
    let δ : ℝ := c - inner ℝ n x
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let D : ℝ := 2 * (|inner ℝ n (x₀ - x)| + 1)
    have hD_pos : 0 < D := by dsimp only [D]; linarith [abs_nonneg (inner ℝ n (x₀ - x))]
    let t : ℝ := min (1 / 2 : ℝ) (δ / D)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos hD_pos)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have htD : t * D ≤ δ := (le_div_iff₀ hD_pos).mp (min_le_right _ _)
    let m : R3 := (1 - t) • x + t • x₀
    have hm_eq : m = x + t • (x₀ - x) := by
      dsimp only [m]; rw [sub_smul, one_smul, smul_sub]; abel
    have hm_inner : inner ℝ n m ≤ c - δ / 2 := by
      have h1 : inner ℝ n m = inner ℝ n x + t * inner ℝ n (x₀ - x) := by
        rw [hm_eq, hInnerAdd, real_inner_smul_right]
      have h2 : inner ℝ n (x₀ - x) ≤ |inner ℝ n (x₀ - x)| := le_abs_self _
      dsimp only [D, δ] at htD ⊢
      nlinarith [le_of_lt ht_pos]
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    let ρ : ℝ := min (t * r) ((δ / 2) / ‖n‖)
    have hρ_pos : 0 < ρ := lt_min (mul_pos ht_pos hr_pos) (div_pos (by linarith) hn_pos)
    refine ⟨m, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hρ_pos)⟩
    intro y hy q hq
    rw [Metric.mem_ball, dist_eq_norm] at hy
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hqK
    · have h1 : inner ℝ n (y - m) ≤ ‖n‖ * ‖y - m‖ := real_inner_le_norm n (y - m)
      have h2 : ‖y - m‖ < (δ / 2) / ‖n‖ := lt_of_lt_of_le hy (min_le_right _ _)
      have h3 : ‖n‖ * ‖y - m‖ < δ / 2 := by
        calc ‖n‖ * ‖y - m‖ < ‖n‖ * ((δ / 2) / ‖n‖) := mul_lt_mul_of_pos_left h2 hn_pos
          _ = δ / 2 := mul_div_cancel₀ _ (ne_of_gt hn_pos)
      have h4 : inner ℝ n y = inner ℝ n m + inner ℝ n (y - m) := by
        rw [← hInnerAdd, add_sub_cancel]
      linarith
    · let z : R3 := x₀ + t⁻¹ • (y - m)
      have hz_ball : z ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, show z - x₀ = t⁻¹ • (y - m) by dsimp [z]; abel,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        calc t⁻¹ * ‖y - m‖ < t⁻¹ * (t * r) :=
              mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_left _ _)) (inv_pos.mpr ht_pos)
          _ = r := inv_mul_cancel_left₀ (ne_of_gt ht_pos) r
      have hz_K : inner ℝ q.1 z ≤ q.2 := hball_K hz_ball q hqK
      have hx_K : inner ℝ q.1 x ≤ q.2 := hx q hqK
      have hy_eq : y = (1 - t) • x + t • z := by
        dsimp only [z, m]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
        abel
      rw [hy_eq, hInnerAdd, real_inner_smul_right, real_inner_smul_right]
      nlinarith [le_of_lt ht_pos]

  have hPolyCoverPA : ∀ (H_X : PolyCell3) (n_out : ℕ) (F : R3 → (Fin n_out → ℝ))
      (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin n_out → ℝ)))),
      let X := polyCellSet H_X
      (interior X).Nonempty →
      ContinuousOn F X →
      (∀ x ∈ X, ∃ pc ∈ pieces, x ∈ polyCellSet pc.1) →
      (∀ pc ∈ pieces, Set.EqOn F pc.2 (X ∩ polyCellSet pc.1)) →
      IsZHChartPAOn X F := by
    intro H_X n_out F pieces X hIntX hContF hCover hAgree
    let DisjInt : PolyCell3 → PolyCell3 → Prop :=
      fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
    let SignDef : R3 × ℝ → PolyCell3 → Prop :=
      fun p H => (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
                 (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)
    let splitRaw : R3 × ℝ → List PolyCell3 → List PolyCell3 :=
      fun p cs => cs.foldr (fun K acc => ((p.1, p.2) :: K) :: ((-p.1, -p.2) :: K) :: acc) []
    have hSplitRaw_mem : ∀ (p : R3 × ℝ) (cs : List PolyCell3) (H : PolyCell3),
        H ∈ splitRaw p cs ↔
          ∃ K ∈ cs, H = (p.1, p.2) :: K ∨ H = (-p.1, -p.2) :: K := by
      intro p cs
      induction cs with
      | nil => intro H; simp [splitRaw]
      | cons K rest ih =>
        intro H
        simp only [splitRaw, List.foldr_cons, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | ⟨K', hK', hEq⟩)
          · exact ⟨K, Or.inl rfl, Or.inl rfl⟩
          · exact ⟨K, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨K', Or.inr hK', hEq⟩
        · rintro ⟨K', hK', hEq⟩
          rcases hK' with rfl | hK'_rest
          · rcases hEq with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨K', hK'_rest, hEq⟩)
    have hConsSub : ∀ (q : R3 × ℝ) (K : PolyCell3), polyCellSet (q :: K) ⊆ polyCellSet K :=
      fun q K _ hx r hr => hx r (List.mem_cons_of_mem _ hr)
    have hOppositeDisj : ∀ (p : R3 × ℝ) (K : PolyCell3), p.1 ≠ 0 →
        DisjInt ((p.1, p.2) :: K) ((-p.1, -p.2) :: K) := by
      intro p K hp_ne
      dsimp only [DisjInt]
      rw [Set.disjoint_left]
      intro x₀ hx_le hx_ge
      have hx₀_le : inner ℝ p.1 x₀ ≤ p.2 :=
        (interior_subset hx_le) (p.1, p.2) List.mem_cons_self
      have hx₀_ge : p.2 ≤ inner ℝ p.1 x₀ := by
        have h1 := (interior_subset hx_ge) (-p.1, -p.2) List.mem_cons_self
        rw [inner_neg_left] at h1; linarith
      have hx₀_eq : inner ℝ p.1 x₀ = p.2 := le_antisymm hx₀_le hx₀_ge
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx_le
      have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
      let y : R3 := x₀ + (r / (2 * ‖p.1‖)) • p.1
      have hy_ball : y ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = (r / (2 * ‖p.1‖)) • p.1 by dsimp [y]; abel,
          norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hr_pos) (by positivity))]
        have h1 : (r / (2 * ‖p.1‖)) * ‖p.1‖ = r / 2 := by
          field_simp [ne_of_gt hp_pos]
        linarith
      have hy_le : inner ℝ p.1 y ≤ p.2 :=
        (interior_subset (hball hy_ball)) (p.1, p.2) List.mem_cons_self
      have hy_gt : p.2 < inner ℝ p.1 y := by
        dsimp only [y]
        rw [hInnerAdd, real_inner_smul_right, real_inner_self_eq_norm_sq, hx₀_eq]
        have h1 : (r / (2 * ‖p.1‖)) * ‖p.1‖ ^ 2 = (r / 2) * ‖p.1‖ := by
          field_simp [ne_of_gt hp_pos]
        linarith [mul_pos (half_pos hr_pos) hp_pos]
      linarith
    have hSplitRaw_pw : ∀ (p : R3 × ℝ) (cs : List PolyCell3), p.1 ≠ 0 →
        List.Pairwise DisjInt cs → List.Pairwise DisjInt (splitRaw p cs) := by
      intro p cs hp_ne hpw
      induction hpw with
      | nil => simp [splitRaw]
      | @cons K rest hrel _ ih =>
        simp only [splitRaw, List.foldr_cons, List.pairwise_cons]
        refine ⟨?_, ?_, ih⟩
        · intro H hH
          rcases List.mem_cons.mp hH with rfl | hH_rest
          · exact hOppositeDisj p K hp_ne
          · obtain ⟨K', hK', rfl | rfl⟩ := (hSplitRaw_mem p rest H).mp hH_rest
            · exact (hrel K' hK').mono (interior_mono (hConsSub _ _)) (interior_mono (hConsSub _ _))
            · exact (hrel K' hK').mono (interior_mono (hConsSub _ _)) (interior_mono (hConsSub _ _))
        · intro H hH
          obtain ⟨K', hK', rfl | rfl⟩ := (hSplitRaw_mem p rest H).mp hH
          · exact (hrel K' hK').mono (interior_mono (hConsSub _ _)) (interior_mono (hConsSub _ _))
          · exact (hrel K' hK').mono (interior_mono (hConsSub _ _)) (interior_mono (hConsSub _ _))
    let splitOne : R3 × ℝ → List PolyCell3 → List PolyCell3 :=
      fun p cs =>
        if p.1 = 0 then cs
        else (splitRaw p cs).filter
          (fun H => @decide (interior (polyCellSet H)).Nonempty (Classical.propDecidable _))
    have hSplitOne_step : ∀ (p : R3 × ℝ) (seen : List (R3 × ℝ)) (cs : List PolyCell3),
        (∀ K ∈ cs, (interior (polyCellSet K)).Nonempty) →
        List.Pairwise DisjInt cs →
        X = {x : R3 | ∃ K ∈ cs, x ∈ polyCellSet K} →
        (∀ q ∈ seen, ∀ K ∈ cs, SignDef q K) →
        let cs' := splitOne p cs
        (∀ H ∈ cs', (interior (polyCellSet H)).Nonempty) ∧
        List.Pairwise DisjInt cs' ∧
        X = {x : R3 | ∃ H ∈ cs', x ∈ polyCellSet H} ∧
        (∀ q ∈ p :: seen, ∀ H ∈ cs', SignDef q H) := by
      intro p seen cs hNe hPw hEqX hSeen
      by_cases hp0 : p.1 = 0
      · simp only [splitOne, hp0, ↓reduceIte]
        refine ⟨hNe, hPw, hEqX, ?_⟩
        intro q hq H hH
        rcases List.mem_cons.mp hq with hqp | hq_seen
        · subst q
          rcases le_total (0 : ℝ) p.2 with h0le | hle0
          · left; intro x _; rw [hp0, inner_zero_left]; exact h0le
          · right; intro x _; rw [hp0, inner_zero_left]; exact hle0
        · exact hSeen q hq_seen H hH
      · simp only [splitOne, hp0, ↓reduceIte]
        refine ⟨?_, (hSplitRaw_pw p cs hp0 hPw).filter _, ?_, ?_⟩
        · intro H hH
          rw [List.mem_filter] at hH
          exact @of_decide_eq_true _ (Classical.propDecidable _) hH.2
        · ext x
          constructor
          · intro hxX
            rw [hEqX] at hxX
            rcases hxX with ⟨K, hK, hxK⟩
            obtain ⟨x₀, hx₀⟩ := hNe K hK
            rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
            · have hIntLe := hHalfInt K x₀ x p.1 p.2 hx₀ hxK hp0 hlt
              refine ⟨(p.1, p.2) :: K, List.mem_filter.mpr ⟨(hSplitRaw_mem p cs _).mpr
                ⟨K, hK, Or.inl rfl⟩, @decide_eq_true _ (Classical.propDecidable _) hIntLe⟩, ?_⟩
              intro r hr; rcases List.mem_cons.mp hr with rfl | hrK
              · exact le_of_lt hlt
              · exact hxK r hrK
            · rcases lt_trichotomy (inner ℝ p.1 x₀) p.2 with hx₀_lt | hx₀_eq | hx₀_gt
              · have hIntLe := hHalfInt K x₀ x₀ p.1 p.2 hx₀ (interior_subset hx₀) hp0 hx₀_lt
                refine ⟨(p.1, p.2) :: K, List.mem_filter.mpr ⟨(hSplitRaw_mem p cs _).mpr
                  ⟨K, hK, Or.inl rfl⟩, @decide_eq_true _ (Classical.propDecidable _) hIntLe⟩, ?_⟩
                intro r hr; rcases List.mem_cons.mp hr with rfl | hrK
                · exact le_of_eq heq
                · exact hxK r hrK
              · obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
                have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
                let x₁ : R3 := x₀ - (r₀ / (2 * ‖p.1‖)) • p.1
                have hx₁_ball : x₁ ∈ Metric.ball x₀ r₀ := by
                  rw [Metric.mem_ball, dist_eq_norm,
                    show x₁ - x₀ = -((r₀ / (2 * ‖p.1‖)) • p.1) by dsimp [x₁]; abel,
                    norm_neg, norm_smul,
                    Real.norm_of_nonneg (div_nonneg (le_of_lt hr₀_pos) (by positivity))]
                  have h1 : (r₀ / (2 * ‖p.1‖)) * ‖p.1‖ = r₀ / 2 := by field_simp [ne_of_gt hp_pos]
                  linarith
                have hx₁_K : x₁ ∈ polyCellSet K := interior_subset (hball₀ hx₁_ball)
                have hx₁_lt : inner ℝ p.1 x₁ < p.2 := by
                  dsimp only [x₁]
                  rw [hInnerSub, real_inner_smul_right, real_inner_self_eq_norm_sq, hx₀_eq]
                  have h1 : (r₀ / (2 * ‖p.1‖)) * ‖p.1‖ ^ 2 = (r₀ / 2) * ‖p.1‖ := by
                    field_simp [ne_of_gt hp_pos]
                  linarith [mul_pos (half_pos hr₀_pos) hp_pos]
                have hIntLe := hHalfInt K x₀ x₁ p.1 p.2 hx₀ hx₁_K hp0 hx₁_lt
                refine ⟨(p.1, p.2) :: K, List.mem_filter.mpr ⟨(hSplitRaw_mem p cs _).mpr
                  ⟨K, hK, Or.inl rfl⟩, @decide_eq_true _ (Classical.propDecidable _) hIntLe⟩, ?_⟩
                intro r hr; rcases List.mem_cons.mp hr with rfl | hrK
                · exact le_of_eq heq
                · exact hxK r hrK
              · have hIntGe := hHalfInt K x₀ x₀ (-p.1) (-p.2) hx₀ (interior_subset hx₀)
                  (neg_ne_zero.mpr hp0) (by rw [inner_neg_left]; linarith)
                refine ⟨(-p.1, -p.2) :: K, List.mem_filter.mpr ⟨(hSplitRaw_mem p cs _).mpr
                  ⟨K, hK, Or.inr rfl⟩, @decide_eq_true _ (Classical.propDecidable _) hIntGe⟩, ?_⟩
                intro r hr; rcases List.mem_cons.mp hr with rfl | hrK
                · rw [inner_neg_left]; linarith
                · exact hxK r hrK
            · have hIntGe := hHalfInt K x₀ x (-p.1) (-p.2) hx₀ hxK
                (neg_ne_zero.mpr hp0) (by rw [inner_neg_left]; linarith)
              refine ⟨(-p.1, -p.2) :: K, List.mem_filter.mpr ⟨(hSplitRaw_mem p cs _).mpr
                ⟨K, hK, Or.inr rfl⟩, @decide_eq_true _ (Classical.propDecidable _) hIntGe⟩, ?_⟩
              intro r hr; rcases List.mem_cons.mp hr with rfl | hrK
              · rw [inner_neg_left]; linarith
              · exact hxK r hrK
          · rintro ⟨H, hH, hxH⟩
            rw [List.mem_filter] at hH
            obtain ⟨K, hK, rfl | rfl⟩ := (hSplitRaw_mem p cs H).mp hH.1
            · rw [hEqX]; exact ⟨K, hK, hConsSub _ _ hxH⟩
            · rw [hEqX]; exact ⟨K, hK, hConsSub _ _ hxH⟩
        · intro q hq H hH
          rw [List.mem_filter] at hH
          obtain ⟨K, hK, hHK⟩ := (hSplitRaw_mem p cs H).mp hH.1
          rcases List.mem_cons.mp hq with hqp | hq_seen
          · subst q
            rcases hHK with rfl | rfl
            · left; intro x hx; exact hx (p.1, p.2) List.mem_cons_self
            · right; intro x hx
              have h1 := hx (-p.1, -p.2) List.mem_cons_self
              rw [inner_neg_left] at h1; linarith
          · have hSK := hSeen q hq_seen K hK
            have hSub : polyCellSet H ⊆ polyCellSet K := by
              rcases hHK with rfl | rfl <;> exact hConsSub _ _
            rcases hSK with hL | hR
            · exact Or.inl (fun x hx => hL x (hSub hx))
            · exact Or.inr (fun x hx => hR x (hSub hx))
    have hFoldPlanes : ∀ (ps seen : List (R3 × ℝ)) (cs : List PolyCell3),
        (∀ K ∈ cs, (interior (polyCellSet K)).Nonempty) →
        List.Pairwise DisjInt cs →
        X = {x : R3 | ∃ K ∈ cs, x ∈ polyCellSet K} →
        (∀ q ∈ seen, ∀ K ∈ cs, SignDef q K) →
        ∃ cs_fin : List PolyCell3,
          (∀ H ∈ cs_fin, (interior (polyCellSet H)).Nonempty) ∧
          List.Pairwise DisjInt cs_fin ∧
          X = {x : R3 | ∃ H ∈ cs_fin, x ∈ polyCellSet H} ∧
          (∀ q ∈ ps ++ seen, ∀ H ∈ cs_fin, SignDef q H) := by
      intro ps
      induction ps with
      | nil =>
        intro seen cs hNe hPw hEqX hSeen
        exact ⟨cs, hNe, hPw, hEqX, by simpa using hSeen⟩
      | cons p rest ih =>
        intro seen cs hNe hPw hEqX hSeen
        obtain ⟨hNe1, hPw1, hEqX1, hSeen1⟩ := hSplitOne_step p seen cs hNe hPw hEqX hSeen
        obtain ⟨cs_fin, hNe2, hPw2, hEqX2, hSeen2⟩ := ih (p :: seen) (splitOne p cs) hNe1 hPw1 hEqX1 hSeen1
        refine ⟨cs_fin, hNe2, hPw2, hEqX2, ?_⟩
        intro q hq H hH
        refine hSeen2 q ?_ H hH
        simp only [List.mem_append, List.mem_cons] at hq ⊢
        tauto
    let planes : List (R3 × ℝ) := pieces.flatMap Prod.fst
    obtain ⟨cells_fin, hNe_fin, hPw_fin, hEqX_fin, hSign_fin⟩ :=
      hFoldPlanes planes [] [H_X]
        (by intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hIntX)
        (List.pairwise_singleton DisjInt H_X)
        (by ext x; simp [X])
        (by intro q hq; cases hq)
    refine ⟨hContF, cells_fin, ⟨hNe_fin, ?_, hEqX_fin⟩, ?_⟩
    · intro i j hij
      have hpw_idx := List.pairwise_iff_getElem.mp hPw_fin
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hpw_idx i.val j.val i.isLt j.isLt hlt
      · exact (hpw_idx j.val i.val j.isLt i.isLt hgt).symm
    · intro H hH
      obtain ⟨x_star, hx_star⟩ := hNe_fin H hH
      have hx_in_H : x_star ∈ polyCellSet H := interior_subset hx_star
      have hH_sub_X : polyCellSet H ⊆ X := by
        intro y hy; rw [hEqX_fin]; exact ⟨H, hH, hy⟩
      obtain ⟨pc, hpc, hx_pc⟩ := hCover x_star (hH_sub_X hx_in_H)
      have hSub_pc : polyCellSet H ⊆ X ∩ polyCellSet pc.1 := by
        intro y hy
        refine ⟨hH_sub_X hy, ?_⟩
        intro q hq
        have hq_planes : q ∈ planes ++ [] := by
          rw [List.append_nil]
          exact List.mem_flatMap.mpr ⟨pc, hpc, hq⟩
        rcases hSign_fin q hq_planes H hH with hLe | hGe
        · exact hLe y hy
        · have hx_q : inner ℝ q.1 x_star ≤ q.2 := hx_pc q hq
          by_cases hq0 : q.1 = 0
          · rw [hq0, inner_zero_left] at hx_q ⊢; exact hx_q
          · exfalso
            obtain ⟨δ₀, hδ₀_pos, hball_H⟩ := Metric.isOpen_iff.mp isOpen_interior x_star hx_star
            have hq_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
            let z : R3 := x_star - (δ₀ / (2 * ‖q.1‖)) • q.1
            have hz_ball : z ∈ Metric.ball x_star δ₀ := by
              rw [Metric.mem_ball, dist_eq_norm,
                show z - x_star = -((δ₀ / (2 * ‖q.1‖)) • q.1) by dsimp [z]; abel,
                norm_neg, norm_smul,
                Real.norm_of_nonneg (div_nonneg (le_of_lt hδ₀_pos) (by positivity))]
              have h1 : (δ₀ / (2 * ‖q.1‖)) * ‖q.1‖ = δ₀ / 2 := by field_simp [ne_of_gt hq_pos]
              linarith
            have hz_ge : q.2 ≤ inner ℝ q.1 z := hGe z (interior_subset (hball_H hz_ball))
            have hz_lt : inner ℝ q.1 z < q.2 := by
              dsimp only [z]
              rw [hInnerSub, real_inner_smul_right, real_inner_self_eq_norm_sq]
              have h1 : (δ₀ / (2 * ‖q.1‖)) * ‖q.1‖ ^ 2 = (δ₀ / 2) * ‖q.1‖ := by
                field_simp [ne_of_gt hq_pos]
              linarith [mul_pos (half_pos hδ₀_pos) hq_pos]
            linarith
      exact ⟨pc.2, (hAgree pc hpc).mono hSub_pc⟩

  
  have hPrismPA : ∀ (j : Fin m) (f' : Fin (S_fam' j).n × Fin (S_fam' j).n × Fin (S_fam' j).n),
      f' ∈ (S_fam' j).tris →
      IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
        (fun x => bic_fam' j (pecsStdTriEmbed (S_fam' j).n f' x, x 2)) := by
    intro j f' hf'
    obtain ⟨f, hf, hTriRef⟩ := (hSurf' j).2.2.2.2.2.2.1 f' hf'
    have hPA_f : IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
        (fun y => bic_fam j (pecsStdTriEmbed (S_fam j).n f y, y 2)) :=
      (hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.2.2.2.1 f hf
    let H_prism : PolyCell3 :=
      [(BraidClosure.mkR3 (-1) 0 0, 0),
       (BraidClosure.mkR3 0 (-1) 0, 0),
       (BraidClosure.mkR3 1 1 0, 1),
       (BraidClosure.mkR3 0 0 (-1), 2),
       (BraidClosure.mkR3 0 0 1, 2)]
    have hPrismEq : pecsStdTriPrism3 (-2) 2 = polyCellSet H_prism := by
      ext x
      simp only [pecsStdTriPrism3, polyCellSet, H_prism, Set.mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hInnerMkR3]
      constructor
      · rintro ⟨h0, h1, h01, h2a, h2b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h01, h2a, h2b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPrismInt : (interior (polyCellSet H_prism)).Nonempty := by
      rw [← hPrismEq]
      let c₀ : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) 0
      refine ⟨c₀, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hd0 : |y 0 - 1 / 4| < 1 / 8 := by
        have h := lt_of_le_of_lt (hCoordLeNorm (y - c₀) 0) hy
        simpa [c₀, hSubR3, hMk0] using h
      have hd1 : |y 1 - 1 / 4| < 1 / 8 := by
        have h := lt_of_le_of_lt (hCoordLeNorm (y - c₀) 1) hy
        simpa [c₀, hSubR3, hMk1] using h
      have hd2 : |y 2| < 1 / 8 := by
        have h := lt_of_le_of_lt (hCoordLeNorm (y - c₀) 2) hy
        simpa [c₀, hSubR3, hMk2] using h
      rcases abs_lt.mp hd0 with ⟨_, _⟩
      rcases abs_lt.mp hd1 with ⟨_, _⟩
      rcases abs_lt.mp hd2 with ⟨_, _⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

    
    have hf_card : (pbtcTriFinset f).card = 3 :=
      (hSep_N.2.2.2.2.2.2.2.2.2.1 j).1.2.2.1 f hf
    obtain ⟨hf_01, hf_02, hf_12⟩ := hCard3Dist hf_card
    have hTriReconstruct : ∀ u ∈ zhSimplexCarrier (S_fam j).n (pbtcTriFinset f),
        pecsStdTriEmbed (S_fam j).n f (BraidClosure.mkR3 (u f.2.1) (u f.2.2) 0) = u := by
      intro u hu
      have hsum3 : u f.1 + u f.2.1 + u f.2.2 = 1 := by
        have hsub_sum : ∑ i ∈ pbtcTriFinset f, u i = ∑ i : Fin (S_fam j).n, u i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu.2.2 i hi)
        rw [hu.2.1] at hsub_sum
        dsimp only [pbtcTriFinset] at hsub_sum
        rw [Finset.sum_insert (by simp [hf_01, hf_02]),
            Finset.sum_insert (by simp [hf_12]), Finset.sum_singleton] at hsub_sum
        linarith
      ext i
      dsimp only [pecsStdTriEmbed]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMk0, hMk1, hSingleAt]
      by_cases hi0 : i = f.1
      · subst hi0
        simp only [↓reduceIte, hf_01, hf_02]
        linarith
      · by_cases hi1 : i = f.2.1
        · subst hi1
          simp only [hi0, ↓reduceIte, hf_12]
          ring
        · by_cases hi2 : i = f.2.2
          · subst hi2
            simp only [hi0, hi1, ↓reduceIte]
            ring
          · have hnot : i ∉ pbtcTriFinset f := by simp [pbtcTriFinset, hi0, hi1, hi2]
            simp [hu.2.2 i hnot, hi0, hi1, hi2]
    let g₀ : Fin (S_fam j).n → ℝ := π_S j (Pi.single f'.1 1)
    let g₁ : Fin (S_fam j).n → ℝ := π_S j (Pi.single f'.2.1 1)
    let g₂ : Fin (S_fam j).n → ℝ := π_S j (Pi.single f'.2.2 1)
    let L_E : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3
        (v 0 * (g₁ f.2.1 - g₀ f.2.1) + v 1 * (g₂ f.2.1 - g₀ f.2.1))
        (v 0 * (g₁ f.2.2 - g₀ f.2.2) + v 1 * (g₂ f.2.2 - g₀ f.2.2))
        (v 2)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    }
    let c_E : R3 := BraidClosure.mkR3 (g₀ f.2.1) (g₀ f.2.2) 0
    let E_f' : R3 →ᵃ[ℝ] R3 := {
      toFun := fun x => L_E x + c_E
      linear := L_E
      map_vadd' := fun p v => by
        change L_E (v + p) + c_E = L_E v + (L_E p + c_E)
        rw [map_add]; abel
    }
    have hEf'_eval : ∀ x : R3, E_f' x = L_E x + c_E := fun _ => rfl
    have hEmbed_f' : ∀ x ∈ pecsStdTriPrism3 (-2) 2,
        pecsStdTriEmbed (S_fam' j).n f' x ∈ zhSimplexCarrier (S_fam' j).n (pbtcTriFinset f') := by
      intro x ⟨hx0, hx1, hx01, _, _⟩
      have h10 : 0 ≤ 1 - x 0 - x 1 := by linarith
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [pecsStdTriEmbed]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleAt]
        have hle0 : (0 : ℝ) ≤ if i = f'.1 then 1 else 0 := by split_ifs <;> norm_num
        have hle1 : (0 : ℝ) ≤ if i = f'.2.1 then 1 else 0 := by split_ifs <;> norm_num
        have hle2 : (0 : ℝ) ≤ if i = f'.2.2 then 1 else 0 := by split_ifs <;> norm_num
        nlinarith
      · dsimp only [pecsStdTriEmbed]
        simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, hSumSingle]
        ring
      · simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        dsimp only [pecsStdTriEmbed]
        simp [hi.1, hi.2.1, hi.2.2]
    have hEf'_prop : ∀ x ∈ pecsStdTriPrism3 (-2) 2,
        E_f' x ∈ pecsStdTriPrism3 (-2) 2 ∧
        pecsStdTriEmbed (S_fam j).n f (E_f' x) = π_S j (pecsStdTriEmbed (S_fam' j).n f' x) := by
      intro x hx
      let u_x := π_S j (pecsStdTriEmbed (S_fam' j).n f' x)
      have hu_x_mem : u_x ∈ zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) :=
        hTriRef ⟨pecsStdTriEmbed (S_fam' j).n f' x, hEmbed_f' x hx, rfl⟩
      have hu_x_expand : u_x = (1 - x 0 - x 1) • g₀ + x 0 • g₁ + x 1 • g₂ := by
        dsimp only [u_x, pecsStdTriEmbed, g₀, g₁, g₂]
        simp only [map_add, map_smul]
      have hEx_0 : (E_f' x) 0 = u_x f.2.1 := by
        rw [hEf'_eval, hAddR3, hu_x_expand]
        dsimp only [L_E, c_E, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hMk0, hMk0]; ring
      have hEx_1 : (E_f' x) 1 = u_x f.2.2 := by
        rw [hEf'_eval, hAddR3, hu_x_expand]
        dsimp only [L_E, c_E, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hMk1, hMk1]; ring
      have hEx_2 : (E_f' x) 2 = x 2 := by
        rw [hEf'_eval, hAddR3]
        dsimp only [L_E, c_E, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hMk2, hMk2]; ring
      have hsum3 : u_x f.1 + u_x f.2.1 + u_x f.2.2 = 1 := by
        have hsub_sum : ∑ i ∈ pbtcTriFinset f, u_x i = ∑ i : Fin (S_fam j).n, u_x i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu_x_mem.2.2 i hi)
        rw [hu_x_mem.2.1] at hsub_sum
        dsimp only [pbtcTriFinset] at hsub_sum
        rw [Finset.sum_insert (by simp [hf_01, hf_02]),
            Finset.sum_insert (by simp [hf_12]), Finset.sum_singleton] at hsub_sum
        linarith
      refine ⟨?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hEx_0]; exact hu_x_mem.1 f.2.1
        · rw [hEx_1]; exact hu_x_mem.1 f.2.2
        · rw [hEx_0, hEx_1]; linarith [hu_x_mem.1 f.1]
        · rw [hEx_2]; exact hx.2.2.2.1
        · rw [hEx_2]; exact hx.2.2.2.2
      · calc pecsStdTriEmbed (S_fam j).n f (E_f' x)
            = pecsStdTriEmbed (S_fam j).n f (BraidClosure.mkR3 (u_x f.2.1) (u_x f.2.2) 0) := by
              dsimp only [pecsStdTriEmbed]
              rw [hEx_0, hEx_1, hMk0, hMk1]
          _ = u_x := hTriReconstruct u_x hu_x_mem

    
    have hTetCut : ∀ t' ∈ N'.tets,
        ∃ (B_t' : (Fin N.n → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ))
          (F_t' : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ)),
          (∀ z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t'),
            ∀ fc ∈ F_t', fc.1 z ≤ fc.2) ∧
          (∀ z : Fin N.n → ℝ,
            (∀ fc ∈ F_t', fc.1 z ≤ fc.2) → σ' z = B_t' z) := by
      intro t' ht'
      have ht'_card : (zhTetFinset t').card = 4 := hAff_N'.1.2.2.1 t' ht'
      obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hCard4Dist ht'_card
      let uOf : Fin 4 → Fin N'.n := ![t'.1, t'.2.1, t'.2.2.1, t'.2.2.2]
      have huOf_inj : Function.Injective uOf := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          simp [uOf, hd01, hd02, hd03, hd12, hd13, hd23,
            hd01.symm, hd02.symm, hd03.symm, hd12.symm, hd13.symm, hd23.symm] at hab ⊢
      have huOf_mem : ∀ k : Fin 4, uOf k ∈ zhTetFinset t' := by
        intro k; fin_cases k <;> simp [uOf, zhTetFinset]
      have hPushEval : ∀ (lam : Fin 4 → ℝ) (k : Fin 4),
          pbtcPushLinear uOf lam (uOf k) = lam k := by
        intro lam k
        dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro r _ hrk
          have hne : uOf k ≠ uOf r := fun h => hrk (huOf_inj h.symm)
          simp [hne]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hPushSimp : ∀ lam : Fin 4 → ℝ,
          (∀ k, 0 ≤ lam k) → ∑ k : Fin 4, lam k = 1 →
          pbtcPushLinear uOf lam ∈ zhSimplexCarrier N'.n (zhTetFinset t') := by
        intro lam hnn hsum
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_apply]
          refine Finset.sum_nonneg (fun k _ => ?_)
          simp only [Pi.smul_apply, smul_eq_mul]
          refine mul_nonneg (hnn k) ?_
          rw [hSingleAt]; split_ifs <;> norm_num
        · rw [hPushLinear_sum, hsum]
        · dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          have hne : i ≠ uOf k := fun h => hi (h ▸ huOf_mem k)
          simp [hne]
      have hSimpToLam : ∀ w' ∈ zhSimplexCarrier N'.n (zhTetFinset t'),
          ∃ lam : Fin 4 → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k : Fin 4, lam k = 1 ∧
            pbtcPushLinear uOf lam = w' := by
        intro w' hw'
        refine ⟨fun k => w' (uOf k), fun k => hw'.1 (uOf k), ?_, ?_⟩
        · have hsub_sum : ∑ v ∈ zhTetFinset t', w' v = ∑ v : Fin N'.n, w' v :=
            Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw'.2.2 v hv)
          rw [hw'.2.1] at hsub_sum
          dsimp only [zhTetFinset] at hsub_sum
          rw [Finset.sum_insert (by simp [hd01, hd02, hd03]),
              Finset.sum_insert (by simp [hd12, hd13]),
              Finset.sum_insert (by simp [hd23]), Finset.sum_singleton] at hsub_sum
          have hu0 : uOf 0 = t'.1 := rfl
          have hu1 : uOf 1 = t'.2.1 := rfl
          have hu2 : uOf 2 = t'.2.2.1 := rfl
          have hu3 : uOf 3 = t'.2.2.2 := rfl
          rw [Fin.sum_univ_four, hu0, hu1, hu2, hu3]
          linarith
        · ext i
          by_cases hi : i ∈ zhTetFinset t'
          · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · exact hPushEval _ 0
            · exact hPushEval _ 1
            · exact hPushEval _ 2
            · exact hPushEval _ 3
          · rw [hw'.2.2 i hi]
            dsimp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_apply]
            exact Finset.sum_eq_zero (fun k _ => by
              have hne : i ≠ uOf k := fun h => hi (h ▸ huOf_mem k)
              simp [hne])
      let M_t' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) := π'.comp (pbtcPushLinear uOf)
      have hM_col_sum : ∀ k : Fin 4, ∑ i : Fin N.n, π' (Pi.single (uOf k) 1) i = 1 := by
        intro k
        have hc : π' (Pi.single (uOf k) 1) ∈ N.carrier :=
          hMaps_π' ⟨t', ht', hSingleMem (huOf_mem k)⟩
        rcases hc with ⟨t, _, ht_s⟩
        exact ht_s.2.1
      have hM_sum : ∀ lam : Fin 4 → ℝ, ∑ i : Fin N.n, M_t' lam i = ∑ k : Fin 4, lam k := by
        intro lam
        have hexp : M_t' lam = ∑ k : Fin 4, lam k • π' (Pi.single (uOf k) 1) := by
          dsimp only [M_t', LinearMap.comp_apply, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_sum]
          exact Finset.sum_congr rfl (fun k _ => map_smul π' (lam k) _)
        rw [hexp]
        calc ∑ i : Fin N.n, (∑ k : Fin 4, lam k • π' (Pi.single (uOf k) 1)) i
            = ∑ i : Fin N.n, ∑ k : Fin 4, lam k * π' (Pi.single (uOf k) 1) i :=
              Finset.sum_congr rfl (fun i _ => by simp [Finset.sum_apply])
          _ = ∑ k : Fin 4, ∑ i : Fin N.n, lam k * π' (Pi.single (uOf k) 1) i := Finset.sum_comm
          _ = ∑ k : Fin 4, lam k * (∑ i : Fin N.n, π' (Pi.single (uOf k) 1) i) :=
              Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ k : Fin 4, lam k := by simp [hM_col_sum]
      have hInj_Mt' : Function.Injective M_t' := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro lam hker
        rw [LinearMap.mem_ker] at hker
        have hsum0 : ∑ k : Fin 4, lam k = 0 := by
          rw [← hM_sum lam, hker]; simp
        let S_abs : ℝ := ∑ k : Fin 4, |lam k|
        have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        let η : ℝ := (8 * (1 + S_abs))⁻¹
        have hη_pos : 0 < η := inv_pos.mpr (by linarith)
        let μ₀ : Fin 4 → ℝ := fun _ => 1 / 4
        let μ₁ : Fin 4 → ℝ := μ₀ + η • lam
        have hμ₀_mem : pbtcPushLinear uOf μ₀ ∈ N'.carrier :=
          ⟨t', ht', hPushSimp μ₀ (fun _ => by norm_num) (by simp [μ₀])⟩
        have hμ₁_nn : ∀ k : Fin 4, 0 ≤ μ₁ k := by
          intro k
          have hk_le : |lam k| ≤ S_abs :=
            Finset.single_le_sum (fun j _ => abs_nonneg (lam j)) (Finset.mem_univ k)
          have h1 : η * |lam k| ≤ 1 / 8 := by
            dsimp only [η]
            rw [inv_mul_le_iff₀ (by linarith)]
            linarith
          have h2 : -(η * |lam k|) ≤ η * lam k := by
            nlinarith [neg_abs_le (lam k), le_of_lt hη_pos]
          dsimp only [μ₁, μ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        have hμ₁_sum : ∑ k : Fin 4, μ₁ k = 1 := by
          dsimp only [μ₁]
          simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, hsum0, mul_zero, add_zero]
          simp [μ₀]
        have hμ₁_mem : pbtcPushLinear uOf μ₁ ∈ N'.carrier :=
          ⟨t', ht', hPushSimp μ₁ hμ₁_nn hμ₁_sum⟩
        have hπ_eq : π' (pbtcPushLinear uOf μ₁) = π' (pbtcPushLinear uOf μ₀) := by
          change M_t' (μ₀ + η • lam) = M_t' μ₀
          rw [map_add, map_smul, hker, smul_zero, add_zero]
        have hw_eq := hInj_π' hμ₁_mem hμ₀_mem hπ_eq
        ext k
        have hev := congrFun hw_eq (uOf k)
        rw [hPushEval μ₁ k, hPushEval μ₀ k] at hev
        dsimp only [μ₁, μ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hev
        have hmul0 : η * lam k = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hη_pos)
      obtain ⟨L_t', hLt'⟩ :=
        LinearMap.exists_leftInverse_of_injective M_t' (LinearMap.ker_eq_bot.mpr hInj_Mt')
      let B_t' : (Fin N.n → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ) := (pbtcPushLinear uOf).comp L_t'
      let sumProj4 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ k : Fin 4, LinearMap.proj k
      let F_nonneg : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
        (List.finRange 4).map (fun k => (-((LinearMap.proj k).comp L_t'), 0))
      let F_sum : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
        [(sumProj4.comp L_t', 1), (-(sumProj4.comp L_t'), -1)]
      let F_range : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
        (List.finRange N.n).flatMap (fun i =>
          [((LinearMap.proj i).comp (LinearMap.id - M_t'.comp L_t'), 0),
           ((LinearMap.proj i).comp (M_t'.comp L_t' - LinearMap.id), 0)])
      let F_t' := F_nonneg ++ F_sum ++ F_range
      refine ⟨B_t', F_t', ?_, ?_⟩
      · rintro z ⟨w', hw', rfl⟩ fc hfc
        obtain ⟨lam, hlam_nn, hlam_sum, rfl⟩ := hSimpToLam w' hw'
        have hLz : L_t' (π' (pbtcPushLinear uOf lam)) = lam := by
          change (L_t'.comp M_t') lam = lam
          rw [hLt']; rfl
        simp only [F_t', F_nonneg, F_sum, F_range, List.mem_append, List.mem_map,
          List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap] at hfc
        rcases hfc with (⟨k, rfl⟩ | (rfl | rfl)) | ⟨i, rfl | rfl⟩
        · simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply, hLz]
          linarith [hlam_nn k]
        · simp only [LinearMap.comp_apply, hLz, sumProj4, LinearMap.sum_apply,
            LinearMap.proj_apply]
          exact le_of_eq hlam_sum
        · simp only [LinearMap.neg_apply, LinearMap.comp_apply, hLz, sumProj4,
            LinearMap.sum_apply, LinearMap.proj_apply]
          linarith
        · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.proj_apply, Pi.sub_apply, hLz]
          change π' (pbtcPushLinear uOf lam) i - M_t' lam i ≤ 0
          dsimp [M_t']; linarith
        · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.proj_apply, Pi.sub_apply, hLz]
          change M_t' lam i - π' (pbtcPushLinear uOf lam) i ≤ 0
          dsimp [M_t']; linarith
      · intro z hz_all
        have hnn : ∀ k : Fin 4, 0 ≤ L_t' z k := by
          intro k
          have h1 := hz_all (-((LinearMap.proj k).comp L_t'), 0) (by simp [F_t', F_nonneg])
          simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply] at h1
          linarith
        have hsum1 : ∑ k : Fin 4, L_t' z k = 1 := by
          have hle1 := hz_all (sumProj4.comp L_t', 1) (by simp [F_t', F_sum])
          have hge1 := hz_all (-(sumProj4.comp L_t'), -1) (by simp [F_t', F_sum])
          simp only [LinearMap.neg_apply, LinearMap.comp_apply, sumProj4, LinearMap.sum_apply,
            LinearMap.proj_apply] at hle1 hge1
          linarith
        have hMz : M_t' (L_t' z) = z := by
          ext i
          have h1 := hz_all ((LinearMap.proj i).comp (LinearMap.id - M_t'.comp L_t'), 0) (by
            simp only [F_t', F_range, List.mem_append, List.mem_flatMap, List.mem_finRange,
              List.mem_cons, true_and]
            exact Or.inr ⟨i, Or.inl rfl⟩)
          have h2 := hz_all ((LinearMap.proj i).comp (M_t'.comp L_t' - LinearMap.id), 0) (by
            simp only [F_t', F_range, List.mem_append, List.mem_flatMap, List.mem_finRange,
              List.mem_cons, true_and]
            exact Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.proj_apply, Pi.sub_apply] at h1 h2
          linarith
        have hBz_carr : B_t' z ∈ N'.carrier :=
          ⟨t', ht', hPushSimp (L_t' z) hnn hsum1⟩
        have hπBz : π' (B_t' z) = z := hMz
        calc σ' z = σ' (π' (B_t' z)) := by rw [hπBz]
          _ = B_t' z := hLeft_σ' (B_t' z) hBz_carr

    
    let pullAffIneq : (R3 →ᵃ[ℝ] ℝ) → ℝ → R3 × ℝ := fun α c =>
      (BraidClosure.mkR3 (α.linear (BraidClosure.mkR3 1 0 0))
                         (α.linear (BraidClosure.mkR3 0 1 0))
                         (α.linear (BraidClosure.mkR3 0 0 1)),
       c - α 0)
    have hPullIneq_iff : ∀ (α : R3 →ᵃ[ℝ] ℝ) (c : ℝ) (x : R3),
        inner ℝ (pullAffIneq α c).1 x ≤ (pullAffIneq α c).2 ↔ α x ≤ c := by
      intro α c x
      have hx_basis : x = x 0 • BraidClosure.mkR3 1 0 0 +
          x 1 • BraidClosure.mkR3 0 1 0 + x 2 • BraidClosure.mkR3 0 0 1 := by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      have hα_eval : α x = inner ℝ (pullAffIneq α c).1 x + α 0 := by
        have h1 : α x = α (x +ᵥ (0 : R3)) := by simp [vadd_eq_add]
        rw [h1, AffineMap.map_vadd, vadd_eq_add]
        conv_lhs => rw [hx_basis]
        simp only [map_add, map_smul, smul_eq_mul, pullAffIneq, hInnerMkR3]
        ring
      dsimp only [pullAffIneq]
      rw [hα_eval]
      constructor <;> intro h <;> linarith

    
    let G_f : R3 → (Fin N.n → ℝ) := fun y => bic_fam j (pecsStdTriEmbed (S_fam j).n f y, y 2)
    let F_tgt : R3 → (Fin N'.n → ℝ) := fun x => bic_fam' j (pecsStdTriEmbed (S_fam' j).n f' x, x 2)
    have hFtgt_cont : ContinuousOn F_tgt (polyCellSet H_prism) := by
      rw [← hPrismEq]
      have hContEmbed : Continuous (fun x : R3 => (pecsStdTriEmbed (S_fam' j).n f' x, x 2)) := by
        have hc0 : Continuous (fun x : R3 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
        have hc1 : Continuous (fun x : R3 => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
        have hc2 : Continuous (fun x : R3 => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
        refine Continuous.prodMk ?_ hc2
        change Continuous (fun x : R3 =>
          ((1 - x 0 - x 1) • Pi.single f'.1 (1 : ℝ) + x 0 • Pi.single f'.2.1 (1 : ℝ)) +
            x 1 • Pi.single f'.2.2 (1 : ℝ))
        exact ((((continuous_const.sub hc0).sub hc1).smul continuous_const).add
          (hc0.smul continuous_const)).add (hc1.smul continuous_const)
      exact (hBic'_cont j).comp hContEmbed.continuousOn
        (fun x hx => ⟨⟨f', hf', hEmbed_f' x hx⟩, hx.2.2.2.1, hx.2.2.2.2⟩)
    obtain ⟨_, cells_f, hPart_f, hAff_f⟩ := hPA_f
    let getAH : (H : PolyCell3) → H ∈ cells_f → (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) :=
      fun H hH => Classical.choose (hAff_f H hH)
    have hGetAH : ∀ (H : PolyCell3) (hH : H ∈ cells_f),
        Set.EqOn G_f (getAH H hH) (polyCellSet H) :=
      fun H hH => Classical.choose_spec (hAff_f H hH)
    let getBF : (t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n) → t' ∈ N'.tets →
        ((Fin N.n → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ)) × List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
      fun t' ht' =>
        (Classical.choose (hTetCut t' ht'),
         Classical.choose (Classical.choose_spec (hTetCut t' ht')))
    have hGetBF_spec : ∀ (t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n) (ht' : t' ∈ N'.tets),
        (∀ z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t'),
          ∀ fc ∈ (getBF t' ht').2, fc.1 z ≤ fc.2) ∧
        (∀ z : Fin N.n → ℝ,
          (∀ fc ∈ (getBF t' ht').2, fc.1 z ≤ fc.2) → σ' z = (getBF t' ht').1 z) :=
      fun t' ht' => Classical.choose_spec (Classical.choose_spec (hTetCut t' ht'))
    let mkPiece : (H : PolyCell3) → H ∈ cells_f →
        (t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n) → t' ∈ N'.tets →
        PolyCell3 × (R3 →ᵃ[ℝ] (Fin N'.n → ℝ)) :=
      fun H hH t' ht' =>
        let A_H := getAH H hH
        let bf := getBF t' ht'
        let P_H : PolyCell3 := H.map (fun p =>
          pullAffIneq (((innerSL ℝ p.1).toLinearMap).toAffineMap.comp E_f') p.2)
        let P_t' : PolyCell3 := bf.2.map (fun fc =>
          pullAffIneq (fc.1.toAffineMap.comp (A_H.comp E_f')) fc.2)
        (P_H ++ P_t', bf.1.toAffineMap.comp (A_H.comp E_f'))
    let pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N'.n → ℝ))) :=
      cells_f.attach.flatMap (fun ⟨H, hH⟩ =>
        N'.tets.attach.map (fun ⟨t', ht'⟩ => mkPiece H hH t' ht'))
    have hPA_out : IsZHChartPAOn (polyCellSet H_prism) F_tgt := by
      refine hPolyCoverPA H_prism N'.n F_tgt pieces hPrismInt hFtgt_cont ?_ ?_
      · intro x hx
        have hx_prism : x ∈ pecsStdTriPrism3 (-2) 2 := hPrismEq.symm ▸ hx
        obtain ⟨hEx_prism, hEx_emb⟩ := hEf'_prop x hx_prism
        have hEx_union : E_f' x ∈ {y : R3 | ∃ H ∈ cells_f, y ∈ polyCellSet H} := by
          rw [← hPart_f.2.2]; exact hEx_prism
        rcases hEx_union with ⟨H, hH, hEx_H⟩
        have hGF_eq : G_f (E_f' x) = getAH H hH (E_f' x) := hGetAH H hH hEx_H
        have hGF_carr : G_f (E_f' x) ∈ N.carrier := by
          dsimp only [G_f]
          have hEmb_f : pecsStdTriEmbed (S_fam j).n f (E_f' x) ∈ (S_fam j).carrier := by
            rw [hEx_emb]
            exact hMaps_πS j ⟨f', hf', hEmbed_f' x hx_prism⟩
          have hEx2 : (E_f' x) 2 ∈ Set.Icc (-2 : ℝ) 2 := ⟨hEx_prism.2.2.2.1, hEx_prism.2.2.2.2⟩
          exact ((hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1 ⟨hEmb_f, hEx2⟩).1
        rw [← hImg_π'] at hGF_carr
        rcases hGF_carr with ⟨w', ⟨t', ht', hw'_t'⟩, hπw'⟩
        refine ⟨mkPiece H hH t' ht', ?_, ?_⟩
        · simp only [pieces, List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨H, hH, t', ht', rfl⟩
        · intro r hr
          simp only [mkPiece, List.mem_append, List.mem_map] at hr
          rcases hr with ⟨p, hp, rfl⟩ | ⟨fc, hfc, rfl⟩
          · rw [hPullIneq_iff]
            exact hEx_H p hp
          · rw [hPullIneq_iff]
            simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap]
            rw [← hGF_eq, ← hπw']
            exact (hGetBF_spec t' ht').1 (π' w') ⟨w', hw'_t', rfl⟩ fc hfc
      · intro pc hpc x ⟨hx_X, hx_pc⟩
        simp only [pieces, List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hpc
        rcases hpc with ⟨H, hH, t', ht', rfl⟩
        have hx_prism : x ∈ pecsStdTriPrism3 (-2) 2 := hPrismEq.symm ▸ hx_X
        obtain ⟨_, hEx_emb⟩ := hEf'_prop x hx_prism
        have hEx_H : E_f' x ∈ polyCellSet H := by
          intro p hp
          have hmem : pullAffIneq (((innerSL ℝ p.1).toLinearMap).toAffineMap.comp E_f') p.2 ∈
              (mkPiece H hH t' ht').1 := by
            simp only [mkPiece, List.mem_append, List.mem_map]
            exact Or.inl ⟨p, hp, rfl⟩
          have h1 := hx_pc _ hmem
          rwa [hPullIneq_iff] at h1
        have hFc_all : ∀ fc ∈ (getBF t' ht').2, fc.1 (getAH H hH (E_f' x)) ≤ fc.2 := by
          intro fc hfc
          have hmem : pullAffIneq (fc.1.toAffineMap.comp ((getAH H hH).comp E_f')) fc.2 ∈
              (mkPiece H hH t' ht').1 := by
            simp only [mkPiece, List.mem_append, List.mem_map]
            exact Or.inr ⟨fc, hfc, rfl⟩
          have h1 := hx_pc _ hmem
          rw [hPullIneq_iff] at h1
          exact h1
        have hEx2_eq : (E_f' x) 2 = x 2 := by
          rw [hEf'_eval, hAddR3]
          dsimp only [L_E, c_E, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hMk2, hMk2]; ring
        have hFtgt_eq : F_tgt x = σ' (G_f (E_f' x)) := by
          dsimp only [F_tgt, bic_fam', G_f]
          rw [hEx_emb, hEx2_eq]
        rw [hFtgt_eq, hGetAH H hH hEx_H, (hGetBF_spec t' ht').2 _ hFc_all]
        rfl
    rwa [← hPrismEq] at hPA_out

  
  have hSliceLift : ∀ (j : Fin m) (s₀ : ℝ), s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) →
      (∀ t' ∈ N'.tets,
        Disjoint {w' ∈ zhSimplexCarrier N'.n (zhTetFinset t') | ∀ v' ∈ zhTetFinset t', 0 < w' v'}
          (bic_fam' j '' ((S_fam' j).carrier ×ˢ {s₀}))) ∧
      (∀ v' : Fin N'.n, Pi.single v' (1 : ℝ) ∈ bic_fam' j '' ((S_fam' j).carrier ×ˢ {s₀}) →
        N'.closedStar v' ⊆ bic_fam' j '' ((S_fam' j).carrier ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
        ∃ slicePos' : Fin N'.n → R3,
          let sliceMap' : (Fin N'.n → ℝ) → R3 := fun w' => ∑ i' : Fin N'.n, w' i' • slicePos' i'
          slicePos' v' = 0 ∧
          Set.InjOn sliceMap' (N'.closedStar v') ∧
          (∀ w' ∈ N'.closedStar v',
            (sliceMap' w') 2 = 0 ↔ w' ∈ bic_fam' j '' ((S_fam' j).carrier ×ˢ {s₀})) ∧
          (∀ w' ∈ N'.closedStar v',
            0 ≤ (sliceMap' w') 2 ↔ w' ∈ bic_fam' j '' ((S_fam' j).carrier ×ˢ Set.Icc s₀ (s₀ + 1))) ∧
          (∃ ε' > 0, Metric.ball (0 : R3) ε' ⊆ sliceMap' '' N'.closedStar v')) := by
    intro j s₀ hs₀
    let Sig0 : Set (Fin N.n → ℝ) := bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})
    let Sig_band : Set (Fin N.n → ℝ) := bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))
    let Sig_up : Set (Fin N.n → ℝ) := bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc s₀ (s₀ + 1))
    have hs₀_sub : ({s₀} : Set ℝ) ⊆ Set.Icc (-2 : ℝ) 2 := by
      rcases hs₀ with rfl | rfl | rfl <;> intro s hs <;> rw [Set.mem_singleton_iff.mp hs] <;> norm_num
    have hband_sub : Set.Icc (s₀ - 1) (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 := by
      rcases hs₀ with rfl | rfl | rfl <;> intro s hs <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hup_sub : Set.Icc s₀ (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 := by
      rcases hs₀ with rfl | rfl | rfl <;> intro s hs <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hPull_0 := hBandPull j {s₀} hs₀_sub
    have hPull_band := hBandPull j (Set.Icc (s₀ - 1) (s₀ + 1)) hband_sub
    have hPull_up := hBandPull j (Set.Icc s₀ (s₀ + 1)) hup_sub
    have hSlice_N := (hSep_N.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀

    refine ⟨?_, ?_⟩
    · 
      intro t' ht'
      rw [Set.disjoint_left]
      intro w' ⟨hw'_simp, hw'_pos⟩ hw'_sl
      rw [hPull_0] at hw'_sl
      obtain ⟨t, ht, hSub_t, hDet_pos⟩ := hRef_π' t' ht'
      have hπw'_t : π' w' ∈ zhSimplexCarrier N.n (zhTetFinset t) := hSub_t ⟨w', hw'_simp, rfl⟩
      by_cases hAllPos : ∀ v ∈ zhTetFinset t, 0 < (π' w') v
      · exact Set.disjoint_left.mp (hSlice_N.1 t ht) ⟨hπw'_t, hAllPos⟩ hw'_sl.1
      · simp only [not_forall, not_lt] at hAllPos
        rcases hAllPos with ⟨v_miss, hv_miss, hv_le⟩
        have hv_eq0 : (π' w') v_miss = 0 := le_antisymm hv_le (hπw'_t.1 v_miss)
        obtain ⟨hd'01, hd'02, hd'03, hd'12, hd'13, hd'23⟩ := hCard4Dist (hAff_N'.1.2.2.1 t' ht')
        have hw'_decomp : w' =
            w' t'.1 • Pi.single t'.1 1 + w' t'.2.1 • Pi.single t'.2.1 1 +
            w' t'.2.2.1 • Pi.single t'.2.2.1 1 + w' t'.2.2.2 • Pi.single t'.2.2.2 1 := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSingleAt]
          by_cases hi : i ∈ zhTetFinset t'
          · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simp [hd'01, hd'02, hd'03]
            · simp [hd'01.symm, hd'12, hd'13]
            · simp [hd'02.symm, hd'12.symm, hd'23]
            · simp [hd'03.symm, hd'13.symm, hd'23.symm]
          · rw [hw'_simp.2.2 i hi]
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
        let z₀ := π' (Pi.single t'.1 1)
        let z₁ := π' (Pi.single t'.2.1 1)
        let z₂ := π' (Pi.single t'.2.2.1 1)
        let z₃ := π' (Pi.single t'.2.2.2 1)
        have hz0_t : z₀ ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
          hSub_t ⟨_, hSingleMem (by simp [zhTetFinset]), rfl⟩
        have hz1_t : z₁ ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
          hSub_t ⟨_, hSingleMem (by simp [zhTetFinset]), rfl⟩
        have hz2_t : z₂ ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
          hSub_t ⟨_, hSingleMem (by simp [zhTetFinset]), rfl⟩
        have hz3_t : z₃ ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
          hSub_t ⟨_, hSingleMem (by simp [zhTetFinset]), rfl⟩
        have hlin_miss : w' t'.1 * z₀ v_miss + w' t'.2.1 * z₁ v_miss +
            w' t'.2.2.1 * z₂ v_miss + w' t'.2.2.2 * z₃ v_miss = 0 := by
          have h1 : π' w' = w' t'.1 • z₀ + w' t'.2.1 • z₁ + w' t'.2.2.1 • z₂ + w' t'.2.2.2 • z₃ := by
            conv_lhs => rw [hw'_decomp]
            simp only [map_add, map_smul, z₀, z₁, z₂, z₃]
          have h2 := congrFun h1 v_miss
          rw [hv_eq0] at h2
          simpa using h2.symm
        have hp0 : 0 < w' t'.1 := hw'_pos t'.1 (by simp [zhTetFinset])
        have hp1 : 0 < w' t'.2.1 := hw'_pos t'.2.1 (by simp [zhTetFinset])
        have hp2 : 0 < w' t'.2.2.1 := hw'_pos t'.2.2.1 (by simp [zhTetFinset])
        have hp3 : 0 < w' t'.2.2.2 := hw'_pos t'.2.2.2 (by simp [zhTetFinset])
        have hz0_nn := hz0_t.1 v_miss
        have hz1_nn := hz1_t.1 v_miss
        have hz2_nn := hz2_t.1 v_miss
        have hz3_nn := hz3_t.1 v_miss
        have hz0_z : z₀ v_miss = 0 := by nlinarith
        have hz1_z : z₁ v_miss = 0 := by nlinarith
        have hz2_z : z₂ v_miss = 0 := by nlinarith
        have hz3_z : z₃ v_miss = 0 := by nlinarith
        obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hCard4Dist (hAff_N.1.2.2.1 t ht)
        have hSum4 : ∀ z ∈ zhSimplexCarrier N.n (zhTetFinset t),
            z t.1 + z t.2.1 + z t.2.2.1 + z t.2.2.2 = 1 := by
          intro z hz
          have hs : ∑ v ∈ zhTetFinset t, z v = ∑ v : Fin N.n, z v :=
            Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz.2.2 v hv)
          rw [hz.2.1] at hs
          dsimp only [zhTetFinset] at hs
          rw [Finset.sum_insert (by simp [hd01, hd02, hd03]),
              Finset.sum_insert (by simp [hd12, hd13]),
              Finset.sum_insert (by simp [hd23]), Finset.sum_singleton] at hs
          linarith
        let p_proj : (Fin N.n → ℝ) → R3 :=
          fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        have hDet0 : det3Vec (p_proj z₁ - p_proj z₀) (p_proj z₂ - p_proj z₀)
            (p_proj z₃ - p_proj z₀) = 0 := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_miss
          rcases hv_miss with rfl | rfl | rfl | rfl
          · have hs0 := hSum4 z₀ hz0_t
            have hs1 := hSum4 z₁ hz1_t
            have hs2 := hSum4 z₂ hz2_t
            have hs3 := hSum4 z₃ hz3_t
            have he0 : z₀ t.2.2.2 = 1 - z₀ t.2.1 - z₀ t.2.2.1 := by linarith
            have he1 : z₁ t.2.2.2 = 1 - z₁ t.2.1 - z₁ t.2.2.1 := by linarith
            have he2 : z₂ t.2.2.2 = 1 - z₂ t.2.1 - z₂ t.2.2.1 := by linarith
            have he3 : z₃ t.2.2.2 = 1 - z₃ t.2.1 - z₃ t.2.2.1 := by linarith
            simp only [det3Vec, p_proj, hSubR3, hMk0, hMk1, hMk2, he0, he1, he2, he3]
            ring
          · simp only [det3Vec, p_proj, hSubR3, hMk0, hMk1, hMk2, hz0_z, hz1_z, hz2_z, hz3_z]
            ring
          · simp only [det3Vec, p_proj, hSubR3, hMk0, hMk1, hMk2, hz0_z, hz1_z, hz2_z, hz3_z]
            ring
          · simp only [det3Vec, p_proj, hSubR3, hMk0, hMk1, hMk2, hz0_z, hz1_z, hz2_z, hz3_z]
            ring
        change 0 < det3Vec (p_proj z₁ - p_proj z₀) (p_proj z₂ - p_proj z₀)
          (p_proj z₃ - p_proj z₀) at hDet_pos
        linarith

    · 
      intro v' hv'_mem
      rw [hPull_0] at hv'_mem
      rcases hv'_mem with ⟨hz₀_Sig0, hev'_carr⟩
      let z₀ : Fin N.n → ℝ := π' (Pi.single v' 1)
      have hz₀_carr : z₀ ∈ N.carrier := hMaps_π' hev'_carr
      rcases hz₀_carr with ⟨t₀, ht₀, hz₀_t₀⟩
      let σ : Finset (Fin N.n) :=
        (zhTetFinset t₀).filter (fun v => @decide (0 < z₀ v) (Classical.propDecidable _))
      have hσ_sub : σ ⊆ zhTetFinset t₀ := Finset.filter_subset _ _
      have hsum_t₀ : ∑ v ∈ zhTetFinset t₀, z₀ v = 1 := by
        calc ∑ v ∈ zhTetFinset t₀, z₀ v = ∑ v : Fin N.n, z₀ v :=
              Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz₀_t₀.2.2 v hv)
          _ = 1 := hz₀_t₀.2.1
      obtain ⟨v_sl, hv_sl_t₀, hv_sl_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum_t₀]; norm_num)
      have hv_sl_pos : 0 < z₀ v_sl := lt_of_le_of_ne (hz₀_t₀.1 v_sl) (Ne.symm hv_sl_ne)
      have hv_sl_σ : v_sl ∈ σ :=
        Finset.mem_filter.mpr ⟨hv_sl_t₀, @decide_eq_true _ (Classical.propDecidable _) hv_sl_pos⟩
      have hz₀_σ : z₀ ∈ zhSimplexCarrier N.n σ := by
        refine ⟨hz₀_t₀.1, hz₀_t₀.2.1, fun i hi => ?_⟩
        by_cases hit₀ : i ∈ zhTetFinset t₀
        · have hnot : ¬ (0 < z₀ i) := fun hpos =>
            hi (Finset.mem_filter.mpr ⟨hit₀, @decide_eq_true _ (Classical.propDecidable _) hpos⟩)
          linarith [hz₀_t₀.1 i]
        · exact hz₀_t₀.2.2 i hit₀
      have hσ_in_Sig0 : zhSimplexCarrier N.n σ ⊆ Sig0 := by
        refine hSubcomp j s₀ hs₀ t₀ ht₀ σ hσ_sub ⟨v_sl, hv_sl_σ⟩ ⟨z₀, ⟨hz₀_σ, ?_⟩, hz₀_Sig0⟩
        intro v hv
        exact @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hv).2
      have he_vsl_Sig0 : Pi.single v_sl (1 : ℝ) ∈ Sig0 := hσ_in_Sig0 (hSingleMem hv_sl_σ)

      have hStarSub : ∀ w' ∈ N'.closedStar v', π' w' ∈ N.closedStar v_sl := by
        rintro w' ⟨t', ht', hv'_t', hw'_t'⟩
        obtain ⟨t, ht, hSub_t, _⟩ := hRef_π' t' ht'
        have hz₀_t : z₀ ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
          hSub_t ⟨Pi.single v' 1, hSingleMem hv'_t', rfl⟩
        have hv_sl_t : v_sl ∈ zhTetFinset t := by
          by_contra hnot
          linarith [hz₀_t.2.2 v_sl hnot, hv_sl_pos]
        exact ⟨t, ht, hv_sl_t, hSub_t ⟨w', hw'_t', rfl⟩⟩
      have hev'_star : Pi.single v' (1 : ℝ) ∈ N'.closedStar v' := by
        obtain ⟨t', ht', hv'_t'⟩ := hAff_N'.1.2.2.2.1 v'
        exact ⟨t', ht', hv'_t', hSingleMem hv'_t'⟩
      have hz₀_star : z₀ ∈ N.closedStar v_sl := hStarSub _ hev'_star
      have hStar_carr' : ∀ w' ∈ N'.closedStar v', w' ∈ N'.carrier :=
        fun _ ⟨t', ht', _, hw'⟩ => ⟨t', ht', hw'⟩

      obtain ⟨hStarBand_N, slicePos, hSP_vsl, hSP_inj, hSP_zero, hSP_nn, ε_N, hε_N_pos, hSP_ball⟩ :=
        hSlice_N.2 v_sl he_vsl_Sig0
      refine ⟨?_, ?_⟩
      · intro w' hw'
        rw [hPull_band]
        exact ⟨hStarBand_N (hStarSub w' hw'), hStar_carr' w' hw'⟩
      · let L_sl : (Fin N.n → ℝ) →ₗ[ℝ] R3 := {
          toFun := fun z => ∑ i : Fin N.n, z i • slicePos i
          map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
        }
        let p₀ : R3 := L_sl z₀
        have hp₀_2 : p₀ 2 = 0 := (hSP_zero z₀ hz₀_star).mpr hz₀_Sig0
        let slicePos' : Fin N'.n → R3 := fun i' => L_sl (π' (Pi.single i' 1)) - p₀
        let sliceMap' : (Fin N'.n → ℝ) → R3 := fun w' => ∑ i' : Fin N'.n, w' i' • slicePos' i'
        have hSliceMap'_eq : ∀ w' ∈ N'.closedStar v', sliceMap' w' = L_sl (π' w') - p₀ := by
          intro w' ⟨_, _, _, hw'_t'⟩
          dsimp only [sliceMap', slicePos']
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw'_t'.2.1, one_smul]
          congr 1
          calc ∑ i' : Fin N'.n, w' i' • L_sl (π' (Pi.single i' 1))
              = L_sl (π' (∑ i' : Fin N'.n, w' i' • Pi.single i' 1)) := by
                rw [map_sum, map_sum]
                exact Finset.sum_congr rfl (fun i' _ => by rw [map_smul, map_smul])
            _ = L_sl (π' w') := by rw [hVecDecomp]
        have hSliceMap'_z : ∀ w' ∈ N'.closedStar v', (sliceMap' w') 2 = (L_sl (π' w')) 2 := by
          intro w' hw'
          rw [hSliceMap'_eq w' hw', hSubR3, hp₀_2, sub_zero]
        refine ⟨slicePos', ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [slicePos', p₀, z₀]; exact sub_self _
        · intro w₁' hw₁' w₂' hw₂' heq
          change sliceMap' w₁' = sliceMap' w₂' at heq
          rw [hSliceMap'_eq w₁' hw₁', hSliceMap'_eq w₂' hw₂'] at heq
          have hL_eq : L_sl (π' w₁') = L_sl (π' w₂') := sub_left_inj.mp heq
          have hπ_eq : π' w₁' = π' w₂' := hSP_inj (hStarSub w₁' hw₁') (hStarSub w₂' hw₂') hL_eq
          exact hInj_π' (hStar_carr' w₁' hw₁') (hStar_carr' w₂' hw₂') hπ_eq
        · intro w' hw'
          change (sliceMap' w') 2 = 0 ↔ _
          rw [hSliceMap'_z w' hw', hPull_0]
          exact ⟨fun h0 => ⟨(hSP_zero (π' w') (hStarSub w' hw')).mp h0, hStar_carr' w' hw'⟩,
                 fun ⟨hmem, _⟩ => (hSP_zero (π' w') (hStarSub w' hw')).mpr hmem⟩
        · intro w' hw'
          change 0 ≤ (sliceMap' w') 2 ↔ _
          rw [hSliceMap'_z w' hw', hPull_up]
          exact ⟨fun hnn => ⟨(hSP_nn (π' w') (hStarSub w' hw')).mp hnn, hStar_carr' w' hw'⟩,
                 fun ⟨hmem, _⟩ => (hSP_nn (π' w') (hStarSub w' hw')).mpr hmem⟩
        · 
          let K_opp : Set (Fin N'.n → ℝ) := N'.carrier ∩ {w' | w' v' = 0}
          have hComp_Kopp : IsCompact K_opp :=
            hComp_N'.inter_right (isClosed_eq (continuous_apply v') continuous_const)
          have hOpen_opp_c : IsOpen (π' '' K_opp)ᶜ :=
            (hComp_Kopp.image π'.continuous_of_finiteDimensional).isClosed.isOpen_compl
          have hz₀_not_opp : z₀ ∉ π' '' K_opp := by
            rintro ⟨w', ⟨hw'_c, hw'_0⟩, hπ_eq⟩
            have heq : w' = Pi.single v' 1 := hInj_π' hw'_c hev'_carr hπ_eq
            change w' v' = 0 at hw'_0
            rw [heq, hSingleAt] at hw'_0
            simp at hw'_0
          obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp hOpen_opp_c z₀ hz₀_not_opp
          have hr₁_star : ∀ w ∈ Metric.ball z₀ r₁ ∩ N.carrier, w ∈ π' '' (N'.closedStar v') := by
            rintro w ⟨hw_b, hw_c⟩
            rw [← hImg_π'] at hw_c
            rcases hw_c with ⟨w', ⟨t', ht', hw'_t'⟩, rfl⟩
            by_cases hv'_t' : v' ∈ zhTetFinset t'
            · exact ⟨w', ⟨t', ht', hv'_t', hw'_t'⟩, rfl⟩
            · exfalso
              exact hr₁_ball hw_b ⟨w', ⟨⟨t', ht', hw'_t'⟩, hw'_t'.2.2 v' hv'_t'⟩, rfl⟩

          let α : ℝ := min 1 (ε_N / (2 * (‖p₀‖ + 1)))
          have hα_pos : 0 < α :=
            lt_min (by norm_num) (div_pos hε_N_pos (by linarith [norm_nonneg p₀]))
          have hα_le1 : α ≤ 1 := min_le_left _ _
          have h1α_nn : 0 ≤ 1 - α := by linarith
          have hαp₀_norm : ‖α • p₀‖ < ε_N / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
            have hle : α * (2 * (‖p₀‖ + 1)) ≤ ε_N :=
              (le_div_iff₀ (by linarith [norm_nonneg p₀])).mp (min_le_right _ _)
            nlinarith [norm_nonneg p₀]
          let q_α : Fin N.n → ℝ := (1 - α) • Pi.single v_sl 1 + α • z₀
          have hq_α_star : q_α ∈ N.closedStar v_sl := by
            rcases hz₀_star with ⟨t_z, ht_z, hvsl_tz, hz₀_tz⟩
            have he_tz := hSingleMem hvsl_tz
            refine ⟨t_z, ht_z, hvsl_tz, fun i => ?_, ?_, fun i hi => ?_⟩
            · dsimp only [q_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [he_tz.1 i, hz₀_tz.1 i, le_of_lt hα_pos]
            · dsimp only [q_α]
              simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
                ← Finset.mul_sum, he_tz.2.1, hz₀_tz.2.1]
              ring
            · dsimp only [q_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [he_tz.2.2 i hi, hz₀_tz.2.2 i hi]; ring
          have hLvsl : L_sl (Pi.single v_sl 1) = 0 := by
            dsimp only [L_sl, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single v_sl]
            · simp [hSP_vsl]
            · intro i _ hi; simp [hi]
            · intro h; exact absurd (Finset.mem_univ v_sl) h
          have hLq_α : L_sl q_α = α • p₀ := by
            dsimp only [q_α]
            rw [map_add, map_smul, map_smul, hLvsl, smul_zero, zero_add]
          let g_inv : (Fin N.n → ℝ) → (Fin N.n → ℝ) :=
            fun z => α⁻¹ • (z - (1 - α) • Pi.single v_sl 1)
          have hCont_ginv : Continuous g_inv :=
            (continuous_id.sub continuous_const).const_smul α⁻¹
          let O_good : Set (Fin N.n → ℝ) :=
            {z | 1 - α < z v_sl} ∩ g_inv ⁻¹' (Metric.ball z₀ r₁)
          have hOpen_Ogood : IsOpen O_good :=
            (isOpen_lt continuous_const (continuous_apply v_sl)).inter
              (Metric.isOpen_ball.preimage hCont_ginv)
          have hq_α_good : q_α ∈ O_good := by
            refine ⟨?_, ?_⟩
            · change 1 - α < q_α v_sl
              dsimp only [q_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              simp only [hSingleAt, ↓reduceIte, mul_one]
              nlinarith [hv_sl_pos]
            · change g_inv q_α ∈ Metric.ball z₀ r₁
              have hgq : g_inv q_α = z₀ := by
                dsimp only [g_inv, q_α]
                rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hα_pos), one_smul]
              rw [hgq]
              exact Metric.mem_ball_self hr₁_pos
          let K_bad : Set (Fin N.n → ℝ) := N.closedStar v_sl ∩ O_goodᶜ
          have hComp_Kbad : IsCompact K_bad :=
            (hComp_StarN v_sl).inter_right hOpen_Ogood.isClosed_compl
          have hOpen_bad_c : IsOpen (L_sl '' K_bad)ᶜ :=
            (hComp_Kbad.image L_sl.continuous_of_finiteDimensional).isClosed.isOpen_compl
          have hαp₀_not_bad : α • p₀ ∉ L_sl '' K_bad := by
            rintro ⟨z, ⟨hz_st, hz_ng⟩, hLz⟩
            rw [← hLq_α] at hLz
            have heq := hSP_inj hz_st hq_α_star hLz
            exact hz_ng (heq ▸ hq_α_good)
          obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.mp hOpen_bad_c (α • p₀) hαp₀_not_bad
          let ε' : ℝ := α⁻¹ * min (ε_N / 2) r₂
          have hε'_pos : 0 < ε' :=
            mul_pos (inv_pos.mpr hα_pos) (lt_min (half_pos hε_N_pos) hr₂_pos)
          refine ⟨ε', hε'_pos, ?_⟩
          intro x hx
          rw [Metric.mem_ball, dist_zero_right] at hx
          have hαx_lt : ‖α • x‖ < min (ε_N / 2) r₂ := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
            calc α * ‖x‖ < α * ε' := mul_lt_mul_of_pos_left hx hα_pos
              _ = min (ε_N / 2) r₂ := mul_inv_cancel_left₀ (ne_of_gt hα_pos) _
          let y : R3 := α • (p₀ + x)
          have hy_eq : y = α • p₀ + α • x := smul_add α p₀ x
          have hy_ball_N : y ∈ Metric.ball (0 : R3) ε_N := by
            rw [Metric.mem_ball, dist_zero_right, hy_eq]
            calc ‖α • p₀ + α • x‖ ≤ ‖α • p₀‖ + ‖α • x‖ := norm_add_le _ _
              _ < ε_N / 2 + ε_N / 2 := add_lt_add hαp₀_norm (lt_of_lt_of_le hαx_lt (min_le_left _ _))
              _ = ε_N := add_halves ε_N
          have hy_ball_r2 : y ∈ Metric.ball (α • p₀) r₂ := by
            rw [Metric.mem_ball, dist_eq_norm, show y - α • p₀ = α • x by rw [hy_eq]; abel]
            exact lt_of_lt_of_le hαx_lt (min_le_right _ _)
          obtain ⟨z, hz_star, hLz⟩ := hSP_ball hy_ball_N
          change L_sl z = y at hLz
          have hz_good : z ∈ O_good := by
            by_contra hng
            exact hr₂_ball hy_ball_r2 ⟨z, ⟨hz_star, hng⟩, hLz⟩
          let w : Fin N.n → ℝ := g_inv z
          have hw_carr : w ∈ N.carrier := by
            rcases hz_star with ⟨t_z, ht_z, hvsl_tz, hz_tz⟩
            refine ⟨t_z, ht_z, fun i => ?_, ?_, fun i hi => ?_⟩
            · dsimp only [w, g_inv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              by_cases hiv : i = v_sl
              · subst hiv
                have hz_gt : 1 - α < z i := hz_good.1
                simp only [hSingleAt, ↓reduceIte, mul_one]
                exact mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (by linarith [hz_gt])
              · simp only [hSingleAt, hiv, ↓reduceIte, mul_zero, sub_zero]
                exact mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (hz_tz.1 i)
            · dsimp only [w, g_inv]
              simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
                Finset.sum_sub_distrib, hz_tz.2.1, hSumSingle]
              have h1 : 1 - (1 - α) * 1 = α := by ring
              rw [h1, inv_mul_cancel₀ (ne_of_gt hα_pos)]
            · dsimp only [w, g_inv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              have hne : i ≠ v_sl := fun h => hi (h ▸ hvsl_tz)
              simp [hz_tz.2.2 i hi, hne]
          obtain ⟨w', hw'_star, hπw'⟩ := hr₁_star w ⟨hz_good.2, hw_carr⟩
          refine ⟨w', hw'_star, ?_⟩
          change sliceMap' w' = x
          rw [hSliceMap'_eq w' hw'_star, hπw']
          dsimp only [w, g_inv]
          rw [map_smul, map_sub, map_smul, hLvsl, smul_zero, sub_zero, hLz]
          dsimp only [y]
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hα_pos), one_smul, add_sub_cancel_left]

  
  refine ⟨bic_fam', U_in', U_out', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      exact (hSep_N.1.preimage π'.continuous_of_finiteDimensional).inter hCl_N'
    · 
      exact (hSep_N.2.1.preimage π'.continuous_of_finiteDimensional).inter hCl_N'
    · 
      rw [Set.disjoint_left]
      intro w' h1 h2
      exact Set.disjoint_left.mp hSep_N.2.2.1 h1.1 h2.1
    · 
      ext w'
      constructor
      · intro hw'
        have h1 : w' ∈ N'.carrier ∧ π' w' ∈ B_in ∪ B_out := by
          rcases hw' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨hb, Or.inl ha⟩
          · exact ⟨hb, Or.inr ha⟩
        rcases h1 with ⟨hw'_c, hπw'⟩
        rw [hSep_N.2.2.2.1, ← hBdry_π'] at hπw'
        rcases hπw' with ⟨w₂', hw₂'_b, heq⟩
        have hw_eq : w' = w₂' := hInj_π' hw'_c (hBdrySub N' hw₂'_b) heq.symm
        rwa [hw_eq]
      · intro hw'_b
        have hw'_c : w' ∈ N'.carrier := hBdrySub N' hw'_b
        have hπw' : π' w' ∈ N.bdryCarrier := by rw [← hBdry_π']; exact ⟨w', hw'_b, rfl⟩
        rw [← hSep_N.2.2.2.1] at hπw'
        rcases hπw' with hin | hout
        · exact Or.inl ⟨hin, hw'_c⟩
        · exact Or.inr ⟨hout, hw'_c⟩
    · 
      obtain ⟨O_in, O_out, hO_in, hO_out, hU_in_eq, hU_out_eq⟩ := hSep_N.2.2.2.2.1
      refine ⟨π' ⁻¹' O_in, π' ⁻¹' O_out,
        hO_in.preimage π'.continuous_of_finiteDimensional,
        hO_out.preimage π'.continuous_of_finiteDimensional, ?_, ?_⟩
      · ext w'
        simp only [U_in', hU_in_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hMaps_π' h3⟩, h3⟩⟩
      · ext w'
        simp only [U_out', hU_out_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hMaps_π' h3⟩, h3⟩⟩
    · 
      rw [Set.disjoint_left]
      intro w' h1 h2
      exact Set.disjoint_left.mp hSep_N.2.2.2.2.2.1 h1.1 h2.1
    · 
      ext w'
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, U_in', U_out', Set.mem_union,
        Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hw'_c, hnot⟩
        have hπ_diff : π' w' ∈ N.carrier \ (⋃ j : Fin m, pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) := by
          refine ⟨hMaps_π' hw'_c, ?_⟩
          simp only [Set.mem_iUnion, not_exists]
          intro j hj
          have hw'_j : w' ∈ pbtcPushLinear (ι_fam' j) '' (S_fam' j).carrier := by
            rw [hZeroPull j]; exact ⟨hj, hw'_c⟩
          exact hnot j hw'_j
        rw [hSep_N.2.2.2.2.2.2.1] at hπ_diff
        rcases hπ_diff with hin | hout
        · exact Or.inl ⟨hin, hw'_c⟩
        · exact Or.inr ⟨hout, hw'_c⟩
      · intro hU
        have hw'_cu : w' ∈ N'.carrier ∧ π' w' ∈ U_in ∪ U_out := by
          rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h2, Or.inl h1⟩
          · exact ⟨h2, Or.inr h1⟩
        rcases hw'_cu with ⟨hw'_c, hπ_u⟩
        rw [← hSep_N.2.2.2.2.2.2.1] at hπ_u
        refine ⟨hw'_c, fun j hj => ?_⟩
        rw [hZeroPull j] at hj
        exact hπ_u.2 (Set.mem_iUnion.mpr ⟨j, hj.1⟩)
    · 
      exact fun w' ⟨h1, h2⟩ => ⟨hSep_N.2.2.2.2.2.2.2.1 h1, h2⟩
    · 
      exact fun w' ⟨h1, h2⟩ => ⟨hSep_N.2.2.2.2.2.2.2.2.1 h1, h2⟩
    · 
      intro j
      have hj_N := hSep_N.2.2.2.2.2.2.2.2.2.1 j
      have hj' := hSurf' j
      obtain ⟨O_bic1, hO1, hEq1⟩ := hj_N.2.2.2.2.2.2.2.2.1
      obtain ⟨O_bic2, hO2, hEq2⟩ := hj_N.2.2.2.2.2.2.2.2.2.1
      refine ⟨hj'.1, hj'.2.1, hj'.2.2.1, hj'.2.2.2.1,
        hBic'_cont j, hBic'_inj j, hBic'_maps j, hBic'_zero j, ?_, ?_,
        hPrismPA j, fun s₀ hs₀ => hSliceLift j s₀ hs₀⟩
      · refine ⟨π' ⁻¹' O_bic1, hO1.preimage π'.continuous_of_finiteDimensional, ?_⟩
        rw [hBandPull j (Set.Ioo (-1 : ℝ) 1)
          (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩), ← hEq1]
        ext w'
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hMaps_π' h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      · refine ⟨π' ⁻¹' O_bic2, hO2.preimage π'.continuous_of_finiteDimensional, ?_⟩
        rw [hBandPull j (Set.Ioo (-2 : ℝ) 2)
          (fun s hs => ⟨le_of_lt hs.1, le_of_lt hs.2⟩), ← hEq2]
        ext w'
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hMaps_π' h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    · 
      intro j₁ j₂ hne
      rw [hBandPull j₁ (Set.Icc (-2 : ℝ) 2) Set.Subset.rfl,
          hBandPull j₂ (Set.Icc (-2 : ℝ) 2) Set.Subset.rfl, Set.disjoint_left]
      intro w' h1 h2
      exact Set.disjoint_left.mp (hSep_N.2.2.2.2.2.2.2.2.2.2.1 j₁ j₂ hne) h1.1 h2.1
    · 
      intro j
      rcases hSep_N.2.2.2.2.2.2.2.2.2.2.2 j with hStd | hRev
      · left
        intro u' hu'
        obtain ⟨hL, hR⟩ := hStd (π_S j u') (hMaps_πS j hu')
        refine ⟨fun s hs => ?_, fun s hs => ?_⟩
        · have hs_cc : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨hs.1, le_trans (le_of_lt hs.2) (by norm_num)⟩
          exact ⟨by rw [Set.mem_preimage, hBic'_π j (u', s) ⟨hu', hs_cc⟩]; exact hL s hs,
            (hBic'_maps j ⟨hu', hs_cc⟩).1⟩
        · have hs_cc : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨le_trans (by norm_num) (le_of_lt hs.1), hs.2⟩
          exact ⟨by rw [Set.mem_preimage, hBic'_π j (u', s) ⟨hu', hs_cc⟩]; exact hR s hs,
            (hBic'_maps j ⟨hu', hs_cc⟩).1⟩
      · right
        intro u' hu'
        obtain ⟨hL, hR⟩ := hRev (π_S j u') (hMaps_πS j hu')
        refine ⟨fun s hs => ?_, fun s hs => ?_⟩
        · have hs_cc : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨hs.1, le_trans (le_of_lt hs.2) (by norm_num)⟩
          exact ⟨by rw [Set.mem_preimage, hBic'_π j (u', s) ⟨hu', hs_cc⟩]; exact hL s hs,
            (hBic'_maps j ⟨hu', hs_cc⟩).1⟩
        · have hs_cc : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨le_trans (by norm_num) (le_of_lt hs.1), hs.2⟩
          exact ⟨by rw [Set.mem_preimage, hBic'_π j (u', s) ⟨hu', hs_cc⟩]; exact hR s hs,
            (hBic'_maps j ⟨hu', hs_cc⟩).1⟩
  · 
    intro j q hq
    rw [hBic'_π j q hq]
    exact ⟨(π_S j q.1, q.2), ⟨hMaps_πS j hq.1, hq.2⟩, rfl⟩


theorem pecs_shell_star_affine_and_frozen_bicollar_subdiv : ∀ (N_raw : ZHCombMan3)
      (B_in_raw B_out_raw : Set (Fin N_raw.n → ℝ))
      (Φ_raw : (Fin N_raw.n → ℝ) → Torus3)
      (u_raw : Fin N_raw.n → ℝ)
      (c_in_box c_out_box : ℝ),
      c_in_box ∈ Set.Ioo (5 / 64 : ℝ) (11 / 128) →
      c_out_box ∈ Set.Ioo (12 / 64 : ℝ) (25 / 128) →
      IsZHOrientablePLMan3 N_raw →
      IsClosed B_in_raw →
      IsClosed B_out_raw →
      Disjoint B_in_raw B_out_raw →
      B_in_raw ∪ B_out_raw = N_raw.bdryCarrier →
      (∀ w ∈ B_in_raw, pecsLinEval u_raw w = c_in_box) →
      (∀ w ∈ B_out_raw, pecsLinEval u_raw w = c_out_box) →
      (∀ w ∈ N_raw.carrier, c_in_box ≤ pecsLinEval u_raw w ∧ pecsLinEval u_raw w ≤ c_out_box) →
      (∀ w ∈ N_raw.carrier \ N_raw.bdryCarrier,
        c_in_box < pecsLinEval u_raw w ∧ pecsLinEval u_raw w < c_out_box) →
      ContinuousOn Φ_raw N_raw.carrier →
      Set.InjOn Φ_raw N_raw.carrier →
      (∀ w ∈ N_raw.carrier, |pecsPunctureDist (Φ_raw w) - pecsLinEval u_raw w| < 1 / 512) →
      ∃ (N₀ : ZHCombMan3)
        (π_N₀ : (Fin N₀.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ))
        (M₀ : ℕ)
        (u_shell : Fin N₀.n → ℝ)
        (m₀ : ℕ)
        (S_fam₀ : Fin m₀ → PBTCCombSurf2)
        (ι_fam₀ : (j : Fin m₀) → Fin (S_fam₀ j).n → Fin N₀.n)
        (bic_fam₀ : (j : Fin m₀) → (Fin (S_fam₀ j).n → ℝ) × ℝ → (Fin N₀.n → ℝ))
        (U_in₀ U_out₀ : Set (Fin N₀.n → ℝ)),
        let Δr : ℝ := 1 / (64 * ((M₀ : ℝ) + 4))
        let B_in₀ := π_N₀ ⁻¹' B_in_raw ∩ N₀.carrier
        let B_out₀ := π_N₀ ⁻¹' B_out_raw ∩ N₀.carrier
        IsPECSStarAffineMan3 N₀ ∧
        Set.InjOn π_N₀ N₀.carrier ∧
        π_N₀ '' N₀.carrier = N_raw.carrier ∧
        π_N₀ '' N₀.bdryCarrier = N_raw.bdryCarrier ∧
        (∀ t₀' ∈ N₀.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_N₀ t₀' t_r) ∧
        IsPECSSepBicollaredSurf N₀ B_in₀ B_out₀ m₀ S_fam₀ ι_fam₀ bic_fam₀ U_in₀ U_out₀ ∧
        pecsFamMu S_fam₀ = M₀ ∧
        (∀ w ∈ N₀.carrier,
          |pecsPunctureDist (Φ_raw (π_N₀ w)) - pecsLinEval u_shell w| < Δr / 8) ∧
        (∀ w ∈ B_in₀, pecsLinEval u_shell w < 6 / 64) ∧
        (∀ w ∈ B_out₀, 11 / 64 < pecsLinEval u_shell w) ∧
        (∀ j : Fin m₀, ∀ q ∈ (S_fam₀ j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u_shell (bic_fam₀ j q) ∈ Set.Ioo (7 / 64 : ℝ) (10 / 64)) :=
by
  classical
  intro N_raw B_in_raw B_out_raw Φ_raw u_raw c_in_box c_out_box
    hc_in hc_out hMan_raw hCl_Bin hCl_Bout hDisj_B hUnion_B
    hEval_Bin hEval_Bout hBounds_raw _ hCont_Φraw _ hOsc_raw

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hSimp_compact : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hBox : IsCompact (Set.pi Set.univ (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          {w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
          (⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w : Fin n₀ → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      exact ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i))
          continuous_const)).inter
        (isClosed_iInter (fun i =>
          isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const)))
    refine IsCompact.of_isClosed_subset hBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n₀, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCarr_compact : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t _ => hSimp_compact K.n (zhTetFinset t))

  have hSingle_nn : ∀ {n₀ : ℕ} (v i : Fin n₀),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
    intro n₀ v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hSingle_sum : ∀ {n₀ : ℕ} (v : Fin n₀),
      ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
    intro n₀ v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
    · intro hv; exact absurd (Finset.mem_univ v) hv

  have hSimp_single : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨hSingle_nn v, hSingle_sum v, ?_⟩
    intro i hi
    have hne : i ≠ v := fun heq => hi (heq ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  have hDecomp_vec : ∀ {m₁ : ℕ} (u : Fin m₁ → ℝ),
      u = ∑ i : Fin m₁, u i • Pi.single i (1 : ℝ) := by
    intro m₁ u
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hLinEval_comp : ∀ {a₀ b₀ : ℕ} (π : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ))
      (u : Fin b₀ → ℝ) (w : Fin a₀ → ℝ),
      pecsLinEval (fun j => pecsLinEval u (π (Pi.single j 1))) w = pecsLinEval u (π w) := by
    intro a₀ b₀ π u w
    have hπw : π w = ∑ j : Fin a₀, w j • π (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hDecomp_vec w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_smul π (w j) _)
    dsimp only [pecsLinEval]
    rw [hπw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin a₀, (∑ i : Fin b₀, u i * (π (Pi.single j 1)) i) * w j
        = ∑ j : Fin a₀, ∑ i : Fin b₀, u i * (w j * (π (Pi.single j 1)) i) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ i : Fin b₀, ∑ j : Fin a₀, u i * (w j * (π (Pi.single j 1)) i) := Finset.sum_comm
      _ = ∑ i : Fin b₀, u i * ∑ j : Fin a₀, w j * (π (Pi.single j 1)) i :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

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

  have hRefinesPos_trans : ∀ {a₀ b₀ c₀ : ℕ}
      {π₁ : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin b₀ → ℝ)}
      {π₂ : (Fin b₀ → ℝ) →ₗ[ℝ] (Fin c₀ → ℝ)}
      {t'' : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀}
      {t' : Fin b₀ × Fin b₀ × Fin b₀ × Fin b₀}
      {t : Fin c₀ × Fin c₀ × Fin c₀ × Fin c₀},
      (zhTetFinset t').card = 4 →
      pecsTetRefinesPos π₁ t'' t' →
      pecsTetRefinesPos π₂ t' t →
      pecsTetRefinesPos (π₂.comp π₁) t'' t := by
    intro a₀ b₀ c₀ π₁ π₂ t'' t' t hCard4 hRef1 hRef2
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hRef2.1 ⟨π₁ w, hRef1.1 ⟨w, hw, rfl⟩, rfl⟩
    · obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct t' hCard4
      have hz_diff : ∀ z w : Fin b₀ → ℝ,
          z ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          w ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          z - w =
            (z t'.2.1 - w t'.2.1) • (Pi.single t'.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
            (z t'.2.2.1 - w t'.2.2.1) • (Pi.single t'.2.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
            (z t'.2.2.2 - w t'.2.2.2) • (Pi.single t'.2.2.2 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) := by
        intro z w hz hw
        have hsum4 : ∀ u : Fin b₀ → ℝ, u ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
            u t'.1 + u t'.2.1 + u t'.2.2.1 + u t'.2.2.2 = 1 := by
          intro u hu
          have h1 : ∑ i : Fin b₀, u i = ∑ i ∈ zhTetFinset t', u i :=
            (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu.2.2 i hi)).symm
          rw [hu.2.1] at h1
          dsimp only [zhTetFinset] at h1
          have hm0 : t'.1 ∉ ({t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin b₀)) := by
            simp [hne01, hne02, hne03]
          have hm1 : t'.2.1 ∉ ({t'.2.2.1, t'.2.2.2} : Finset (Fin b₀)) := by simp [hne12, hne13]
          have hm2 : t'.2.2.1 ∉ ({t'.2.2.2} : Finset (Fin b₀)) := by simp [hne23]
          rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
            Finset.sum_singleton] at h1
          linarith
        have hzs := hsum4 z hz
        have hws := hsum4 w hw
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = t'.1
        · subst hi0
          simp [Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02, Pi.single_eq_of_ne hne03]
          linarith
        · by_cases hi1 : i = t'.2.1
          · subst hi1
            simp [Pi.single_eq_of_ne hne01.symm, Pi.single_eq_of_ne hne12, Pi.single_eq_of_ne hne13]
          · by_cases hi2 : i = t'.2.2.1
            · subst hi2
              simp [Pi.single_eq_of_ne hne02.symm, Pi.single_eq_of_ne hne12.symm,
                Pi.single_eq_of_ne hne23]
            · by_cases hi3 : i = t'.2.2.2
              · subst hi3
                simp [Pi.single_eq_of_ne hne03.symm, Pi.single_eq_of_ne hne13.symm,
                  Pi.single_eq_of_ne hne23.symm]
              · have hni : i ∉ zhTetFinset t' := by
                  simp [zhTetFinset, hi0, hi1, hi2, hi3]
                rw [hz.2.2 i hni, hw.2.2 i hni]
                simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                  Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
      let z₀ := π₁ (Pi.single t''.1 1)
      let z₁ := π₁ (Pi.single t''.2.1 1)
      let z₂ := π₁ (Pi.single t''.2.2.1 1)
      let z₃ := π₁ (Pi.single t''.2.2.2 1)
      have hz₀ : z₀ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₁ : z₁ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₂ : z₂ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.2.1 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      have hz₃ : z₃ ∈ zhSimplexCarrier b₀ (zhTetFinset t') :=
        hRef1.1 ⟨Pi.single t''.2.2.2 1, hSimp_single (by simp [zhTetFinset]), rfl⟩
      let p_t : (Fin c₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t.2.1) (u t.2.2.1) (u t.2.2.2)
      let p_t' : (Fin b₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t'.2.1) (u t'.2.2.1) (u t'.2.2.2)
      let U₁ : R3 := p_t (π₂ (Pi.single t'.2.1 1)) - p_t (π₂ (Pi.single t'.1 1))
      let U₂ : R3 := p_t (π₂ (Pi.single t'.2.2.1 1)) - p_t (π₂ (Pi.single t'.1 1))
      let U₃ : R3 := p_t (π₂ (Pi.single t'.2.2.2 1)) - p_t (π₂ (Pi.single t'.1 1))
      let d₁ : R3 := p_t' z₁ - p_t' z₀
      let d₂ : R3 := p_t' z₂ - p_t' z₀
      let d₃ : R3 := p_t' z₃ - p_t' z₀
      have hDet_U : 0 < det3Vec U₁ U₂ U₃ := hRef2.2
      have hDet_d : 0 < det3Vec d₁ d₂ d₃ := hRef1.2
      have hCol : ∀ z : Fin b₀ → ℝ, z ∈ zhSimplexCarrier b₀ (zhTetFinset t') →
          p_t (π₂ z) - p_t (π₂ z₀) =
            (z t'.2.1 - z₀ t'.2.1) • U₁ +
            (z t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
            (z t'.2.2.2 - z₀ t'.2.2.2) • U₃ := by
        intro z hz
        have hπ_sub : π₂ z - π₂ z₀ =
            (z t'.2.1 - z₀ t'.2.1) • (π₂ (Pi.single t'.2.1 1) - π₂ (Pi.single t'.1 1)) +
            (z t'.2.2.1 - z₀ t'.2.2.1) • (π₂ (Pi.single t'.2.2.1 1) - π₂ (Pi.single t'.1 1)) +
            (z t'.2.2.2 - z₀ t'.2.2.2) • (π₂ (Pi.single t'.2.2.2 1) - π₂ (Pi.single t'.1 1)) := by
          rw [← map_sub, hz_diff z z₀ hz hz₀]
          simp only [map_add, map_smul, map_sub]
        ext k
        fin_cases k <;> {
          dsimp only [p_t, U₁, U₂, U₃, BraidClosure.mkR3]
          have hk := congrFun hπ_sub
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
          simp [hk]
        }
      change 0 < det3Vec (p_t (π₂ z₁) - p_t (π₂ z₀))
        (p_t (π₂ z₂) - p_t (π₂ z₀)) (p_t (π₂ z₃) - p_t (π₂ z₀))
      rw [hCol z₁ hz₁, hCol z₂ hz₂, hCol z₃ hz₃]
      have hPoly :
          det3Vec
            ((z₁ t'.2.1 - z₀ t'.2.1) • U₁ + (z₁ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₁ t'.2.2.2 - z₀ t'.2.2.2) • U₃)
            ((z₂ t'.2.1 - z₀ t'.2.1) • U₁ + (z₂ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₂ t'.2.2.2 - z₀ t'.2.2.2) • U₃)
            ((z₃ t'.2.1 - z₀ t'.2.1) • U₁ + (z₃ t'.2.2.1 - z₀ t'.2.2.1) • U₂ +
              (z₃ t'.2.2.2 - z₀ t'.2.2.2) • U₃) =
          det3Vec U₁ U₂ U₃ * det3Vec d₁ d₂ d₃ := by
        simp [det3Vec, d₁, d₂, d₃, p_t', BraidClosure.mkR3]
        ring
      rw [hPoly]
      exact mul_pos hDet_U hDet_d

  
  have hCoord_uniq : ∀ (x y : ℝ),
      |x - (1 / 2 : ℝ)| < 1 / 4 →
      |y - (1 / 2 : ℝ)| < 1 / 4 →
      (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x →
      y = x := by
    intro x y hx hy heq
    have hmem : -y + x ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp heq
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    have hk' : (k : ℝ) = x - y := by
      have h1 : k • (1 : ℝ) = (k : ℝ) := by simp
      linarith
    have hbd1 : (-1 : ℝ) < (k : ℝ) := by
      rw [hk']; linarith [(abs_lt.mp hx).1, (abs_lt.mp hy).2]
    have hbd2 : (k : ℝ) < (1 : ℝ) := by
      rw [hk']; linarith [(abs_lt.mp hx).2, (abs_lt.mp hy).1]
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hbd1
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hbd2
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hk'
    linarith

  have hPuncDist_eval : ∀ x : R3,
      (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) →
      pecsPunctureDist (torus3Proj x) =
        max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) := by
    intro x hx
    have hp : ∃ y : R3, (∀ i : Fin 3, |y i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj y = torus3Proj x :=
      ⟨x, hx, rfl⟩
    unfold pecsPunctureDist
    simp only [hp, ↓reduceDIte]
    set y := Classical.choose hp
    obtain ⟨hy, heq⟩ := Classical.choose_spec hp
    have h0 : y 0 = x 0 := hCoord_uniq (x 0) (y 0) (hx 0) (hy 0) (congrArg Prod.fst heq)
    have h1 : y 1 = x 1 :=
      hCoord_uniq (x 1) (y 1) (hx 1) (hy 1) (congrArg (Prod.fst ∘ Prod.snd) heq)
    have h2 : y 2 = x 2 :=
      hCoord_uniq (x 2) (y 2) (hx 2) (hy 2) (congrArg (Prod.snd ∘ Prod.snd) heq)
    rw [h0, h1, h2]

  have hDist_lt_imp_openPunc : ∀ {r : ℝ} {p : Torus3},
      r ≤ 1 / 4 → pecsPunctureDist p < r → p ∈ pbtcOpenPuncture3 r := by
    intro r p hr hlt
    unfold pecsPunctureDist at hlt
    split_ifs at hlt with hp
    · set x := Classical.choose hp
      obtain ⟨_, hproj⟩ := Classical.choose_spec hp
      refine ⟨x, ?_, hproj⟩
      intro i
      fin_cases i
      · exact lt_of_le_of_lt (le_max_left _ _) hlt
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlt
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlt
    · exfalso; linarith

  have hCont_gdist : ContinuousOn (fun w => pecsPunctureDist (Φ_raw w)) N_raw.carrier := by
    let q : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    let I : Set ℝ := Set.Ioo (1 / 4 : ℝ) (3 / 4)
    let J : Set (AddCircle (1 : ℝ)) := q '' I
    have hOpenQ : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
    have hOpenJ : IsOpen J := hOpenQ I isOpen_Ioo
    have hI_abs : ∀ x ∈ I, |x - (1 / 2 : ℝ)| < 1 / 4 := fun x hx =>
      abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hInjI : Set.InjOn q I := fun x hx y hy heq =>
      hCoord_uniq y x (hI_abs y hy) (hI_abs x hx) heq
    let unproj : AddCircle (1 : ℝ) → ℝ := fun a =>
      if ha : a ∈ J then Classical.choose ha else 0
    have hunproj_eq : ∀ x ∈ I, unproj (q x) = x := by
      intro x hx
      have ha : q x ∈ J := ⟨x, hx, rfl⟩
      dsimp only [unproj]
      simp only [ha, ↓reduceDIte]
      exact hInjI (Classical.choose_spec ha).1 hx (Classical.choose_spec ha).2
    have hunproj_cont : ContinuousOn unproj J := by
      rw [continuousOn_open_iff hOpenJ]
      intro W hW
      have hEq : J ∩ unproj ⁻¹' W = q '' (I ∩ W) := by
        ext a
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, haW⟩
          exact ⟨x, ⟨hx, by simpa [hunproj_eq x hx] using haW⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by simpa [hunproj_eq x hx] using hxW⟩
      rw [hEq]
      exact hOpenQ (I ∩ W) (isOpen_Ioo.inter hW)
    let U_punc : Set Torus3 := J ×ˢ (J ×ˢ J)
    let d_torus : Torus3 → ℝ := fun p =>
      max (|unproj p.1 - (1 / 2 : ℝ)|)
        (max (|unproj p.2.1 - (1 / 2 : ℝ)|) (|unproj p.2.2 - (1 / 2 : ℝ)|))
    have hc1 : ContinuousOn (fun p : Torus3 => unproj p.1) U_punc :=
      hunproj_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hc2 : ContinuousOn (fun p : Torus3 => unproj p.2.1) U_punc :=
      hunproj_cont.comp (continuous_fst.comp continuous_snd).continuousOn (fun _ hp => hp.2.1)
    have hc3 : ContinuousOn (fun p : Torus3 => unproj p.2.2) U_punc :=
      hunproj_cont.comp (continuous_snd.comp continuous_snd).continuousOn (fun _ hp => hp.2.2)
    let d_real3 : ℝ × ℝ × ℝ → ℝ := fun v =>
      max (|v.1 - (1 / 2 : ℝ)|) (max (|v.2.1 - (1 / 2 : ℝ)|) (|v.2.2 - (1 / 2 : ℝ)|))
    have hCont_dreal3 : Continuous d_real3 :=
      ((continuous_fst.sub continuous_const).abs).max
        ((((continuous_fst.comp continuous_snd).sub continuous_const).abs).max
          (((continuous_snd.comp continuous_snd).sub continuous_const).abs))
    have hCont_dtorus : ContinuousOn d_torus U_punc :=
      hCont_dreal3.comp_continuousOn (hc1.prodMk (hc2.prodMk hc3))
    have hCont_punc : ContinuousOn pecsPunctureDist U_punc := by
      refine hCont_dtorus.congr ?_
      rintro ⟨a₀, a₁, a₂⟩ ⟨⟨x₀, hx₀, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
      let x : R3 := BraidClosure.mkR3 x₀ x₁ x₂
      have hx_lt : ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4 := by
        intro i
        fin_cases i
        · simpa [x, BraidClosure.mkR3] using hI_abs x₀ hx₀
        · simpa [x, BraidClosure.mkR3] using hI_abs x₁ hx₁
        · simpa [x, BraidClosure.mkR3] using hI_abs x₂ hx₂
      have hproj : torus3Proj x = (q x₀, q x₁, q x₂) := by
        simp [torus3Proj, x, BraidClosure.mkR3, q]
      calc pecsPunctureDist (q x₀, q x₁, q x₂)
          = pecsPunctureDist (torus3Proj x) := by rw [hproj]
        _ = max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) :=
            hPuncDist_eval x hx_lt
        _ = d_torus (q x₀, q x₁, q x₂) := by
            simp [d_torus, x, BraidClosure.mkR3,
              hunproj_eq x₀ hx₀, hunproj_eq x₁ hx₁, hunproj_eq x₂ hx₂]
    have hMaps_Φ : Set.MapsTo Φ_raw N_raw.carrier U_punc := by
      intro w hw
      have hbd := (hBounds_raw w hw).2
      have hosc := (abs_lt.mp (hOsc_raw w hw)).2
      have hlt : pecsPunctureDist (Φ_raw w) < 1 / 4 := by linarith [hc_out.2]
      rcases hDist_lt_imp_openPunc le_rfl hlt with ⟨x, hx, hproj⟩
      rw [← hproj]
      have hxI : ∀ i : Fin 3, x i ∈ I := fun i =>
        ⟨by linarith [(abs_lt.mp (hx i)).1], by linarith [(abs_lt.mp (hx i)).2]⟩
      exact ⟨⟨x 0, hxI 0, rfl⟩, ⟨x 1, hxI 1, rfl⟩, ⟨x 2, hxI 2, rfl⟩⟩
    exact hCont_punc.comp hCont_Φraw hMaps_Φ

  
  have hUpgrade : SSBCStarAffineUpgradeProp := ssbc_star_affine_upgrade_and_cut_handle.1
  obtain ⟨N_aff, π_aff, hAff_aff, hInj_aff, hImg_aff, hBdry_aff, hRef_aff⟩ :=
    pecs_orientable_man3_crease_split_star_affine hUpgrade N_raw hMan_raw

  let u_aff : Fin N_aff.n → ℝ := fun v => pecsLinEval u_raw (π_aff (Pi.single v 1))
  have hu_aff_eval : ∀ z : Fin N_aff.n → ℝ, pecsLinEval u_aff z = pecsLinEval u_raw (π_aff z) :=
    hLinEval_comp π_aff u_raw
  let B_in_aff : Set (Fin N_aff.n → ℝ) := π_aff ⁻¹' B_in_raw ∩ N_aff.carrier
  let B_out_aff : Set (Fin N_aff.n → ℝ) := π_aff ⁻¹' B_out_raw ∩ N_aff.carrier

  have hCl_Bin_aff : IsClosed B_in_aff :=
    (hCl_Bin.preimage π_aff.continuous_of_finiteDimensional).inter (hCarr_compact N_aff).isClosed
  have hCl_Bout_aff : IsClosed B_out_aff :=
    (hCl_Bout.preimage π_aff.continuous_of_finiteDimensional).inter (hCarr_compact N_aff).isClosed
  have hDisj_B_aff : Disjoint B_in_aff B_out_aff := by
    rw [Set.disjoint_left]
    intro z hz_in hz_out
    exact Set.disjoint_left.mp hDisj_B hz_in.1 hz_out.1
  have hUnion_B_aff : B_in_aff ∪ B_out_aff = N_aff.bdryCarrier := by
    ext z
    constructor
    · intro hz
      have hzc : z ∈ N_aff.carrier ∧ π_aff z ∈ B_in_raw ∪ B_out_raw := by
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h2, Or.inl h1⟩
        · exact ⟨h2, Or.inr h1⟩
      rcases hzc with ⟨hzc, hπz⟩
      rw [hUnion_B, ← hBdry_aff] at hπz
      rcases hπz with ⟨z₂, hz₂_b, heq⟩
      have hz_eq : z = z₂ := hInj_aff hzc (hBdry_sub_carr N_aff hz₂_b) heq.symm
      rwa [hz_eq]
    · intro hz_b
      have hzc : z ∈ N_aff.carrier := hBdry_sub_carr N_aff hz_b
      have hπz : π_aff z ∈ N_raw.bdryCarrier := by rw [← hBdry_aff]; exact ⟨z, hz_b, rfl⟩
      rw [← hUnion_B] at hπz
      rcases hπz with h_in | h_out
      · exact Or.inl ⟨h_in, hzc⟩
      · exact Or.inr ⟨h_out, hzc⟩

  
  have hInf_c : (Set.Ioo (33 / 256 : ℝ) (35 / 256) \ Set.range u_aff).Infinite :=
    (Set.Ioo_infinite (by norm_num : (33 / 256 : ℝ) < 35 / 256)).sdiff (Set.finite_range u_aff)
  obtain ⟨c_star, hc_star_ioo, hc_star_nmem⟩ := hInf_c.nonempty
  have hu_aff_ne : ∀ v : Fin N_aff.n, u_aff v ≠ c_star :=
    fun v heq => hc_star_nmem ⟨v, heq⟩
  obtain ⟨t_aff0, ht_aff0⟩ := List.exists_mem_of_ne_nil N_aff.tets hAff_aff.1.1
  have hUniv_ne : (Finset.univ : Finset (Fin N_aff.n)).Nonempty := ⟨t_aff0.1, Finset.mem_univ _⟩
  let δ_min : ℝ := (Finset.univ : Finset (Fin N_aff.n)).inf' hUniv_ne (fun v => |u_aff v - c_star|)
  have hδ_min_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff hUniv_ne).mpr
      (fun v _ => abs_pos.mpr (sub_ne_zero.mpr (hu_aff_ne v)))
  have hδ_min_le : ∀ v : Fin N_aff.n, δ_min ≤ |u_aff v - c_star| :=
    fun v => Finset.inf'_le _ (Finset.mem_univ v)
  let ε_star : ℝ := (1 / 4 : ℝ) * min δ_min (1 / 256)
  have hε_star_pos : 0 < ε_star := by
    dsimp only [ε_star]
    exact mul_pos (by norm_num) (lt_min hδ_min_pos (by norm_num))
  have hε_star_le_δ : 4 * ε_star ≤ δ_min := by
    dsimp only [ε_star]
    linarith [min_le_left δ_min (1 / 256 : ℝ)]
  have hε_star_le_1024 : ε_star ≤ 1 / 1024 := by
    dsimp only [ε_star]
    linarith [min_le_right δ_min (1 / 256 : ℝ)]

  have hBin_aff_lt : ∀ w ∈ B_in_aff, pecsLinEval u_aff w < c_star - 2 * ε_star := by
    intro w hw
    rw [hu_aff_eval w, hEval_Bin (π_aff w) hw.1]
    linarith [hc_in.2, hc_star_ioo.1, hε_star_le_1024]
  have hBout_aff_gt : ∀ w ∈ B_out_aff, c_star + 2 * ε_star < pecsLinEval u_aff w := by
    intro w hw
    rw [hu_aff_eval w, hEval_Bout (π_aff w) hw.1]
    linarith [hc_out.1, hc_star_ioo.2, hε_star_le_1024]
  have hVert_avoid : ∀ v : Fin N_aff.n,
      u_aff v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star) := by
    intro v ⟨hlo, hhi⟩
    have habs : |u_aff v - c_star| ≤ 2 * ε_star := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [hδ_min_le v, hε_star_le_δ, hε_star_pos]

  obtain ⟨N_sl, π_sl, m₀, S_fam_c, ι_fam_c, bic_fam_c, U_in_c, U_out_c,
      hAff_sl, hInj_sl, hImg_sl, hBdry_sl, hRef_sl, hSep_c, hBic_height_c, hSubcomp_c⟩ :=
    pecs_five_level_band_prism_slice_and_bicollar
      hUpgrade ssbc_local_slice_comb_surf2_extraction
      N_aff B_in_aff B_out_aff u_aff c_star ε_star
      hε_star_pos hAff_aff hCl_Bin_aff hCl_Bout_aff hDisj_B_aff hUnion_B_aff
      hBin_aff_lt hBout_aff_gt hVert_avoid

  let M₀ : ℕ := pecsFamMu S_fam_c
  let Δr : ℝ := 1 / (64 * ((M₀ : ℝ) + 4))
  have hM₀_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
  have hΔr_pos : 0 < Δr := by
    dsimp only [Δr]
    positivity
  have hΔr_le : Δr ≤ 1 / 256 := by
    dsimp only [Δr]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

  
  have hUC_raw := (hCarr_compact N_raw).uniformContinuousOn_of_continuous hCont_gdist
  rw [Metric.uniformContinuousOn_iff] at hUC_raw
  obtain ⟨δ_uc, hδ_uc_pos, hUC_δ⟩ := hUC_raw (Δr / 8) (by linarith [hΔr_pos])

  let π_c : (Fin N_sl.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ) := π_aff.comp π_sl
  let S_norm : ℝ := ∑ i : Fin N_sl.n, ‖π_c (Pi.single i (1 : ℝ))‖
  have hS_norm_nn : 0 ≤ S_norm := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let C_lip : ℝ := 1 + S_norm
  have hC_lip_pos : 0 < C_lip := by dsimp only [C_lip]; linarith
  have hπ_c_lip : ∀ z : Fin N_sl.n → ℝ, ‖π_c z‖ ≤ C_lip * ‖z‖ := by
    intro z
    have hz_eq : π_c z = ∑ i : Fin N_sl.n, z i • π_c (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [hDecomp_vec z]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => map_smul π_c (z i) _)
    rw [hz_eq]
    calc ‖∑ i : Fin N_sl.n, z i • π_c (Pi.single i (1 : ℝ))‖
        ≤ ∑ i : Fin N_sl.n, ‖z i • π_c (Pi.single i (1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ i : Fin N_sl.n, ‖z i‖ * ‖π_c (Pi.single i (1 : ℝ))‖ :=
          Finset.sum_congr rfl (fun i _ => norm_smul (z i) _)
      _ ≤ ∑ i : Fin N_sl.n, ‖z‖ * ‖π_c (Pi.single i (1 : ℝ))‖ :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _))
      _ = ‖z‖ * S_norm := (Finset.mul_sum _ _ _).symm
      _ ≤ C_lip * ‖z‖ := by dsimp only [C_lip]; nlinarith [norm_nonneg z]

  have hSurf_c_in : ∀ j : Fin m₀,
      IsPBTCClosedOrientSurf2 (S_fam_c j) ∧
      IsPreconnected (S_fam_c j).carrier ∧
      Function.Injective (ι_fam_c j) ∧
      (∀ f ∈ (S_fam_c j).tris, ∃ t ∈ N_sl.tets, (pbtcTriFinset f).image (ι_fam_c j) ⊆ zhTetFinset t) := by
    intro j
    have hj := hSep_c.2.2.2.2.2.2.2.2.2.1 j
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1⟩

  obtain ⟨N₀, π', S_fam₀, ι_fam₀, π_S,
      hAff_N₀, hInj_π', hImg_π', hBdry_π', hRef_π', hMesh_π', hSurf_₀⟩ :=
    pecs_barycentric_subdiv_man3_and_surf2_euler
      hUpgrade N_sl m₀ S_fam_c ι_fam_c (δ_uc / C_lip)
      (div_pos hδ_uc_pos hC_lip_pos) hAff_sl hSurf_c_in

  obtain ⟨bic_fam₀, U_in₀, U_out₀, hSep_raw, hBic_img⟩ :=
    pecs_sep_bicollared_surf_refinement_transfer
      N_sl N₀ π' (π_sl ⁻¹' B_in_aff ∩ N_sl.carrier) (π_sl ⁻¹' B_out_aff ∩ N_sl.carrier)
      m₀ S_fam_c ι_fam_c bic_fam_c U_in_c U_out_c S_fam₀ ι_fam₀ π_S
      hAff_sl hAff_N₀ hInj_π' hImg_π' hBdry_π' hRef_π' hSep_c hSubcomp_c
      (fun j => by
        have hj := hSurf_₀ j
        exact ⟨hj.1, hj.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1,
          hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩)

  let π_N₀ : (Fin N₀.n → ℝ) →ₗ[ℝ] (Fin N_raw.n → ℝ) := π_c.comp π'
  let u_shell : Fin N₀.n → ℝ := fun v => pecsPunctureDist (Φ_raw (π_N₀ (Pi.single v 1)))
  let B_in₀ : Set (Fin N₀.n → ℝ) := π_N₀ ⁻¹' B_in_raw ∩ N₀.carrier
  let B_out₀ : Set (Fin N₀.n → ℝ) := π_N₀ ⁻¹' B_out_raw ∩ N₀.carrier

  have hMaps_π' : Set.MapsTo π' N₀.carrier N_sl.carrier := by
    intro w hw; rw [← hImg_π']; exact ⟨w, hw, rfl⟩
  have hMaps_π_sl : Set.MapsTo π_sl N_sl.carrier N_aff.carrier := by
    intro w hw; rw [← hImg_sl]; exact ⟨w, hw, rfl⟩
  have hMaps_π_aff : Set.MapsTo π_aff N_aff.carrier N_raw.carrier := by
    intro w hw; rw [← hImg_aff]; exact ⟨w, hw, rfl⟩
  have hMaps_πc : Set.MapsTo π_c N_sl.carrier N_raw.carrier :=
    hMaps_π_aff.comp hMaps_π_sl
  have hMaps_πN₀ : Set.MapsTo π_N₀ N₀.carrier N_raw.carrier :=
    hMaps_πc.comp hMaps_π'

  have hInj_πc : Set.InjOn π_c N_sl.carrier :=
    hInj_aff.comp hInj_sl hMaps_π_sl
  have hInj_πN₀ : Set.InjOn π_N₀ N₀.carrier :=
    hInj_πc.comp hInj_π' hMaps_π'

  have hImg_πN₀ : π_N₀ '' N₀.carrier = N_raw.carrier := by
    change (π_aff ∘ π_sl ∘ π') '' N₀.carrier = N_raw.carrier
    rw [Set.image_comp, Set.image_comp, hImg_π', hImg_sl, hImg_aff]

  have hBdry_πN₀ : π_N₀ '' N₀.bdryCarrier = N_raw.bdryCarrier := by
    change (π_aff ∘ π_sl ∘ π') '' N₀.bdryCarrier = N_raw.bdryCarrier
    rw [Set.image_comp, Set.image_comp, hBdry_π', hBdry_sl, hBdry_aff]

  have hRef_πN₀ : ∀ t₀' ∈ N₀.tets, ∃ t_r ∈ N_raw.tets, pecsTetRefinesPos π_N₀ t₀' t_r := by
    intro t₀' ht₀'
    obtain ⟨t_sl, ht_sl, hpos1⟩ := hRef_π' t₀' ht₀'
    obtain ⟨t_aff, ht_aff, hpos2⟩ := hRef_sl t_sl ht_sl
    obtain ⟨t_r, ht_r, hpos3⟩ := hRef_aff t_aff ht_aff
    have hpos23 : pecsTetRefinesPos π_c t_sl t_r :=
      hRefinesPos_trans (hAff_aff.1.2.2.1 t_aff ht_aff) hpos2 hpos3
    exact ⟨t_r, ht_r, hRefinesPos_trans (hAff_sl.1.2.2.1 t_sl ht_sl) hpos1 hpos23⟩

  have hBin₀_eq : π' ⁻¹' (π_sl ⁻¹' B_in_aff ∩ N_sl.carrier) ∩ N₀.carrier = B_in₀ := by
    ext w
    simp only [B_in₀, B_in_aff, π_N₀, π_c, Set.mem_inter_iff, Set.mem_preimage,
      LinearMap.comp_apply]
    refine ⟨fun ⟨⟨⟨h1, _⟩, _⟩, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ?_⟩
    exact ⟨⟨⟨h1, hMaps_π_sl (hMaps_π' h4)⟩, hMaps_π' h4⟩, h4⟩

  have hBout₀_eq : π' ⁻¹' (π_sl ⁻¹' B_out_aff ∩ N_sl.carrier) ∩ N₀.carrier = B_out₀ := by
    ext w
    simp only [B_out₀, B_out_aff, π_N₀, π_c, Set.mem_inter_iff, Set.mem_preimage,
      LinearMap.comp_apply]
    refine ⟨fun ⟨⟨⟨h1, _⟩, _⟩, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ?_⟩
    exact ⟨⟨⟨h1, hMaps_π_sl (hMaps_π' h4)⟩, hMaps_π' h4⟩, h4⟩

  have hSep_₀ : IsPECSSepBicollaredSurf N₀ B_in₀ B_out₀ m₀ S_fam₀ ι_fam₀ bic_fam₀ U_in₀ U_out₀ := by
    rwa [hBin₀_eq, hBout₀_eq] at hSep_raw

  have hMu_eq : pecsFamMu S_fam₀ = M₀ := by
    dsimp only [M₀, pecsFamMu]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hBetti : pecsSurfBetti1 (S_fam₀ j) = pecsSurfBetti1 (S_fam_c j) := by
      unfold pecsSurfBetti1
      rw [(hSurf_₀ j).2.2.1]
    simp only [pecsSurfCompMu, hBetti]

  have hOsc_shell : ∀ w ∈ N₀.carrier,
      |pecsPunctureDist (Φ_raw (π_N₀ w)) - pecsLinEval u_shell w| < Δr / 8 := by
    intro w hw
    rcases hw with ⟨t₀', ht₀', hw_t⟩
    have hOsc_v : ∀ v ∈ zhTetFinset t₀',
        |pecsPunctureDist (Φ_raw (π_N₀ w)) - u_shell v| < Δr / 8 := by
      intro v hv
      have hv_t : (Pi.single v (1 : ℝ) : Fin N₀.n → ℝ) ∈ zhSimplexCarrier N₀.n (zhTetFinset t₀') :=
        hSimp_single hv
      have hlt_mesh : ‖π' w - π' (Pi.single v 1)‖ < δ_uc / C_lip :=
        hMesh_π' t₀' ht₀' w hw_t (Pi.single v 1) hv_t
      have hlt_uc : ‖π_N₀ w - π_N₀ (Pi.single v 1)‖ < δ_uc := by
        have hsub_eq : π_N₀ w - π_N₀ (Pi.single v 1) = π_c (π' w - π' (Pi.single v 1)) := by
          simp only [π_N₀, LinearMap.comp_apply, map_sub]
        rw [hsub_eq]
        calc ‖π_c (π' w - π' (Pi.single v 1))‖
            ≤ C_lip * ‖π' w - π' (Pi.single v 1)‖ := hπ_c_lip _
          _ < C_lip * (δ_uc / C_lip) := mul_lt_mul_of_pos_left hlt_mesh hC_lip_pos
          _ = δ_uc := mul_div_cancel₀ δ_uc (ne_of_gt hC_lip_pos)
      have hw_raw : π_N₀ w ∈ N_raw.carrier := hMaps_πN₀ ⟨t₀', ht₀', hw_t⟩
      have hv_raw : π_N₀ (Pi.single v 1) ∈ N_raw.carrier := hMaps_πN₀ ⟨t₀', ht₀', hv_t⟩
      have hdist_lt : dist (pecsPunctureDist (Φ_raw (π_N₀ w))) (u_shell v) < Δr / 8 :=
        hUC_δ (π_N₀ w) hw_raw (π_N₀ (Pi.single v 1)) hv_raw
          (by rwa [dist_eq_norm])
      rwa [Real.dist_eq] at hdist_lt
    have hsum_w : ∑ v ∈ zhTetFinset t₀', w v = 1 := by
      calc ∑ v ∈ zhTetFinset t₀', w v
          = ∑ v : Fin N₀.n, w v :=
            Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw_t.2.2 v hv)
        _ = 1 := hw_t.2.1
    have hsum_ne : ∑ v ∈ zhTetFinset t₀', w v ≠ 0 := by rw [hsum_w]; norm_num
    obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hv₁_pos : 0 < w v₁ := lt_of_le_of_ne (hw_t.1 v₁) (Ne.symm hv₁_ne)
    have hDiff_eq : pecsPunctureDist (Φ_raw (π_N₀ w)) - pecsLinEval u_shell w =
        ∑ v ∈ zhTetFinset t₀', (pecsPunctureDist (Φ_raw (π_N₀ w)) - u_shell v) * w v := by
      have hLin_sub : pecsLinEval u_shell w = ∑ v ∈ zhTetFinset t₀', u_shell v * w v := by
        dsimp only [pecsLinEval]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
        rw [hw_t.2.2 v hv, mul_zero]
      rw [hLin_sub]
      calc pecsPunctureDist (Φ_raw (π_N₀ w)) - ∑ v ∈ zhTetFinset t₀', u_shell v * w v
          = pecsPunctureDist (Φ_raw (π_N₀ w)) * (∑ v ∈ zhTetFinset t₀', w v) -
              ∑ v ∈ zhTetFinset t₀', u_shell v * w v := by rw [hsum_w, mul_one]
        _ = ∑ v ∈ zhTetFinset t₀', pecsPunctureDist (Φ_raw (π_N₀ w)) * w v -
              ∑ v ∈ zhTetFinset t₀', u_shell v * w v := by rw [Finset.mul_sum]
        _ = ∑ v ∈ zhTetFinset t₀',
              (pecsPunctureDist (Φ_raw (π_N₀ w)) - u_shell v) * w v := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [hDiff_eq]
    calc |∑ v ∈ zhTetFinset t₀', (pecsPunctureDist (Φ_raw (π_N₀ w)) - u_shell v) * w v|
        ≤ ∑ v ∈ zhTetFinset t₀', |(pecsPunctureDist (Φ_raw (π_N₀ w)) - u_shell v) * w v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ zhTetFinset t₀', |pecsPunctureDist (Φ_raw (π_N₀ w)) - u_shell v| * w v :=
          Finset.sum_congr rfl (fun v _ => by rw [abs_mul, abs_of_nonneg (hw_t.1 v)])
      _ < ∑ v ∈ zhTetFinset t₀', (Δr / 8) * w v := by
          refine Finset.sum_lt_sum
            (fun v hv => mul_le_mul_of_nonneg_right (le_of_lt (hOsc_v v hv)) (hw_t.1 v))
            ⟨v₁, hv₁_mem, mul_lt_mul_of_pos_right (hOsc_v v₁ hv₁_mem) hv₁_pos⟩
      _ = Δr / 8 := by rw [← Finset.mul_sum, hsum_w, mul_one]

  have hBin₀_lt : ∀ w ∈ B_in₀, pecsLinEval u_shell w < 6 / 64 := by
    intro w ⟨hw_in, hw_c⟩
    have hw_raw : π_N₀ w ∈ N_raw.carrier := hMaps_πN₀ hw_c
    have hev := hEval_Bin (π_N₀ w) hw_in
    have hosc_r := abs_lt.mp (hOsc_raw (π_N₀ w) hw_raw)
    have hosc_s := abs_lt.mp (hOsc_shell w hw_c)
    linarith [hc_in.2, hΔr_le]

  have hBout₀_gt : ∀ w ∈ B_out₀, 11 / 64 < pecsLinEval u_shell w := by
    intro w ⟨hw_out, hw_c⟩
    have hw_raw : π_N₀ w ∈ N_raw.carrier := hMaps_πN₀ hw_c
    have hev := hEval_Bout (π_N₀ w) hw_out
    have hosc_r := abs_lt.mp (hOsc_raw (π_N₀ w) hw_raw)
    have hosc_s := abs_lt.mp (hOsc_shell w hw_c)
    linarith [hc_out.1, hΔr_le]

  have hBic₀_bounds : ∀ j : Fin m₀, ∀ q ∈ (S_fam₀ j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
      pecsLinEval u_shell (bic_fam₀ j q) ∈ Set.Ioo (7 / 64 : ℝ) (10 / 64) := by
    intro j q hq
    have hw_c : bic_fam₀ j q ∈ N₀.carrier :=
      ((hSep_₀.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1 hq).1
    have hw_raw : π_N₀ (bic_fam₀ j q) ∈ N_raw.carrier := hMaps_πN₀ hw_c
    rcases hBic_img j q hq with ⟨⟨u_s, s⟩, ⟨hu_s, hs⟩, hπ'_eq⟩
    have hht := hBic_height_c j u_s hu_s s hs
    rw [hπ'_eq, hu_aff_eval] at hht
    have hht_N₀ : pecsLinEval u_raw (π_N₀ (bic_fam₀ j q)) = c_star + s * ε_star := hht
    have hs_lo : -2 * ε_star ≤ s * ε_star :=
      mul_le_mul_of_nonneg_right hs.1 (le_of_lt hε_star_pos)
    have hs_hi : s * ε_star ≤ 2 * ε_star :=
      mul_le_mul_of_nonneg_right hs.2 (le_of_lt hε_star_pos)
    have hosc_r := abs_lt.mp (hOsc_raw (π_N₀ (bic_fam₀ j q)) hw_raw)
    have hosc_s := abs_lt.mp (hOsc_shell (bic_fam₀ j q) hw_c)
    refine ⟨?_, ?_⟩
    · linarith [hc_star_ioo.1, hε_star_le_1024, hΔr_le, hht_N₀]
    · linarith [hc_star_ioo.2, hε_star_le_1024, hΔr_le, hht_N₀]

  exact ⟨N₀, π_N₀, M₀, u_shell, m₀, S_fam₀, ι_fam₀, bic_fam₀, U_in₀, U_out₀,
    hAff_N₀, hInj_πN₀, hImg_πN₀, hBdry_πN₀, hRef_πN₀,
    hSep_₀, hMu_eq, hOsc_shell, hBin₀_lt, hBout₀_gt, hBic₀_bounds⟩


theorem pecs_star_affine_refinement_orient_align : ∀ (N₀ N_fin : ZHCombMan3)
      (π_fin : (Fin N_fin.n → ℝ) →ₗ[ℝ] (Fin N₀.n → ℝ))
      (B_in B_out : Set (Fin N_fin.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N_fin.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N_fin.n → ℝ))
      (U_in U_out : Set (Fin N_fin.n → ℝ)),
      IsPECSStarAffineMan3 N₀ →
      IsPECSStarAffineMan3 N_fin →
      Set.InjOn π_fin N_fin.carrier →
      π_fin '' N_fin.carrier = N₀.carrier →
      π_fin '' N_fin.bdryCarrier = N₀.bdryCarrier →
      (∀ t' ∈ N_fin.tets, ∃ t ∈ N₀.tets,
        π_fin '' zhSimplexCarrier N_fin.n (zhTetFinset t') ⊆
          zhSimplexCarrier N₀.n (zhTetFinset t)) →
      IsPECSSepBicollaredSurf N_fin B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      ∃ tets_pos : List (Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n),
        let N_pos : ZHCombMan3 := { n := N_fin.n, tets := tets_pos }
        N_pos.carrier = N_fin.carrier ∧
        N_pos.bdryCarrier = N_fin.bdryCarrier ∧
        (∀ u : Fin N_fin.n, N_pos.closedStar u = N_fin.closedStar u) ∧
        IsPECSStarAffineMan3 N_pos ∧
        IsPECSSepBicollaredSurf N_pos B_in B_out m S_fam ι_fam bic_fam U_in U_out ∧
        (∀ t'' ∈ N_pos.tets, ∃ t ∈ N₀.tets, pecsTetRefinesPos π_fin t'' t) :=
by
  classical
  intro N₀ N_fin π_fin B_in B_out m S_fam ι_fam bic_fam U_in U_out
    hAff₀ hAff_fin hInj _hImg _hBdry hRef hSep

  
  let revTet : ∀ {α : Type}, α × α × α × α → α × α × α × α :=
    fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1)

  have hRevFinset : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      zhTetFinset (revTet t) = zhTetFinset t := by
    intro n t
    ext x
    simp [zhTetFinset, revTet]
    tauto

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun i hi => hws i (fun h => hi (hsub h))⟩

  have hPiSingleSum : ∀ {n : ℕ} (v : Fin n) (c : ℝ),
      (∑ i : Fin n, (Pi.single v c : Fin n → ℝ) i) = c := by
    intro n v c
    rw [Finset.sum_eq_single v
      (fun i _ hi => by simp only [Pi.single_apply, hi, ↓reduceIte])
      (fun hv => absurd (Finset.mem_univ v) hv)]
    simp only [Pi.single_apply, ↓reduceIte]

  have hPiSingleNonneg : ∀ {n : ℕ} (v : Fin n) (i : Fin n),
      0 ≤ (Pi.single v (1 : ℝ) : Fin n → ℝ) i := by
    intro n v i
    rw [Pi.single_apply]
    split_ifs <;> norm_num

  have hSingle_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨hPiSingleNonneg v, hPiSingleSum v 1, ?_⟩
    intro i hi
    have hne : i ≠ v := fun h => hi (h ▸ hv)
    simp only [Pi.single_apply, hne, ↓reduceIte]

  have hConv3_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {x y z : Fin n}
      {cx cy cz : ℝ},
      x ∈ s → y ∈ s → z ∈ s →
      0 ≤ cx → 0 ≤ cy → 0 ≤ cz → cx + cy + cz = 1 →
      cx • Pi.single x (1 : ℝ) + cy • Pi.single y (1 : ℝ) + cz • Pi.single z (1 : ℝ) ∈
        zhSimplexCarrier n s := by
    intro n s x y z cx cy cz hx hy hz hcx hcy hcz hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hPiSingleNonneg x i, hPiSingleNonneg y i, hPiSingleNonneg z i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hPiSingleSum]
      linarith
    · intro i hi
      have hnx : i ≠ x := fun h => hi (h ▸ hx)
      have hny : i ≠ y := fun h => hi (h ▸ hy)
      have hnz : i ≠ z := fun h => hi (h ▸ hz)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hnx, hny, hnz, ↓reduceIte, mul_zero, add_zero]

  have hConv4_mem : ∀ {n : ℕ} {s : Finset (Fin n)} {v₀ v₁ v₂ v₃ : Fin n}
      {c₀ c₁ c₂ c₃ : ℝ},
      v₀ ∈ s → v₁ ∈ s → v₂ ∈ s → v₃ ∈ s →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
      c₀ • Pi.single v₀ (1 : ℝ) + c₁ • Pi.single v₁ (1 : ℝ) +
        c₂ • Pi.single v₂ (1 : ℝ) + c₃ • Pi.single v₃ (1 : ℝ) ∈
        zhSimplexCarrier n s := by
    intro n s v₀ v₁ v₂ v₃ c₀ c₁ c₂ c₃ hv₀ hv₁ hv₂ hv₃ hc₀ hc₁ hc₂ hc₃ hsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hPiSingleNonneg v₀ i, hPiSingleNonneg v₁ i,
        hPiSingleNonneg v₂ i, hPiSingleNonneg v₃ i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hPiSingleSum]
      linarith
    · intro i hi
      have hn0 : i ≠ v₀ := fun h => hi (h ▸ hv₀)
      have hn1 : i ≠ v₁ := fun h => hi (h ▸ hv₁)
      have hn2 : i ≠ v₂ := fun h => hi (h ▸ hv₂)
      have hn3 : i ≠ v₃ := fun h => hi (h ▸ hv₃)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hn0, hn1, hn2, hn3, ↓reduceIte, mul_zero, add_zero]

  have hCard4_ne12 : ∀ {n : ℕ} (a b c d : Fin n),
      ({a, b, c, d} : Finset (Fin n)).card = 4 → a ≠ b := by
    rintro n a b c d h rfl
    have h1 : ({a, a, c, d} : Finset (Fin n)) = {a, c, d} := by ext x; simp
    rw [h1] at h
    have h2 := Finset.card_insert_le a ({c, d} : Finset (Fin n))
    have h3 := Finset.card_insert_le c ({d} : Finset (Fin n))
    simp only [Finset.card_singleton] at h3
    omega

  have hCard4_distinct : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro n t h
    refine ⟨hCard4_ne12 t.1 t.2.1 t.2.2.1 t.2.2.2 h,
      hCard4_ne12 t.1 t.2.2.1 t.2.1 t.2.2.2 (by convert h using 2; ext x; simp [zhTetFinset]; tauto),
      hCard4_ne12 t.1 t.2.2.2 t.2.1 t.2.2.1 (by convert h using 2; ext x; simp [zhTetFinset]; tauto),
      hCard4_ne12 t.2.1 t.2.2.1 t.1 t.2.2.2 (by convert h using 2; ext x; simp [zhTetFinset]; tauto),
      hCard4_ne12 t.2.1 t.2.2.2 t.1 t.2.2.1 (by convert h using 2; ext x; simp [zhTetFinset]; tauto),
      hCard4_ne12 t.2.2.1 t.2.2.2 t.1 t.2.1 (by convert h using 2; ext x; simp [zhTetFinset]; tauto)⟩

  have hTet_diff_eq : ∀ {b : ℕ} {t : Fin b × Fin b × Fin b × Fin b},
      (zhTetFinset t).card = 4 →
      ∀ {z w : Fin b → ℝ},
        z ∈ zhSimplexCarrier b (zhTetFinset t) →
        w ∈ zhSimplexCarrier b (zhTetFinset t) →
        z - w =
          (z t.2.1 - w t.2.1) • (Pi.single t.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
          (z t.2.2.1 - w t.2.2.1) • (Pi.single t.2.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
          (z t.2.2.2 - w t.2.2.2) • (Pi.single t.2.2.2 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) := by
    intro b t ht4 z w hz hw
    rcases hCard4_distinct t ht4 with ⟨h01, h02, h03, h12, h13, h23⟩
    have hsum4 : ∀ u : Fin b → ℝ, u ∈ zhSimplexCarrier b (zhTetFinset t) →
        u t.1 + u t.2.1 + u t.2.2.1 + u t.2.2.2 = 1 := by
      intro u hu
      have hsub : ∑ i ∈ zhTetFinset t, u i = ∑ i : Fin b, u i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu.2.2 i hi)
      rw [hu.2.1] at hsub
      dsimp only [zhTetFinset] at hsub
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hsub
      linarith
    have hz4 := hsum4 z hz
    have hw4 := hsum4 w hw
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i = t.1
    · subst hi0
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
        Pi.single_eq_of_ne h03]
      linarith
    · by_cases hi1 : i = t.2.1
      · subst hi1
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h01),
          Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
        ring
      · by_cases hi2 : i = t.2.2.1
        · subst hi2
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h02),
            Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23]
          ring
        · by_cases hi3 : i = t.2.2.2
          · subst hi3
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h03),
              Pi.single_eq_of_ne (Ne.symm h13), Pi.single_eq_of_ne (Ne.symm h23)]
            ring
          · have hnot : i ∉ zhTetFinset t := by
              simp [zhTetFinset, hi0, hi1, hi2, hi3]
            rw [hz.2.2 i hnot, hw.2.2 i hnot]
            simp only [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
              Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
            ring

  
  have hDetL_ne_zero : ∀ {a : ℕ} (L : (Fin a → ℝ) →ₗ[ℝ] R3)
      (t : Fin a × Fin a × Fin a × Fin a),
      (zhTetFinset t).card = 4 →
      Set.InjOn L (zhSimplexCarrier a (zhTetFinset t)) →
      pkstTetDetL L t ≠ 0 := by
    intro a L t ht4 hInjL hdet0
    rcases hCard4_distinct t ht4 with ⟨h01, h02, h03, h12, h13, h23⟩
    let d₁ : R3 := L (Pi.single t.2.1 1) - L (Pi.single t.1 1)
    let d₂ : R3 := L (Pi.single t.2.2.1 1) - L (Pi.single t.1 1)
    let d₃ : R3 := L (Pi.single t.2.2.2 1) - L (Pi.single t.1 1)
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => if j = 0 then d₁ i else if j = 1 then d₂ i else d₃ i
    have hMdet : M.det = 0 := by
      rw [Matrix.det_fin_three]
      dsimp only [M]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      change pkstTetDetL L t = 0 at hdet0
      dsimp only [pkstTetDetL, det3Vec] at hdet0
      dsimp only [d₁, d₂, d₃]
      linarith
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
    have hcomb_coord : ∀ k : Fin 3, c 0 * d₁ k + c 1 * d₂ k + c 2 * d₃ k = 0 := by
      intro k
      have hk := congr_fun hMc k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, Pi.zero_apply] at hk
      linarith
    have hcomb : c 0 • d₁ + c 1 • d₂ + c 2 • d₃ = 0 := by
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      exact hcomb_coord k
    let D : ℝ := 8 * (1 + |c 0| + |c 1| + |c 2|)
    have hD_pos : 0 < D := by
      dsimp only [D]
      positivity
    let α : ℝ := 1 / D
    have hα_pos : 0 < α := one_div_pos.mpr hD_pos
    have hα_bound : α * (|c 0| + |c 1| + |c 2|) ≤ 1 / 8 := by
      dsimp only [α, D]
      rw [one_div_mul_eq_div, div_le_iff₀ hD_pos]
      dsimp only [D]
      linarith [abs_nonneg (c 0), abs_nonneg (c 1), abs_nonneg (c 2)]
    have hc0_abs : -|c 0| ≤ c 0 ∧ c 0 ≤ |c 0| := ⟨neg_abs_le _, le_abs_self _⟩
    have hc1_abs : -|c 1| ≤ c 1 ∧ c 1 ≤ |c 1| := ⟨neg_abs_le _, le_abs_self _⟩
    have hc2_abs : -|c 2| ≤ c 2 ∧ c 2 ≤ |c 2| := ⟨neg_abs_le _, le_abs_self _⟩
    have ht_mem : t.1 ∈ zhTetFinset t ∧ t.2.1 ∈ zhTetFinset t ∧
        t.2.2.1 ∈ zhTetFinset t ∧ t.2.2.2 ∈ zhTetFinset t := by
      simp [zhTetFinset]
    let w_neg : Fin a → ℝ :=
      (1 / 4 : ℝ) • Pi.single t.1 (1 : ℝ) + (1 / 4 : ℝ) • Pi.single t.2.1 (1 : ℝ) +
      (1 / 4 : ℝ) • Pi.single t.2.2.1 (1 : ℝ) + (1 / 4 : ℝ) • Pi.single t.2.2.2 (1 : ℝ)
    let w_pos : Fin a → ℝ :=
      (1 / 4 - α * (c 0 + c 1 + c 2)) • Pi.single t.1 (1 : ℝ) +
      (1 / 4 + α * c 0) • Pi.single t.2.1 (1 : ℝ) +
      (1 / 4 + α * c 1) • Pi.single t.2.2.1 (1 : ℝ) +
      (1 / 4 + α * c 2) • Pi.single t.2.2.2 (1 : ℝ)
    have hw_neg_mem : w_neg ∈ zhSimplexCarrier a (zhTetFinset t) :=
      hConv4_mem ht_mem.1 ht_mem.2.1 ht_mem.2.2.1 ht_mem.2.2.2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hw_pos_mem : w_pos ∈ zhSimplexCarrier a (zhTetFinset t) :=
      hConv4_mem ht_mem.1 ht_mem.2.1 ht_mem.2.2.1 ht_mem.2.2.2
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by ring)
    have hw_diff : w_pos - w_neg =
        (α * c 0) • (Pi.single t.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
        (α * c 1) • (Pi.single t.2.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) +
        (α * c 2) • (Pi.single t.2.2.2 (1 : ℝ) - Pi.single t.1 (1 : ℝ)) := by
      ext i
      dsimp only [w_pos, w_neg]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hL_eq : L w_pos = L w_neg := by
      have hsub : L w_pos - L w_neg = 0 := by
        rw [← map_sub, hw_diff, map_add, map_add, map_smul, map_smul, map_smul,
            map_sub, map_sub, map_sub]
        change (α * c 0) • d₁ + (α * c 1) • d₂ + (α * c 2) • d₃ = 0
        rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, hcomb, smul_zero]
      exact sub_eq_zero.mp hsub
    have hw_eq : w_pos = w_neg := hInjL hw_pos_mem hw_neg_mem hL_eq
    have hw_sub0 : w_pos - w_neg = 0 := sub_eq_zero.mpr hw_eq
    have hc0 : c 0 = 0 := by
      have hv := congr_fun hw_sub0 t.2.1
      rw [hw_diff] at hv
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h01),
        Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13] at hv
      nlinarith
    have hc1 : c 1 = 0 := by
      have hv := congr_fun hw_sub0 t.2.2.1
      rw [hw_diff] at hv
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h02),
        Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23] at hv
      nlinarith
    have hc2 : c 2 = 0 := by
      have hv := congr_fun hw_sub0 t.2.2.2
      rw [hw_diff] at hv
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h03),
        Pi.single_eq_of_ne (Ne.symm h13), Pi.single_eq_of_ne (Ne.symm h23)] at hv
      nlinarith
    apply hc_ne
    ext k
    fin_cases k
    · exact hc0
    · exact hc1
    · exact hc2

  let tetCoordLin : ∀ {b : ℕ} (t : Fin b × Fin b × Fin b × Fin b),
      (Fin b → ℝ) →ₗ[ℝ] R3 :=
    fun t =>
      { toFun := fun w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3]
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3] }

  let tetJac : ∀ {a b : ℕ},
      ((Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) →
      (Fin a × Fin a × Fin a × Fin a) →
      (Fin b × Fin b × Fin b × Fin b) → ℝ :=
    fun π t' t => pkstTetDetL ((tetCoordLin t).comp π) t'

  have hCoordInj : ∀ {b : ℕ} {t : Fin b × Fin b × Fin b × Fin b},
      (zhTetFinset t).card = 4 →
      Set.InjOn (tetCoordLin t) (zhSimplexCarrier b (zhTetFinset t)) := by
    intro b t ht4 z hz w hw hEq
    have h0 : (tetCoordLin t z) 0 = (tetCoordLin t w) 0 := by rw [hEq]
    have h1 : (tetCoordLin t z) 1 = (tetCoordLin t w) 1 := by rw [hEq]
    have h2 : (tetCoordLin t z) 2 = (tetCoordLin t w) 2 := by rw [hEq]
    simp only [tetCoordLin, LinearMap.coe_mk, AddHom.coe_mk, BraidClosure.mkR3] at h0 h1 h2
    have hdiff := hTet_diff_eq ht4 hz hw
    have hs1 : z t.2.1 - w t.2.1 = 0 := sub_eq_zero.mpr h0
    have hs2 : z t.2.2.1 - w t.2.2.1 = 0 := sub_eq_zero.mpr h1
    have hs3 : z t.2.2.2 - w t.2.2.2 = 0 := sub_eq_zero.mpr h2
    rw [hs1, hs2, hs3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hdiff
    exact sub_eq_zero.mp hdiff

  have hJac_ne_zero : ∀ {t' : Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n}
      {t : Fin N₀.n × Fin N₀.n × Fin N₀.n × Fin N₀.n},
      (zhTetFinset t').card = 4 →
      (zhTetFinset t).card = 4 →
      Set.InjOn π_fin (zhSimplexCarrier N_fin.n (zhTetFinset t')) →
      π_fin '' zhSimplexCarrier N_fin.n (zhTetFinset t') ⊆
        zhSimplexCarrier N₀.n (zhTetFinset t) →
      tetJac π_fin t' t ≠ 0 := by
    intro t' t ht'4 ht4 hInj_t' hSub
    apply hDetL_ne_zero ((tetCoordLin t).comp π_fin) t' ht'4
    exact (hCoordInj ht4).comp hInj_t' (Set.mapsTo_iff_image_subset.mpr hSub)

  have hJac_rev : ∀ (t' : Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n)
      (t : Fin N₀.n × Fin N₀.n × Fin N₀.n × Fin N₀.n),
      tetJac π_fin (revTet t') t = - tetJac π_fin t' t := by
    intro t' t
    dsimp only [tetJac, pkstTetDetL, revTet, det3Vec]
    ring

  have hChain : ∀ {t' : Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n}
      {t : Fin N₀.n × Fin N₀.n × Fin N₀.n × Fin N₀.n}
      (L : (Fin N₀.n → ℝ) →ₗ[ℝ] R3),
      (zhTetFinset t).card = 4 →
      π_fin '' zhSimplexCarrier N_fin.n (zhTetFinset t') ⊆
        zhSimplexCarrier N₀.n (zhTetFinset t) →
      pkstTetDetL (L.comp π_fin) t' = pkstTetDetL L t * tetJac π_fin t' t := by
    intro t' t L ht4 hSub
    have hmem : ∀ v ∈ zhTetFinset t',
        π_fin (Pi.single v (1 : ℝ)) ∈ zhSimplexCarrier N₀.n (zhTetFinset t) :=
      fun v hv => hSub ⟨Pi.single v 1, hSingle_mem hv, rfl⟩
    have hz0 := hmem t'.1 (by simp [zhTetFinset])
    have hz1 := hmem t'.2.1 (by simp [zhTetFinset])
    have hz2 := hmem t'.2.2.1 (by simp [zhTetFinset])
    have hz3 := hmem t'.2.2.2 (by simp [zhTetFinset])
    let U₁ : R3 := L (Pi.single t.2.1 1) - L (Pi.single t.1 1)
    let U₂ : R3 := L (Pi.single t.2.2.1 1) - L (Pi.single t.1 1)
    let U₃ : R3 := L (Pi.single t.2.2.2 1) - L (Pi.single t.1 1)
    have hexp : ∀ {z : Fin N₀.n → ℝ}, z ∈ zhSimplexCarrier N₀.n (zhTetFinset t) →
        L z - L (Pi.single t'.1 1 |> π_fin) =
          ((tetCoordLin t z - tetCoordLin t (π_fin (Pi.single t'.1 1))) 0) • U₁ +
          ((tetCoordLin t z - tetCoordLin t (π_fin (Pi.single t'.1 1))) 1) • U₂ +
          ((tetCoordLin t z - tetCoordLin t (π_fin (Pi.single t'.1 1))) 2) • U₃ := by
      intro z hz
      rw [← map_sub, hTet_diff_eq ht4 hz hz0,
          map_add, map_add, map_smul, map_smul, map_smul,
          map_sub, map_sub, map_sub]
      simp [tetCoordLin, BraidClosure.mkR3, U₁, U₂, U₃]
    let Q₁ : R3 := tetCoordLin t (π_fin (Pi.single t'.2.1 1)) - tetCoordLin t (π_fin (Pi.single t'.1 1))
    let Q₂ : R3 := tetCoordLin t (π_fin (Pi.single t'.2.2.1 1)) - tetCoordLin t (π_fin (Pi.single t'.1 1))
    let Q₃ : R3 := tetCoordLin t (π_fin (Pi.single t'.2.2.2 1)) - tetCoordLin t (π_fin (Pi.single t'.1 1))
    have e1 : L (π_fin (Pi.single t'.2.1 1)) - L (π_fin (Pi.single t'.1 1)) =
        Q₁ 0 • U₁ + Q₁ 1 • U₂ + Q₁ 2 • U₃ := hexp hz1
    have e2 : L (π_fin (Pi.single t'.2.2.1 1)) - L (π_fin (Pi.single t'.1 1)) =
        Q₂ 0 • U₁ + Q₂ 1 • U₂ + Q₂ 2 • U₃ := hexp hz2
    have e3 : L (π_fin (Pi.single t'.2.2.2 1)) - L (π_fin (Pi.single t'.1 1)) =
        Q₃ 0 • U₁ + Q₃ 1 • U₂ + Q₃ 2 • U₃ := hexp hz3
    dsimp only [pkstTetDetL, tetJac, LinearMap.comp_apply]
    rw [e1, e2, e3]
    change det3Vec (Q₁ 0 • U₁ + Q₁ 1 • U₂ + Q₁ 2 • U₃)
        (Q₂ 0 • U₁ + Q₂ 1 • U₂ + Q₂ 2 • U₃)
        (Q₃ 0 • U₁ + Q₃ 1 • U₂ + Q₃ 2 • U₃) =
      det3Vec U₁ U₂ U₃ * det3Vec Q₁ Q₂ Q₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  
  have hFaceDim : ∀ (f' : Finset (Fin N_fin.n)) (s₁ s₂ : Finset (Fin N₀.n)),
      3 ≤ f'.card →
      Set.InjOn π_fin (zhSimplexCarrier N_fin.n f') →
      π_fin '' zhSimplexCarrier N_fin.n f' ⊆ zhSimplexCarrier N₀.n s₁ →
      π_fin '' zhSimplexCarrier N_fin.n f' ⊆ zhSimplexCarrier N₀.n s₂ →
      3 ≤ (s₁ ∩ s₂).card := by
    intro f' s₁ s₂ hf'3 hInjf' hSub1 hSub2
    let S := s₁ ∩ s₂
    obtain ⟨f₀, hf₀_sub, hf₀_card⟩ := Finset.exists_subset_card_eq hf'3
    rcases Finset.card_eq_three.mp hf₀_card with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have hSub_f₀ : zhSimplexCarrier N_fin.n {x, y, z} ⊆ zhSimplexCarrier N_fin.n f' :=
      hSimp_mono hf₀_sub
    have hInj0 : Set.InjOn π_fin (zhSimplexCarrier N_fin.n {x, y, z}) :=
      hInjf'.mono hSub_f₀
    have hMapS : ∀ w ∈ zhSimplexCarrier N_fin.n {x, y, z},
        π_fin w ∈ zhSimplexCarrier N₀.n S := by
      intro w hw
      have hw1 : π_fin w ∈ zhSimplexCarrier N₀.n s₁ := hSub1 ⟨w, hSub_f₀ hw, rfl⟩
      have hw2 : π_fin w ∈ zhSimplexCarrier N₀.n s₂ := hSub2 ⟨w, hSub_f₀ hw, rfl⟩
      refine ⟨hw1.1, hw1.2.1, fun i hi => ?_⟩
      by_cases hi1 : i ∈ s₁
      · exact hw2.2.2 i (fun hi2 => hi (Finset.mem_inter.mpr ⟨hi1, hi2⟩))
      · exact hw1.2.2 i hi1
    have hx_mem : Pi.single x (1 : ℝ) ∈ zhSimplexCarrier N_fin.n {x, y, z} :=
      hSingle_mem (by simp)
    have hy_mem : Pi.single y (1 : ℝ) ∈ zhSimplexCarrier N_fin.n {x, y, z} :=
      hSingle_mem (by simp)
    by_contra hlt
    change ¬ 3 ≤ S.card at hlt
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero] at hc0
      have hpx := hMapS _ hx_mem
      rw [hc0] at hpx
      have hsum := hpx.2.1
      have hzero : ∀ i : Fin N₀.n, π_fin (Pi.single x 1) i = 0 :=
        fun i => hpx.2.2 i (Finset.notMem_empty i)
      simp only [hzero, Finset.sum_const_zero] at hsum
      norm_num at hsum
    · rcases Finset.card_eq_one.mp hc1 with ⟨v₀, hv₀⟩
      have huniq : ∀ u ∈ zhSimplexCarrier N₀.n S, u = Pi.single v₀ (1 : ℝ) := by
        intro u hu
        rw [hv₀] at hu
        have hsum := hu.2.1
        rw [Finset.sum_eq_single v₀
          (fun i _ hi => hu.2.2 i (Finset.notMem_singleton.mpr hi))
          (fun h => absurd (Finset.mem_univ v₀) h)] at hsum
        ext i
        by_cases hi : i = v₀
        · subst hi; simp [hsum]
        · rw [hu.2.2 i (Finset.notMem_singleton.mpr hi), Pi.single_eq_of_ne hi]
      have hEqπ : π_fin (Pi.single x 1) = π_fin (Pi.single y 1) := by
        rw [huniq _ (hMapS _ hx_mem), huniq _ (hMapS _ hy_mem)]
      have hEqSingle := hInj0 hx_mem hy_mem hEqπ
      have h10 := congr_fun hEqSingle x
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at h10
      norm_num at h10
    · rcases Finset.card_eq_two.mp hc2 with ⟨v₀, v₁, hv01, hvS⟩
      have huniq2 : ∀ {u₁ u₂ : Fin N₀.n → ℝ},
          u₁ ∈ zhSimplexCarrier N₀.n S →
          u₂ ∈ zhSimplexCarrier N₀.n S →
          u₁ v₁ = u₂ v₁ → u₁ = u₂ := by
        intro u₁ u₂ hu₁ hu₂ heq1
        have hsum_s : ∀ u ∈ zhSimplexCarrier N₀.n S, u v₀ + u v₁ = 1 := by
          intro u hu
          have hs := Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hu.2.2 i hi)
          rw [hu.2.1, hvS, Finset.sum_insert (Finset.notMem_singleton.mpr hv01),
              Finset.sum_singleton] at hs
          exact hs
        have h00 := hsum_s u₁ hu₁
        have h02 := hsum_s u₂ hu₂
        ext i
        by_cases hi0 : i = v₀
        · subst hi0; linarith
        · by_cases hi1 : i = v₁
          · subst hi1; exact heq1
          · have hnot : i ∉ S := by rw [hvS]; simp [hi0, hi1]
            rw [hu₁.2.2 i hnot, hu₂.2.2 i hnot]
      let dy : ℝ := π_fin (Pi.single y 1) v₁ - π_fin (Pi.single x 1) v₁
      let dz : ℝ := π_fin (Pi.single z 1) v₁ - π_fin (Pi.single x 1) v₁
      let αy : ℝ := if dy = 0 then 1 else -dz
      let αz : ℝ := if dy = 0 then 0 else dy
      have hker : αy * dy + αz * dz = 0 := by
        dsimp only [αy, αz]
        split_ifs with hdy
        · simp [hdy]
        · ring
      have hα_ne : αy ≠ 0 ∨ αz ≠ 0 := by
        dsimp only [αy, αz]
        split_ifs with hdy
        · left; norm_num
        · right; exact hdy
      let D2 : ℝ := 6 * (1 + |αy| + |αz|)
      have hD2_pos : 0 < D2 := by dsimp only [D2]; positivity
      let ε2 : ℝ := 1 / D2
      have hε2_pos : 0 < ε2 := one_div_pos.mpr hD2_pos
      have hε2_bound : ε2 * (|αy| + |αz|) ≤ 1 / 6 := by
        dsimp only [ε2, D2]
        rw [one_div_mul_eq_div, div_le_iff₀ hD2_pos]
        dsimp only [D2]
        linarith [abs_nonneg αy, abs_nonneg αz]
      have hαy_abs : -|αy| ≤ αy ∧ αy ≤ |αy| := ⟨neg_abs_le _, le_abs_self _⟩
      have hαz_abs : -|αz| ≤ αz ∧ αz ≤ |αz| := ⟨neg_abs_le _, le_abs_self _⟩
      let w₀ : Fin N_fin.n → ℝ :=
        (1 / 3 : ℝ) • Pi.single x (1 : ℝ) + (1 / 3 : ℝ) • Pi.single y (1 : ℝ) +
        (1 / 3 : ℝ) • Pi.single z (1 : ℝ)
      let w₁ : Fin N_fin.n → ℝ :=
        (1 / 3 - ε2 * (αy + αz)) • Pi.single x (1 : ℝ) +
        (1 / 3 + ε2 * αy) • Pi.single y (1 : ℝ) +
        (1 / 3 + ε2 * αz) • Pi.single z (1 : ℝ)
      have hw₀_mem : w₀ ∈ zhSimplexCarrier N_fin.n {x, y, z} :=
        hConv3_mem (by simp) (by simp) (by simp)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hw₁_mem : w₁ ∈ zhSimplexCarrier N_fin.n {x, y, z} :=
        hConv3_mem (by simp) (by simp) (by simp)
          (by nlinarith) (by nlinarith) (by nlinarith) (by ring)
      have hπ_v1 : π_fin w₁ v₁ = π_fin w₀ v₁ := by
        have hw_sub : w₁ - w₀ =
            (ε2 * αy) • (Pi.single y (1 : ℝ) - Pi.single x (1 : ℝ)) +
            (ε2 * αz) • (Pi.single z (1 : ℝ) - Pi.single x (1 : ℝ)) := by
          ext i
          dsimp only [w₁, w₀]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hsub_v1 : (π_fin w₁ - π_fin w₀) v₁ = 0 := by
          rw [← map_sub, hw_sub, map_add, map_smul, map_smul, map_sub, map_sub]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          change (ε2 * αy) * dy + (ε2 * αz) * dz = 0
          calc (ε2 * αy) * dy + (ε2 * αz) * dz
              = ε2 * (αy * dy + αz * dz) := by ring
            _ = 0 := by rw [hker, mul_zero]
        linarith [show (π_fin w₁ - π_fin w₀) v₁ = π_fin w₁ v₁ - π_fin w₀ v₁ from rfl]
      have hπ_eq : π_fin w₁ = π_fin w₀ :=
        huniq2 (hMapS _ hw₁_mem) (hMapS _ hw₀_mem) hπ_v1
      have hw_eq : w₁ = w₀ := hInj0 hw₁_mem hw₀_mem hπ_eq
      rcases hα_ne with hαy_ne | hαz_ne
      · have hvy := congr_fun hw_eq y
        dsimp only [w₁, w₀] at hvy
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hxy), Pi.single_eq_of_ne hyz] at hvy
        have hmul0 : ε2 * αy = 0 := by linarith
        exact hαy_ne ((mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hε2_pos))
      · have hvz := congr_fun hw_eq z
        dsimp only [w₁, w₀] at hvz
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hxz), Pi.single_eq_of_ne (Ne.symm hyz)] at hvz
        have hmul0 : ε2 * αz = 0 := by linarith
        exact hαz_ne ((mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hε2_pos))

  
  have hPerm3 : ∀ {n : ℕ} (x y z a b c : Fin n),
      a ≠ b → a ≠ c → b ≠ c →
      (a = x ∨ a = y ∨ a = z) →
      (b = x ∨ b = y ∨ b = z) →
      (c = x ∨ c = y ∨ c = z) →
      zhEvenCycle3 x y z a b c = true ∨ zhEvenCycle3 x y z a c b = true := by
    intro n x y z a b c hab hac hbc ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | simp only [zhEvenCycle3, decide_eq_true_eq, and_self, true_or, or_true]

  have hDetCyc : ∀ A B C D : R3,
      det3Vec (C - B) (A - B) (D - B) = det3Vec (B - A) (C - A) (D - A) := by
    intro A B C D
    simp only [det3Vec, PiLp.sub_apply]
    ring

  have hDetSlot : ∀ P₀ P₁ P₂ P₃ : R3,
      det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) = - det3Vec (P₂ - P₁) (P₃ - P₁) (P₀ - P₁) ∧
      det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) = - det3Vec (P₃ - P₀) (P₂ - P₀) (P₁ - P₀) ∧
      det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) = - det3Vec (P₁ - P₀) (P₃ - P₀) (P₂ - P₀) ∧
      det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) = - det3Vec (P₂ - P₀) (P₁ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [det3Vec, PiLp.sub_apply]; ring)

  have hDetEven : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3) (X Y Z D x y z : Fin n),
      zhEvenCycle3 X Y Z x y z = true →
      det3Vec (L (Pi.single y 1) - L (Pi.single x 1))
              (L (Pi.single z 1) - L (Pi.single x 1))
              (L (Pi.single D 1) - L (Pi.single x 1)) =
      det3Vec (L (Pi.single Y 1) - L (Pi.single X 1))
              (L (Pi.single Z 1) - L (Pi.single X 1))
              (L (Pi.single D 1) - L (Pi.single X 1)) := by
    intro n L X Y Z D x y z hEv
    simp only [zhEvenCycle3, decide_eq_true_eq] at hEv
    rcases hEv with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    · rw [hx, hy, hz]
    · rw [hx, hy, hz]
      exact hDetCyc (L (Pi.single X 1)) (L (Pi.single Y 1)) (L (Pi.single Z 1)) (L (Pi.single D 1))
    · rw [hx, hy, hz]
      exact (hDetCyc (L (Pi.single Y 1)) (L (Pi.single Z 1)) (L (Pi.single X 1))
        (L (Pi.single D 1))).trans
        (hDetCyc (L (Pi.single X 1)) (L (Pi.single Y 1)) (L (Pi.single Z 1)) (L (Pi.single D 1)))

  have hEvenNe : ∀ {n : ℕ} {X Y Z x y z d : Fin n},
      zhEvenCycle3 X Y Z x y z = true →
      d ≠ x → d ≠ y → d ≠ z →
      d ≠ X ∧ d ≠ Y ∧ d ≠ Z := by
    intro n X Y Z x y z d hEv hdx hdy hdz
    simp only [zhEvenCycle3, decide_eq_true_eq] at hEv
    rcases hEv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hdx, hdy, hdz⟩
    · exact ⟨hdz, hdx, hdy⟩
    · exact ⟨hdy, hdz, hdx⟩

  have hFaceDet : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (t : Fin n × Fin n × Fin n × Fin n) (x y z d : Fin n),
      zhTetHasOrientedFace t x y z = true →
      d ∈ zhTetFinset t → d ≠ x → d ≠ y → d ≠ z →
      pkstTetDetL L t =
        - det3Vec (L (Pi.single y 1) - L (Pi.single x 1))
                  (L (Pi.single z 1) - L (Pi.single x 1))
                  (L (Pi.single d 1) - L (Pi.single x 1)) := by
    intro n L t x y z d hFace hd hdx hdy hdz
    have hSlot := hDetSlot (L (Pi.single t.1 1)) (L (Pi.single t.2.1 1))
      (L (Pi.single t.2.2.1 1)) (L (Pi.single t.2.2.2 1))
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hFace
    dsimp only [pkstTetDetL]
    rcases hFace with ((h1 | h2) | h3) | h4
    · rcases hEvenNe h1 hdx hdy hdz with ⟨hn1, hn2, hn3⟩
      have hd0 : d = t.1 := by
        rcases hd with h | h | h | h
        · exact h
        · exact absurd h hn1
        · exact absurd h hn2
        · exact absurd h hn3
      rw [hd0, hDetEven L t.2.1 t.2.2.1 t.2.2.2 t.1 x y z h1]
      exact hSlot.1
    · rcases hEvenNe h2 hdx hdy hdz with ⟨hn0, hn3, hn2⟩
      have hd1 : d = t.2.1 := by
        rcases hd with h | h | h | h
        · exact absurd h hn0
        · exact h
        · exact absurd h hn2
        · exact absurd h hn3
      rw [hd1, hDetEven L t.1 t.2.2.2 t.2.2.1 t.2.1 x y z h2]
      exact hSlot.2.1
    · rcases hEvenNe h3 hdx hdy hdz with ⟨hn0, hn1, hn3⟩
      have hd2 : d = t.2.2.1 := by
        rcases hd with h | h | h | h
        · exact absurd h hn0
        · exact absurd h hn1
        · exact h
        · exact absurd h hn3
      rw [hd2, hDetEven L t.1 t.2.1 t.2.2.2 t.2.2.1 x y z h3]
      exact hSlot.2.2.1
    · rcases hEvenNe h4 hdx hdy hdz with ⟨hn0, hn2, hn1⟩
      have hd3 : d = t.2.2.2 := by
        rcases hd with h | h | h | h
        · exact absurd h hn0
        · exact absurd h hn1
        · exact absurd h hn2
        · exact h
      rw [hd3, hDetEven L t.1 t.2.2.1 t.2.1 t.2.2.2 x y z h4]
      exact hSlot.2.2.2

  have hFaceExhaust : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (a b c d : Fin n),
      zhTetFinset t = {a, b, c, d} →
      a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
      zhTetHasOrientedFace t a b c = true ∨ zhTetHasOrientedFace t a c b = true := by
    intro n t a b c d ht hab hac hbc hda hdb hdc
    have hd_mem : d ∈ zhTetFinset t := by rw [ht]; simp
    have ha_mem : a ∈ zhTetFinset t := by rw [ht]; simp
    have hb_mem : b ∈ zhTetFinset t := by rw [ht]; simp
    have hc_mem : c ∈ zhTetFinset t := by rw [ht]; simp
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hd_mem ha_mem hb_mem hc_mem
    rcases hd_mem with hd0 | hd1 | hd2 | hd3
    · have ha' : a = t.2.1 ∨ a = t.2.2.1 ∨ a = t.2.2.2 :=
        ha_mem.resolve_left (fun h => hda (hd0.trans h.symm))
      have hb' : b = t.2.1 ∨ b = t.2.2.1 ∨ b = t.2.2.2 :=
        hb_mem.resolve_left (fun h => hdb (hd0.trans h.symm))
      have hc' : c = t.2.1 ∨ c = t.2.2.1 ∨ c = t.2.2.2 :=
        hc_mem.resolve_left (fun h => hdc (hd0.trans h.symm))
      rcases hPerm3 t.2.1 t.2.2.1 t.2.2.2 a b c hab hac hbc ha' hb' hc' with hpos | hneg
      · left; simp only [zhTetHasOrientedFace, hpos, Bool.true_or]
      · right; simp only [zhTetHasOrientedFace, hneg, Bool.true_or]
    · have ha' : a = t.1 ∨ a = t.2.2.2 ∨ a = t.2.2.1 := by
        rcases ha_mem with h | h | h | h
        · exact Or.inl h
        · exact absurd (hd1.trans h.symm) hda
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hb' : b = t.1 ∨ b = t.2.2.2 ∨ b = t.2.2.1 := by
        rcases hb_mem with h | h | h | h
        · exact Or.inl h
        · exact absurd (hd1.trans h.symm) hdb
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hc' : c = t.1 ∨ c = t.2.2.2 ∨ c = t.2.2.1 := by
        rcases hc_mem with h | h | h | h
        · exact Or.inl h
        · exact absurd (hd1.trans h.symm) hdc
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      rcases hPerm3 t.1 t.2.2.2 t.2.2.1 a b c hab hac hbc ha' hb' hc' with hpos | hneg
      · left; simp only [zhTetHasOrientedFace, hpos, Bool.or_true, Bool.true_or]
      · right; simp only [zhTetHasOrientedFace, hneg, Bool.or_true, Bool.true_or]
    · have ha' : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2.2 := by
        rcases ha_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (hd2.trans h.symm) hda
        · exact Or.inr (Or.inr h)
      have hb' : b = t.1 ∨ b = t.2.1 ∨ b = t.2.2.2 := by
        rcases hb_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (hd2.trans h.symm) hdb
        · exact Or.inr (Or.inr h)
      have hc' : c = t.1 ∨ c = t.2.1 ∨ c = t.2.2.2 := by
        rcases hc_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (hd2.trans h.symm) hdc
        · exact Or.inr (Or.inr h)
      rcases hPerm3 t.1 t.2.1 t.2.2.2 a b c hab hac hbc ha' hb' hc' with hpos | hneg
      · left; simp only [zhTetHasOrientedFace, hpos, Bool.or_true, Bool.true_or]
      · right; simp only [zhTetHasOrientedFace, hneg, Bool.or_true, Bool.true_or]
    · have ha' : a = t.1 ∨ a = t.2.2.1 ∨ a = t.2.1 := by
        rcases ha_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact absurd (hd3.trans h.symm) hda
      have hb' : b = t.1 ∨ b = t.2.2.1 ∨ b = t.2.1 := by
        rcases hb_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact absurd (hd3.trans h.symm) hdb
      have hc' : c = t.1 ∨ c = t.2.2.1 ∨ c = t.2.1 := by
        rcases hc_mem with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact absurd (hd3.trans h.symm) hdc
      rcases hPerm3 t.1 t.2.2.1 t.2.1 a b c hab hac hbc ha' hb' hc' with hpos | hneg
      · left; simp only [zhTetHasOrientedFace, hpos, Bool.or_true]
      · right; simp only [zhTetHasOrientedFace, hneg, Bool.or_true]

  have hSharedSign : ∀ (M : ZHCombMan3)
      (t₁ t₂ : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (L : (Fin M.n → ℝ) →ₗ[ℝ] R3),
      IsZHOrientablePLMan3 M →
      t₁ ∈ M.tets →
      t₂ ∈ M.tets →
      3 ≤ (zhTetFinset t₁ ∩ zhTetFinset t₂).card →
      Set.InjOn L (zhSimplexCarrier M.n (zhTetFinset t₁) ∪
        zhSimplexCarrier M.n (zhTetFinset t₂)) →
      0 < pkstTetDetL L t₁ * pkstTetDetL L t₂ := by
    intro M t₁ t₂ L hMan ht₁ ht₂ hCard3 hInjU
    have hNodup := hMan.2.1
    have hCard4 := hMan.2.2.1
    have hNoClash := hMan.2.2.2.2.2.1
    have hdet₁ : pkstTetDetL L t₁ ≠ 0 :=
      hDetL_ne_zero L t₁ (hCard4 t₁ ht₁) (hInjU.mono Set.subset_union_left)
    have hdet₂ : pkstTetDetL L t₂ ≠ 0 :=
      hDetL_ne_zero L t₂ (hCard4 t₂ ht₂) (hInjU.mono Set.subset_union_right)
    by_cases hEq : t₁ = t₂
    · subst hEq
      exact mul_self_pos.mpr hdet₁
    · let S := zhTetFinset t₁ ∩ zhTetFinset t₂
      have hS_sub₁ : S ⊆ zhTetFinset t₁ := Finset.inter_subset_left
      have hS_sub₂ : S ⊆ zhTetFinset t₂ := Finset.inter_subset_right
      have hS_le4 : S.card ≤ 4 := by
        rw [← hCard4 t₁ ht₁]
        exact Finset.card_le_card hS_sub₁
      have hS_ne4 : S.card ≠ 4 := by
        intro h4
        have heq1 : S = zhTetFinset t₁ :=
          Finset.eq_of_subset_of_card_le hS_sub₁ (by rw [hCard4 t₁ ht₁, h4])
        have heq2 : S = zhTetFinset t₂ :=
          Finset.eq_of_subset_of_card_le hS_sub₂ (by rw [hCard4 t₂ ht₂, h4])
        exact hEq (List.inj_on_of_nodup_map hNodup ht₁ ht₂ (heq1.symm.trans heq2))
      have hS_ge3 : 3 ≤ S.card := hCard3
      have hS_card3 : S.card = 3 := by omega
      rcases Finset.card_eq_three.mp hS_card3 with ⟨a, b, c, hab, hac, hbc, hS_abc⟩
      have hd₁_card : (zhTetFinset t₁ \ S).card = 1 := by
        have hs := Finset.card_sdiff_add_card_eq_card hS_sub₁
        rw [hCard4 t₁ ht₁, hS_card3] at hs
        omega
      have hd₂_card : (zhTetFinset t₂ \ S).card = 1 := by
        have hs := Finset.card_sdiff_add_card_eq_card hS_sub₂
        rw [hCard4 t₂ ht₂, hS_card3] at hs
        omega
      rcases Finset.card_eq_one.mp hd₁_card with ⟨d₁, hd₁_eq⟩
      rcases Finset.card_eq_one.mp hd₂_card with ⟨d₂, hd₂_eq⟩
      have hd₁_mem_sdiff : d₁ ∈ zhTetFinset t₁ \ S := by rw [hd₁_eq]; simp
      have hd₂_mem_sdiff : d₂ ∈ zhTetFinset t₂ \ S := by rw [hd₂_eq]; simp
      have hd₁_in : d₁ ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hd₁_mem_sdiff).1
      have hd₁_notS : d₁ ∉ S := (Finset.mem_sdiff.mp hd₁_mem_sdiff).2
      have hd₂_in : d₂ ∈ zhTetFinset t₂ := (Finset.mem_sdiff.mp hd₂_mem_sdiff).1
      have hd₂_notS : d₂ ∉ S := (Finset.mem_sdiff.mp hd₂_mem_sdiff).2
      have hd₂_not_t₁ : d₂ ∉ zhTetFinset t₁ :=
        fun h => hd₂_notS (Finset.mem_inter.mpr ⟨h, hd₂_in⟩)
      have ht₁_set : zhTetFinset t₁ = {a, b, c, d₁} := by
        rw [← Finset.sdiff_union_of_subset hS_sub₁, hd₁_eq, hS_abc]
        ext x; simp; tauto
      have ht₂_set : zhTetFinset t₂ = {a, b, c, d₂} := by
        rw [← Finset.sdiff_union_of_subset hS_sub₂, hd₂_eq, hS_abc]
        ext x; simp; tauto
      have hd₁_ne : d₁ ≠ a ∧ d₁ ≠ b ∧ d₁ ≠ c := by
        rw [hS_abc] at hd₁_notS
        exact ⟨fun h => hd₁_notS (by simp [h]),
               fun h => hd₁_notS (by simp [h]),
               fun h => hd₁_notS (by simp [h])⟩
      have hd₂_ne : d₂ ≠ a ∧ d₂ ≠ b ∧ d₂ ≠ c := by
        rw [hS_abc] at hd₂_notS
        exact ⟨fun h => hd₂_notS (by simp [h]),
               fun h => hd₂_notS (by simp [h]),
               fun h => hd₂_notS (by simp [h])⟩
      have hex₁ := hFaceExhaust t₁ a b c d₁ ht₁_set hab hac hbc hd₁_ne.1 hd₁_ne.2.1 hd₁_ne.2.2
      let b' : Fin M.n := if zhTetHasOrientedFace t₁ a b c then b else c
      let c' : Fin M.n := if zhTetHasOrientedFace t₁ a b c then c else b
      have habc' : a ≠ b' ∧ a ≠ c' ∧ b' ≠ c' ∧
          zhTetFinset t₁ = {a, b', c', d₁} ∧ zhTetFinset t₂ = {a, b', c', d₂} ∧
          d₁ ≠ b' ∧ d₁ ≠ c' ∧ d₂ ≠ b' ∧ d₂ ≠ c' ∧
          zhTetHasOrientedFace t₁ a b' c' = true := by
        dsimp only [b', c']
        split_ifs with h1pos
        · exact ⟨hab, hac, hbc, ht₁_set, ht₂_set, hd₁_ne.2.1, hd₁_ne.2.2,
            hd₂_ne.2.1, hd₂_ne.2.2, h1pos⟩
        · have h1neg : zhTetHasOrientedFace t₁ a c b = true :=
            hex₁.resolve_left h1pos
          refine ⟨hac, hab, Ne.symm hbc, ?_, ?_, hd₁_ne.2.2, hd₁_ne.2.1,
            hd₂_ne.2.2, hd₂_ne.2.1, h1neg⟩
          · rw [ht₁_set]; ext x; simp; tauto
          · rw [ht₂_set]; ext x; simp; tauto
      have hex₂ := hFaceExhaust t₂ a b' c' d₂ habc'.2.2.2.2.1
        habc'.1 habc'.2.1 habc'.2.2.1 hd₂_ne.1 habc'.2.2.2.2.2.2.2.1 habc'.2.2.2.2.2.2.2.2.1
      have h2neg : zhTetHasOrientedFace t₂ a c' b' = true :=
        hex₂.resolve_left (fun h2pos => hNoClash t₁ ht₁ t₂ ht₂ hEq a b' c'
          ⟨habc'.2.2.2.2.2.2.2.2.2, h2pos⟩)
      let U : R3 := L (Pi.single b' 1) - L (Pi.single a 1)
      let V : R3 := L (Pi.single c' 1) - L (Pi.single a 1)
      let W₁ : R3 := L (Pi.single d₁ 1) - L (Pi.single a 1)
      let W₂ : R3 := L (Pi.single d₂ 1) - L (Pi.single a 1)
      let δ₁ : ℝ := det3Vec U V W₁
      let δ₂ : ℝ := det3Vec U V W₂
      have hdet₁_eq : pkstTetDetL L t₁ = -δ₁ :=
        hFaceDet L t₁ a b' c' d₁ habc'.2.2.2.2.2.2.2.2.2 hd₁_in
          hd₁_ne.1 habc'.2.2.2.2.2.1 habc'.2.2.2.2.2.2.1
      have hdet₂_eq : pkstTetDetL L t₂ = δ₂ := by
        rw [hFaceDet L t₂ a c' b' d₂ h2neg hd₂_in
          hd₂_ne.1 habc'.2.2.2.2.2.2.2.2.1 habc'.2.2.2.2.2.2.2.1]
        change - det3Vec V U W₂ = det3Vec U V W₂
        dsimp only [det3Vec]
        ring
      have hδ₁_ne : δ₁ ≠ 0 := fun h0 => hdet₁ (by rw [hdet₁_eq, h0, neg_zero])
      have hδ₂_ne : δ₂ ≠ 0 := fun h0 => hdet₂ (by rw [hdet₂_eq, h0])
      rw [hdet₁_eq, hdet₂_eq]
      by_contra hnot_pos
      have hprod_pos : 0 < δ₁ * δ₂ := by
        have hnn : 0 ≤ δ₁ * δ₂ := by linarith
        exact lt_of_le_of_ne hnn (mul_ne_zero hδ₁_ne hδ₂_ne).symm
      let lam_b : ℝ := det3Vec W₂ V W₁ / δ₁
      let lam_c : ℝ := det3Vec U W₂ W₁ / δ₁
      let lam_1 : ℝ := δ₂ / δ₁
      have hlam1_mul : lam_1 * δ₁ = δ₂ := div_mul_cancel₀ δ₂ hδ₁_ne
      have hδ₁_sq : 0 < δ₁ * δ₁ := mul_self_pos.mpr hδ₁_ne
      have hlam1_sq : lam_1 * (δ₁ * δ₁) = δ₁ * δ₂ := by
        calc lam_1 * (δ₁ * δ₁) = (lam_1 * δ₁) * δ₁ := by ring
          _ = δ₂ * δ₁ := by rw [hlam1_mul]
          _ = δ₁ * δ₂ := by ring
      have hlam1_pos : 0 < lam_1 := by nlinarith [hlam1_sq, hprod_pos, hδ₁_sq]
      have hCramer_poly : ∀ k : Fin 3,
          det3Vec W₂ V W₁ * U k + det3Vec U W₂ W₁ * V k + δ₂ * W₁ k = δ₁ * W₂ k := by
        have hp0 : det3Vec W₂ V W₁ * U 0 + det3Vec U W₂ W₁ * V 0 + δ₂ * W₁ 0 = δ₁ * W₂ 0 := by
          dsimp only [δ₁, δ₂, det3Vec]; ring
        have hp1 : det3Vec W₂ V W₁ * U 1 + det3Vec U W₂ W₁ * V 1 + δ₂ * W₁ 1 = δ₁ * W₂ 1 := by
          dsimp only [δ₁, δ₂, det3Vec]; ring
        have hp2 : det3Vec W₂ V W₁ * U 2 + det3Vec U W₂ W₁ * V 2 + δ₂ * W₁ 2 = δ₁ * W₂ 2 := by
          dsimp only [δ₁, δ₂, det3Vec]; ring
        intro k
        fin_cases k
        · exact hp0
        · exact hp1
        · exact hp2
      have hW₂_eq : W₂ = lam_b • U + lam_c • V + lam_1 • W₁ := by
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hk := hCramer_poly k
        have hb_mul : lam_b * δ₁ = det3Vec W₂ V W₁ := div_mul_cancel₀ _ hδ₁_ne
        have hc_mul : lam_c * δ₁ = det3Vec U W₂ W₁ := div_mul_cancel₀ _ hδ₁_ne
        have hdiff0 : (lam_b * U k + lam_c * V k + lam_1 * W₁ k - W₂ k) * δ₁ = 0 := by
          calc (lam_b * U k + lam_c * V k + lam_1 * W₁ k - W₂ k) * δ₁
              = (lam_b * δ₁) * U k + (lam_c * δ₁) * V k + (lam_1 * δ₁) * W₁ k - δ₁ * W₂ k := by ring
            _ = 0 := by rw [hb_mul, hc_mul, hlam1_mul]; linarith
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hδ₁_ne)).symm
      let Dc : ℝ := 8 * (1 + |lam_b| + |lam_c| + lam_1)
      have hDc_pos : 0 < Dc := by dsimp only [Dc]; positivity
      let εc : ℝ := 1 / Dc
      have hεc_pos : 0 < εc := one_div_pos.mpr hDc_pos
      have hεc_le : εc * (1 + |lam_b| + |lam_c| + lam_1) = 1 / 8 := by
        dsimp only [εc, Dc]
        field_simp [ne_of_gt (show (0 : ℝ) < 1 + |lam_b| + |lam_c| + lam_1 by positivity)]
      have hεc_small : εc ≤ 1 / 8 := by
        nlinarith [hεc_pos, abs_nonneg lam_b, abs_nonneg lam_c, hlam1_pos, hεc_le]
      have hlamb_abs : -|lam_b| ≤ lam_b ∧ lam_b ≤ |lam_b| := ⟨neg_abs_le _, le_abs_self _⟩
      have hlamc_abs : -|lam_c| ≤ lam_c ∧ lam_c ≤ |lam_c| := ⟨neg_abs_le _, le_abs_self _⟩
      let z₂ : Fin M.n → ℝ :=
        ((1 - εc) / 3) • Pi.single a (1 : ℝ) +
        ((1 - εc) / 3) • Pi.single b' (1 : ℝ) +
        ((1 - εc) / 3) • Pi.single c' (1 : ℝ) +
        εc • Pi.single d₂ (1 : ℝ)
      let z₁ : Fin M.n → ℝ :=
        ((1 - εc) / 3 + εc * (1 - lam_b - lam_c - lam_1)) • Pi.single a (1 : ℝ) +
        ((1 - εc) / 3 + εc * lam_b) • Pi.single b' (1 : ℝ) +
        ((1 - εc) / 3 + εc * lam_c) • Pi.single c' (1 : ℝ) +
        (εc * lam_1) • Pi.single d₁ (1 : ℝ)
      have hz₁_mem : z₁ ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := by
        rw [habc'.2.2.2.1]
        exact hConv4_mem (by simp) (by simp) (by simp) (by simp)
          (by nlinarith) (by nlinarith) (by nlinarith) (mul_nonneg (le_of_lt hεc_pos) (le_of_lt hlam1_pos))
          (by ring)
      have hz₂_mem : z₂ ∈ zhSimplexCarrier M.n (zhTetFinset t₂) := by
        rw [habc'.2.2.2.2.1]
        exact hConv4_mem (by simp) (by simp) (by simp) (by simp)
          (by linarith) (by linarith) (by linarith) (le_of_lt hεc_pos) (by ring)
      have hz₁_sub : z₁ - Pi.single a (1 : ℝ) =
          ((1 - εc) / 3 + εc * lam_b) • (Pi.single b' (1 : ℝ) - Pi.single a (1 : ℝ)) +
          ((1 - εc) / 3 + εc * lam_c) • (Pi.single c' (1 : ℝ) - Pi.single a (1 : ℝ)) +
          (εc * lam_1) • (Pi.single d₁ (1 : ℝ) - Pi.single a (1 : ℝ)) := by
        ext i
        dsimp only [z₁]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hz₂_sub : z₂ - Pi.single a (1 : ℝ) =
          ((1 - εc) / 3) • (Pi.single b' (1 : ℝ) - Pi.single a (1 : ℝ)) +
          ((1 - εc) / 3) • (Pi.single c' (1 : ℝ) - Pi.single a (1 : ℝ)) +
          εc • (Pi.single d₂ (1 : ℝ) - Pi.single a (1 : ℝ)) := by
        ext i
        dsimp only [z₂]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hLz_eq : L z₁ = L z₂ := by
        have hsub1 : L z₁ - L (Pi.single a 1) =
            ((1 - εc) / 3 + εc * lam_b) • U + ((1 - εc) / 3 + εc * lam_c) • V + (εc * lam_1) • W₁ := by
          rw [← map_sub, hz₁_sub, map_add, map_add, map_smul, map_smul, map_smul,
              map_sub, map_sub, map_sub]
        have hsub2 : L z₂ - L (Pi.single a 1) =
            ((1 - εc) / 3) • U + ((1 - εc) / 3) • V + εc • W₂ := by
          rw [← map_sub, hz₂_sub, map_add, map_add, map_smul, map_smul, map_smul,
              map_sub, map_sub, map_sub]
        have hdiffL : L z₁ - L z₂ = 0 := by
          calc L z₁ - L z₂
              = (L z₁ - L (Pi.single a 1)) - (L z₂ - L (Pi.single a 1)) := by abel
            _ = (((1 - εc) / 3 + εc * lam_b) • U + ((1 - εc) / 3 + εc * lam_c) • V + (εc * lam_1) • W₁) -
                (((1 - εc) / 3) • U + ((1 - εc) / 3) • V + εc • W₂) := by rw [hsub1, hsub2]
            _ = 0 := by
                rw [hW₂_eq]
                ext k
                simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
                ring
        exact sub_eq_zero.mp hdiffL
      have hz_eq : z₁ = z₂ :=
        hInjU (Set.mem_union_left _ hz₁_mem) (Set.mem_union_right _ hz₂_mem) hLz_eq
      have hz₁_d2 : z₁ d₂ = 0 := hz₁_mem.2.2 d₂ hd₂_not_t₁
      have hz₂_d2 : z₂ d₂ = εc := by
        dsimp only [z₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hd₂_ne.1,
          Pi.single_eq_of_ne habc'.2.2.2.2.2.2.2.1,
          Pi.single_eq_of_ne habc'.2.2.2.2.2.2.2.2.1]
        ring
      have h0ε : (0 : ℝ) = εc := by rw [← hz₁_d2, hz_eq, hz₂_d2]
      linarith

  
  let S12Lin : R3 →ₗ[ℝ] R3 := stdUnfold_mkLin3 1 0 0 0 0 1 0 1 0
  have hS12_inv : ∀ x : R3, S12Lin (S12Lin x) = x := by
    intro x
    ext i
    fin_cases i <;> simp [S12Lin, stdUnfold_mkLin3, BraidClosure.mkR3]
  have hS12_cont : Continuous S12Lin := S12Lin.continuous_of_finiteDimensional
  let S12Homeo : R3 ≃ₜ R3 :=
    { toFun := S12Lin
      invFun := S12Lin
      left_inv := hS12_inv
      right_inv := hS12_inv
      continuous_toFun := hS12_cont
      continuous_invFun := hS12_cont }
  have hS12_inner : ∀ p x : R3, inner ℝ (S12Lin p) x = inner ℝ p (S12Lin x) := by
    intro p x
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [S12Lin, stdUnfold_mkLin3, BraidClosure.mkR3]
    ring
  have hS12_stdTet : ∀ u : R3, S12Lin u ∈ stdTetSet3 ↔ u ∈ stdTetSet3 := by
    intro u
    have h0 : (S12Lin u) 0 = u 0 := by simp [S12Lin, stdUnfold_mkLin3, BraidClosure.mkR3]
    have h1 : (S12Lin u) 1 = u 2 := by simp [S12Lin, stdUnfold_mkLin3, BraidClosure.mkR3]
    have h2 : (S12Lin u) 2 = u 1 := by simp [S12Lin, stdUnfold_mkLin3, BraidClosure.mkR3]
    change (0 ≤ (S12Lin u) 0 ∧ 0 ≤ (S12Lin u) 1 ∧ 0 ≤ (S12Lin u) 2 ∧
        (S12Lin u) 0 + (S12Lin u) 1 + (S12Lin u) 2 ≤ 1) ↔
      (0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 0 + u 1 + u 2 ≤ 1)
    rw [h0, h1, h2]
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, by linarith⟩
  have hS12_PA : ∀ F : R3 → R3,
      IsPiecewiseAffineMapOn stdTetSet3 F →
      IsPiecewiseAffineMapOn stdTetSet3 (F ∘ S12Lin) := by
    rintro F ⟨hContF, cells, ⟨hNe, hDisj, hUnion⟩, hAffH⟩
    let mapCell : PolyCell3 → PolyCell3 := fun H => H.map (fun p => (S12Lin p.1, p.2))
    have hCellPre : ∀ H : PolyCell3,
        polyCellSet (mapCell H) = S12Homeo ⁻¹' polyCellSet H := by
      intro H
      ext x
      simp only [polyCellSet, mapCell, Set.mem_preimage, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      change (∀ a ∈ H, inner ℝ (S12Lin a.1) x ≤ a.2) ↔ ∀ p ∈ H, inner ℝ p.1 (S12Lin x) ≤ p.2
      simp only [hS12_inner]
    have hIntPre : ∀ H : PolyCell3,
        interior (polyCellSet (mapCell H)) = S12Homeo ⁻¹' interior (polyCellSet H) := by
      intro H
      rw [hCellPre H, ← S12Homeo.preimage_interior]
    refine ⟨hContF.comp hS12_cont.continuousOn (fun u hu => (hS12_stdTet u).mpr hu),
      cells.map mapCell, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rw [hIntPre H]
      rcases hNe H hH with ⟨y, hy⟩
      refine ⟨S12Homeo y, ?_⟩
      change S12Lin (S12Lin y) ∈ interior (polyCellSet H)
      rwa [hS12_inv y]
    · intro i j hij
      have hi_lt : i.val < cells.length := by simpa [List.length_map] using i.isLt
      have hj_lt : j.val < cells.length := by simpa [List.length_map] using j.isLt
      let i' : Fin cells.length := ⟨i.val, hi_lt⟩
      let j' : Fin cells.length := ⟨j.val, hj_lt⟩
      have hij' : i' ≠ j' := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hi_eq : (cells.map mapCell)[i] = mapCell (cells[i']) := by
        change (cells.map mapCell)[i.val]'i.isLt = mapCell (cells[i.val]'hi_lt)
        exact List.getElem_map _
      have hj_eq : (cells.map mapCell)[j] = mapCell (cells[j']) := by
        change (cells.map mapCell)[j.val]'j.isLt = mapCell (cells[j.val]'hj_lt)
        exact List.getElem_map _
      rw [hi_eq, hj_eq, hIntPre, hIntPre]
      exact (hDisj i' j' hij').preimage S12Homeo
    · ext x
      change x ∈ stdTetSet3 ↔ ∃ H' ∈ cells.map mapCell, x ∈ polyCellSet H'
      simp only [List.mem_map]
      constructor
      · intro hx
        have hx' : S12Lin x ∈ stdTetSet3 := (hS12_stdTet x).mpr hx
        rw [hUnion] at hx'
        rcases hx' with ⟨H, hH, hxH⟩
        refine ⟨mapCell H, ⟨H, hH, rfl⟩, ?_⟩
        rw [hCellPre H]
        exact hxH
      · rintro ⟨_, ⟨H, hH, rfl⟩, hxH⟩
        rw [hCellPre H] at hxH
        have hx' : S12Lin x ∈ stdTetSet3 := by
          rw [hUnion]
          exact ⟨H, hH, hxH⟩
        exact (hS12_stdTet x).mp hx'
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
      rcases hAffH H hH with ⟨A, hEqA⟩
      refine ⟨A.comp S12Lin.toAffineMap, ?_⟩
      intro x hx
      rw [hCellPre H] at hx
      exact hEqA hx

  have hEmbed_rev : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      zhStdTetEmbed n (revTet t) = zhStdTetEmbed n t ∘ S12Lin := by
    intro n t
    funext u
    ext i
    dsimp only [zhStdTetEmbed, zhTetBaryComb, revTet, Function.comp_apply]
    simp only [S12Lin, stdUnfold_mkLin3, BraidClosure.mkR3, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp
    ring

  have hRevOrientedFace : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (a b c : Fin n),
      zhTetHasOrientedFace (revTet t) a b c = zhTetHasOrientedFace t a c b := by
    intro n t a b c
    have hev : ∀ x y z : Fin n, zhEvenCycle3 x y z a b c = zhEvenCycle3 x z y a c b := by
      intro x y z
      simp only [zhEvenCycle3, decide_eq_decide]
      tauto
    dsimp only [zhTetHasOrientedFace, revTet]
    rw [hev t.2.1 t.2.2.2 t.2.2.1, hev t.1 t.2.2.1 t.2.2.2,
        hev t.1 t.2.1 t.2.2.1, hev t.1 t.2.2.2 t.2.1]
    ac_rfl

  have hOrientedFace_card3 : ∀ {n : ℕ} {t : Fin n × Fin n × Fin n × Fin n} {a b c : Fin n},
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin n)) ⊆ zhTetFinset t ∧
      ({a, b, c} : Finset (Fin n)).card = 3 := by
    intro n t a b c ht4 hFace
    rcases hCard4_distinct t ht4 with ⟨h01, h02, h03, h12, h13, h23⟩
    have hmk3 : ∀ {x y z : Fin n}, x ≠ y → x ≠ z → y ≠ z →
        ({x, y, z} : Finset (Fin n)).card = 3 :=
      fun hxy hxz hyz => Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩
    simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hFace
    rcases hFace with ((h1 | h2) | h3) | h4
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 h12 h13 h23⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 h23 (Ne.symm h12) (Ne.symm h13)⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 (Ne.symm h13) (Ne.symm h23) h12⟩
    · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 h03 h02 (Ne.symm h23)⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 (Ne.symm h23) (Ne.symm h03) (Ne.symm h02)⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 (Ne.symm h02) h23 h03⟩
    · rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 h01 h03 h13⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 h13 (Ne.symm h01) (Ne.symm h03)⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 (Ne.symm h03) (Ne.symm h13) h01⟩
    · rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 h02 h01 (Ne.symm h12)⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 (Ne.symm h12) (Ne.symm h02) (Ne.symm h01)⟩
      · exact ⟨by intro u hu; simp [zhTetFinset] at hu ⊢; tauto, hmk3 (Ne.symm h01) h12 h02⟩

  
  let t_def := N₀.tets.head hAff₀.1.1
  let parentTet : (Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n) →
      (Fin N₀.n × Fin N₀.n × Fin N₀.n × Fin N₀.n) :=
    fun t' => if ht' : t' ∈ N_fin.tets then Classical.choose (hRef t' ht') else t_def

  have hParent_spec : ∀ {t' : Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n},
      t' ∈ N_fin.tets →
      parentTet t' ∈ N₀.tets ∧
      π_fin '' zhSimplexCarrier N_fin.n (zhTetFinset t') ⊆
        zhSimplexCarrier N₀.n (zhTetFinset (parentTet t')) := by
    intro t' ht'
    dsimp only [parentTet]
    simp only [ht', ↓reduceDIte]
    exact Classical.choose_spec (hRef t' ht')

  let flip : (Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n) → Bool :=
    fun t' => decide ¬ (0 < tetJac π_fin t' (parentTet t'))

  have hFlip_coherent : ∀ t₁' ∈ N_fin.tets, ∀ t₂' ∈ N_fin.tets,
      3 ≤ (zhTetFinset t₁' ∩ zhTetFinset t₂').card →
      flip t₁' = flip t₂' := by
    intro t₁' ht₁' t₂' ht₂' hCard3'
    let t₁ := parentTet t₁'
    let t₂ := parentTet t₂'
    rcases hParent_spec ht₁' with ⟨ht₁, hSub₁⟩
    rcases hParent_spec ht₂' with ⟨ht₂, hSub₂⟩
    let f' := zhTetFinset t₁' ∩ zhTetFinset t₂'
    have hf'_sub_carr : zhSimplexCarrier N_fin.n f' ⊆ N_fin.carrier := by
      intro w hw
      exact ⟨t₁', ht₁', hSimp_mono Finset.inter_subset_left hw⟩
    have hCard3_coarse : 3 ≤ (zhTetFinset t₁ ∩ zhTetFinset t₂).card :=
      hFaceDim f' (zhTetFinset t₁) (zhTetFinset t₂) hCard3'
        (hInj.mono hf'_sub_carr)
        ((Set.image_mono (hSimp_mono Finset.inter_subset_left)).trans hSub₁)
        ((Set.image_mono (hSimp_mono Finset.inter_subset_right)).trans hSub₂)
    obtain ⟨v₀, hv₀_inter⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t₁ ∩ zhTetFinset t₂).card)
    have hv₀₁ : v₀ ∈ zhTetFinset t₁ := (Finset.mem_inter.mp hv₀_inter).1
    have hv₀₂ : v₀ ∈ zhTetFinset t₂ := (Finset.mem_inter.mp hv₀_inter).2
    obtain ⟨starPos₀, _, hInj_star₀, _, _⟩ := hAff₀.2 v₀
    let L₀ : (Fin N₀.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => ∑ i : Fin N₀.n, w i • starPos₀ i
        map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hUnion_star₀ :
        zhSimplexCarrier N₀.n (zhTetFinset t₁) ∪ zhSimplexCarrier N₀.n (zhTetFinset t₂) ⊆
          N₀.closedStar v₀ := by
      rintro w (hw₁ | hw₂)
      · exact ⟨t₁, ht₁, hv₀₁, hw₁⟩
      · exact ⟨t₂, ht₂, hv₀₂, hw₂⟩
    have hInj_L₀ : Set.InjOn L₀
        (zhSimplexCarrier N₀.n (zhTetFinset t₁) ∪ zhSimplexCarrier N₀.n (zhTetFinset t₂)) :=
      hInj_star₀.mono hUnion_star₀
    have hUnion_carr_fin :
        zhSimplexCarrier N_fin.n (zhTetFinset t₁') ∪ zhSimplexCarrier N_fin.n (zhTetFinset t₂') ⊆
          N_fin.carrier := by
      rintro w (hw₁ | hw₂)
      · exact ⟨t₁', ht₁', hw₁⟩
      · exact ⟨t₂', ht₂', hw₂⟩
    have hMaps_union : Set.MapsTo π_fin
        (zhSimplexCarrier N_fin.n (zhTetFinset t₁') ∪ zhSimplexCarrier N_fin.n (zhTetFinset t₂'))
        (zhSimplexCarrier N₀.n (zhTetFinset t₁) ∪ zhSimplexCarrier N₀.n (zhTetFinset t₂)) := by
      rintro w (hw₁ | hw₂)
      · exact Or.inl (hSub₁ ⟨w, hw₁, rfl⟩)
      · exact Or.inr (hSub₂ ⟨w, hw₂, rfl⟩)
    have hInj_comp : Set.InjOn (L₀.comp π_fin)
        (zhSimplexCarrier N_fin.n (zhTetFinset t₁') ∪ zhSimplexCarrier N_fin.n (zhTetFinset t₂')) :=
      hInj_L₀.comp (hInj.mono hUnion_carr_fin) hMaps_union
    have hPos₀ : 0 < pkstTetDetL L₀ t₁ * pkstTetDetL L₀ t₂ :=
      hSharedSign N₀ t₁ t₂ L₀ hAff₀.1 ht₁ ht₂ hCard3_coarse hInj_L₀
    have hPos_fin : 0 < pkstTetDetL (L₀.comp π_fin) t₁' * pkstTetDetL (L₀.comp π_fin) t₂' :=
      hSharedSign N_fin t₁' t₂' (L₀.comp π_fin) hAff_fin.1 ht₁' ht₂' hCard3' hInj_comp
    rw [hChain L₀ (hAff₀.1.2.2.1 t₁ ht₁) hSub₁,
        hChain L₀ (hAff₀.1.2.2.1 t₂ ht₂) hSub₂] at hPos_fin
    have hJ_prod : 0 < tetJac π_fin t₁' t₁ * tetJac π_fin t₂' t₂ := by
      have hrearr : (pkstTetDetL L₀ t₁ * tetJac π_fin t₁' t₁) *
          (pkstTetDetL L₀ t₂ * tetJac π_fin t₂' t₂) =
          (pkstTetDetL L₀ t₁ * pkstTetDetL L₀ t₂) *
          (tetJac π_fin t₁' t₁ * tetJac π_fin t₂' t₂) := by ring
      rw [hrearr] at hPos_fin
      nlinarith
    dsimp only [flip]
    rw [decide_eq_decide]
    exact not_congr ⟨fun h1 => by nlinarith, fun h2 => by nlinarith⟩

  
  let g : (Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n) →
      (Fin N_fin.n × Fin N_fin.n × Fin N_fin.n × Fin N_fin.n) :=
    fun t' => if flip t' then revTet t' else t'
  let tets_pos := N_fin.tets.map g
  let N_pos : ZHCombMan3 := { n := N_fin.n, tets := tets_pos }

  have hg_finset : ∀ t', zhTetFinset (g t') = zhTetFinset t' := by
    intro t'
    dsimp only [g]
    split_ifs
    · exact hRevFinset t'
    · rfl

  have hCarr_eq : N_pos.carrier = N_fin.carrier := by
    ext w
    simp only [ZHCombMan3.carrier, N_pos, tets_pos, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t', ht', rfl⟩, hw⟩
      rw [hg_finset] at hw
      exact ⟨t', ht', hw⟩
    · rintro ⟨t', ht', hw⟩
      refine ⟨g t', ⟨t', ht', rfl⟩, ?_⟩
      rwa [hg_finset]

  have hStar_eq : ∀ u : Fin N_fin.n, N_pos.closedStar u = N_fin.closedStar u := by
    intro u
    ext w
    simp only [ZHCombMan3.closedStar, N_pos, tets_pos, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t', ht', rfl⟩, hu, hw⟩
      rw [hg_finset] at hu hw
      exact ⟨t', ht', hu, hw⟩
    · rintro ⟨t', ht', hu, hw⟩
      refine ⟨g t', ⟨t', ht', rfl⟩, ?_, ?_⟩
      · rwa [hg_finset]
      · rwa [hg_finset]

  have hFilterLen_eq : ∀ f : Finset (Fin N_fin.n),
      (N_pos.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length =
      (N_fin.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
    intro f
    dsimp only [N_pos, tets_pos]
    rw [List.filter_map, List.length_map]
    have hfn : ((fun t => decide (f ⊆ zhTetFinset t)) ∘ g) =
        (fun t => decide (f ⊆ zhTetFinset t)) := by
      funext t'
      simp only [Function.comp_apply, hg_finset]
    rw [hfn]

  have hBdryFace_iff : ∀ f : Finset (Fin N_fin.n), N_pos.isBdryFace f ↔ N_fin.isBdryFace f := by
    intro f
    unfold ZHCombMan3.isBdryFace
    rw [hFilterLen_eq f]

  have hBdry_eq : N_pos.bdryCarrier = N_fin.bdryCarrier := by
    ext w
    simp only [ZHCombMan3.bdryCarrier, N_pos, Set.mem_ofPred_eq, hBdryFace_iff]

  have hMapFinset_eq : N_pos.tets.map zhTetFinset = N_fin.tets.map zhTetFinset := by
    dsimp only [N_pos, tets_pos]
    rw [List.map_map]
    have hcomp : zhTetFinset ∘ g = zhTetFinset := funext hg_finset
    rw [hcomp]

  have hOrientMan_pos : IsZHOrientablePLMan3 N_pos := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [N_pos, tets_pos]
      rw [ Ne, List.map_eq_nil_iff ]
      exact hAff_fin.1.1
    · rw [hMapFinset_eq]
      exact hAff_fin.1.2.1
    · intro t'' ht''
      rcases List.mem_map.mp ht'' with ⟨t', ht', rfl⟩
      rw [hg_finset]
      exact hAff_fin.1.2.2.1 t' ht'
    · intro v
      obtain ⟨t', ht', hv⟩ := hAff_fin.1.2.2.2.1 v
      refine ⟨g t', List.mem_map.mpr ⟨t', ht', rfl⟩, ?_⟩
      rwa [hg_finset]
    · intro f hf3 ⟨t'', ht'', hf_sub⟩
      rcases List.mem_map.mp ht'' with ⟨t', ht', rfl⟩
      rw [hg_finset] at hf_sub
      rw [hFilterLen_eq]
      exact hAff_fin.1.2.2.2.2.1 f hf3 ⟨t', ht', hf_sub⟩
    · intro t₁'' ht₁'' t₂'' ht₂'' hne'' a b c ⟨hf₁, hf₂⟩
      rcases List.mem_map.mp ht₁'' with ⟨t₁', ht₁', rfl⟩
      rcases List.mem_map.mp ht₂'' with ⟨t₂', ht₂', rfl⟩
      have hne' : t₁' ≠ t₂' := fun h => hne'' (congr_arg g h)
      have h1card4 : (zhTetFinset (g t₁')).card = 4 := by
        rw [hg_finset]; exact hAff_fin.1.2.2.1 t₁' ht₁'
      have h2card4 : (zhTetFinset (g t₂')).card = 4 := by
        rw [hg_finset]; exact hAff_fin.1.2.2.1 t₂' ht₂'
      rcases hOrientedFace_card3 h1card4 hf₁ with ⟨hsub1, hcard_abc⟩
      rcases hOrientedFace_card3 h2card4 hf₂ with ⟨hsub2, _⟩
      rw [hg_finset] at hsub1 hsub2
      have hsub_inter : ({a, b, c} : Finset (Fin N_fin.n)) ⊆
          zhTetFinset t₁' ∩ zhTetFinset t₂' :=
        Finset.subset_inter hsub1 hsub2
      have hcard3_inter : 3 ≤ (zhTetFinset t₁' ∩ zhTetFinset t₂').card := by
        rw [← hcard_abc]
        exact Finset.card_le_card hsub_inter
      have hfeq := hFlip_coherent t₁' ht₁' t₂' ht₂' hcard3_inter
      dsimp only [g] at hf₁ hf₂
      cases hfl : flip t₁'
      · have hfl2 : flip t₂' = false := hfeq.symm.trans hfl
        rw [hfl] at hf₁
        rw [hfl2] at hf₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hf₁ hf₂
        exact hAff_fin.1.2.2.2.2.2.1 t₁' ht₁' t₂' ht₂' hne' a b c ⟨hf₁, hf₂⟩
      · have hfl2 : flip t₂' = true := hfeq.symm.trans hfl
        rw [hfl] at hf₁
        rw [hfl2] at hf₂
        simp only [↓reduceIte, hRevOrientedFace] at hf₁ hf₂
        exact hAff_fin.1.2.2.2.2.2.1 t₁' ht₁' t₂' ht₂' hne' a c b ⟨hf₁, hf₂⟩
    · intro v
      rcases hAff_fin.1.2.2.2.2.2.2 v with ⟨hInt, hBdryV⟩
      constructor
      · intro hv_int
        have hv_int' : ∀ f : Finset (Fin N_fin.n), N_fin.isBdryFace f → v ∉ f :=
          fun f hf => hv_int f ((hBdryFace_iff f).mpr hf)
        obtain ⟨φ_v, ψ_v, hCφ, hPAψ, hPAt, hMφ, hMψ, hL, hR, h0, hRim⟩ := hInt hv_int'
        refine ⟨φ_v, ψ_v, ?_, hPAψ, ?_, ?_, ?_, ?_, hR, h0, ?_⟩
        · rwa [hStar_eq]
        · intro t'' ht'' hv_t''
          rcases List.mem_map.mp ht'' with ⟨t', ht', rfl⟩
          rw [hg_finset] at hv_t''
          have hBasePA := hPAt t' ht' hv_t''
          dsimp only [g, N_pos]
          split_ifs
          · rw [hEmbed_rev, ← Function.comp_assoc]
            exact hS12_PA _ hBasePA
          · exact hBasePA
        · rwa [hStar_eq]
        · rwa [hStar_eq]
        · rwa [hStar_eq]
        · rwa [hStar_eq]
      · rintro ⟨f, hf_bdry, hvf⟩
        obtain ⟨φ_v, ψ_v, hCφ, hPAψ, hPAt, hMφ, hMψ, hL, hR, h0, hBdImg, hRim⟩ :=
          hBdryV ⟨f, (hBdryFace_iff f).mp hf_bdry, hvf⟩
        refine ⟨φ_v, ψ_v, ?_, hPAψ, ?_, ?_, ?_, ?_, hR, h0, ?_, ?_⟩
        · rwa [hStar_eq]
        · intro t'' ht'' hv_t''
          rcases List.mem_map.mp ht'' with ⟨t', ht', rfl⟩
          rw [hg_finset] at hv_t''
          have hBasePA := hPAt t' ht' hv_t''
          dsimp only [g, N_pos]
          split_ifs
          · rw [hEmbed_rev, ← Function.comp_assoc]
            exact hS12_PA _ hBasePA
          · exact hBasePA
        · rwa [hStar_eq]
        · rwa [hStar_eq]
        · rwa [hStar_eq]
        · rwa [hStar_eq, hBdry_eq]
        · rwa [hStar_eq]

  have hAff_pos : IsPECSStarAffineMan3 N_pos := by
    refine ⟨hOrientMan_pos, fun v => ?_⟩
    obtain ⟨starPos, hv0, hInjS, hIntS, hBdryS⟩ := hAff_fin.2 v
    refine ⟨starPos, hv0, ?_, ?_, ?_⟩
    · rwa [hStar_eq]
    · intro hv_int
      rw [hStar_eq]
      exact hIntS (fun f hf => hv_int f ((hBdryFace_iff f).mpr hf))
    · rintro ⟨f, hf, hvf⟩
      rcases hBdryS ⟨f, (hBdryFace_iff f).mp hf, hvf⟩ with ⟨hge0, heq0, hball⟩
      rw [hStar_eq, hBdry_eq]
      exact ⟨hge0, heq0, hball⟩

  have hSep_pos : IsPECSSepBicollaredSurf N_pos B_in B_out m S_fam ι_fam bic_fam U_in U_out := by
    rcases hSep with ⟨hCl_in, hCl_out, hDisj_B, hUnion_B, hOpen_U, hDisj_U, hComp_U,
      hSub_in, hSub_out, hSurf_j, hDisj_bic, hSide_j⟩
    refine ⟨hCl_in, hCl_out, hDisj_B, ?_, ?_, hDisj_U, ?_, hSub_in, hSub_out, ?_, hDisj_bic, hSide_j⟩
    · rwa [hBdry_eq]
    · rwa [hCarr_eq]
    · rwa [hCarr_eq]
    · intro j
      rcases hSurf_j j with ⟨hClS, hConnS, hInjι, hTriSub, hContB, hInjB, hMapsB,
        hZeroB, hObic1, hObic2, hPAB, hSlice⟩
      refine ⟨hClS, hConnS, hInjι, ?_, hContB, hInjB, ?_, hZeroB, ?_, ?_, hPAB, ?_⟩
      · intro f hf
        obtain ⟨t', ht', hf_sub⟩ := hTriSub f hf
        refine ⟨g t', List.mem_map.mpr ⟨t', ht', rfl⟩, ?_⟩
        rwa [hg_finset]
      · rwa [hCarr_eq, hBdry_eq]
      · rwa [hCarr_eq]
      · rwa [hCarr_eq]
      · intro s₀ hs₀
        rcases hSlice s₀ hs₀ with ⟨hDisjInt, hVertStar⟩
        refine ⟨?_, ?_⟩
        · intro t'' ht''
          rcases List.mem_map.mp ht'' with ⟨t', ht', rfl⟩
          dsimp only [N_pos]
          rw [hg_finset]
          exact hDisjInt t' ht'
        · intro v hv
          simp only [N_pos, hStar_eq v]
          exact hVertStar v hv

  have hRefPos : ∀ t'' ∈ N_pos.tets, ∃ t ∈ N₀.tets, pecsTetRefinesPos π_fin t'' t := by
    intro t'' ht''
    rcases List.mem_map.mp ht'' with ⟨t', ht', rfl⟩
    rcases hParent_spec ht' with ⟨ht, hSub⟩
    refine ⟨parentTet t', ht, ?_, ?_⟩
    · rwa [hg_finset]
    · have hSubCarr : zhSimplexCarrier N_fin.n (zhTetFinset t') ⊆ N_fin.carrier :=
        fun w hw => ⟨t', ht', hw⟩
      have hJ_ne : tetJac π_fin t' (parentTet t') ≠ 0 :=
        hJac_ne_zero (hAff_fin.1.2.2.1 t' ht') (hAff₀.1.2.2.1 _ ht)
          (hInj.mono hSubCarr) hSub
      change 0 < tetJac π_fin (g t') (parentTet t')
      dsimp only [g, flip]
      by_cases hpos : 0 < tetJac π_fin t' (parentTet t')
      · simp only [hpos, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [hpos, not_false_eq_true, decide_true, ↓reduceIte, hJac_rev]
        have hlt : tetJac π_fin t' (parentTet t') < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hJ_ne
        linarith

  exact ⟨tets_pos, hCarr_eq, hBdry_eq, hStar_eq, hAff_pos, hSep_pos, hRefPos⟩


theorem pecs_compact_cover_sphere_indicator : ∀ (K₁ N_pos : ZHCombMan3)
      (Q_buf₁ : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (Φ₁ : (Fin K₁.n → ℝ) → Torus3)
      (ι_N : Fin N_pos.n → Fin K₁.n)
      (B_in B_out : Set (Fin N_pos.n → ℝ))
      (K_inner_set K_outer_set : Set (Fin K₁.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam_N : (j : Fin m) → Fin (S_fam j).n → Fin N_pos.n)
      (bic_fam_N : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N_pos.n → ℝ))
      (U_in U_out : Set (Fin N_pos.n → ℝ)),
      let ι_fam := fun j => ι_N ∘ ι_fam_N j
      let bic_fam := fun j q => pbtcPushLinear ι_N (bic_fam_N j q)
      Function.Injective ι_N →
      IsPECSSepBicollaredSurf N_pos B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out →
      (∀ j : Fin m, IsPBTCComb2Sphere (S_fam j)) →
      ContinuousOn Φ₁ K₁.carrier →
      Set.InjOn Φ₁ K₁.carrier →
      (pbtcOpenPuncture3 (1 / 16))ᶜ ⊆ Φ₁ '' (K₁.carrier \ K₁.bdryCarrier) →
      IsCompact K_inner_set →
      IsCompact K_outer_set →
      K_inner_set ∪ (pbtcPushLinear ι_N '' N_pos.carrier) ∪ K_outer_set = K₁.carrier →
      Disjoint K_inner_set K_outer_set →
      K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) = pbtcPushLinear ι_N '' B_in →
      K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) = pbtcPushLinear ι_N '' B_out →
      Φ₁ '' K_inner_set ⊆ pbtcOpenPuncture3 (6 / 64) →
      Φ₁ '' K_outer_set ⊆ (punctureBox3 (11 / 64))ᶜ →
      Φ₁ '' (pbtcPushLinear ι_N '' N_pos.carrier) ⊆
        pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16) →
      Disjoint (pbtcPushLinear ι_N '' N_pos.carrier)
        (K₁.bdryCarrier ∪
          {w : Fin K₁.n → ℝ | ∃ t ∈ Q_buf₁, w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)}) →
      ∃ χ_in : Torus3 → Bool,
        0 < m ∧
        (∀ j : Fin m, IsPBTCSphereSliceIn K₁ Q_buf₁ (S_fam j) (ι_fam j) (bic_fam j)) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
          Disjoint (bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-1 : ℝ) 1))
                   (bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-1 : ℝ) 1))) ∧
        (∀ j : Fin m,
          Φ₁ '' (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) ⊆
            pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16)) ∧
        ContinuousOn χ_in
          (pbtcOpenPuncture3 (1 / 4) \
            ⋃ j : Fin m, Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier)) ∧
        (∀ p ∈ punctureBox3 (1 / 16), χ_in p = true) ∧
        (∀ p ∈ pbtcOpenPuncture3 (1 / 4) \ pbtcOpenPuncture3 (13 / 64), χ_in p = false) ∧
        (∀ j : Fin m, ∀ u ∈ (S_fam j).carrier,
          χ_in (Φ₁ (bic_fam j (u, -1))) = !χ_in (Φ₁ (bic_fam j (u, 1)))) :=
by
  classical
  intro K₁ N_pos Q_buf₁ Φ₁ ι_N B_in B_out K_inner_set K_outer_set
    m S_fam ι_fam_N bic_fam_N U_in U_out
  dsimp only
  intro hInj_ι_N hSep hSph hCont_Φ₁ hInj_Φ₁ hCover_Φ₁
    hComp_inner hComp_outer hUnion_K₁ hDisj_io
    hInter_inner hInter_outer hPunc_inner hPunc_outer hPunc_N hDisj_N_bdrybuf

  let ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin K₁.n := fun j => ι_N ∘ ι_fam_N j
  let bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin K₁.n → ℝ) :=
    fun j q => pbtcPushLinear ι_N (bic_fam_N j q)

  have hPush_single : ∀ {a₀ b₀ : ℕ} (ι : Fin a₀ → Fin b₀) (i : Fin a₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro a₀ b₀ ι i
    change (∑ k : Fin a₀, ((Pi.single i (1 : ℝ) : Fin a₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) =
      (Pi.single (ι i) (1 : ℝ) : Fin b₀ → ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_comp : ∀ {a₀ b₀ c₀ : ℕ} (ι₂ : Fin b₀ → Fin c₀) (ι₁ : Fin a₀ → Fin b₀)
      (u : Fin a₀ → ℝ),
      pbtcPushLinear ι₂ (pbtcPushLinear ι₁ u) = pbtcPushLinear (ι₂ ∘ ι₁) u := by
    intro a₀ b₀ c₀ ι₂ ι₁ u
    change pbtcPushLinear ι₂ (∑ i : Fin a₀, u i • Pi.single (ι₁ i) (1 : ℝ)) =
      ∑ i : Fin a₀, u i • Pi.single (ι₂ (ι₁ i)) (1 : ℝ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hPush_single]

  have hPush_apply_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → ∀ (u : Fin a₀ → ℝ) (i : Fin a₀),
      pbtcPushLinear ι u (ι i) = u i := by
    intro a₀ b₀ ι hι u i
    change (∑ k : Fin a₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin b₀ → ℝ)) (ι i) = u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : ι i ≠ ι k := fun heq => hki (hι heq).symm
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_inj : ∀ {a₀ b₀ : ℕ} {ι : Fin a₀ → Fin b₀},
      Function.Injective ι → Function.Injective (pbtcPushLinear ι) := by
    intro a₀ b₀ ι hι u v huv
    ext i
    rw [← hPush_apply_inj hι u i, ← hPush_apply_inj hι v i, huv]

  have hInj_pushN : Function.Injective (pbtcPushLinear ι_N) := hPush_inj hInj_ι_N
  have hCont_pushN : Continuous (pbtcPushLinear ι_N) :=
    (pbtcPushLinear ι_N).continuous_of_finiteDimensional

  have hComp_simp : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)),
      IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    let box : Set (Fin n₀ → ℝ) := Set.univ.pi (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    let C₁ : Set (Fin n₀ → ℝ) := {w | ∀ i : Fin n₀, 0 ≤ w i}
    let C₂ : Set (Fin n₀ → ℝ) := {w | ∑ i : Fin n₀, w i = 1}
    let C₃ : Set (Fin n₀ → ℝ) := {w | ∀ i : Fin n₀, i ∉ s → w i = 0}
    have hC₁_eq : C₁ = ⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i} := by ext w; simp [C₁]
    have hCl₁ : IsClosed C₁ := by
      rw [hC₁_eq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hCl₂ : IsClosed C₂ :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    have hC₃_eq : C₃ = ⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w : Fin n₀ → ℝ | w i = 0} := by
      ext w; simp [C₃]
    have hCl₃ : IsClosed C₃ := by
      rw [hC₃_eq]
      exact isClosed_iInter fun i =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    have hSimp_eq : zhSimplexCarrier n₀ s = (C₁ ∩ C₂) ∩ C₃ := by
      ext w
      change ((∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, i ∉ s → w i = 0)) ↔
        ((∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1)) ∧ (∀ i, i ∉ s → w i = 0)
      exact and_assoc.symm
    have hCl_simp : IsClosed (zhSimplexCarrier n₀ s) := by
      rw [hSimp_eq]
      exact (hCl₁.inter hCl₂).inter hCl₃
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    refine ⟨hw0 i, ?_⟩
    calc w i ≤ ∑ j : Fin n₀, w j := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      _ = 1 := hw1

  have hComp_man : ∀ (K : ZHCombMan3), IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ =>
      hComp_simp K.n (zhTetFinset t)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_proj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord 1)).prodMk
        (continuous_quot_mk.comp (hCont_coord 2)))

  have hComp_box16 : IsCompact (punctureBox3 (1 / 16)) := by
    let P₁₆ : Set R3 := {x : R3 | ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| ≤ 1 / 16}
    have hP₁₆_eq : P₁₆ = ⋂ i : Fin 3, {x : R3 | |x i - (1 / 2 : ℝ)| ≤ 1 / 16} := by
      ext x; simp [P₁₆]
    have hCl_P₁₆ : IsClosed P₁₆ := by
      rw [hP₁₆_eq]
      exact isClosed_iInter fun i =>
        isClosed_le ((hCont_coord i).sub continuous_const).abs continuous_const
    have hComp_P₁₆ : IsCompact P₁₆ := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_P₁₆ ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
        intro i
        have hi := abs_le.mp (hx i)
        have habs : |x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (x i)]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]
    exact hComp_P₁₆.image hCont_proj

  obtain ⟨_, _, _, hB_union,
    ⟨O_in, O_out, hOpen_Oin, hOpen_Oout, hUin_eq, hUout_eq⟩,
    hDisj_U, hCompl_SigmaN, hBin_sub, hBout_sub,
    hSurf_fam, hDisj_bic2, hSides_fam⟩ := hSep

  have hPushN_sub_K₁ : pbtcPushLinear ι_N '' N_pos.carrier ⊆ K₁.carrier := by
    intro w hw
    rw [← hUnion_K₁]
    exact Or.inl (Or.inr hw)

  have hSlice_fam : ∀ j : Fin m,
      IsPBTCSphereSliceIn K₁ Q_buf₁ (S_fam j) (ι_fam j) (bic_fam j) := by
    intro j
    obtain ⟨_, _, hInj_ιNj, _, hCont_bicNj, hInj_bicNj, hMaps_bicNj, hBic0_Nj,
      ⟨O_bic1, hOpen_Obic1, hObic1_eq⟩, _, _, _⟩ := hSurf_fam j
    have hSub_1_2 : (S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1 ⊆
        (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      Set.prod_mono_right (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    refine ⟨hSph j, hInj_ι_N.comp hInj_ιNj,
      hCont_pushN.comp_continuousOn (hCont_bicNj.mono hSub_1_2),
      fun q₁ hq₁ q₂ hq₂ hEq => hInj_bicNj (hSub_1_2 hq₁) (hSub_1_2 hq₂) (hInj_pushN hEq),
      ?_, ?_, ?_⟩
    · intro q hq
      have hwN : bic_fam_N j q ∈ N_pos.carrier := (hMaps_bicNj (hSub_1_2 hq)).1
      have hw_push : bic_fam j q ∈ pbtcPushLinear ι_N '' N_pos.carrier :=
        ⟨bic_fam_N j q, hwN, rfl⟩
      exact ⟨hPushN_sub_K₁ hw_push, Set.disjoint_left.mp hDisj_N_bdrybuf hw_push⟩
    · intro u hu
      change pbtcPushLinear ι_N (bic_fam_N j (u, 0)) = pbtcPushLinear (ι_N ∘ ι_fam_N j) u
      rw [hBic0_Nj u hu, hPush_comp]
    · let F_j : Set (Fin K₁.n → ℝ) :=
        K_inner_set ∪ (pbtcPushLinear ι_N '' (N_pos.carrier ∩ O_bic1ᶜ)) ∪ K_outer_set
      have hComp_mid : IsCompact (N_pos.carrier ∩ O_bic1ᶜ) :=
        (hComp_man N_pos).inter_right hOpen_Obic1.isClosed_compl
      have hComp_Fj : IsCompact F_j :=
        (hComp_inner.union (hComp_mid.image hCont_pushN)).union hComp_outer
      refine ⟨F_jᶜ, hComp_Fj.isClosed.isOpen_compl, ?_⟩
      ext w
      constructor
      · rintro ⟨hw_not_Fj, hw_K₁⟩
        rw [← hUnion_K₁] at hw_K₁
        rcases hw_K₁ with (hw_in | ⟨u, hu_N, rfl⟩) | hw_out
        · exact False.elim (hw_not_Fj (Or.inl (Or.inl hw_in)))
        · have hu_Obic1 : u ∈ O_bic1 := by
            by_contra hu_not_O
            exact hw_not_Fj (Or.inl (Or.inr ⟨u, ⟨hu_N, hu_not_O⟩, rfl⟩))
          have hu_ON : u ∈ bic_fam_N j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) := by
            rw [← hObic1_eq]
            exact ⟨hu_Obic1, hu_N⟩
          rcases hu_ON with ⟨q, hq, rfl⟩
          exact ⟨q, hq, rfl⟩
        · exact False.elim (hw_not_Fj (Or.inr hw_out))
      · rintro ⟨q, hq, rfl⟩
        let u := bic_fam_N j q
        have hq_2 : q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
        have hu_int : u ∈ N_pos.carrier \ N_pos.bdryCarrier := hMaps_bicNj hq_2
        have hu_ON : u ∈ bic_fam_N j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) :=
          ⟨q, hq, rfl⟩
        have hu_Obic1 : u ∈ O_bic1 := by
          rw [← hObic1_eq] at hu_ON
          exact hu_ON.1
        refine ⟨?_, hPushN_sub_K₁ ⟨u, hu_int.1, rfl⟩⟩
        rintro ((h_in | ⟨u', ⟨_, hu'_not_O⟩, hEq⟩) | h_out)
        · have hmem : pbtcPushLinear ι_N u ∈
              K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) :=
            ⟨h_in, ⟨u, hu_int.1, rfl⟩⟩
          rw [hInter_inner] at hmem
          rcases hmem with ⟨b, hb_in, hEq⟩
          have hbu : b = u := hInj_pushN hEq
          exact hu_int.2 (hB_union ▸ Or.inl (hbu ▸ hb_in))
        · have hu'u : u' = u := hInj_pushN hEq
          exact hu'_not_O (hu'u ▸ hu_Obic1)
        · have hmem : pbtcPushLinear ι_N u ∈
              K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) :=
            ⟨h_out, ⟨u, hu_int.1, rfl⟩⟩
          rw [hInter_outer] at hmem
          rcases hmem with ⟨b, hb_out, hEq⟩
          have hbu : b = u := hInj_pushN hEq
          exact hu_int.2 (hB_union ▸ Or.inr (hbu ▸ hb_out))

  have hDisj_bic : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      Disjoint (bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-1 : ℝ) 1))
               (bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    have hEqN : bic_fam_N j₂ q₂ = bic_fam_N j₁ q₁ := hInj_pushN hEq
    have hq₁_2 : q₁ ∈ (S_fam j₁).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      ⟨hq₁.1, by linarith [hq₁.2.1], by linarith [hq₁.2.2]⟩
    have hq₂_2 : q₂ ∈ (S_fam j₂).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      ⟨hq₂.1, by linarith [hq₂.2.1], by linarith [hq₂.2.2]⟩
    exact Set.disjoint_left.mp (hDisj_bic2 j₁ j₂ hne)
      ⟨q₁, hq₁_2, rfl⟩ ⟨q₂, hq₂_2, hEqN⟩

  have hPunc_bic : ∀ j : Fin m,
      Φ₁ '' (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) ⊆
        pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16) := by
    intro j
    obtain ⟨_, _, _, _, _, _, hMaps_bicNj, _, _, _, _, _⟩ := hSurf_fam j
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hq_2 : q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hwN : bic_fam_N j q ∈ N_pos.carrier := (hMaps_bicNj hq_2).1
    exact hPunc_N ⟨pbtcPushLinear ι_N (bic_fam_N j q), ⟨bic_fam_N j q, hwN, rfl⟩, rfl⟩

  let Sigma_N : Set (Fin N_pos.n → ℝ) :=
    ⋃ j : Fin m, pbtcPushLinear (ι_fam_N j) '' (S_fam j).carrier
  let Sigma_K : Set (Fin K₁.n → ℝ) :=
    ⋃ j : Fin m, pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let Sigma_T : Set Torus3 :=
    ⋃ j : Fin m, Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier)

  have hPush_SigmaN : pbtcPushLinear ι_N '' Sigma_N = Sigma_K := by
    dsimp only [Sigma_N, Sigma_K, ι_fam]
    rw [Set.image_iUnion]
    refine Set.iUnion_congr fun j => ?_
    rw [← Set.image_comp]
    refine Set.image_congr fun u _ => ?_
    exact hPush_comp ι_N (ι_fam_N j) u

  have hΦ₁_SigmaK : Φ₁ '' Sigma_K = Sigma_T := by
    dsimp only [Sigma_K, Sigma_T]
    rw [Set.image_iUnion]

  have hSigmaN_sub : Sigma_N ⊆ N_pos.carrier := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨j, u, hu, rfl⟩
    obtain ⟨_, _, _, _, _, _, hMaps_bicNj, hBic0_Nj, _, _, _, _⟩ := hSurf_fam j
    rw [← hBic0_Nj u hu]
    exact (hMaps_bicNj ⟨hu, by norm_num, by norm_num⟩).1

  let W_in_cl : Set (Fin N_pos.n → ℝ) := N_pos.carrier ∩ O_outᶜ
  let W_out_cl : Set (Fin N_pos.n → ℝ) := N_pos.carrier ∩ O_inᶜ

  have hWin_iff : ∀ u : Fin N_pos.n → ℝ,
      u ∈ W_in_cl ↔ u ∈ N_pos.carrier ∧ u ∉ U_out := by
    intro u
    rw [hUout_eq]
    simp only [W_in_cl, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto

  have hWout_iff : ∀ u : Fin N_pos.n → ℝ,
      u ∈ W_out_cl ↔ u ∈ N_pos.carrier ∧ u ∉ U_in := by
    intro u
    rw [hUin_eq]
    simp only [W_out_cl, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto

  have hComp_Win : IsCompact W_in_cl :=
    (hComp_man N_pos).inter_right hOpen_Oout.isClosed_compl
  have hComp_Wout : IsCompact W_out_cl :=
    (hComp_man N_pos).inter_right hOpen_Oin.isClosed_compl

  have hUnion_W : W_in_cl ∪ W_out_cl = N_pos.carrier := by
    ext u
    rw [Set.mem_union, hWin_iff, hWout_iff]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      by_cases hu_out : u ∈ U_out
      · exact Or.inr ⟨hu, fun hu_in => Set.disjoint_left.mp hDisj_U hu_in hu_out⟩
      · exact Or.inl ⟨hu, hu_out⟩

  have hInter_W : W_in_cl ∩ W_out_cl = Sigma_N := by
    ext u
    rw [Set.mem_inter_iff, hWin_iff, hWout_iff]
    constructor
    · rintro ⟨⟨hu_c, hu_not_out⟩, ⟨_, hu_not_in⟩⟩
      by_contra hu_not_Sig
      have hdiff : u ∈ N_pos.carrier \ Sigma_N := ⟨hu_c, hu_not_Sig⟩
      rw [hCompl_SigmaN] at hdiff
      rcases hdiff with hu_in | hu_out
      · exact hu_not_in hu_in
      · exact hu_not_out hu_out
    · intro hu_Sig
      have hu_c : u ∈ N_pos.carrier := hSigmaN_sub hu_Sig
      have hnot_diff : u ∉ N_pos.carrier \ Sigma_N := fun h => h.2 hu_Sig
      rw [hCompl_SigmaN] at hnot_diff
      exact ⟨⟨hu_c, fun h => hnot_diff (Or.inr h)⟩,
             ⟨hu_c, fun h => hnot_diff (Or.inl h)⟩⟩

  let K_in_cl : Set (Fin K₁.n → ℝ) := K_inner_set ∪ (pbtcPushLinear ι_N '' W_in_cl)
  let K_out_cl : Set (Fin K₁.n → ℝ) := K_outer_set ∪ (pbtcPushLinear ι_N '' W_out_cl)

  have hComp_Kin : IsCompact K_in_cl :=
    hComp_inner.union (hComp_Win.image hCont_pushN)
  have hComp_Kout : IsCompact K_out_cl :=
    hComp_outer.union (hComp_Wout.image hCont_pushN)

  have hUnion_Kcl : K_in_cl ∪ K_out_cl = K₁.carrier := by
    calc K_in_cl ∪ K_out_cl
        = K_inner_set ∪ ((pbtcPushLinear ι_N '' W_in_cl) ∪ (pbtcPushLinear ι_N '' W_out_cl)) ∪
            K_outer_set := by
          ext w; simp only [K_in_cl, K_out_cl, Set.mem_union]; tauto
      _ = K_inner_set ∪ (pbtcPushLinear ι_N '' (W_in_cl ∪ W_out_cl)) ∪ K_outer_set := by
          rw [Set.image_union]
      _ = K_inner_set ∪ (pbtcPushLinear ι_N '' N_pos.carrier) ∪ K_outer_set := by
          rw [hUnion_W]
      _ = K₁.carrier := hUnion_K₁

  have hKin_sub_K₁ : K_in_cl ⊆ K₁.carrier := by
    intro w hw; rw [← hUnion_Kcl]; exact Or.inl hw
  have hKout_sub_K₁ : K_out_cl ⊆ K₁.carrier := by
    intro w hw; rw [← hUnion_Kcl]; exact Or.inr hw

  have hInter_Kcl : K_in_cl ∩ K_out_cl = Sigma_K := by
    ext w
    constructor
    · rintro ⟨hw_in | ⟨u₁, hu₁, rfl⟩, hw_out | ⟨u₂, hu₂, hEq⟩⟩
      · exact False.elim (Set.disjoint_left.mp hDisj_io hw_in hw_out)
      · rw [← hEq] at hw_in
        have hu₂_c : u₂ ∈ N_pos.carrier := ((hWout_iff u₂).mp hu₂).1
        have hmem : pbtcPushLinear ι_N u₂ ∈
            K_inner_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) :=
          ⟨hw_in, ⟨u₂, hu₂_c, rfl⟩⟩
        rw [hInter_inner] at hmem
        rcases hmem with ⟨b, hb_in, hEqb⟩
        have hbu : b = u₂ := hInj_pushN hEqb
        exact False.elim (((hWout_iff u₂).mp hu₂).2 (hBin_sub (hbu ▸ hb_in)))
      · have hu₁_c : u₁ ∈ N_pos.carrier := ((hWin_iff u₁).mp hu₁).1
        have hmem : pbtcPushLinear ι_N u₁ ∈
            K_outer_set ∩ (pbtcPushLinear ι_N '' N_pos.carrier) :=
          ⟨hw_out, ⟨u₁, hu₁_c, rfl⟩⟩
        rw [hInter_outer] at hmem
        rcases hmem with ⟨b, hb_out, hEqb⟩
        have hbu : b = u₁ := hInj_pushN hEqb
        exact False.elim (((hWin_iff u₁).mp hu₁).2 (hBout_sub (hbu ▸ hb_out)))
      · have hu₂₁ : u₂ = u₁ := hInj_pushN hEq
        have hu₁_Sig : u₁ ∈ Sigma_N := by
          rw [← hInter_W]
          exact ⟨hu₁, hu₂₁ ▸ hu₂⟩
        rw [← hPush_SigmaN]
        exact ⟨u₁, hu₁_Sig, rfl⟩
    · intro hw_SigK
      rw [← hPush_SigmaN] at hw_SigK
      rcases hw_SigK with ⟨u, hu_SigN, rfl⟩
      rw [← hInter_W] at hu_SigN
      exact ⟨Or.inr ⟨u, hu_SigN.1, rfl⟩, Or.inr ⟨u, hu_SigN.2, rfl⟩⟩

  let C_in : Set Torus3 := punctureBox3 (1 / 16) ∪ (Φ₁ '' K_in_cl)
  let C_out : Set Torus3 := Φ₁ '' K_out_cl

  have hComp_Cin : IsCompact C_in :=
    hComp_box16.union (hComp_Kin.image_of_continuousOn (hCont_Φ₁.mono hKin_sub_K₁))
  have hComp_Cout : IsCompact C_out :=
    hComp_Kout.image_of_continuousOn (hCont_Φ₁.mono hKout_sub_K₁)

  have hCl_Cin : IsClosed C_in := hComp_Cin.isClosed
  have hCl_Cout : IsClosed C_out := hComp_Cout.isClosed

  have hUnion_C : C_in ∪ C_out = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    by_cases hp_open : p ∈ pbtcOpenPuncture3 (1 / 16)
    · rcases hp_open with ⟨x, hx, rfl⟩
      exact Or.inl (Or.inl ⟨x, fun i => le_of_lt (hx i), rfl⟩)
    · rcases hCover_Φ₁ hp_open with ⟨w, ⟨hw_K₁, _⟩, rfl⟩
      rw [← hUnion_Kcl] at hw_K₁
      rcases hw_K₁ with hw_in | hw_out
      · exact Or.inl (Or.inr ⟨w, hw_in, rfl⟩)
      · exact Or.inr ⟨w, hw_out, rfl⟩

  have hDisj_box_Cout : Disjoint (punctureBox3 (1 / 16)) C_out := by
    rw [Set.disjoint_left]
    rintro p hp_box ⟨w, hw_out | ⟨u, hu_Wout, rfl⟩, rfl⟩
    · have hp_not11 : Φ₁ w ∈ (punctureBox3 (11 / 64))ᶜ := hPunc_outer ⟨w, hw_out, rfl⟩
      rcases hp_box with ⟨x, hx, hproj⟩
      exact hp_not11 ⟨x, fun i => le_trans (hx i) (by norm_num), hproj⟩
    · have hu_c : u ∈ N_pos.carrier := ((hWout_iff u).mp hu_Wout).1
      have hp_N := hPunc_N ⟨pbtcPushLinear ι_N u, ⟨u, hu_c, rfl⟩, rfl⟩
      exact hp_N.2 hp_box

  have hInter_C : C_in ∩ C_out = Sigma_T := by
    have hEq1 : C_in ∩ C_out = (Φ₁ '' K_in_cl) ∩ (Φ₁ '' K_out_cl) := by
      ext p
      simp only [C_in, C_out, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨hp_box | hp_in, hp_out⟩
        · exact False.elim (Set.disjoint_left.mp hDisj_box_Cout hp_box hp_out)
        · exact ⟨hp_in, hp_out⟩
      · rintro ⟨hp_in, hp_out⟩
        exact ⟨Or.inr hp_in, hp_out⟩
    rw [hEq1, ← hInj_Φ₁.image_inter hKin_sub_K₁ hKout_sub_K₁, hInter_Kcl, hΦ₁_SigmaK]

  have hCin_sub_13 : C_in ⊆ pbtcOpenPuncture3 (13 / 64) := by
    rintro p (⟨x, hx, rfl⟩ | ⟨w, hw_in | ⟨u, hu_Win, rfl⟩, rfl⟩)
    · exact ⟨x, fun i => lt_of_le_of_lt (hx i) (by norm_num), rfl⟩
    · rcases hPunc_inner ⟨w, hw_in, rfl⟩ with ⟨x, hx, hproj⟩
      exact ⟨x, fun i => lt_trans (hx i) (by norm_num), hproj⟩
    · have hu_c : u ∈ N_pos.carrier := ((hWin_iff u).mp hu_Win).1
      exact (hPunc_N ⟨pbtcPushLinear ι_N u, ⟨u, hu_c, rfl⟩, rfl⟩).1

  let χ_in : Torus3 → Bool := fun p => @decide (p ∈ C_in) (Classical.propDecidable _)
  have hχ_true : ∀ p : Torus3, p ∈ C_in → χ_in p = true :=
    fun p hp => @decide_eq_true (p ∈ C_in) (Classical.propDecidable _) hp
  have hχ_false : ∀ p : Torus3, p ∉ C_in → χ_in p = false :=
    fun p hp => @decide_eq_false (p ∈ C_in) (Classical.propDecidable _) hp

  have hCont_χ : ContinuousOn χ_in (pbtcOpenPuncture3 (1 / 4) \ Sigma_T) := by
    intro p ⟨_, hp_not_Sig⟩
    rw [← hInter_C] at hp_not_Sig
    by_cases hp_in : p ∈ C_in
    · have hp_not_out : p ∈ C_outᶜ := fun hp_out => hp_not_Sig ⟨hp_in, hp_out⟩
      have hEv : (fun _ : Torus3 => true) =ᶠ[nhds p] χ_in :=
        Filter.eventuallyEq_of_mem (hCl_Cout.isOpen_compl.mem_nhds hp_not_out)
          fun q hq_not_out => by
            have hq_u : q ∈ C_in ∪ C_out := hUnion_C ▸ Set.mem_univ q
            exact (hχ_true q (hq_u.resolve_right hq_not_out)).symm
      exact (continuousAt_const.congr hEv).continuousWithinAt
    · have hEv : (fun _ : Torus3 => false) =ᶠ[nhds p] χ_in :=
        Filter.eventuallyEq_of_mem (hCl_Cin.isOpen_compl.mem_nhds hp_in)
          fun q hq_not_in => (hχ_false q hq_not_in).symm
      exact (continuousAt_const.congr hEv).continuousWithinAt

  have hχ_on_box : ∀ p ∈ punctureBox3 (1 / 16), χ_in p = true :=
    fun p hp => hχ_true p (Or.inl hp)

  have hχ_on_ann : ∀ p ∈ pbtcOpenPuncture3 (1 / 4) \ pbtcOpenPuncture3 (13 / 64),
      χ_in p = false :=
    fun p hp => hχ_false p (fun hp_in => hp.2 (hCin_sub_13 hp_in))

  have hχ_Uin : ∀ w_N ∈ U_in, χ_in (Φ₁ (pbtcPushLinear ι_N w_N)) = true := by
    intro w_N hw_in
    have hw_c : w_N ∈ N_pos.carrier := by rw [hUin_eq] at hw_in; exact hw_in.2
    have hw_not_out : w_N ∉ U_out := Set.disjoint_left.mp hDisj_U hw_in
    have hw_Win : w_N ∈ W_in_cl := (hWin_iff w_N).mpr ⟨hw_c, hw_not_out⟩
    exact hχ_true _ (Or.inr ⟨pbtcPushLinear ι_N w_N, Or.inr ⟨w_N, hw_Win, rfl⟩, rfl⟩)

  have hχ_Uout : ∀ w_N ∈ U_out, χ_in (Φ₁ (pbtcPushLinear ι_N w_N)) = false := by
    intro w_N hw_out
    have hw_diff : w_N ∈ N_pos.carrier \ Sigma_N := hCompl_SigmaN.symm ▸ Or.inr hw_out
    have hw_not_in : w_N ∉ U_in := fun h_in => Set.disjoint_left.mp hDisj_U h_in hw_out
    have hw_Wout : w_N ∈ W_out_cl := (hWout_iff w_N).mpr ⟨hw_diff.1, hw_not_in⟩
    let z := pbtcPushLinear ι_N w_N
    have hz_Kout : z ∈ K_out_cl := Or.inr ⟨w_N, hw_Wout, rfl⟩
    have hz_K₁ : z ∈ K₁.carrier := hKout_sub_K₁ hz_Kout
    have hΦz_Cout : Φ₁ z ∈ C_out := ⟨z, hz_Kout, rfl⟩
    refine hχ_false _ (fun hΦz_Cin => ?_)
    have hΦz_SigT : Φ₁ z ∈ Sigma_T := hInter_C ▸ ⟨hΦz_Cin, hΦz_Cout⟩
    rw [← hΦ₁_SigmaK] at hΦz_SigT
    rcases hΦz_SigT with ⟨z', hz'_SigK, hEqΦ⟩
    have hz'_K₁ : z' ∈ K₁.carrier :=
      hKin_sub_K₁ (hInter_Kcl ▸ hz'_SigK).1
    have hzz' : z = z' := hInj_Φ₁ hz_K₁ hz'_K₁ hEqΦ.symm
    have hz_SigK : z ∈ Sigma_K := hzz' ▸ hz'_SigK
    rw [← hPush_SigmaN] at hz_SigK
    rcases hz_SigK with ⟨u', hu'_SigN, hEq_push⟩
    have hu'w : u' = w_N := hInj_pushN hEq_push
    exact hw_diff.2 (hu'w ▸ hu'_SigN)

  have hχ_flip : ∀ j : Fin m, ∀ u ∈ (S_fam j).carrier,
      χ_in (Φ₁ (bic_fam j (u, -1))) = !χ_in (Φ₁ (bic_fam j (u, 1))) := by
    intro j u hu
    have hm1 : (-1 : ℝ) ∈ Set.Ico (-2 : ℝ) 0 := ⟨by norm_num, by norm_num⟩
    have hp1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    rcases hSides_fam j with hBranch1 | hBranch2
    · have h_neg : bic_fam_N j (u, -1) ∈ U_in := (hBranch1 u hu).1 (-1) hm1
      have h_pos : bic_fam_N j (u, 1) ∈ U_out := (hBranch1 u hu).2 1 hp1
      change χ_in (Φ₁ (pbtcPushLinear ι_N (bic_fam_N j (u, -1)))) =
        !χ_in (Φ₁ (pbtcPushLinear ι_N (bic_fam_N j (u, 1))))
      rw [hχ_Uin _ h_neg, hχ_Uout _ h_pos]
      rfl
    · have h_neg : bic_fam_N j (u, -1) ∈ U_out := (hBranch2 u hu).1 (-1) hm1
      have h_pos : bic_fam_N j (u, 1) ∈ U_in := (hBranch2 u hu).2 1 hp1
      change χ_in (Φ₁ (pbtcPushLinear ι_N (bic_fam_N j (u, -1)))) =
        !χ_in (Φ₁ (pbtcPushLinear ι_N (bic_fam_N j (u, 1))))
      rw [hχ_Uout _ h_neg, hχ_Uin _ h_pos]
      rfl

  have hm_pos : 0 < m := by
    by_contra hm_not_pos
    have hm0 : m = 0 := by omega
    have hSigT_empty : Sigma_T = ∅ := by
      ext p
      simp only [Sigma_T, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro j
      exact Fin.elim0 (hm0 ▸ j)
    have hDisj_C : Disjoint C_in C_out :=
      Set.disjoint_iff_inter_eq_empty.mpr (hInter_C.trans hSigT_empty)
    have hEq_Cin : C_in = C_outᶜ := by
      ext p
      constructor
      · intro hp hpo; exact Set.disjoint_left.mp hDisj_C hp hpo
      · intro hnpo
        have hu : p ∈ C_in ∪ C_out := hUnion_C ▸ Set.mem_univ p
        exact hu.resolve_right hnpo
    have hEq_Cout : C_out = C_inᶜ := by
      ext p
      constructor
      · intro hpo hp; exact Set.disjoint_left.mp hDisj_C hp hpo
      · intro hnpi
        have hu : p ∈ C_in ∪ C_out := hUnion_C ▸ Set.mem_univ p
        exact hu.resolve_left hnpi
    have hOpen_Cin : IsOpen C_in := hEq_Cin ▸ hCl_Cout.isOpen_compl
    have hOpen_Cout : IsOpen C_out := hEq_Cout ▸ hCl_Cin.isOpen_compl
    have hSurj_proj : torus3Proj '' (Set.univ : Set R3) = Set.univ := by
      ext ⟨a₀, a₁, a₂⟩
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a₀
      obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective a₁
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective a₂
      refine ⟨BraidClosure.mkR3 x₀ x₁ x₂, ?_⟩
      simp [torus3Proj, BraidClosure.mkR3]
    have hPreconn_Torus3 : IsPreconnected (Set.univ : Set Torus3) := by
      rw [← hSurj_proj]
      exact isPreconnected_univ.image torus3Proj hCont_proj.continuousOn
    let p_ctr : Torus3 := torus3Proj (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
    have hp_ctr_box : p_ctr ∈ punctureBox3 (1 / 16) := by
      refine ⟨BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2), fun i => ?_, rfl⟩
      fin_cases i <;> simp [BraidClosure.mkR3]
    have hp_ctr_Cin : p_ctr ∈ C_in := Or.inl hp_ctr_box
    have hUniv_sub_Cin : (Set.univ : Set Torus3) ⊆ C_in :=
      IsPreconnected.subset_left_of_subset_union hOpen_Cin hOpen_Cout hDisj_C
        (by rw [hUnion_C]) ⟨p_ctr, Set.mem_univ _, hp_ctr_Cin⟩ hPreconn_Torus3
    let p_zero : Torus3 := torus3Proj (BraidClosure.mkR3 0 0 0)
    have hp_zero_13 : p_zero ∈ pbtcOpenPuncture3 (13 / 64) :=
      hCin_sub_13 (hUniv_sub_Cin (Set.mem_univ p_zero))
    rcases hp_zero_13 with ⟨y, hy, hproj⟩
    have h0 : (QuotientAddGroup.mk (y 0) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk ((BraidClosure.mkR3 0 0 0) 0) :=
      congrArg Prod.fst hproj
    have hmk0 : (BraidClosure.mkR3 0 0 0) 0 = 0 := by simp [BraidClosure.mkR3]
    rw [hmk0] at h0
    have hmem := QuotientAddGroup.eq.mp h0
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
    have hk_real : (k : ℝ) = -y 0 := by
      simpa [zsmul_eq_mul] using hk
    have hb := abs_lt.mp (hy 0)
    have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
    have hhi : (k : ℝ) < (0 : ℝ) := by linarith
    have hlo_z : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hhi_z : k < (0 : ℤ) := by exact_mod_cast hhi
    omega

  exact ⟨χ_in, hm_pos, hSlice_fam, hDisj_bic, hPunc_bic,
    hCont_χ, hχ_on_box, hχ_on_ann, hχ_flip⟩


theorem pecs_shell_bicollar_half_subcomplex_star_affine : SSBCStarAffineUpgradeProp →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam_N : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam_N : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ))
      (j : Fin m)
      (G_in G_out : Set (Fin N.n → ℝ)),
      let Sigma_N := pbtcPushLinear (ι_fam_N j) '' (S_fam j).carrier
      let W_in := N.carrier ∩ G_in
      let W_out := N.carrier ∩ G_out
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out →
      IsOpen G_in →
      IsOpen G_out →
      Disjoint W_in W_out →
      N.carrier \ Sigma_N = W_in ∪ W_out →
      ((∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          bic_fam_N j (u, s) ∈ W_out ∧ bic_fam_N j (u, -s) ∈ W_in) ∨
       (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          bic_fam_N j (u, -s) ∈ W_out ∧ bic_fam_N j (u, s) ∈ W_in)) →
      (∀ t_N ∈ N.tets, ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N),
        w ∉ Sigma_N → (w ∈ W_out ↔ pecsTetBary N.n t_N ∈ W_out)) ∧
      (∀ f_N : Finset (Fin N.n),
        f_N.card = 3 →
        zhSimplexCarrier N.n f_N ⊆ Sigma_N →
        (∃ t_N ∈ N.tets, f_N ⊆ zhTetFinset t_N) →
        (N.tets.filter (fun t_N =>
          @decide (pecsTetBary N.n t_N ∈ W_out) (Classical.propDecidable _) &&
          decide (f_N ⊆ zhTetFinset t_N))).length = 1) ∧
      (∃ (N_half : ZHCombMan3)
         (ι_H : Fin N_half.n → Fin N.n)
         (ι_bdry_H : Fin (S_fam j).n → Fin N_half.n),
         Function.Injective ι_H ∧
         Function.Injective ι_bdry_H ∧
         (∀ u : Fin (S_fam j).n, ι_H (ι_bdry_H u) = ι_fam_N j u) ∧
         IsZHOrientablePLMan3 N_half ∧
         (∀ t_H ∈ N_half.tets,
           pbtcMapTet ι_H t_H ∈ N.tets ∧
           pecsTetBary N.n (pbtcMapTet ι_H t_H) ∈ W_out) ∧
         (∀ t_N ∈ N.tets,
           pecsTetBary N.n t_N ∈ W_out →
           ∃ t_H ∈ N_half.tets, pbtcMapTet ι_H t_H = t_N) ∧
         pbtcPushLinear ι_H '' N_half.carrier = W_out ∪ Sigma_N ∧
         (∀ u₀ : Fin (S_fam j).n,
           (∃ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H ∧ ι_bdry_H u₀ ∈ f_H) ∧
           N_half.closedStar (ι_bdry_H u₀) ∩ N_half.bdryCarrier =
             {z ∈ N_half.closedStar (ι_bdry_H u₀) | pbtcPushLinear ι_H z ∈ Sigma_N})) :=
by
  classical
  have hExtR3 : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => by
    simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => by
    simp [BraidClosure.mkR3]

  let mkStarLin : ∀ (k : ℕ), (Fin k → R3) → ((Fin k → ℝ) →ₗ[ℝ] R3) :=
    fun k pos => {
      toFun := fun w => ∑ i : Fin k, w i • pos i
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }

  have hStarLinSingle : ∀ {k : ℕ} (pos : Fin k → R3) (u : Fin k),
      mkStarLin k pos (Pi.single u 1) = pos u := by
    intro k pos u
    change ∑ i : Fin k, ((Pi.single u (1 : ℝ) : Fin k → ℝ) i) • pos i = pos u
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))

  let reflZLin : R3 →ₗ[ℝ] R3 := {
    toFun := reflectZ
    map_add' := fun x y => hExtR3 _ _
      (by simp [reflectZ, PiLp.add_apply])
      (by simp [reflectZ, PiLp.add_apply])
      (by simp [reflectZ, PiLp.add_apply]; ring)
    map_smul' := fun r x => hExtR3 _ _
      (by simp [reflectZ, PiLp.smul_apply, smul_eq_mul])
      (by simp [reflectZ, PiLp.smul_apply, smul_eq_mul])
      (by simp [reflectZ, PiLp.smul_apply, smul_eq_mul])
  }

  have hReflInv : ∀ x : R3, reflectZ (reflectZ x) = x := fun x =>
    hExtR3 _ _ (by simp [reflectZ]) (by simp [reflectZ]) (by simp [reflectZ])

  have hRefl2 : ∀ x : R3, (reflectZ x) 2 = -(x 2) := fun x => by simp [reflectZ]

  have hReflNorm : ∀ x : R3, ‖reflectZ x‖ = ‖x‖ := by
    intro x
    have h1 : ‖reflectZ x‖ ^ 2 = ∑ i : Fin 3, ‖(reflectZ x).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (reflectZ x)
    have h2 : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at h1 h2
    have c0 : ‖(reflectZ x).ofLp 0‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 := by simp [reflectZ]
    have c1 : ‖(reflectZ x).ofLp 1‖ ^ 2 = ‖x.ofLp 1‖ ^ 2 := by simp [reflectZ]
    have c2 : ‖(reflectZ x).ofLp 2‖ ^ 2 = ‖x.ofLp 2‖ ^ 2 := by simp [reflectZ, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg (reflectZ x)) (norm_nonneg x)).mp (by linarith)

  have hSingleSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {u : Fin k},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier k s := by
    intro k s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = u <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ u := fun hEq => hi (hEq ▸ hu)
      simp [Pi.single_eq_of_ne hne]

  have hSimpMono : ∀ {k : ℕ} {s₁ s₂ : Finset (Fin k)},
      s₁ ⊆ s₂ → zhSimplexCarrier k s₁ ⊆ zhSimplexCarrier k s₂ :=
    fun hsub _ hw => ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his₁ => hi (hsub his₁))⟩

  have hBaryMem : ∀ {k : ℕ} (t : Fin k × Fin k × Fin k × Fin k),
      pecsTetBary k t ∈ zhSimplexCarrier k (zhTetFinset t) := by
    intro k t
    have hPi0 : ∀ u i : Fin k, 0 ≤ (Pi.single u (1 : ℝ) : Fin k → ℝ) i := by
      intro u i; by_cases h : i = u <;> simp [h]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [pecsTetBary, zhTetBaryComb]
      nlinarith [hPi0 t.1 i, hPi0 t.2.1 i, hPi0 t.2.2.1 i, hPi0 t.2.2.2 i]
    · dsimp [pecsTetBary, zhTetBaryComb]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hS : ∀ u : Fin k, ∑ i : Fin k, (Pi.single u (1 : ℝ) : Fin k → ℝ) i = 1 :=
        fun _ => by simp
      rw [hS, hS, hS, hS]; norm_num
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h1, h2, h3, h4⟩
      dsimp [pecsTetBary, zhTetBaryComb]
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]

  have hBaryPos : ∀ {k : ℕ} (t : Fin k × Fin k × Fin k × Fin k) (v : Fin k),
      v ∈ zhTetFinset t → 0 < pecsTetBary k t v := by
    intro k t v hv
    have hPi0 : ∀ u i : Fin k, 0 ≤ (Pi.single u (1 : ℝ) : Fin k → ℝ) i := by
      intro u i; by_cases h : i = u <;> simp [h]
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    dsimp [pecsTetBary, zhTetBaryComb]
    rcases hv with rfl | rfl | rfl | rfl
    · have h1 : (Pi.single t.1 (1 : ℝ) : Fin k → ℝ) t.1 = 1 := Pi.single_eq_same t.1 1
      nlinarith [h1, hPi0 t.2.1 t.1, hPi0 t.2.2.1 t.1, hPi0 t.2.2.2 t.1]
    · have h1 : (Pi.single t.2.1 (1 : ℝ) : Fin k → ℝ) t.2.1 = 1 := Pi.single_eq_same t.2.1 1
      nlinarith [hPi0 t.1 t.2.1, h1, hPi0 t.2.2.1 t.2.1, hPi0 t.2.2.2 t.2.1]
    · have h1 : (Pi.single t.2.2.1 (1 : ℝ) : Fin k → ℝ) t.2.2.1 = 1 := Pi.single_eq_same t.2.2.1 1
      nlinarith [hPi0 t.1 t.2.2.1, hPi0 t.2.1 t.2.2.1, h1, hPi0 t.2.2.2 t.2.2.1]
    · have h1 : (Pi.single t.2.2.2 (1 : ℝ) : Fin k → ℝ) t.2.2.2 = 1 := Pi.single_eq_same t.2.2.2 1
      nlinarith [hPi0 t.1 t.2.2.2, hPi0 t.2.1 t.2.2.2, hPi0 t.2.2.1 t.2.2.2, h1]

  have hPushCoord : ∀ {m₁ m₂ : ℕ} {ι : Fin m₁ → Fin m₂},
      Function.Injective ι → ∀ (u : Fin m₁ → ℝ) (i : Fin m₁),
        pbtcPushLinear ι u (ι i) = u i := by
    intro m₁ m₂ ι hInj u i
    dsimp [pbtcPushLinear]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hne
      have hne' : ι i ≠ ι r := fun hEq => hne (hInj hEq).symm
      simp [Pi.single_eq_of_ne hne']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

  have hPushOut : ∀ {m₁ m₂ : ℕ} (ι : Fin m₁ → Fin m₂) (u : Fin m₁ → ℝ) (k : Fin m₂),
      (∀ i : Fin m₁, ι i ≠ k) → pbtcPushLinear ι u k = 0 := by
    intro m₁ m₂ ι u k hk
    dsimp [pbtcPushLinear]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ ι i := (hk i).symm
    simp [Pi.single_eq_of_ne hne]

  have hPushInj : ∀ {m₁ m₂ : ℕ} {ι : Fin m₁ → Fin m₂},
      Function.Injective ι → Function.Injective (pbtcPushLinear ι) := by
    intro m₁ m₂ ι hInj u₁ u₂ hEq
    funext i
    rw [← hPushCoord hInj u₁ i, hEq, hPushCoord hInj u₂ i]

  have hPushSingle : ∀ {m₁ m₂ : ℕ} (ι : Fin m₁ → Fin m₂) (i : Fin m₁),
      pbtcPushLinear ι (Pi.single i 1) = Pi.single (ι i) 1 := by
    intro m₁ m₂ ι i
    dsimp [pbtcPushLinear]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

  have hPushSum : ∀ {m₁ m₂ : ℕ} (ι : Fin m₁ → Fin m₂) (u : Fin m₁ → ℝ),
      ∑ k : Fin m₂, pbtcPushLinear ι u k = ∑ i : Fin m₁, u i := by
    intro m₁ m₂ ι u
    dsimp [pbtcPushLinear]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; simp

  have hPushSimp : ∀ {m₁ m₂ : ℕ} {ι : Fin m₁ → Fin m₂} (s : Finset (Fin m₁)),
      Function.Injective ι →
      pbtcPushLinear ι '' zhSimplexCarrier m₁ s = zhSimplexCarrier m₂ (s.image ι) := by
    intro m₁ m₂ ι s hInj
    ext w
    constructor
    · rintro ⟨u, ⟨hu0, husum, husupp⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k
        dsimp [pbtcPushLinear]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun i _ => mul_nonneg (hu0 i) ?_
        by_cases h : k = ι i <;> simp [h]
      · rw [hPushSum, husum]
      · intro k hk
        dsimp [pbtcPushLinear]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases his : i ∈ s
        · have hne : k ≠ ι i := fun hEq => hk (hEq ▸ Finset.mem_image_of_mem ι his)
          simp [Pi.single_eq_of_ne hne]
        · rw [husupp i his, zero_mul]
    · rintro ⟨hw0, hwsum, hwsupp⟩
      let u : Fin m₁ → ℝ := fun i => w (ι i)
      have hπu : pbtcPushLinear ι u = w := by
        funext k
        by_cases hkr : ∃ i : Fin m₁, ι i = k
        · rcases hkr with ⟨i, rfl⟩
          exact hPushCoord hInj u i
        · push_neg at hkr
          rw [hPushOut ι u k hkr, hwsupp k]
          simp only [Finset.mem_image]
          rintro ⟨i, _, hEq⟩
          exact hkr i hEq
      refine ⟨u, ⟨fun i => hw0 (ι i), ?_, fun i his => hwsupp (ι i) ?_⟩, hπu⟩
      · rw [← hPushSum ι u, hπu, hwsum]
      · simp only [Finset.mem_image]
        rintro ⟨r, hrs, hrEq⟩
        exact his (hInj hrEq ▸ hrs)

  
  have ax_s2 :
      ∀ (N : ZHCombMan3)
        (keepB : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Bool),
        (N.tets.map zhTetFinset).Nodup →
        (∀ t ∈ N.tets, (zhTetFinset t).card = 4) →
        (∀ f : Finset (Fin N.n), f.card = 3 → (∃ t ∈ N.tets, f ⊆ zhTetFinset t) →
          (N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
          (N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
        (∀ t₁ ∈ N.tets, ∀ t₂ ∈ N.tets, t₁ ≠ t₂ → ∀ a b c : Fin N.n,
          ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
        (∃ t₀ ∈ N.tets, keepB t₀ = true) →
        ∃ (N_half : ZHCombMan3) (ι_H : Fin N_half.n → Fin N.n),
          let T_H := N.tets.filter keepB
          let π_H := pbtcPushLinear ι_H
          Function.Injective ι_H ∧
          Function.Injective π_H ∧
          (Finset.univ : Finset (Fin N_half.n)).image ι_H =
            T_H.toFinset.biUnion zhTetFinset ∧
          N_half.tets ≠ [] ∧
          (N_half.tets.map zhTetFinset).Nodup ∧
          (∀ t_H ∈ N_half.tets, (zhTetFinset t_H).card = 4) ∧
          (∀ v_H : Fin N_half.n, ∃ t_H ∈ N_half.tets, v_H ∈ zhTetFinset t_H) ∧
          (∀ f_H : Finset (Fin N_half.n), f_H.card = 3 →
            (∃ t_H ∈ N_half.tets, f_H ⊆ zhTetFinset t_H) →
            (N_half.tets.filter (fun t_H => decide (f_H ⊆ zhTetFinset t_H))).length = 1 ∨
            (N_half.tets.filter (fun t_H => decide (f_H ⊆ zhTetFinset t_H))).length = 2) ∧
          (∀ t₁_H ∈ N_half.tets, ∀ t₂_H ∈ N_half.tets, t₁_H ≠ t₂_H →
            ∀ a b c : Fin N_half.n,
              ¬ (zhTetHasOrientedFace t₁_H a b c = true ∧
                 zhTetHasOrientedFace t₂_H a b c = true)) ∧
          (∀ t_H ∈ N_half.tets,
            pbtcMapTet ι_H t_H ∈ N.tets ∧ keepB (pbtcMapTet ι_H t_H) = true) ∧
          (∀ t_N ∈ N.tets, keepB t_N = true →
            ∃ t_H ∈ N_half.tets, pbtcMapTet ι_H t_H = t_N) ∧
          π_H '' N_half.carrier =
            {w : Fin N.n → ℝ | ∃ t_N ∈ T_H, w ∈ zhSimplexCarrier N.n (zhTetFinset t_N)} ∧
          (∀ v_H : Fin N_half.n,
            π_H '' N_half.closedStar v_H =
              {w : Fin N.n → ℝ | ∃ t_N ∈ T_H,
                ι_H v_H ∈ zhTetFinset t_N ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N)}) ∧
          (∀ f_H : Finset (Fin N_half.n),
            N_half.isBdryFace f_H ↔
              (f_H.image ι_H).card = 3 ∧
              (T_H.filter (fun t_N => decide (f_H.image ι_H ⊆ zhTetFinset t_N))).length = 1) ∧
          π_H '' N_half.bdryCarrier =
            {w : Fin N.n → ℝ | ∃ f_N : Finset (Fin N.n),
              f_N.card = 3 ∧
              (T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))).length = 1 ∧
              w ∈ zhSimplexCarrier N.n f_N} := by
    intro N keepB hNodupN hCard4N hMultN hNoClashN ⟨t₀, ht₀_N, ht₀_keep⟩
    let T_H := N.tets.filter keepB
    have ht₀_TH : t₀ ∈ T_H := List.mem_filter.mpr ⟨ht₀_N, ht₀_keep⟩
    let V_H : Finset (Fin N.n) := T_H.toFinset.biUnion zhTetFinset
    have hv_def_mem : t₀.1 ∈ V_H :=
      Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀_TH, by simp [zhTetFinset]⟩
    let e_V : ↥V_H ≃ Fin V_H.card := V_H.equivFin
    let ι_H : Fin V_H.card → Fin N.n := fun v_H => (e_V.symm v_H).1
    let toHalf : Fin N.n → Fin V_H.card :=
      fun v => if hv : v ∈ V_H then e_V ⟨v, hv⟩ else e_V ⟨t₀.1, hv_def_mem⟩
    let N_half : ZHCombMan3 := { n := V_H.card, tets := T_H.map (pbtcMapTet toHalf) }

    have hInj_ι : Function.Injective ι_H := Subtype.val_injective.comp e_V.symm.injective
    have hInj_π : Function.Injective (pbtcPushLinear ι_H) := hPushInj hInj_ι

    have hLeftInv : ∀ v_H : Fin N_half.n, toHalf (ι_H v_H) = v_H := by
      intro v_H
      simp [toHalf, ι_H, (e_V.symm v_H).2]

    have hRightInv : ∀ {v : Fin N.n}, v ∈ V_H → ι_H (toHalf v) = v := by
      intro v hv
      simp [toHalf, ι_H, hv]

    have hUnivImg : (Finset.univ : Finset (Fin N_half.n)).image ι_H = V_H := by
      ext v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v_H, _, rfl⟩
        exact (e_V.symm v_H).2
      · intro hv
        exact ⟨toHalf v, Finset.mem_univ _, hRightInv hv⟩

    have hTetInVH : ∀ {t_N}, t_N ∈ T_H → zhTetFinset t_N ⊆ V_H := by
      intro t_N ht_N u hu
      exact Finset.mem_biUnion.mpr ⟨t_N, List.mem_toFinset.mpr ht_N, hu⟩

    have hMapTetRound : ∀ {t_N}, t_N ∈ T_H → pbtcMapTet ι_H (pbtcMapTet toHalf t_N) = t_N := by
      intro t_N ht_N
      have hsub := hTetInVH ht_N
      rcases t_N with ⟨a, b, c, d⟩
      dsimp [pbtcMapTet]
      rw [hRightInv (hsub (by simp [zhTetFinset])),
          hRightInv (hsub (by simp [zhTetFinset])),
          hRightInv (hsub (by simp [zhTetFinset])),
          hRightInv (hsub (by simp [zhTetFinset]))]

    have hTetFinImg : ∀ t_H : Fin N_half.n × Fin N_half.n × Fin N_half.n × Fin N_half.n,
        (zhTetFinset t_H).image ι_H = zhTetFinset (pbtcMapTet ι_H t_H) := by
      intro t_H
      simp [zhTetFinset, pbtcMapTet]

    have hTetFinRound : ∀ {t_N}, t_N ∈ T_H →
        (zhTetFinset (pbtcMapTet toHalf t_N)).image ι_H = zhTetFinset t_N := by
      intro t_N ht_N
      rw [hTetFinImg, hMapTetRound ht_N]

    have hMapTetInj : Function.Injective (pbtcMapTet ι_H) := by
      rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ hEq
      dsimp [pbtcMapTet] at hEq
      injection hEq with ha hbcd
      injection hbcd with hb hcd
      injection hcd with hc hd
      rw [hInj_ι ha, hInj_ι hb, hInj_ι hc, hInj_ι hd]

    have hTetsNe : N_half.tets ≠ [] := by
      intro hnil
      have hm : pbtcMapTet toHalf t₀ ∈ N_half.tets := List.mem_map.mpr ⟨t₀, ht₀_TH, rfl⟩
      rw [hnil] at hm; cases hm

    have hNodupHalf : (N_half.tets.map zhTetFinset).Nodup := by
      have hMapEq : (N_half.tets.map zhTetFinset).map (Finset.image ι_H) =
          T_H.map zhTetFinset := by
        dsimp [N_half]
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun t_N ht_N => hTetFinRound ht_N
      have hSub : List.Sublist (T_H.map zhTetFinset) (N.tets.map zhTetFinset) :=
        List.Sublist.map zhTetFinset List.filter_sublist
      have hNodupImg : ((N_half.tets.map zhTetFinset).map (Finset.image ι_H)).Nodup := by
        rw [hMapEq]
        exact hNodupN.sublist hSub
      exact List.Nodup.of_map (Finset.image ι_H) hNodupImg

    have hCard4Half : ∀ t_H ∈ N_half.tets, (zhTetFinset t_H).card = 4 := by
      intro t_H ht_H
      rcases List.mem_map.mp ht_H with ⟨t_N, ht_N, rfl⟩
      rw [← Finset.card_image_of_injective _ hInj_ι, hTetFinRound ht_N]
      exact hCard4N t_N (List.mem_filter.mp ht_N).1

    have hVertHalf : ∀ v_H : Fin N_half.n, ∃ t_H ∈ N_half.tets, v_H ∈ zhTetFinset t_H := by
      intro v_H
      have hv_mem : ι_H v_H ∈ V_H := (e_V.symm v_H).2
      rcases Finset.mem_biUnion.mp hv_mem with ⟨t_N, ht_N_fin, hv_tN⟩
      have ht_N : t_N ∈ T_H := List.mem_toFinset.mp ht_N_fin
      refine ⟨pbtcMapTet toHalf t_N, List.mem_map.mpr ⟨t_N, ht_N, rfl⟩, ?_⟩
      rw [← hTetFinRound ht_N] at hv_tN
      rcases Finset.mem_image.mp hv_tN with ⟨u_H, hu_H, huEq⟩
      exact hInj_ι huEq ▸ hu_H

    have hFiltLen : ∀ f_H : Finset (Fin N_half.n),
        (N_half.tets.filter (fun t_H => decide (f_H ⊆ zhTetFinset t_H))).length =
        (T_H.filter (fun t_N => decide (f_H.image ι_H ⊆ zhTetFinset t_N))).length := by
      intro f_H
      dsimp [N_half]
      rw [List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun t_N ht_N => ?_)
      dsimp only [Function.comp_apply]
      rw [← hTetFinRound ht_N]
      exact decide_eq_decide.mpr (Finset.image_subset_image_iff hInj_ι).symm

    have hMultHalf : ∀ f_H : Finset (Fin N_half.n), f_H.card = 3 →
        (∃ t_H ∈ N_half.tets, f_H ⊆ zhTetFinset t_H) →
        (N_half.tets.filter (fun t_H => decide (f_H ⊆ zhTetFinset t_H))).length = 1 ∨
        (N_half.tets.filter (fun t_H => decide (f_H ⊆ zhTetFinset t_H))).length = 2 := by
      intro f_H hf_card ⟨t_H, ht_H, hf_sub⟩
      have hPos : 0 < (N_half.tets.filter (fun t => decide (f_H ⊆ zhTetFinset t))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨ht_H, decide_eq_true hf_sub⟩)
      rw [hFiltLen f_H] at hPos ⊢
      rcases List.mem_map.mp ht_H with ⟨t_N, ht_N, rfl⟩
      have hfN_card : (f_H.image ι_H).card = 3 := by
        rw [Finset.card_image_of_injective _ hInj_ι]; exact hf_card
      have hfN_sub : f_H.image ι_H ⊆ zhTetFinset t_N := by
        rw [← hTetFinRound ht_N]; exact Finset.image_subset_image hf_sub
      have hLe : (T_H.filter (fun t => decide (f_H.image ι_H ⊆ zhTetFinset t))).length ≤
          (N.tets.filter (fun t => decide (f_H.image ι_H ⊆ zhTetFinset t))).length :=
        ((List.filter_sublist (l := N.tets) (p := keepB)).filter _).length_le
      rcases hMultN (f_H.image ι_H) hfN_card ⟨t_N, (List.mem_filter.mp ht_N).1, hfN_sub⟩ with h1 | h2
      · omega
      · omega

    have hNoClashHalf : ∀ t₁_H ∈ N_half.tets, ∀ t₂_H ∈ N_half.tets, t₁_H ≠ t₂_H →
        ∀ a b c : Fin N_half.n,
          ¬ (zhTetHasOrientedFace t₁_H a b c = true ∧
             zhTetHasOrientedFace t₂_H a b c = true) := by
      intro t₁_H ht₁_H t₂_H ht₂_H hne a b c ⟨ho₁, ho₂⟩
      have hEven : ∀ x y z u v w : Fin N_half.n,
          zhEvenCycle3 (ι_H x) (ι_H y) (ι_H z) (ι_H u) (ι_H v) (ι_H w) =
          zhEvenCycle3 x y z u v w := by
        intro x y z u v w
        simp [zhEvenCycle3, hInj_ι.eq_iff]
      have hOri : ∀ t_H : Fin N_half.n × Fin N_half.n × Fin N_half.n × Fin N_half.n,
          zhTetHasOrientedFace (pbtcMapTet ι_H t_H) (ι_H a) (ι_H b) (ι_H c) =
          zhTetHasOrientedFace t_H a b c := by
        intro t_H
        dsimp [zhTetHasOrientedFace, pbtcMapTet]
        rw [hEven, hEven, hEven, hEven]
      rcases List.mem_map.mp ht₁_H with ⟨t₁_N, ht₁_N, rfl⟩
      rcases List.mem_map.mp ht₂_H with ⟨t₂_N, ht₂_N, rfl⟩
      have hneN : pbtcMapTet ι_H (pbtcMapTet toHalf t₁_N) ≠
          pbtcMapTet ι_H (pbtcMapTet toHalf t₂_N) := fun hEq => hne (hMapTetInj hEq)
      exact hNoClashN _ (List.mem_filter.mp (hMapTetRound ht₁_N ▸ ht₁_N)).1
        _ (List.mem_filter.mp (hMapTetRound ht₂_N ▸ ht₂_N)).1 hneN
        (ι_H a) (ι_H b) (ι_H c) ⟨(hOri _).trans ho₁, (hOri _).trans ho₂⟩

    have hFwdTet : ∀ t_H ∈ N_half.tets,
        pbtcMapTet ι_H t_H ∈ N.tets ∧ keepB (pbtcMapTet ι_H t_H) = true := by
      intro t_H ht_H
      rcases List.mem_map.mp ht_H with ⟨t_N, ht_N, rfl⟩
      rw [hMapTetRound ht_N]
      exact List.mem_filter.mp ht_N

    have hBwdTet : ∀ t_N ∈ N.tets, keepB t_N = true →
        ∃ t_H ∈ N_half.tets, pbtcMapTet ι_H t_H = t_N := by
      intro t_N ht_N hkeep
      have ht_TH : t_N ∈ T_H := List.mem_filter.mpr ⟨ht_N, hkeep⟩
      exact ⟨pbtcMapTet toHalf t_N, List.mem_map.mpr ⟨t_N, ht_TH, rfl⟩, hMapTetRound ht_TH⟩

    have hCarrImg : pbtcPushLinear ι_H '' N_half.carrier =
        {w : Fin N.n → ℝ | ∃ t_N ∈ T_H, w ∈ zhSimplexCarrier N.n (zhTetFinset t_N)} := by
      ext w
      constructor
      · rintro ⟨u, ⟨t_H, ht_H, hu_t⟩, rfl⟩
        rcases List.mem_map.mp ht_H with ⟨t_N, ht_N, rfl⟩
        refine ⟨t_N, ht_N, ?_⟩
        rw [← hTetFinRound ht_N, ← hPushSimp _ hInj_ι]
        exact Set.mem_image_of_mem _ hu_t
      · rintro ⟨t_N, ht_N, hw_t⟩
        rw [← hTetFinRound ht_N, ← hPushSimp _ hInj_ι] at hw_t
        rcases hw_t with ⟨u, hu_t, rfl⟩
        exact ⟨u, ⟨pbtcMapTet toHalf t_N, List.mem_map.mpr ⟨t_N, ht_N, rfl⟩, hu_t⟩, rfl⟩

    have hStarImg : ∀ v_H : Fin N_half.n,
        pbtcPushLinear ι_H '' N_half.closedStar v_H =
          {w : Fin N.n → ℝ | ∃ t_N ∈ T_H,
            ι_H v_H ∈ zhTetFinset t_N ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N)} := by
      intro v_H
      ext w
      constructor
      · rintro ⟨u, ⟨t_H, ht_H, hv_tH, hu_tH⟩, rfl⟩
        rcases List.mem_map.mp ht_H with ⟨t_N, ht_N, rfl⟩
        refine ⟨t_N, ht_N, ?_, ?_⟩
        · rw [← hTetFinRound ht_N]
          exact Finset.mem_image_of_mem ι_H hv_tH
        · rw [← hTetFinRound ht_N, ← hPushSimp _ hInj_ι]
          exact Set.mem_image_of_mem _ hu_tH
      · rintro ⟨t_N, ht_N, hv_tN, hw_tN⟩
        rw [← hTetFinRound ht_N] at hv_tN hw_tN
        rcases Finset.mem_image.mp hv_tN with ⟨u_H, hu_H, huEq⟩
        have hv_tH : v_H ∈ zhTetFinset (pbtcMapTet toHalf t_N) := hInj_ι huEq ▸ hu_H
        rw [← hPushSimp _ hInj_ι] at hw_tN
        rcases hw_tN with ⟨u, hu_tH, rfl⟩
        exact ⟨u, ⟨pbtcMapTet toHalf t_N, List.mem_map.mpr ⟨t_N, ht_N, rfl⟩, hv_tH, hu_tH⟩, rfl⟩

    have hBdryFaceIff : ∀ f_H : Finset (Fin N_half.n),
        N_half.isBdryFace f_H ↔
          (f_H.image ι_H).card = 3 ∧
          (T_H.filter (fun t_N => decide (f_H.image ι_H ⊆ zhTetFinset t_N))).length = 1 := by
      intro f_H
      dsimp [ZHCombMan3.isBdryFace]
      rw [Finset.card_image_of_injective _ hInj_ι, hFiltLen f_H]

    have hBdryCarrImg : pbtcPushLinear ι_H '' N_half.bdryCarrier =
        {w : Fin N.n → ℝ | ∃ f_N : Finset (Fin N.n),
          f_N.card = 3 ∧
          (T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))).length = 1 ∧
          w ∈ zhSimplexCarrier N.n f_N} := by
      ext w
      constructor
      · rintro ⟨u, ⟨f_H, hf_bdry, hu_f⟩, rfl⟩
        rcases (hBdryFaceIff f_H).mp hf_bdry with ⟨hcard, hlen1⟩
        refine ⟨f_H.image ι_H, hcard, hlen1, ?_⟩
        rw [← hPushSimp _ hInj_ι]
        exact Set.mem_image_of_mem _ hu_f
      · rintro ⟨f_N, hf_card, hlen1, hw_f⟩
        have hne : T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N)) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; exact Nat.zero_ne_one hlen1
        obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_ne_nil _ hne
        rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_TH, hf_sub_dec⟩
        have hf_VH : f_N ⊆ V_H :=
          fun x hx => hTetInVH ht₁_TH ((of_decide_eq_true hf_sub_dec) hx)
        let f_H : Finset (Fin N_half.n) := f_N.image toHalf
        have hfH_img : f_H.image ι_H = f_N := by
          ext x
          simp only [f_H, Finset.mem_image]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            rwa [hRightInv (hf_VH hz)]
          · intro hx
            exact ⟨toHalf x, ⟨x, hx, rfl⟩, hRightInv (hf_VH hx)⟩
        have hfH_bdry : N_half.isBdryFace f_H := by
          rw [hBdryFaceIff, hfH_img]
          exact ⟨hf_card, hlen1⟩
        rw [← hfH_img, ← hPushSimp _ hInj_ι] at hw_f
        rcases hw_f with ⟨u, hu_f, rfl⟩
        exact ⟨u, ⟨f_H, hfH_bdry, hu_f⟩, rfl⟩

    exact ⟨N_half, ι_H, hInj_ι, hInj_π, hUnivImg, hTetsNe, hNodupHalf, hCard4Half,
      hVertHalf, hMultHalf, hNoClashHalf, hFwdTet, hBwdTet, hCarrImg, hStarImg,
      hBdryFaceIff, hBdryCarrImg⟩

  
  have ax_s3 :
      ∀ (N : ZHCombMan3)
        (v : Fin N.n)
        (L : (Fin N.n → ℝ) →ₗ[ℝ] R3),
        (N.tets.map zhTetFinset).Nodup →
        (∀ t ∈ N.tets, (zhTetFinset t).card = 4) →
        L (Pi.single v 1) = 0 →
        Set.InjOn L (N.closedStar v) →
        (∀ f : Finset (Fin N.n),
          f.card = 3 →
          v ∈ f →
          (∀ u ∈ f, (L (Pi.single u 1)) 2 = 0) →
          ∀ t₁ ∈ N.tets, ∀ t₂ ∈ N.tets,
            f ⊆ zhTetFinset t₁ →
            f ⊆ zhTetFinset t₂ →
            0 < (L (pecsTetBary N.n t₁)) 2 →
            0 < (L (pecsTetBary N.n t₂)) 2 →
            t₁ = t₂) ∧
        (∀ (keepB : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Bool) (ε : ℝ),
          0 < ε →
          Metric.ball (0 : R3) ε ⊆ L '' N.closedStar v →
          (∀ t ∈ N.tets, v ∈ zhTetFinset t → keepB t = false →
            ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t), (L w) 2 ≤ 0) →
          {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆
            L '' {w : Fin N.n → ℝ | ∃ t ∈ N.tets.filter keepB,
              v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}) := by
    intro N v L hNodupN hCard4N hLv0 hInj_L
    let P : Fin N.n → R3 := fun u => L (Pi.single u 1)
    have hPv0 : P v = 0 := hLv0

    constructor
    · 
      intro f hf_card hv_f hf_z0 t₁ ht₁_N t₂ ht₂_N hf_t₁ hf_t₂ hb₁_pos hb₂_pos
      have herase_card : (f.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv_f, hf_card]
      obtain ⟨a, b, hab, herase_eq⟩ := Finset.card_eq_two.mp herase_card
      have hf_vab : f = {v, a, b} := by
        rw [← Finset.insert_erase hv_f, herase_eq]
      have ha_er : a ∈ f.erase v := by rw [herase_eq]; simp
      have hb_er : b ∈ f.erase v := by rw [herase_eq]; simp
      have hav : a ≠ v := (Finset.mem_erase.mp ha_er).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hb_er).1
      have ha_f : a ∈ f := (Finset.mem_erase.mp ha_er).2
      have hb_f : b ∈ f := (Finset.mem_erase.mp hb_er).2
      have hPa2 : (P a) 2 = 0 := hf_z0 a ha_f
      have hPb2 : (P b) 2 = 0 := hf_z0 b hb_f

      have hsdiff₁ : (zhTetFinset t₁ \ f).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_t₁, hCard4N t₁ ht₁_N, hf_card]
      have hsdiff₂ : (zhTetFinset t₂ \ f).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_t₂, hCard4N t₂ ht₂_N, hf_card]
      obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hsdiff₁
      obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hsdiff₂
      have hu₁_sdiff : u₁ ∈ zhTetFinset t₁ \ f := by rw [hu₁_eq]; simp
      have hu₂_sdiff : u₂ ∈ zhTetFinset t₂ \ f := by rw [hu₂_eq]; simp
      have hu₁_not_f : u₁ ∉ f := (Finset.mem_sdiff.mp hu₁_sdiff).2
      have hu₂_not_f : u₂ ∉ f := (Finset.mem_sdiff.mp hu₂_sdiff).2
      have htet₁_eq : zhTetFinset t₁ = f ∪ {u₁} := by
        rw [← hu₁_eq, Finset.union_sdiff_of_subset hf_t₁]
      have htet₂_eq : zhTetFinset t₂ = f ∪ {u₂} := by
        rw [← hu₂_eq, Finset.union_sdiff_of_subset hf_t₂]
      have hv₁ : v ∈ zhTetFinset t₁ := hf_t₁ hv_f
      have hv₂ : v ∈ zhTetFinset t₂ := hf_t₂ hv_f

      have hApexPos : ∀ (t_r : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u_r : Fin N.n),
          zhTetFinset t_r = f ∪ {u_r} → 0 < (L (pecsTetBary N.n t_r)) 2 → 0 < (P u_r) 2 := by
        intro t_r u_r htet_r hb_pos
        by_contra hle
        push_neg at hle
        have hVertLe : ∀ x ∈ zhTetFinset t_r, (P x) 2 ≤ 0 := by
          intro x hx
          rw [htet_r, Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with hxf | rfl
          · exact le_of_eq (hf_z0 x hxf)
          · exact hle
        have hb_eval : (L (pecsTetBary N.n t_r)) 2 =
            (1 / 4 : ℝ) * ((P t_r.1) 2 + (P t_r.2.1) 2 + (P t_r.2.2.1) 2 + (P t_r.2.2.2) 2) := by
          dsimp [pecsTetBary, zhTetBaryComb, P]
          simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h1 := hVertLe t_r.1 (by simp [zhTetFinset])
        have h2 := hVertLe t_r.2.1 (by simp [zhTetFinset])
        have h3 := hVertLe t_r.2.2.1 (by simp [zhTetFinset])
        have h4 := hVertLe t_r.2.2.2 (by simp [zhTetFinset])
        linarith

      let Q₁ := P u₁
      let Q₂ := P u₂
      have hQ₁_pos : 0 < Q₁ 2 := hApexPos t₁ u₁ htet₁_eq hb₁_pos
      have hQ₂_pos : 0 < Q₂ 2 := hApexPos t₂ u₂ htet₂_eq hb₂_pos

      have hPa_ne : P a ≠ 0 := by
        intro h0
        have ha_star : Pi.single a (1 : ℝ) ∈ N.closedStar v :=
          ⟨t₁, ht₁_N, hv₁, hSingleSimp (hf_t₁ ha_f)⟩
        have hv_star : Pi.single v (1 : ℝ) ∈ N.closedStar v :=
          ⟨t₁, ht₁_N, hv₁, hSingleSimp hv₁⟩
        have hLa_eq : L (Pi.single a (1 : ℝ)) = L (Pi.single v (1 : ℝ)) :=
          h0.trans hLv0.symm
        have hEq := hInj_L ha_star hv_star hLa_eq
        have h10 := congrFun hEq a
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hav] at h10

      let D_ab : ℝ := (P a) 0 * (P b) 1 - (P a) 1 * (P b) 0
      have hD_ne : D_ab ≠ 0 := by
        intro hD0
        let c_a : ℝ := if (P a) 0 ≠ 0 then -((P b) 0 / (P a) 0) else -((P b) 1 / (P a) 1)
        let c_b : ℝ := 1
        have hRel0 : c_a • P a + c_b • P b = 0 := by
          by_cases ha0 : (P a) 0 ≠ 0
          · have hca : c_a = -((P b) 0 / (P a) 0) := if_pos ha0
            refine hExtR3 _ _ ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hca, c_b]
              field_simp [ha0]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hca, c_b]
              have hD0' : (P a) 0 * (P b) 1 - (P a) 1 * (P b) 0 = 0 := hD0
              field_simp [ha0]; linarith
            · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hPa2, hPb2]
          · push_neg at ha0
            have ha1 : (P a) 1 ≠ 0 := by
              intro ha1_0
              exact hPa_ne (hExtR3 _ _ ha0 ha1_0 hPa2)
            have hPb0 : (P b) 0 = 0 := by
              have hD0' : (P a) 0 * (P b) 1 - (P a) 1 * (P b) 0 = 0 := hD0
              rw [ha0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hD0'
              rcases hD0' with h | h
              · exact False.elim (ha1 h)
              · exact h
            have hca : c_a = -((P b) 1 / (P a) 1) := if_neg (not_not.mpr ha0)
            refine hExtR3 _ _ ?_ ?_ ?_
            · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, ha0, hPb0]
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hca, c_b]
              field_simp [ha1]; ring
            · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hPa2, hPb2]

        have hBc_pos : 0 < 1 + |c_a| + |c_b| := by
          linarith [abs_nonneg c_a, abs_nonneg c_b]
        obtain ⟨γ, hγ_pos, hγ_bd⟩ :
            ∃ γ : ℝ, 0 < γ ∧ γ * (1 + |c_a| + |c_b|) ≤ 1 / 6 :=
          ⟨(1 / 6 : ℝ) / (1 + |c_a| + |c_b|), div_pos (by norm_num) hBc_pos,
            le_of_eq (div_mul_cancel₀ (1 / 6 : ℝ) (ne_of_gt hBc_pos))⟩

        have hInStarF : ∀ (sgn : ℝ), |sgn| = 1 →
            (1 / 3 - sgn * γ * (c_a + c_b)) • Pi.single v (1 : ℝ) +
            (1 / 3 + sgn * γ * c_a) • Pi.single a (1 : ℝ) +
            (1 / 3 + sgn * γ * c_b) • Pi.single b (1 : ℝ) ∈ N.closedStar v := by
          intro sgn hsgn
          have hPi0 : ∀ u i : Fin N.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i := by
            intro u i; by_cases h : i = u <;> simp [h]
          have habs1 : |sgn * (c_a + c_b)| ≤ 1 + |c_a| + |c_b| := by
            rw [abs_mul, hsgn, one_mul]
            linarith [abs_add_le c_a c_b]
          have habs2 : |sgn * c_a| ≤ 1 + |c_a| + |c_b| := by
            rw [abs_mul, hsgn, one_mul]; linarith [abs_nonneg c_b]
          have habs3 : |sgn * c_b| ≤ 1 + |c_a| + |c_b| := by
            rw [abs_mul, hsgn, one_mul]; linarith [abs_nonneg c_a]
          have hc0 : 0 ≤ 1 / 3 - sgn * γ * (c_a + c_b) := by
            have h1 : γ * (sgn * (c_a + c_b)) ≤ 1 / 6 :=
              le_trans (mul_le_mul_of_nonneg_left
                (le_trans (le_abs_self _) habs1) (le_of_lt hγ_pos)) hγ_bd
            calc (0 : ℝ) ≤ 1 / 3 - 1 / 6 := by norm_num
              _ ≤ 1 / 3 - γ * (sgn * (c_a + c_b)) := by linarith
              _ = 1 / 3 - sgn * γ * (c_a + c_b) := by ring
          have hc1 : 0 ≤ 1 / 3 + sgn * γ * c_a := by
            have h1 : γ * (-(1 + |c_a| + |c_b|)) ≤ γ * (sgn * c_a) :=
              mul_le_mul_of_nonneg_left
                (by linarith [neg_abs_le (sgn * c_a), habs2]) (le_of_lt hγ_pos)
            rw [mul_neg] at h1
            have hge : -(1 / 6 : ℝ) ≤ γ * (sgn * c_a) := le_trans (neg_le_neg hγ_bd) h1
            calc (0 : ℝ) ≤ 1 / 3 - 1 / 6 := by norm_num
              _ ≤ 1 / 3 + γ * (sgn * c_a) := by linarith [hge]
              _ = 1 / 3 + sgn * γ * c_a := by ring
          have hc2 : 0 ≤ 1 / 3 + sgn * γ * c_b := by
            have h1 : γ * (-(1 + |c_a| + |c_b|)) ≤ γ * (sgn * c_b) :=
              mul_le_mul_of_nonneg_left
                (by linarith [neg_abs_le (sgn * c_b), habs3]) (le_of_lt hγ_pos)
            rw [mul_neg] at h1
            have hge : -(1 / 6 : ℝ) ≤ γ * (sgn * c_b) := le_trans (neg_le_neg hγ_bd) h1
            calc (0 : ℝ) ≤ 1 / 3 - 1 / 6 := by norm_num
              _ ≤ 1 / 3 + γ * (sgn * c_b) := by linarith [hge]
              _ = 1 / 3 + sgn * γ * c_b := by ring
          refine ⟨t₁, ht₁_N, hv₁, hSimpMono hf_t₁ ?_⟩
          refine ⟨?_, ?_, ?_⟩
          · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [hPi0 v i, hPi0 a i, hPi0 b i]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            have hS : ∀ u : Fin N.n, ∑ i : Fin N.n, (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i = 1 :=
              fun _ => by simp
            rw [hS, hS, hS]; ring
          · intro i hi
            rw [hf_vab] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rcases hi with ⟨hiv, hia, hib⟩
            simp [Pi.single_eq_of_ne hiv, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]

        let z_plus :=
          (1 / 3 - 1 * γ * (c_a + c_b)) • Pi.single v (1 : ℝ) +
          (1 / 3 + 1 * γ * c_a) • Pi.single a (1 : ℝ) +
          (1 / 3 + 1 * γ * c_b) • Pi.single b (1 : ℝ)
        let z_minus :=
          (1 / 3 - (-1) * γ * (c_a + c_b)) • Pi.single v (1 : ℝ) +
          (1 / 3 + (-1) * γ * c_a) • Pi.single a (1 : ℝ) +
          (1 / 3 + (-1) * γ * c_b) • Pi.single b (1 : ℝ)
        have hzp_star : z_plus ∈ N.closedStar v := hInStarF 1 (by norm_num)
        have hzm_star : z_minus ∈ N.closedStar v := hInStarF (-1) (by norm_num)
        have hLz_eq : L z_plus = L z_minus := by
          have hEvalZ : ∀ sgn : ℝ,
              L ((1 / 3 - sgn * γ * (c_a + c_b)) • Pi.single v (1 : ℝ) +
                 (1 / 3 + sgn * γ * c_a) • Pi.single a (1 : ℝ) +
                 (1 / 3 + sgn * γ * c_b) • Pi.single b (1 : ℝ)) =
              (1 / 3 : ℝ) • (P a + P b) := by
            intro sgn
            simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
            change (1 / 3 + sgn * γ * c_a) • P a + (1 / 3 + sgn * γ * c_b) • P b =
              (1 / 3 : ℝ) • (P a + P b)
            calc (1 / 3 + sgn * γ * c_a) • P a + (1 / 3 + sgn * γ * c_b) • P b
                = (1 / 3 : ℝ) • (P a + P b) + (sgn * γ) • (c_a • P a + c_b • P b) := by
                    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              _ = (1 / 3 : ℝ) • (P a + P b) := by rw [hRel0, smul_zero, add_zero]
          dsimp [z_plus, z_minus]
          rw [hEvalZ 1, hEvalZ (-1)]
        have hz_eq : z_plus = z_minus := hInj_L hzp_star hzm_star hLz_eq
        have hzb := congrFun hz_eq b
        dsimp [z_plus, z_minus, c_b] at hzb
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hbv, Pi.single_eq_of_ne hab.symm,
          mul_zero, mul_one, zero_add] at hzb
        linarith

      have hCramer : ∀ Q : R3,
          let α_q := (Q 0 * (P b) 1 - Q 1 * (P b) 0) / D_ab
          let β_q := ((P a) 0 * Q 1 - (P a) 1 * Q 0) / D_ab
          Q - α_q • P a - β_q • P b = BraidClosure.mkR3 0 0 (Q 2) := by
        intro Q
        dsimp only
        refine hExtR3 _ _ ?_ ?_ ?_
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
          field_simp [hD_ne]; dsimp [D_ab]; ring
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
          field_simp [hD_ne]; dsimp [D_ab]; ring
        · simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk2, hPa2, hPb2]

      let α₁ := (Q₁ 0 * (P b) 1 - Q₁ 1 * (P b) 0) / D_ab
      let β₁ := ((P a) 0 * Q₁ 1 - (P a) 1 * Q₁ 0) / D_ab
      let α₂ := (Q₂ 0 * (P b) 1 - Q₂ 1 * (P b) 0) / D_ab
      let β₂ := ((P a) 0 * Q₂ 1 - (P a) 1 * Q₂ 0) / D_ab

      let B₁ : ℝ := 1 + |α₁| + |β₁|
      let B₂ : ℝ := 1 + |α₂| + |β₂|
      have hB₁_pos : 0 < B₁ := by dsimp [B₁]; linarith [abs_nonneg α₁, abs_nonneg β₁]
      have hB₂_pos : 0 < B₂ := by dsimp [B₂]; linarith [abs_nonneg α₂, abs_nonneg β₂]
      have hRatio_pos : 0 < Q₁ 2 / Q₂ 2 := div_pos hQ₁_pos hQ₂_pos
      let M_den : ℝ := 24 * (B₁ + (Q₁ 2 / Q₂ 2) * B₂)
      have hM_pos : 0 < M_den := by
        dsimp [M_den]
        nlinarith [mul_pos hRatio_pos hB₂_pos]
      let lam₁ : ℝ := 1 / M_den
      let lam₂ : ℝ := (Q₁ 2 / Q₂ 2) * lam₁
      have hlam₁_pos : 0 < lam₁ := div_pos one_pos hM_pos
      have hlam₂_pos : 0 < lam₂ := mul_pos hRatio_pos hlam₁_pos
      have hHeightEq : lam₁ * Q₁ 2 = lam₂ * Q₂ 2 := by
        dsimp [lam₂]
        field_simp [ne_of_gt hQ₂_pos]
      have hlamM : lam₁ * M_den = 1 := by
        dsimp [lam₁]; field_simp [ne_of_gt hM_pos]
      have hlam₁_bd : lam₁ * B₁ ≤ 1 / 24 := by
        have h1 : 24 * (lam₁ * B₁) ≤ lam₁ * M_den := by
          dsimp [M_den]
          nlinarith [mul_pos hRatio_pos hB₂_pos, hlam₁_pos]
        linarith
      have hlam₂_bd : lam₂ * B₂ ≤ 1 / 24 := by
        have h1 : 24 * (lam₂ * B₂) ≤ lam₁ * M_den := by
          dsimp [lam₂, M_den]
          nlinarith [hB₁_pos, hlam₁_pos]
        linarith

      have hBuildStar : ∀ (t_r : Fin N.n × Fin N.n × Fin N.n × Fin N.n)
          (u_r : Fin N.n) (lam α_r β_r : ℝ),
          t_r ∈ N.tets → v ∈ zhTetFinset t_r → zhTetFinset t_r = f ∪ {u_r} →
          0 < lam → lam * (1 + |α_r| + |β_r|) ≤ 1 / 24 →
          (1 / 3 - lam * (1 - α_r - β_r)) • Pi.single v (1 : ℝ) +
          (1 / 3 - lam * α_r) • Pi.single a (1 : ℝ) +
          (1 / 3 - lam * β_r) • Pi.single b (1 : ℝ) +
          lam • Pi.single u_r (1 : ℝ) ∈ N.closedStar v := by
        intro t_r u_r lam α_r β_r htr_N hvr htet_r hlam_p hbd
        have hPi0 : ∀ u i : Fin N.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i := by
          intro u i; by_cases h : i = u <;> simp [h]
        have hc0 : 0 ≤ 1 / 3 - lam * (1 - α_r - β_r) := by
          have h1 : 1 - α_r - β_r ≤ 1 + |α_r| + |β_r| := by
            linarith [neg_le_abs α_r, neg_le_abs β_r]
          nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_p)]
        have hc1 : 0 ≤ 1 / 3 - lam * α_r := by
          have h1 : α_r ≤ 1 + |α_r| + |β_r| := by linarith [le_abs_self α_r, abs_nonneg β_r]
          nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_p)]
        have hc2 : 0 ≤ 1 / 3 - lam * β_r := by
          have h1 : β_r ≤ 1 + |α_r| + |β_r| := by linarith [abs_nonneg α_r, le_abs_self β_r]
          nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_p)]
        refine ⟨t_r, htr_N, hvr, ?_, ?_, ?_⟩
        · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hPi0 v i, hPi0 a i, hPi0 b i, hPi0 u_r i]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          have hS : ∀ u : Fin N.n, ∑ i : Fin N.n, (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i = 1 :=
            fun _ => by simp
          rw [hS, hS, hS, hS]; ring
        · intro i hi
          rw [htet_r, hf_vab] at hi
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨⟨hiv, hia, hib⟩, hiu⟩
          simp [Pi.single_eq_of_ne hiv, Pi.single_eq_of_ne hia,
            Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hiu]

      let w₁ :=
        (1 / 3 - lam₁ * (1 - α₁ - β₁)) • Pi.single v (1 : ℝ) +
        (1 / 3 - lam₁ * α₁) • Pi.single a (1 : ℝ) +
        (1 / 3 - lam₁ * β₁) • Pi.single b (1 : ℝ) +
        lam₁ • Pi.single u₁ (1 : ℝ)
      let w₂ :=
        (1 / 3 - lam₂ * (1 - α₂ - β₂)) • Pi.single v (1 : ℝ) +
        (1 / 3 - lam₂ * α₂) • Pi.single a (1 : ℝ) +
        (1 / 3 - lam₂ * β₂) • Pi.single b (1 : ℝ) +
        lam₂ • Pi.single u₂ (1 : ℝ)
      have hw₁_star : w₁ ∈ N.closedStar v :=
        hBuildStar t₁ u₁ lam₁ α₁ β₁ ht₁_N hv₁ htet₁_eq hlam₁_pos hlam₁_bd
      have hw₂_star : w₂ ∈ N.closedStar v :=
        hBuildStar t₂ u₂ lam₂ α₂ β₂ ht₂_N hv₂ htet₂_eq hlam₂_pos hlam₂_bd

      have hEvalL : ∀ (u_r : Fin N.n) (lam : ℝ),
          let Q := P u_r
          let α_q := (Q 0 * (P b) 1 - Q 1 * (P b) 0) / D_ab
          let β_q := ((P a) 0 * Q 1 - (P a) 1 * Q 0) / D_ab
          L ((1 / 3 - lam * (1 - α_q - β_q)) • Pi.single v (1 : ℝ) +
             (1 / 3 - lam * α_q) • Pi.single a (1 : ℝ) +
             (1 / 3 - lam * β_q) • Pi.single b (1 : ℝ) +
             lam • Pi.single u_r (1 : ℝ)) =
          (1 / 3 : ℝ) • (P a + P b) + BraidClosure.mkR3 0 0 (lam * Q 2) := by
        intro u_r lam
        let Q := P u_r
        let α_q := (Q 0 * (P b) 1 - Q 1 * (P b) 0) / D_ab
        let β_q := ((P a) 0 * Q 1 - (P a) 1 * Q 0) / D_ab
        simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
        change (1 / 3 - lam * α_q) • P a + (1 / 3 - lam * β_q) • P b + lam • Q =
          (1 / 3 : ℝ) • (P a + P b) + BraidClosure.mkR3 0 0 (lam * Q 2)
        have hCr := hCramer Q
        have hCr0 := congrArg (fun x : R3 => x 0) hCr
        have hCr1 := congrArg (fun x : R3 => x 1) hCr
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1] at hCr0 hCr1
        refine hExtR3 _ _ ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
          calc (1 / 3 - lam * α_q) * (P a) 0 + (1 / 3 - lam * β_q) * (P b) 0 + lam * Q 0
              = 1 / 3 * ((P a) 0 + (P b) 0) +
                lam * (Q 0 - α_q * (P a) 0 - β_q * (P b) 0) := by ring
            _ = 1 / 3 * ((P a) 0 + (P b) 0) + 0 := by rw [hCr0]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
          calc (1 / 3 - lam * α_q) * (P a) 1 + (1 / 3 - lam * β_q) * (P b) 1 + lam * Q 1
              = 1 / 3 * ((P a) 1 + (P b) 1) +
                lam * (Q 1 - α_q * (P a) 1 - β_q * (P b) 1) := by ring
            _ = 1 / 3 * ((P a) 1 + (P b) 1) + 0 := by rw [hCr1]; ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2, hPa2, hPb2]

      have hLw_eq : L w₁ = L w₂ := by
        dsimp [w₁, w₂, α₁, β₁, α₂, β₂, Q₁, Q₂]
        rw [hEvalL u₁ lam₁, hEvalL u₂ lam₂, hHeightEq]

      have hw_eq : w₁ = w₂ := hInj_L hw₁_star hw₂_star hLw_eq
      have hu₁_ne : u₁ ≠ v ∧ u₁ ≠ a ∧ u₁ ≠ b := by
        rw [hf_vab] at hu₁_not_f
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hu₁_not_f
      have hEval_u₁ := congrFun hw_eq u₁
      dsimp [w₁, w₂] at hEval_u₁
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hu₁_ne.1,
        Pi.single_eq_of_ne hu₁_ne.2.1, Pi.single_eq_of_ne hu₁_ne.2.2,
        mul_zero, mul_one, zero_add] at hEval_u₁
      have hu_eq : u₁ = u₂ := by
        by_contra hne_u
        rw [Pi.single_eq_of_ne hne_u, mul_zero] at hEval_u₁
        linarith
      have hFin_eq : zhTetFinset t₁ = zhTetFinset t₂ := by
        rw [htet₁_eq, htet₂_eq, hu_eq]
      exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hNodupN)).mp hNodupN
        t₁ ht₁_N t₂ ht₂_N hFin_eq

    · 
      intro keepB ε hε hBall hDropLe0
      let T_H := N.tets.filter keepB
      let S_H : Set (Fin N.n → ℝ) :=
        {w : Fin N.n → ℝ | ∃ t ∈ T_H,
          v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}

      have hSimpCompact : ∀ s : Finset (Fin N.n), IsCompact (zhSimplexCarrier N.n s) := by
        intro s
        let K_box : Set (Fin N.n → ℝ) := Set.univ.pi (fun _ : Fin N.n => Set.Icc (0 : ℝ) 1)
        have hBoxComp : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
        have hClosed : IsClosed (zhSimplexCarrier N.n s) := by
          have hEq : zhSimplexCarrier N.n s =
              (⋂ i : Fin N.n, {w : Fin N.n → ℝ | 0 ≤ w i}) ∩
              {w : Fin N.n → ℝ | ∑ i : Fin N.n, w i = 1} ∩
              (⋂ i : Fin N.n, {w : Fin N.n → ℝ | i ∉ s → w i = 0}) := by
            ext w; simp [zhSimplexCarrier]; tauto
          rw [hEq]
          refine ((isClosed_iInter fun i =>
              isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
              continuous_const)).inter
            (isClosed_iInter fun i => ?_)
          by_cases his : i ∈ s
          · simp [his]
          · simpa [his] using isClosed_eq (continuous_apply i) continuous_const
        refine IsCompact.of_isClosed_subset hBoxComp hClosed ?_
        intro w ⟨hw0, hwsum, _⟩ i _
        refine ⟨hw0 i, ?_⟩
        rw [← hwsum]
        exact Finset.single_le_sum (fun r _ => hw0 r) (Finset.mem_univ i)

      let F_star := (T_H.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
      have hSH_union : S_H = ⋃ t ∈ F_star, zhSimplexCarrier N.n (zhTetFinset t) := by
        ext w
        simp only [S_H, F_star, Set.mem_setOf, Set.mem_iUnion, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨t, ht_H, hv_t, hw_t⟩; exact ⟨t, ⟨ht_H, hv_t⟩, hw_t⟩
        · rintro ⟨t, ⟨ht_H, hv_t⟩, hw_t⟩; exact ⟨t, ht_H, hv_t, hw_t⟩

      have hComp_SH : IsCompact S_H := by
        rw [hSH_union]
        exact F_star.finite_toSet.isCompact_biUnion (fun t _ => hSimpCompact (zhTetFinset t))
      have hClosed_LSH : IsClosed (L '' S_H) :=
        (hComp_SH.image L.continuous_of_finiteDimensional).isClosed

      have hStrictUpper : ∀ y : R3, ‖y‖ < ε → 0 < y 2 → y ∈ L '' S_H := by
        intro y hy_norm hy_pos
        have hy_ball : y ∈ Metric.ball (0 : R3) ε := by
          rwa [Metric.mem_ball, dist_zero_right]
        rcases hBall hy_ball with ⟨w, ⟨t, ht_N, hv_t, hw_t⟩, hLw⟩
        cases hk : keepB t
        · exfalso
          have hle0 := hDropLe0 t ht_N hv_t hk w hw_t
          rw [hLw] at hle0
          linarith
        · exact ⟨w, ⟨t, List.mem_filter.mpr ⟨ht_N, hk⟩, hv_t, hw_t⟩, hLw⟩

      rintro x ⟨hx_norm, hx_z⟩
      rcases lt_or_eq_of_le hx_z with hx_pos | hx_z0
      · exact hStrictUpper x hx_norm hx_pos
      · by_contra hx_not
        have hOpenCompl : IsOpen (L '' S_H)ᶜ := isOpen_compl_iff.mpr hClosed_LSH
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hOpenCompl x hx_not
        let e3 : R3 := BraidClosure.mkR3 0 0 1
        have he3_norm : ‖e3‖ = 1 := by
          have hsq : ‖e3‖ ^ 2 = ∑ i : Fin 3, ‖e3.ofLp i‖ ^ 2 :=
            PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e3
          rw [Fin.sum_univ_three] at hsq
          have c0 : ‖e3.ofLp 0‖ ^ 2 = 0 := by simp [e3, BraidClosure.mkR3]
          have c1 : ‖e3.ofLp 1‖ ^ 2 = 0 := by simp [e3, BraidClosure.mkR3]
          have c2 : ‖e3.ofLp 2‖ ^ 2 = 1 := by simp [e3, BraidClosure.mkR3]
          exact (sq_eq_sq₀ (norm_nonneg e3) zero_le_one).mp (by linarith)
        let δ : ℝ := min (r / 2) ((ε - ‖x‖) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ_lt_rem : δ < ε - ‖x‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let y : R3 := x + δ • e3
        have hnorm_δe3 : ‖δ • e3‖ = δ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), he3_norm, mul_one]
        have hy_ball : y ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm]
          dsimp [y]
          rw [add_sub_cancel_left, hnorm_δe3]
          exact hδ_lt_r
        have hy_norm : ‖y‖ < ε := by
          calc ‖y‖ ≤ ‖x‖ + ‖δ • e3‖ := norm_add_le x (δ • e3)
            _ = ‖x‖ + δ := by rw [hnorm_δe3]
            _ < ε := by linarith
        have hy_z : 0 < y 2 := by
          have hy2 : y 2 = x 2 + δ := by
            simp [y, e3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
          linarith
        exact hr_sub hy_ball (hStrictUpper y hy_norm hy_z)

  
  have ax_s4 :
      ∀ (N : ZHCombMan3)
        (B_in B_out : Set (Fin N.n → ℝ))
        (m : ℕ)
        (S_fam : Fin m → PBTCCombSurf2)
        (ι_fam_N : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
        (bic_fam_N : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
        (U_in U_out : Set (Fin N.n → ℝ))
        (j : Fin m)
        (G_in G_out : Set (Fin N.n → ℝ)),
        let Sigma_N := pbtcPushLinear (ι_fam_N j) '' (S_fam j).carrier
        let W_in := N.carrier ∩ G_in
        let W_out := N.carrier ∩ G_out
        IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out →
        IsOpen G_in →
        IsOpen G_out →
        Disjoint W_in W_out →
        N.carrier \ Sigma_N = W_in ∪ W_out →
        ((∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
            bic_fam_N j (u, s) ∈ W_out ∧ bic_fam_N j (u, -s) ∈ W_in) ∨
         (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
            bic_fam_N j (u, -s) ∈ W_out ∧ bic_fam_N j (u, s) ∈ W_in)) →
        Disjoint Sigma_N N.bdryCarrier ∧
        Disjoint W_in Sigma_N ∧
        Disjoint W_out Sigma_N ∧
        (∀ t_N ∈ N.tets,
          pecsTetBary N.n t_N ∉ Sigma_N ∧
          (∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N),
            w ∉ Sigma_N → (w ∈ W_out ↔ pecsTetBary N.n t_N ∈ W_out)) ∧
          (pecsTetBary N.n t_N ∈ W_out →
            zhSimplexCarrier N.n (zhTetFinset t_N) ⊆ W_out ∪ Sigma_N) ∧
          (pecsTetBary N.n t_N ∉ W_out →
            pecsTetBary N.n t_N ∈ W_in ∧
            zhSimplexCarrier N.n (zhTetFinset t_N) ⊆ W_in ∪ Sigma_N)) ∧
        (∀ w ∈ Sigma_N, ∀ a : Fin N.n, 0 < w a → Pi.single a (1 : ℝ) ∈ Sigma_N) ∧
        (∀ v₀ : Fin N.n, Pi.single v₀ (1 : ℝ) ∈ Sigma_N →
          N.closedStar v₀ ⊆ N.carrier \ N.bdryCarrier ∧
          ∃ (pos_v : Fin N.n → R3) (L_v : (Fin N.n → ℝ) →ₗ[ℝ] R3) (ε : ℝ),
            (∀ w : Fin N.n → ℝ, L_v w = ∑ i : Fin N.n, w i • pos_v i) ∧
            0 < ε ∧
            pos_v v₀ = 0 ∧
            Set.InjOn L_v (N.closedStar v₀) ∧
            Metric.ball (0 : R3) ε ⊆ L_v '' N.closedStar v₀ ∧
            (∀ w ∈ N.closedStar v₀,
              ((L_v w) 2 = 0 ↔ w ∈ Sigma_N) ∧
              (0 < (L_v w) 2 ↔ w ∈ W_out) ∧
              ((L_v w) 2 < 0 ↔ w ∈ W_in) ∧
              (0 ≤ (L_v w) 2 ↔ w ∈ W_out ∪ Sigma_N) ∧
              ((L_v w) 2 ≤ 0 ↔ w ∈ W_in ∪ Sigma_N))) := by
    intro N B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out j G_in G_out
      Sigma_N W_in W_out hSep hOpen_in hOpen_out hDisj_W hCompl_W hCol_W

    have hSj := hSep.2.2.2.2.2.2.2.2.2.1 j
    rcases hSj with ⟨_, _, hInj_Sj, _, _, _, hMaps_bic, hZero_bic, _, _, _, hSlice_bic⟩

    have hZeroSlice : bic_fam_N j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)}) = Sigma_N := by
      ext w
      constructor
      · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        dsimp only at hu hs
        rw [Set.mem_singleton_iff] at hs; subst hs
        rw [hZero_bic u hu]
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(u, 0), ⟨hu, Set.mem_singleton 0⟩, hZero_bic u hu⟩

    have hSig_sub : Sigma_N ⊆ N.carrier \ N.bdryCarrier := by
      rw [← hZeroSlice]
      rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      dsimp only at hu hs
      rw [Set.mem_singleton_iff] at hs; subst hs
      exact hMaps_bic ⟨hu, ⟨by norm_num, by norm_num⟩⟩

    have hDisj_Sig_bdry : Disjoint Sigma_N N.bdryCarrier :=
      Set.disjoint_left.mpr fun _ hw hbdry => (hSig_sub hw).2 hbdry

    have hDisj_Win_Sig : Disjoint W_in Sigma_N := by
      refine Set.disjoint_left.mpr fun w hw_in hw_sig => ?_
      have hw_diff : w ∈ N.carrier \ Sigma_N := by
        rw [hCompl_W]; exact Or.inl hw_in
      exact hw_diff.2 hw_sig

    have hDisj_Wout_Sig : Disjoint W_out Sigma_N := by
      refine Set.disjoint_left.mpr fun w hw_out hw_sig => ?_
      have hw_diff : w ∈ N.carrier \ Sigma_N := by
        rw [hCompl_W]; exact Or.inr hw_out
      exact hw_diff.2 hw_sig

    have hRelintDisj : ∀ t_N ∈ N.tets,
        Disjoint {z ∈ zhSimplexCarrier N.n (zhTetFinset t_N) | ∀ v ∈ zhTetFinset t_N, 0 < z v}
          Sigma_N := by
      intro t_N ht_N
      rw [← hZeroSlice]
      exact (hSlice_bic 0 (by simp)).1 t_N ht_N

    have hTetDich : ∀ t_N ∈ N.tets,
        pecsTetBary N.n t_N ∉ Sigma_N ∧
        (∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N),
          w ∉ Sigma_N → (w ∈ W_out ↔ pecsTetBary N.n t_N ∈ W_out)) ∧
        (pecsTetBary N.n t_N ∈ W_out →
          zhSimplexCarrier N.n (zhTetFinset t_N) ⊆ W_out ∪ Sigma_N) ∧
        (pecsTetBary N.n t_N ∉ W_out →
          pecsTetBary N.n t_N ∈ W_in ∧
          zhSimplexCarrier N.n (zhTetFinset t_N) ⊆ W_in ∪ Sigma_N) := by
      intro t_N ht_N
      let b_N := pecsTetBary N.n t_N
      have hb_simp : b_N ∈ zhSimplexCarrier N.n (zhTetFinset t_N) := hBaryMem t_N
      have hb_carr : b_N ∈ N.carrier := ⟨t_N, ht_N, hb_simp⟩
      have hb_notSig : b_N ∉ Sigma_N :=
        Set.disjoint_left.mp (hRelintDisj t_N ht_N) ⟨hb_simp, fun v hv => hBaryPos t_N v hv⟩
      have hSideIff : ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N),
          w ∉ Sigma_N → (w ∈ W_out ↔ b_N ∈ W_out) := by
        intro w hw_simp hw_notSig
        have hw_carr : w ∈ N.carrier := ⟨t_N, ht_N, hw_simp⟩
        let seg : ℝ → (Fin N.n → ℝ) := fun α => (1 - α) • w + α • b_N
        have hCont_seg : Continuous seg :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        let S : Set (Fin N.n → ℝ) := seg '' Set.Icc (0 : ℝ) 1
        have hPre_S : IsPreconnected S := isPreconnected_Icc.image seg hCont_seg.continuousOn
        have hS_diff : S ⊆ N.carrier \ Sigma_N := by
          rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
          have hseg_simp : seg α ∈ zhSimplexCarrier N.n (zhTetFinset t_N) := by
            refine ⟨?_, ?_, ?_⟩
            · intro i
              simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [hw_simp.1 i, hb_simp.1 i]
            · simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hw_simp.2.1, hb_simp.2.1]
              ring
            · intro i hi
              simp [seg, hw_simp.2.2 i hi, hb_simp.2.2 i hi]
          refine ⟨⟨t_N, ht_N, hseg_simp⟩, ?_⟩
          rcases eq_or_lt_of_le hα0 with rfl | hα_pos
          · simpa [seg] using hw_notSig
          · refine Set.disjoint_left.mp (hRelintDisj t_N ht_N) ⟨hseg_simp, fun v hv => ?_⟩
            simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [hw_simp.1 v, mul_pos hα_pos (hBaryPos t_N v hv)]
        have hS_G : S ⊆ G_in ∪ G_out := by
          intro z hz
          have hz_W : z ∈ W_in ∪ W_out := hCompl_W ▸ hS_diff hz
          rcases hz_W with ⟨_, hG⟩ | ⟨_, hG⟩
          · exact Or.inl hG
          · exact Or.inr hG
        have hS_disj : S ∩ (G_in ∩ G_out) = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hzS, hzin, hzout⟩
          have hzc : z ∈ N.carrier := (hS_diff hzS).1
          exact Set.disjoint_left.mp hDisj_W ⟨hzc, hzin⟩ ⟨hzc, hzout⟩
        have hw_S : w ∈ S := ⟨0, ⟨by norm_num, by norm_num⟩, by simp [seg]⟩
        have hb_S : b_N ∈ S := ⟨1, ⟨by norm_num, by norm_num⟩, by simp [seg]⟩
        rcases isPreconnected_iff_subset_of_disjoint.mp hPre_S G_in G_out
            hOpen_in hOpen_out hS_G hS_disj with hSub_in | hSub_out
        · have hw_in : w ∈ W_in := ⟨hw_carr, hSub_in hw_S⟩
          have hb_in : b_N ∈ W_in := ⟨hb_carr, hSub_in hb_S⟩
          have hw_not_out : w ∉ W_out := Set.disjoint_left.mp hDisj_W hw_in
          have hb_not_out : b_N ∉ W_out := Set.disjoint_left.mp hDisj_W hb_in
          tauto
        · have hw_out : w ∈ W_out := ⟨hw_carr, hSub_out hw_S⟩
          have hb_out : b_N ∈ W_out := ⟨hb_carr, hSub_out hb_S⟩
          tauto

      refine ⟨hb_notSig, hSideIff, fun hb_out w hw => ?_, fun hb_not_out => ?_⟩
      · by_cases hw_sig : w ∈ Sigma_N
        · exact Or.inr hw_sig
        · exact Or.inl ((hSideIff w hw hw_sig).mpr hb_out)
      · have hb_in : b_N ∈ W_in := by
          have hb_W : b_N ∈ W_in ∪ W_out := hCompl_W ▸ ⟨hb_carr, hb_notSig⟩
          rcases hb_W with h | h
          · exact h
          · exact False.elim (hb_not_out h)
        refine ⟨hb_in, fun w hw => ?_⟩
        by_cases hw_sig : w ∈ Sigma_N
        · exact Or.inr hw_sig
        · have hw_not_out : w ∉ W_out := fun hwo => hb_not_out ((hSideIff w hw hw_sig).mp hwo)
          have hw_W : w ∈ W_in ∪ W_out := hCompl_W ▸ ⟨⟨t_N, ht_N, hw⟩, hw_sig⟩
          rcases hw_W with h | h
          · exact Or.inl h
          · exact False.elim (hw_not_out h)

    have hSupp_Sig : ∀ w ∈ Sigma_N, ∀ a : Fin N.n, 0 < w a → Pi.single a (1 : ℝ) ∈ Sigma_N := by
      rintro _ ⟨u, ⟨f_S, hf_S, hu_f⟩, rfl⟩ a hwa_pos
      have hne0 : (∑ i : Fin (S_fam j).n, u i * (Pi.single (ι_fam_N j i) (1 : ℝ) : Fin N.n → ℝ) a) ≠ 0 := by
        have hwa : (pbtcPushLinear (ι_fam_N j) u) a =
            ∑ i : Fin (S_fam j).n, u i * (Pi.single (ι_fam_N j i) (1 : ℝ) : Fin N.n → ℝ) a := by
          simp [pbtcPushLinear]
        linarith
      obtain ⟨k₀, _, hk₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have ha_eq : a = ι_fam_N j k₀ := by
        by_contra hne
        simp [Pi.single_eq_of_ne hne] at hk₀_ne
      have huk₀_ne : u k₀ ≠ 0 := fun h0 => hk₀_ne (by simp [h0])
      have hk₀_tri : k₀ ∈ pbtcTriFinset f_S := by
        by_contra hnot
        exact huk₀_ne (hu_f.2.2 k₀ hnot)
      have he_k₀ : Pi.single k₀ (1 : ℝ) ∈ (S_fam j).carrier :=
        ⟨f_S, hf_S, hSingleSimp hk₀_tri⟩
      rw [ha_eq, ← hPushSingle (ι_fam_N j) k₀]
      exact ⟨Pi.single k₀ 1, he_k₀, rfl⟩

    have hSliceNorm : ∀ v₀ : Fin N.n, Pi.single v₀ (1 : ℝ) ∈ Sigma_N →
        N.closedStar v₀ ⊆ N.carrier \ N.bdryCarrier ∧
        ∃ (pos_v : Fin N.n → R3) (L_v : (Fin N.n → ℝ) →ₗ[ℝ] R3) (ε : ℝ),
          (∀ w : Fin N.n → ℝ, L_v w = ∑ i : Fin N.n, w i • pos_v i) ∧
          0 < ε ∧
          pos_v v₀ = 0 ∧
          Set.InjOn L_v (N.closedStar v₀) ∧
          Metric.ball (0 : R3) ε ⊆ L_v '' N.closedStar v₀ ∧
          (∀ w ∈ N.closedStar v₀,
            ((L_v w) 2 = 0 ↔ w ∈ Sigma_N) ∧
            (0 < (L_v w) 2 ↔ w ∈ W_out) ∧
            ((L_v w) 2 < 0 ↔ w ∈ W_in) ∧
            (0 ≤ (L_v w) 2 ↔ w ∈ W_out ∪ Sigma_N) ∧
            ((L_v w) 2 ≤ 0 ↔ w ∈ W_in ∪ Sigma_N)) := by
      intro v₀ hv₀_Sig
      have hv₀_sl : Pi.single v₀ (1 : ℝ) ∈ bic_fam_N j '' ((S_fam j).carrier ×ˢ {(0 : ℝ)}) := by
        rwa [hZeroSlice]
      obtain ⟨hSub_star, slicePos, hv0_sl, hInj_sl, hZero_sl, hPos_sl, ε, hε, hBall_sl⟩ :=
        (hSlice_bic 0 (by simp)).2 v₀ hv₀_sl
      have hStar_int : N.closedStar v₀ ⊆ N.carrier \ N.bdryCarrier := by
        intro w hw
        rcases hSub_star hw with ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        dsimp only at hu hs
        exact hMaps_bic ⟨hu, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

      let sliceLin := mkStarLin N.n slicePos
      let useId : Bool := @decide
        (∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          bic_fam_N j (u, s) ∈ W_out ∧ bic_fam_N j (u, -s) ∈ W_in)
        (Classical.propDecidable _)
      let pos_v : Fin N.n → R3 := fun i => if useId then slicePos i else reflectZ (slicePos i)
      let L_v := mkStarLin N.n pos_v

      have hLv_eq_sl : ∀ w : Fin N.n → ℝ,
          L_v w = if useId then sliceLin w else reflectZ (sliceLin w) := by
        intro w
        dsimp [L_v, sliceLin, mkStarLin, pos_v]
        cases useId
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (∑ i : Fin N.n, w i • reflectZ (slicePos i)) =
            reflZLin (∑ i : Fin N.n, w i • slicePos i)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [reflZLin.map_smul]; rfl
        · simp

      have hpos_v0 : pos_v v₀ = 0 := by
        dsimp [pos_v]; rw [hv0_sl]
        cases useId
        · exact reflZLin.map_zero
        · rfl

      have hInj_Lv : Set.InjOn L_v (N.closedStar v₀) := by
        intro w₁ hw₁ w₂ hw₂ hEq
        rw [hLv_eq_sl w₁, hLv_eq_sl w₂] at hEq
        cases hB : useId
        · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hEq
          have hEq' : sliceLin w₁ = sliceLin w₂ := by
            rw [← hReflInv (sliceLin w₁), hEq, hReflInv]
          exact hInj_sl hw₁ hw₂ hEq'
        · simp only [hB, ↓reduceIte] at hEq
          exact hInj_sl hw₁ hw₂ hEq

      have hBall_Lv : Metric.ball (0 : R3) ε ⊆ L_v '' N.closedStar v₀ := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        let y : R3 := if useId then x else reflectZ x
        have hy_ball : y ∈ Metric.ball (0 : R3) ε := by
          rw [Metric.mem_ball, dist_zero_right]
          dsimp [y]; cases useId
          · simpa using (hReflNorm x).trans_lt hx
          · simpa using hx
        rcases hBall_sl hy_ball with ⟨w, hw, hSlw⟩
        refine ⟨w, hw, ?_⟩
        rw [hLv_eq_sl w, show sliceLin w = y from hSlw]
        dsimp [y]; cases useId
        · exact hReflInv x
        · rfl

      have hSlPosImp : ∀ w ∈ N.closedStar v₀, 0 < (sliceLin w) 2 →
          ∃ u ∈ (S_fam j).carrier, ∃ s ∈ Set.Ioc (0 : ℝ) 1, w = bic_fam_N j (u, s) := by
        intro w hw hpos
        have hge0 : 0 ≤ (sliceLin w) 2 := le_of_lt hpos
        rcases (hPos_sl w hw).mp hge0 with ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        dsimp only at hu hs
        have hs_ne0 : s ≠ 0 := by
          intro hs0; subst hs0
          have hz0 : (sliceLin (bic_fam_N j (u, 0))) 2 = 0 :=
            (hZero_sl _ hw).mpr ⟨(u, 0), ⟨hu, Set.mem_singleton 0⟩, rfl⟩
          linarith
        exact ⟨u, hu, s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs_ne0), by linarith [hs.2]⟩, rfl⟩

      have hSlNegImp : ∀ w ∈ N.closedStar v₀, (sliceLin w) 2 < 0 →
          ∃ u ∈ (S_fam j).carrier, ∃ s ∈ Set.Ioc (0 : ℝ) 1, w = bic_fam_N j (u, -s) := by
        intro w hw hneg
        rcases hSub_star hw with ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        dsimp only at hu ht
        have ht_lt0 : t < 0 := by
          by_contra hge0; push_neg at hge0
          have hge : 0 ≤ (sliceLin (bic_fam_N j (u, t))) 2 :=
            (hPos_sl _ hw).mpr ⟨(u, t), ⟨hu, ⟨hge0, ht.2⟩⟩, rfl⟩
          linarith
        exact ⟨u, hu, -t, ⟨by linarith, by linarith [ht.1]⟩, by simp⟩

      refine ⟨hStar_int, pos_v, L_v, ε, fun _ => rfl, hε, hpos_v0, hInj_Lv, hBall_Lv, ?_⟩
      intro w hw
      have h3Way :
          ((L_v w) 2 < 0 → w ∈ W_in) ∧
          ((L_v w) 2 = 0 → w ∈ Sigma_N) ∧
          (0 < (L_v w) 2 → w ∈ W_out) := by
        cases hB : useId
        · have hCol2 : ∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              bic_fam_N j (u, -s) ∈ W_out ∧ bic_fam_N j (u, s) ∈ W_in := by
            rcases hCol_W with h1 | h2
            · exfalso
              have hk : useId = true := decide_eq_true h1
              rw [hk] at hB; cases hB
            · exact h2
          have hLv2 : (L_v w) 2 = -((sliceLin w) 2) := by
            rw [hLv_eq_sl w]; simp [hB, hRefl2]
          refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
          · obtain ⟨u, hu, s, hs, rfl⟩ := hSlPosImp w hw (by linarith)
            exact (hCol2 u hu s hs).2
          · have hsl0 : (sliceLin w) 2 = 0 := by linarith
            rw [← hZeroSlice]; exact (hZero_sl w hw).mp hsl0
          · obtain ⟨u, hu, s, hs, rfl⟩ := hSlNegImp w hw (by linarith)
            exact (hCol2 u hu s hs).1
        · have hCol1 : ∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              bic_fam_N j (u, s) ∈ W_out ∧ bic_fam_N j (u, -s) ∈ W_in :=
            of_decide_eq_true hB
          have hLv2 : (L_v w) 2 = (sliceLin w) 2 := by
            rw [hLv_eq_sl w]; simp [hB]
          refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
          · obtain ⟨u, hu, s, hs, rfl⟩ := hSlNegImp w hw (by linarith)
            exact (hCol1 u hu s hs).2
          · have hsl0 : (sliceLin w) 2 = 0 := by linarith
            rw [← hZeroSlice]; exact (hZero_sl w hw).mp hsl0
          · obtain ⟨u, hu, s, hs, rfl⟩ := hSlPosImp w hw (by linarith)
            exact (hCol1 u hu s hs).1

      have hn_in_out : ¬ (w ∈ W_in ∧ w ∈ W_out) :=
        fun ⟨h1, h2⟩ => Set.disjoint_left.mp hDisj_W h1 h2
      have hn_in_sig : ¬ (w ∈ W_in ∧ w ∈ Sigma_N) :=
        fun ⟨h1, h2⟩ => Set.disjoint_left.mp hDisj_Win_Sig h1 h2
      have hn_out_sig : ¬ (w ∈ W_out ∧ w ∈ Sigma_N) :=
        fun ⟨h1, h2⟩ => Set.disjoint_left.mp hDisj_Wout_Sig h1 h2

      have hEq0 : (L_v w) 2 = 0 ↔ w ∈ Sigma_N := by
        constructor
        · exact h3Way.2.1
        · intro hsig
          rcases lt_trichotomy ((L_v w) 2) 0 with hlt | heq | hgt
          · exact False.elim (hn_in_sig ⟨h3Way.1 hlt, hsig⟩)
          · exact heq
          · exact False.elim (hn_out_sig ⟨h3Way.2.2 hgt, hsig⟩)
      have hGt0 : 0 < (L_v w) 2 ↔ w ∈ W_out := by
        constructor
        · exact h3Way.2.2
        · intro hout
          rcases lt_trichotomy ((L_v w) 2) 0 with hlt | heq | hgt
          · exact False.elim (hn_in_out ⟨h3Way.1 hlt, hout⟩)
          · exact False.elim (hn_out_sig ⟨hout, h3Way.2.1 heq⟩)
          · exact hgt
      have hLt0 : (L_v w) 2 < 0 ↔ w ∈ W_in := by
        constructor
        · exact h3Way.1
        · intro hin
          rcases lt_trichotomy ((L_v w) 2) 0 with hlt | heq | hgt
          · exact hlt
          · exact False.elim (hn_in_sig ⟨hin, h3Way.2.1 heq⟩)
          · exact False.elim (hn_in_out ⟨hin, h3Way.2.2 hgt⟩)
      have hGe0 : 0 ≤ (L_v w) 2 ↔ w ∈ W_out ∪ Sigma_N := by
        rw [le_iff_lt_or_eq, eq_comm, hGt0, hEq0]; rfl
      have hLe0 : (L_v w) 2 ≤ 0 ↔ w ∈ W_in ∪ Sigma_N := by
        rw [le_iff_lt_or_eq, hLt0, hEq0]; rfl
      exact ⟨hEq0, hGt0, hLt0, hGe0, hLe0⟩

    exact ⟨hDisj_Sig_bdry, hDisj_Win_Sig, hDisj_Wout_Sig, hTetDich, hSupp_Sig, hSliceNorm⟩

  
  intro hUpgrade N B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out j G_in G_out
    Sigma_N W_in W_out hAff hSep hOpen_in hOpen_out hDisj_W hCompl_W hCol_W
  let keep_N : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Bool :=
    fun t_N => @decide (pecsTetBary N.n t_N ∈ W_out) (Classical.propDecidable _)
  have hKeepIff : ∀ t_N, keep_N t_N = true ↔ pecsTetBary N.n t_N ∈ W_out :=
    fun t_N => @decide_eq_true_iff (pecsTetBary N.n t_N ∈ W_out) (Classical.propDecidable _)
  have hKeepFalseIff : ∀ t_N, keep_N t_N = false ↔ pecsTetBary N.n t_N ∉ W_out :=
    fun t_N => @decide_eq_false_iff_not (pecsTetBary N.n t_N ∈ W_out) (Classical.propDecidable _)
  let T_H := N.tets.filter keep_N

  rcases hAff with ⟨⟨_, hNodupN, hCard4N, _, hMultN, hNoClashN, _⟩, hStarChartsN⟩
  obtain ⟨hDisj_Sig_bdry, hDisj_Win_Sig, hDisj_Wout_Sig, hTetDich, hSupp_Sig, hSliceNorm⟩ :=
    ax_s4 N B_in B_out m S_fam ι_fam_N bic_fam_N U_in U_out j G_in G_out
      hSep hOpen_in hOpen_out hDisj_W hCompl_W hCol_W

  
  have hConj1 : ∀ t_N ∈ N.tets, ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t_N),
      w ∉ Sigma_N → (w ∈ W_out ↔ pecsTetBary N.n t_N ∈ W_out) :=
    fun t_N ht_N => (hTetDich t_N ht_N).2.1

  
  have hConj2 : ∀ f_N : Finset (Fin N.n),
      f_N.card = 3 →
      zhSimplexCarrier N.n f_N ⊆ Sigma_N →
      (∃ t_N ∈ N.tets, f_N ⊆ zhTetFinset t_N) →
      (N.tets.filter (fun t_N =>
        @decide (pecsTetBary N.n t_N ∈ W_out) (Classical.propDecidable _) &&
        decide (f_N ⊆ zhTetFinset t_N))).length = 1 := by
    intro f_N hf_card hf_Sig ⟨t_0, ht_0, hf_t0⟩
    obtain ⟨v₀, hv₀_f⟩ := Finset.card_pos.mp (by omega : 0 < f_N.card)
    have he_v0 : Pi.single v₀ (1 : ℝ) ∈ Sigma_N := hf_Sig (hSingleSimp hv₀_f)
    have hnot_bdry_fN : ¬ N.isBdryFace f_N := fun hbdry =>
      Set.disjoint_left.mp hDisj_Sig_bdry he_v0 ⟨f_N, hbdry, hSingleSimp hv₀_f⟩
    let F_all := N.tets.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))
    have hFall_len : F_all.length = 2 := by
      rcases hMultN f_N hf_card ⟨t_0, ht_0, hf_t0⟩ with h1 | h2
      · exact False.elim (hnot_bdry_fN ⟨hf_card, h1⟩)
      · exact h2
    have hFall_nodup : F_all.Nodup :=
      (List.Nodup.of_map _ hNodupN).sublist List.filter_sublist

    obtain ⟨_, pos_v, L_v, _, hLv_sum, _, hpos_v0, hInj_Lv, _, hCoord_Lv⟩ :=
      hSliceNorm v₀ he_v0
    have hLv0 : L_v (Pi.single v₀ 1) = 0 := by
      rw [hLv_sum]; exact (hStarLinSingle pos_v v₀).trans hpos_v0
    have hf_z0 : ∀ u ∈ f_N, (L_v (Pi.single u 1)) 2 = 0 := by
      intro u hu
      have hu_star : Pi.single u (1 : ℝ) ∈ N.closedStar v₀ :=
        ⟨t_0, ht_0, hf_t0 hv₀_f, hSingleSimp (hf_t0 hu)⟩
      exact (hCoord_Lv _ hu_star).1.mpr (hf_Sig (hSingleSimp hu))

    have hLenLe1_of_allEq : ∀ {α : Type} (l : List α),
        l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x = y) → l.length ≤ 1 := by
      intro α l hnd hall
      rcases l with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · simp
      · simp
      · exfalso
        have hxy : x = y := hall x (by simp) y (by simp)
        subst hxy
        exact (List.nodup_cons.mp hnd).1 (by simp)

    have hUniq_pos := (ax_s3 N v₀ L_v hNodupN hCard4N hLv0 hInj_Lv).1
      f_N hf_card hv₀_f hf_z0
    have hKeepLe1 : (F_all.filter keep_N).length ≤ 1 := by
      refine hLenLe1_of_allEq _ (hFall_nodup.sublist List.filter_sublist) ?_
      intro t₁ ht₁ t₂ ht₂
      rcases List.mem_filter.mp ht₁ with ⟨ht₁_F, hk₁⟩
      rcases List.mem_filter.mp ht₂ with ⟨ht₂_F, hk₂⟩
      rcases List.mem_filter.mp ht₁_F with ⟨ht₁_N, hsub₁_dec⟩
      rcases List.mem_filter.mp ht₂_F with ⟨ht₂_N, hsub₂_dec⟩
      have hsub₁ := of_decide_eq_true hsub₁_dec
      have hsub₂ := of_decide_eq_true hsub₂_dec
      have hb₁_star : pecsTetBary N.n t₁ ∈ N.closedStar v₀ :=
        ⟨t₁, ht₁_N, hsub₁ hv₀_f, hBaryMem t₁⟩
      have hb₂_star : pecsTetBary N.n t₂ ∈ N.closedStar v₀ :=
        ⟨t₂, ht₂_N, hsub₂ hv₀_f, hBaryMem t₂⟩
      exact hUniq_pos t₁ ht₁_N t₂ ht₂_N hsub₁ hsub₂
        ((hCoord_Lv _ hb₁_star).2.1.mpr ((hKeepIff t₁).mp hk₁))
        ((hCoord_Lv _ hb₂_star).2.1.mpr ((hKeepIff t₂).mp hk₂))

    let L_neg := reflZLin.comp L_v
    have hLneg0 : L_neg (Pi.single v₀ 1) = 0 := by
      simp [L_neg, hLv0]
    have hInj_Lneg : Set.InjOn L_neg (N.closedStar v₀) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hEq' : L_v w₁ = L_v w₂ := by
        rw [← hReflInv (L_v w₁), show reflectZ (L_v w₁) = reflectZ (L_v w₂) from hEq, hReflInv]
      exact hInj_Lv hw₁ hw₂ hEq'
    have hf_z0_neg : ∀ u ∈ f_N, (L_neg (Pi.single u 1)) 2 = 0 := by
      intro u hu
      change (reflectZ (L_v (Pi.single u 1))) 2 = 0
      rw [hRefl2, hf_z0 u hu, neg_zero]
    have hUniq_neg := (ax_s3 N v₀ L_neg hNodupN hCard4N hLneg0 hInj_Lneg).1
      f_N hf_card hv₀_f hf_z0_neg
    have hDropLe1 : (F_all.filter (fun x => !keep_N x)).length ≤ 1 := by
      refine hLenLe1_of_allEq _ (hFall_nodup.sublist List.filter_sublist) ?_
      intro t₁ ht₁ t₂ ht₂
      rcases List.mem_filter.mp ht₁ with ⟨ht₁_F, hk₁⟩
      rcases List.mem_filter.mp ht₂ with ⟨ht₂_F, hk₂⟩
      rcases List.mem_filter.mp ht₁_F with ⟨ht₁_N, hsub₁_dec⟩
      rcases List.mem_filter.mp ht₂_F with ⟨ht₂_N, hsub₂_dec⟩
      have hsub₁ := of_decide_eq_true hsub₁_dec
      have hsub₂ := of_decide_eq_true hsub₂_dec
      have hb₁_not : pecsTetBary N.n t₁ ∉ W_out :=
        (hKeepFalseIff t₁).mp (Bool.eq_false_iff.mpr (by simpa using hk₁))
      have hb₂_not : pecsTetBary N.n t₂ ∉ W_out :=
        (hKeepFalseIff t₂).mp (Bool.eq_false_iff.mpr (by simpa using hk₂))
      have hb₁_in : pecsTetBary N.n t₁ ∈ W_in := ((hTetDich t₁ ht₁_N).2.2.2 hb₁_not).1
      have hb₂_in : pecsTetBary N.n t₂ ∈ W_in := ((hTetDich t₂ ht₂_N).2.2.2 hb₂_not).1
      have hb₁_star : pecsTetBary N.n t₁ ∈ N.closedStar v₀ :=
        ⟨t₁, ht₁_N, hsub₁ hv₀_f, hBaryMem t₁⟩
      have hb₂_star : pecsTetBary N.n t₂ ∈ N.closedStar v₀ :=
        ⟨t₂, ht₂_N, hsub₂ hv₀_f, hBaryMem t₂⟩
      have hn₁ : (L_v (pecsTetBary N.n t₁)) 2 < 0 := (hCoord_Lv _ hb₁_star).2.2.1.mpr hb₁_in
      have hn₂ : (L_v (pecsTetBary N.n t₂)) 2 < 0 := (hCoord_Lv _ hb₂_star).2.2.1.mpr hb₂_in
      have hp₁ : 0 < (L_neg (pecsTetBary N.n t₁)) 2 := by
        change 0 < (reflectZ (L_v (pecsTetBary N.n t₁))) 2; rw [hRefl2]; linarith
      have hp₂ : 0 < (L_neg (pecsTetBary N.n t₂)) 2 := by
        change 0 < (reflectZ (L_v (pecsTetBary N.n t₂))) 2; rw [hRefl2]; linarith
      exact hUniq_neg t₁ ht₁_N t₂ ht₂_N hsub₁ hsub₂ hp₁ hp₂

    have hSplit := List.length_eq_length_filter_add keep_N (l := F_all)
    have hKeepEq1 : (F_all.filter keep_N).length = 1 := by omega
    dsimp [F_all] at hKeepEq1
    rw [List.filter_filter] at hKeepEq1
    exact hKeepEq1

  
  have hSj := hSep.2.2.2.2.2.2.2.2.2.1 j
  rcases hSj with ⟨⟨hSj_ne, _, hSj_card3, hSj_vert, _, _, _⟩, _, hInj_Sj, hTris_in_N, _⟩

  have hSurfTri_mult1 : ∀ f_S ∈ (S_fam j).tris,
      let f_N := (pbtcTriFinset f_S).image (ι_fam_N j)
      f_N.card = 3 ∧
      zhSimplexCarrier N.n f_N ⊆ Sigma_N ∧
      (T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))).length = 1 := by
    intro f_S hf_S
    let f_N := (pbtcTriFinset f_S).image (ι_fam_N j)
    have hcard : f_N.card = 3 := by
      dsimp [f_N]; rw [Finset.card_image_of_injective _ hInj_Sj]; exact hSj_card3 f_S hf_S
    have hSig : zhSimplexCarrier N.n f_N ⊆ Sigma_N := by
      dsimp [f_N]
      rw [← hPushSimp _ hInj_Sj]
      refine Set.image_mono ?_
      intro u hu; exact ⟨f_S, hf_S, hu⟩
    have hlen1 := hConj2 f_N hcard hSig (hTris_in_N f_S hf_S)
    have hFiltSwap : T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N)) =
        N.tets.filter (fun t_N => keep_N t_N && decide (f_N ⊆ zhTetFinset t_N)) := by
      dsimp [T_H]
      rw [List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
    exact ⟨hcard, hSig, hFiltSwap.symm ▸ hlen1⟩

  obtain ⟨f_S0, hf_S0⟩ := List.exists_mem_of_ne_nil _ hSj_ne
  have hne_TH0 :
      (T_H.filter (fun t_N =>
        decide ((pbtcTriFinset f_S0).image (ι_fam_N j) ⊆ zhTetFinset t_N))) ≠ [] := by
    intro hnil
    have h1 := (hSurfTri_mult1 f_S0 hf_S0).2.2
    rw [hnil] at h1; exact Nat.zero_ne_one h1
  obtain ⟨t₀, ht₀_filt⟩ := List.exists_mem_of_ne_nil _ hne_TH0
  rcases List.mem_filter.mp (List.mem_filter.mp ht₀_filt).1 with ⟨ht₀_N, ht₀_keep⟩

  obtain ⟨N_half, ι_H, hInj_ι, hInj_π, hUnivImg, hTetsNe_H, hNodup_H, hCard4_H,
      hVert_H, hMult_H, hNoClash_H, hFwdTet_H, hBwdTet_H, hCarrImg_H, hStarImg_H,
      hBdryFaceIff_H, hBdryCarrImg_H⟩ :=
    ax_s2 N keep_N hNodupN hCard4N hMultN hNoClashN ⟨t₀, ht₀_N, ht₀_keep⟩

  let π_H := pbtcPushLinear ι_H

  have hSurfVertInImg : ∀ u : Fin (S_fam j).n,
      ι_fam_N j u ∈ (Finset.univ : Finset (Fin N_half.n)).image ι_H := by
    intro u
    obtain ⟨f_S, hf_S, hu_fS⟩ := hSj_vert u
    have hlen1 := (hSurfTri_mult1 f_S hf_S).2.2
    have hne : (T_H.filter (fun t_N =>
        decide ((pbtcTriFinset f_S).image (ι_fam_N j) ⊆ zhTetFinset t_N))) ≠ [] := by
      intro hnil; rw [hnil] at hlen1; exact Nat.zero_ne_one hlen1
    obtain ⟨t_u, htu_filt⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_filter.mp htu_filt with ⟨htu_TH, hsub_dec⟩
    rw [hUnivImg]
    exact Finset.mem_biUnion.mpr ⟨t_u, List.mem_toFinset.mpr htu_TH,
      (of_decide_eq_true hsub_dec) (Finset.mem_image_of_mem (ι_fam_N j) hu_fS)⟩

  let ι_bdry_H : Fin (S_fam j).n → Fin N_half.n :=
    fun u => Classical.choose (Finset.mem_image.mp (hSurfVertInImg u))

  have hComp_bdry : ∀ u : Fin (S_fam j).n, ι_H (ι_bdry_H u) = ι_fam_N j u :=
    fun u => (Classical.choose_spec (Finset.mem_image.mp (hSurfVertInImg u))).2

  have hInj_bdry : Function.Injective ι_bdry_H := by
    intro u₁ u₂ hEq
    exact hInj_Sj ((hComp_bdry u₁).symm.trans ((congrArg ι_H hEq).trans (hComp_bdry u₂)))

  have hSurfVertBdryFace : ∀ u₀ : Fin (S_fam j).n,
      ∃ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H ∧ ι_bdry_H u₀ ∈ f_H := by
    intro u₀
    obtain ⟨f_S, hf_S, hu₀_fS⟩ := hSj_vert u₀
    let f_H := (pbtcTriFinset f_S).image ι_bdry_H
    have hfH_img : f_H.image ι_H = (pbtcTriFinset f_S).image (ι_fam_N j) := by
      dsimp [f_H]
      rw [Finset.image_image]
      have hfn : ι_H ∘ ι_bdry_H = ι_fam_N j := funext hComp_bdry
      rw [hfn]
    refine ⟨f_H, ?_, Finset.mem_image_of_mem ι_bdry_H hu₀_fS⟩
    rw [hBdryFaceIff_H, hfH_img]
    exact ⟨(hSurfTri_mult1 f_S hf_S).1, (hSurfTri_mult1 f_S hf_S).2.2⟩

  
  have hCarrGoal : π_H '' N_half.carrier = W_out ∪ Sigma_N := by
    rw [hCarrImg_H]
    ext w
    constructor
    · rintro ⟨t_N, ht_TH, hw_t⟩
      rcases List.mem_filter.mp ht_TH with ⟨ht_N, hk⟩
      exact (hTetDich t_N ht_N).2.2.1 ((hKeepIff t_N).mp hk) hw_t
    · rintro (hw_out | hw_sig)
      · rcases hw_out.1 with ⟨t_N, ht_N, hw_t⟩
        have hw_notSig : w ∉ Sigma_N := Set.disjoint_left.mp hDisj_Wout_Sig hw_out
        have hb_out : pecsTetBary N.n t_N ∈ W_out := (hConj1 t_N ht_N w hw_t hw_notSig).mp hw_out
        exact ⟨t_N, List.mem_filter.mpr ⟨ht_N, (hKeepIff t_N).mpr hb_out⟩, hw_t⟩
      · rcases hw_sig with ⟨u, ⟨f_S, hf_S, hu_fS⟩, rfl⟩
        have hlen1 := (hSurfTri_mult1 f_S hf_S).2.2
        have hne : (T_H.filter (fun t_N =>
            decide ((pbtcTriFinset f_S).image (ι_fam_N j) ⊆ zhTetFinset t_N))) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; exact Nat.zero_ne_one hlen1
        obtain ⟨t_N, ht_filt⟩ := List.exists_mem_of_ne_nil _ hne
        rcases List.mem_filter.mp ht_filt with ⟨ht_TH, hsub_dec⟩
        have hw_fN : pbtcPushLinear (ι_fam_N j) u ∈
            zhSimplexCarrier N.n ((pbtcTriFinset f_S).image (ι_fam_N j)) := by
          rw [← hPushSimp _ hInj_Sj]
          exact Set.mem_image_of_mem _ hu_fS
        exact ⟨t_N, ht_TH, hSimpMono (of_decide_eq_true hsub_dec) hw_fN⟩

  
  have hBdryGlobal : π_H '' N_half.bdryCarrier = (N.bdryCarrier ∩ W_out) ∪ Sigma_N := by
    rw [hBdryCarrImg_H]
    ext w
    constructor
    · rintro ⟨f_N, hf_card, hlen1, hw_f⟩
      have hne : T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N)) ≠ [] := by
        intro hnil; rw [hnil] at hlen1; exact Nat.zero_ne_one hlen1
      obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_ne_nil _ hne
      rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_TH, hsub₁_dec⟩
      have hsub₁ := of_decide_eq_true hsub₁_dec
      rcases List.mem_filter.mp ht₁_TH with ⟨ht₁_N, hk₁⟩
      have hw_t₁ : w ∈ zhSimplexCarrier N.n (zhTetFinset t₁) := hSimpMono hsub₁ hw_f
      have hw_out_or_sig : w ∈ W_out ∪ Sigma_N :=
        (hTetDich t₁ ht₁_N).2.2.1 ((hKeepIff t₁).mp hk₁) hw_t₁
      let F_all := N.tets.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))
      rcases hMultN f_N hf_card ⟨t₁, ht₁_N, hsub₁⟩ with hL1 | hL2
      · have hw_bdryN : w ∈ N.bdryCarrier := ⟨f_N, ⟨hf_card, hL1⟩, hw_f⟩
        have hw_notSig : w ∉ Sigma_N := fun hs => Set.disjoint_left.mp hDisj_Sig_bdry hs hw_bdryN
        rcases hw_out_or_sig with hwo | hws
        · exact Or.inl ⟨hw_bdryN, hwo⟩
        · exact False.elim (hw_notSig hws)
      · have hFiltEq : F_all.filter keep_N =
            T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N)) := by
          dsimp [F_all, T_H]
          rw [List.filter_filter, List.filter_filter]
          exact List.filter_congr fun _ _ => Bool.and_comm _ _
        have hSplit := List.length_eq_length_filter_add keep_N (l := F_all)
        rw [hFiltEq, hlen1] at hSplit
        have hFall_len : F_all.length = 2 := hL2
        have hDropLen : (F_all.filter (fun x => !keep_N x)).length = 1 := by omega
        have hDropNe : F_all.filter (fun x => !keep_N x) ≠ [] := by
          intro hnil; rw [hnil] at hDropLen; exact Nat.zero_ne_one hDropLen
        obtain ⟨t₂, ht₂_drop⟩ := List.exists_mem_of_ne_nil _ hDropNe
        rcases List.mem_filter.mp ht₂_drop with ⟨ht₂_F, hnot_k₂⟩
        rcases List.mem_filter.mp ht₂_F with ⟨ht₂_N, hsub₂_dec⟩
        have hsub₂ := of_decide_eq_true hsub₂_dec
        have hb₂_not : pecsTetBary N.n t₂ ∉ W_out :=
          (hKeepFalseIff t₂).mp (Bool.eq_false_iff.mpr (by simpa using hnot_k₂))
        have hw_in_or_sig : w ∈ W_in ∪ Sigma_N :=
          ((hTetDich t₂ ht₂_N).2.2.2 hb₂_not).2 (hSimpMono hsub₂ hw_f)
        rcases hw_out_or_sig with hwo | hws
        · rcases hw_in_or_sig with hwi | hws
          · exact False.elim (Set.disjoint_left.mp hDisj_W hwi hwo)
          · exact Or.inr hws
        · exact Or.inr hws
    · rintro (⟨⟨f_N, ⟨hf_card, hL1⟩, hw_f⟩, hw_out⟩ | hw_sig)
      · have hne : N.tets.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N)) ≠ [] := by
          intro hnil; rw [hnil] at hL1; exact Nat.zero_ne_one hL1
        obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_ne_nil _ hne
        rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_N, hsub₁_dec⟩
        have hsub₁ := of_decide_eq_true hsub₁_dec
        have hw_notSig : w ∉ Sigma_N := Set.disjoint_left.mp hDisj_Wout_Sig hw_out
        have hb₁_out : pecsTetBary N.n t₁ ∈ W_out :=
          (hConj1 t₁ ht₁_N w (hSimpMono hsub₁ hw_f) hw_notSig).mp hw_out
        have ht₁_TH_filt : t₁ ∈ T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N)) :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht₁_N, (hKeepIff t₁).mpr hb₁_out⟩, hsub₁_dec⟩
        have hPos : 0 < (T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))).length :=
          List.length_pos_of_mem ht₁_TH_filt
        have hLe : (T_H.filter (fun t_N => decide (f_N ⊆ zhTetFinset t_N))).length ≤ 1 := by
          rw [← hL1]
          exact ((List.filter_sublist (l := N.tets) (p := keep_N)).filter _).length_le
        exact ⟨f_N, hf_card, Nat.le_antisymm hLe hPos, hw_f⟩
      · rcases hw_sig with ⟨u, ⟨f_S, hf_S, hu_fS⟩, rfl⟩
        have hw_fN : pbtcPushLinear (ι_fam_N j) u ∈
            zhSimplexCarrier N.n ((pbtcTriFinset f_S).image (ι_fam_N j)) := by
          rw [← hPushSimp _ hInj_Sj]
          exact Set.mem_image_of_mem _ hu_fS
        exact ⟨(pbtcTriFinset f_S).image (ι_fam_N j), (hSurfTri_mult1 f_S hf_S).1,
          (hSurfTri_mult1 f_S hf_S).2.2, hw_fN⟩

  have hMemBdryHalf : ∀ z : Fin N_half.n → ℝ,
      z ∈ N_half.bdryCarrier ↔ π_H z ∈ (N.bdryCarrier ∩ W_out) ∪ Sigma_N := by
    intro z
    rw [← hBdryGlobal]
    exact hInj_π.mem_set_image.symm

  have hStarBdry_u0 : ∀ u₀ : Fin (S_fam j).n,
      N_half.closedStar (ι_bdry_H u₀) ∩ N_half.bdryCarrier =
        {z ∈ N_half.closedStar (ι_bdry_H u₀) | π_H z ∈ Sigma_N} := by
    intro u₀
    obtain ⟨f_S, hf_S, hu₀_fS⟩ := hSj_vert u₀
    have he_u0_Sig : Pi.single (ι_fam_N j u₀) (1 : ℝ) ∈ Sigma_N := by
      rw [← hPushSingle (ι_fam_N j) u₀]
      exact ⟨Pi.single u₀ 1, ⟨f_S, hf_S, hSingleSimp hu₀_fS⟩, rfl⟩
    have hStar_int := (hSliceNorm (ι_fam_N j u₀) he_u0_Sig).1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf, hMemBdryHalf z]
    constructor
    · rintro ⟨hz_star, h_bdry_or_sig⟩
      refine ⟨hz_star, ?_⟩
      have hπz_starN : π_H z ∈ N.closedStar (ι_fam_N j u₀) := by
        have hm : π_H z ∈ π_H '' N_half.closedStar (ι_bdry_H u₀) :=
          Set.mem_image_of_mem _ hz_star
        rw [hStarImg_H, hComp_bdry u₀] at hm
        rcases hm with ⟨t_N, ht_TH, hv_t, hw_t⟩
        exact ⟨t_N, (List.mem_filter.mp ht_TH).1, hv_t, hw_t⟩
      rcases h_bdry_or_sig with ⟨hbdryN, _⟩ | hsig
      · exact False.elim ((hStar_int hπz_starN).2 hbdryN)
      · exact hsig
    · rintro ⟨hz_star, hsig⟩
      exact ⟨hz_star, Or.inr hsig⟩

  
  have hPullStarMap : ∀ (pos : Fin N.n → R3) (z : Fin N_half.n → ℝ),
      (∑ i : Fin N_half.n, z i • pos (ι_H i)) = mkStarLin N.n pos (π_H z) := by
    intro pos z
    have hz_eq : π_H z = ∑ i : Fin N_half.n, z i • Pi.single (ι_H i) (1 : ℝ) := rfl
    rw [hz_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(mkStarLin N.n pos).map_smul, hStarLinSingle]

  have hStarCharts_H : ∀ v_H : Fin N_half.n, ∃ starPos : Fin N_half.n → R3,
      let starMap : (Fin N_half.n → ℝ) → R3 := fun z => ∑ i : Fin N_half.n, z i • starPos i
      starPos v_H = 0 ∧
      Set.InjOn starMap (N_half.closedStar v_H) ∧
      ((∀ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H → v_H ∉ f_H) →
        ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap '' N_half.closedStar v_H) ∧
      ((∃ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H ∧ v_H ∈ f_H) →
        (∀ z ∈ N_half.closedStar v_H, 0 ≤ (starMap z) 2) ∧
        (∀ z ∈ N_half.closedStar v_H, (starMap z) 2 = 0 ↔ z ∈ N_half.bdryCarrier) ∧
        ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap '' N_half.closedStar v_H) := by
    intro v_H
    let v_N := ι_H v_H
    have hv_VN : v_N ∈ T_H.toFinset.biUnion zhTetFinset := by
      rw [← hUnivImg]; exact Finset.mem_image_of_mem ι_H (Finset.mem_univ v_H)
    rcases Finset.mem_biUnion.mp hv_VN with ⟨t_v, htv_fin, hv_tv⟩
    rcases List.mem_filter.mp (List.mem_toFinset.mp htv_fin) with ⟨htv_N, hkeep_tv⟩

    by_cases hv_Sig : Pi.single v_N (1 : ℝ) ∈ Sigma_N
    · 
      obtain ⟨hStar_int, pos_v, L_v, ε, hLv_sum, hε, hpos_v0, hInj_Lv, hBall_Lv, hCoord_Lv⟩ :=
        hSliceNorm v_N hv_Sig
      have hLv_eq_mk : ∀ w : Fin N.n → ℝ, L_v w = mkStarLin N.n pos_v w := hLv_sum
      have hLv0 : L_v (Pi.single v_N 1) = 0 := by
        rw [hLv_eq_mk, hStarLinSingle, hpos_v0]
      let starPos_H : Fin N_half.n → R3 := fun i => pos_v (ι_H i)
      let starMap_H : (Fin N_half.n → ℝ) → R3 := fun z => ∑ i : Fin N_half.n, z i • starPos_H i
      have hMapEq : ∀ z : Fin N_half.n → ℝ, starMap_H z = L_v (π_H z) := by
        intro z; dsimp [starMap_H, starPos_H]; rw [hPullStarMap, ← hLv_eq_mk]
      have hπ_star_sub : ∀ z ∈ N_half.closedStar v_H,
          π_H z ∈ N.closedStar v_N ∧ π_H z ∈ W_out ∪ Sigma_N := by
        intro z hz
        have hm : π_H z ∈ π_H '' N_half.closedStar v_H := Set.mem_image_of_mem _ hz
        rw [hStarImg_H] at hm
        rcases hm with ⟨t_N, ht_TH, hv_t, hw_t⟩
        rcases List.mem_filter.mp ht_TH with ⟨ht_N, hk⟩
        exact ⟨⟨t_N, ht_N, hv_t, hw_t⟩, (hTetDich t_N ht_N).2.2.1 ((hKeepIff t_N).mp hk) hw_t⟩

      refine ⟨starPos_H, hpos_v0, ?_, ?_, ?_⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        change starMap_H z₁ = starMap_H z₂ at hEq
        rw [hMapEq z₁, hMapEq z₂] at hEq
        exact hInj_π (hInj_Lv (hπ_star_sub z₁ hz₁).1 (hπ_star_sub z₂ hz₂).1 hEq)
      · intro hNoBdry
        exfalso
        have hev_bdry : Pi.single v_H (1 : ℝ) ∈ N_half.bdryCarrier := by
          rw [hMemBdryHalf, hPushSingle ι_H v_H]
          exact Or.inr hv_Sig
        rcases hev_bdry with ⟨f_H, hf_bdry, hev_f⟩
        have hv_f : v_H ∈ f_H := by
          by_contra hnot
          have h10 := hev_f.2.2 v_H hnot
          simp [Pi.single_eq_same] at h10
        exact hNoBdry f_H hf_bdry hv_f
      · intro _
        refine ⟨fun z hz => ?_, fun z hz => ?_, ε, hε, ?_⟩
        · change 0 ≤ (starMap_H z) 2
          rw [hMapEq z]
          exact (hCoord_Lv (π_H z) (hπ_star_sub z hz).1).2.2.2.1.mpr (hπ_star_sub z hz).2
        · change (starMap_H z) 2 = 0 ↔ z ∈ N_half.bdryCarrier
          rw [hMapEq z, hMemBdryHalf z, (hCoord_Lv (π_H z) (hπ_star_sub z hz).1).1]
          have hnot_bdryN : π_H z ∉ N.bdryCarrier := (hStar_int (hπ_star_sub z hz).1).2
          constructor
          · intro hs; exact Or.inr hs
          · rintro (⟨hb, _⟩ | hs); exact False.elim (hnot_bdryN hb); exact hs
        · have hDropLe0 : ∀ t ∈ N.tets, v_N ∈ zhTetFinset t → keep_N t = false →
              ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t), (L_v w) 2 ≤ 0 := by
            intro t ht hv_t hk w hw
            have hb_not : pecsTetBary N.n t ∉ W_out := (hKeepFalseIff t).mp hk
            have hw_in_sig : w ∈ W_in ∪ Sigma_N := ((hTetDich t ht).2.2.2 hb_not).2 hw
            exact (hCoord_Lv w ⟨t, ht, hv_t, hw⟩).2.2.2.2.mpr hw_in_sig
          have hHB := (ax_s3 N v_N L_v hNodupN hCard4N hLv0 hInj_Lv).2
            keep_N ε hε hBall_Lv hDropLe0
          have hImgEq : starMap_H '' N_half.closedStar v_H =
              L_v '' {w : Fin N.n → ℝ | ∃ t ∈ T_H,
                v_N ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)} := by
            have hfn : starMap_H = L_v ∘ π_H := funext hMapEq
            rw [hfn, Set.image_comp, hStarImg_H]
          rwa [hImgEq]

    · 
      have hev_out : Pi.single v_N (1 : ℝ) ∈ W_out :=
        (hConj1 t_v htv_N _ (hSingleSimp hv_tv) hv_Sig).mpr ((hKeepIff t_v).mp hkeep_tv)
      have hAllKeep : ∀ t_N ∈ N.tets, v_N ∈ zhTetFinset t_N → keep_N t_N = true := by
        intro t_N ht_N hv_tN
        exact (hKeepIff t_N).mpr ((hConj1 t_N ht_N _ (hSingleSimp hv_tN) hv_Sig).mp hev_out)
      have hStarFull : π_H '' N_half.closedStar v_H = N.closedStar v_N := by
        rw [hStarImg_H]
        ext w
        constructor
        · rintro ⟨t_N, ht_TH, hv_tN, hw_tN⟩
          exact ⟨t_N, (List.mem_filter.mp ht_TH).1, hv_tN, hw_tN⟩
        · rintro ⟨t_N, ht_N, hv_tN, hw_tN⟩
          exact ⟨t_N, List.mem_filter.mpr ⟨ht_N, hAllKeep t_N ht_N hv_tN⟩, hv_tN, hw_tN⟩
      have hBdryVertIff :
          (∃ f_H : Finset (Fin N_half.n), N_half.isBdryFace f_H ∧ v_H ∈ f_H) ↔
          (∃ f_N : Finset (Fin N.n), N.isBdryFace f_N ∧ v_N ∈ f_N) := by
        constructor
        · rintro ⟨f_H, hf_bdry, hv_fH⟩
          have hev_H : Pi.single v_H (1 : ℝ) ∈ N_half.bdryCarrier :=
            ⟨f_H, hf_bdry, hSingleSimp hv_fH⟩
          rw [hMemBdryHalf, hPushSingle ι_H v_H] at hev_H
          rcases hev_H with ⟨⟨f_N, hfN_bdry, hev_fN⟩, _⟩ | hsig
          · refine ⟨f_N, hfN_bdry, ?_⟩
            by_contra hnot
            have h10 := hev_fN.2.2 v_N hnot
            dsimp [v_N] at h10
            simp at h10
          · exact False.elim (hv_Sig hsig)
        · rintro ⟨f_N, hfN_bdry, hv_fN⟩
          have hev_N : Pi.single v_N (1 : ℝ) ∈ N.bdryCarrier :=
            ⟨f_N, hfN_bdry, hSingleSimp hv_fN⟩
          have hev_H : Pi.single v_H (1 : ℝ) ∈ N_half.bdryCarrier := by
            rw [hMemBdryHalf, hPushSingle ι_H v_H]
            exact Or.inl ⟨hev_N, hev_out⟩
          rcases hev_H with ⟨f_H, hf_bdry, hev_fH⟩
          refine ⟨f_H, hf_bdry, ?_⟩
          by_contra hnot
          have h10 := hev_fH.2.2 v_H hnot
          simp at h10

      obtain ⟨starPos_N, hv0_N, hInj_N, hInt_N, hBdry_N⟩ := hStarChartsN v_N
      let L_N := mkStarLin N.n starPos_N
      let starPos_H : Fin N_half.n → R3 := fun i => starPos_N (ι_H i)
      let starMap_H : (Fin N_half.n → ℝ) → R3 := fun z => ∑ i : Fin N_half.n, z i • starPos_H i
      have hMapEq : ∀ z : Fin N_half.n → ℝ, starMap_H z = L_N (π_H z) :=
        fun z => hPullStarMap starPos_N z
      have hImgStar : starMap_H '' N_half.closedStar v_H = L_N '' N.closedStar v_N := by
        have hfn : starMap_H = L_N ∘ π_H := funext hMapEq
        rw [hfn, Set.image_comp, hStarFull]

      refine ⟨starPos_H, hv0_N, ?_, ?_, ?_⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        change starMap_H z₁ = starMap_H z₂ at hEq
        rw [hMapEq z₁, hMapEq z₂] at hEq
        have hz₁_N : π_H z₁ ∈ N.closedStar v_N := by
          rw [← hStarFull]; exact Set.mem_image_of_mem _ hz₁
        have hz₂_N : π_H z₂ ∈ N.closedStar v_N := by
          rw [← hStarFull]; exact Set.mem_image_of_mem _ hz₂
        exact hInj_π (hInj_N hz₁_N hz₂_N hEq)
      · intro hNoBdry_H
        have hNoBdry_N : ∀ f_N : Finset (Fin N.n), N.isBdryFace f_N → v_N ∉ f_N := by
          intro f_N hf_N hv_fN
          rcases hBdryVertIff.mpr ⟨f_N, hf_N, hv_fN⟩ with ⟨f_H, hf_H, hv_fH⟩
          exact hNoBdry_H f_H hf_H hv_fH
        obtain ⟨ε, hε, hBall_N⟩ := hInt_N hNoBdry_N
        exact ⟨ε, hε, by rw [hImgStar]; exact hBall_N⟩
      · intro hExBdry_H
        have hExBdry_N := hBdryVertIff.mp hExBdry_H
        obtain ⟨hPos_N, hZero_N, ε, hε, hHalfBall_N⟩ := hBdry_N hExBdry_N
        rcases hExBdry_N with ⟨f_v, hfv_bdry, hv_fv⟩
        have hev_bdryN : Pi.single v_N (1 : ℝ) ∈ N.bdryCarrier :=
          ⟨f_v, hfv_bdry, hSingleSimp hv_fv⟩
        refine ⟨fun z hz => ?_, fun z hz => ?_, ε, hε, by rw [hImgStar]; exact hHalfBall_N⟩
        · change 0 ≤ (starMap_H z) 2
          rw [hMapEq z]
          have hz_N : π_H z ∈ N.closedStar v_N := by
            rw [← hStarFull]; exact Set.mem_image_of_mem _ hz
          exact hPos_N (π_H z) hz_N
        · change (starMap_H z) 2 = 0 ↔ z ∈ N_half.bdryCarrier
          have hz_N : π_H z ∈ N.closedStar v_N := by
            rw [← hStarFull]; exact Set.mem_image_of_mem _ hz
          rcases hz_N with ⟨t_N, ht_N, hv_tN, hw_tN⟩
          have hw_notSig : π_H z ∉ Sigma_N := by
            intro hw_sig
            have hne0 : ∑ i : Fin N.n, (π_H z) i ≠ 0 := by linarith [hw_tN.2.1]
            obtain ⟨a, _, hza_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
            have hza_pos : 0 < (π_H z) a :=
              lt_of_le_of_ne (hw_tN.1 a) (Ne.symm hza_ne)
            have ha_tN : a ∈ zhTetFinset t_N := by
              by_contra hnot; exact hza_ne (hw_tN.2.2 a hnot)
            have hea_sig : Pi.single a (1 : ℝ) ∈ Sigma_N :=
              hSupp_Sig (π_H z) hw_sig a hza_pos
            have hev_star_a : Pi.single v_N (1 : ℝ) ∈ N.closedStar a :=
              ⟨t_N, ht_N, ha_tN, hSingleSimp hv_tN⟩
            exact ((hSliceNorm a hea_sig).1 hev_star_a).2 hev_bdryN
          have hb_out : pecsTetBary N.n t_N ∈ W_out :=
            (hKeepIff t_N).mp (hAllKeep t_N ht_N hv_tN)
          have hw_out : π_H z ∈ W_out :=
            (hConj1 t_N ht_N (π_H z) hw_tN hw_notSig).mpr hb_out
          rw [hMapEq z, hMemBdryHalf z]
          have hZ0 := hZero_N (π_H z) ⟨t_N, ht_N, hv_tN, hw_tN⟩
          constructor
          · intro h0; exact Or.inl ⟨hZ0.mp h0, hw_out⟩
          · rintro (⟨hbN, _⟩ | hs); exact hZ0.mpr hbN; exact False.elim (hw_notSig hs)

  have hSSBC_H : IsSSBCCombStarAffineMan3 N_half :=
    ⟨hTetsNe_H, hNodup_H, hCard4_H, hVert_H, hMult_H, hNoClash_H, hStarCharts_H⟩
  have hOrient_H : IsZHOrientablePLMan3 N_half := (hUpgrade N_half hSSBC_H).1

  refine ⟨hConj1, hConj2, N_half, ι_H, ι_bdry_H, hInj_ι, hInj_bdry, hComp_bdry,
    hOrient_H, ?_, ?_, hCarrGoal, fun u₀ => ⟨hSurfVertBdryFace u₀, hStarBdry_u0 u₀⟩⟩
  · intro t_H ht_H
    rcases hFwdTet_H t_H ht_H with ⟨ht_N, hk⟩
    exact ⟨ht_N, (hKeepIff _).mp hk⟩
  · intro t_N ht_N hb_out
    exact hBwdTet_H t_N ht_N ((hKeepIff _).mpr hb_out)

