import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_delete_open_bicollars_subcomplex : ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∃ w₀ ∈ N.carrier,
        w₀ ∉ ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
      ∃ (N_ext : ZHCombMan3) (π_ext : (Fin N_ext.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ)),
        IsSSBCCombStarAffineMan3 N_ext ∧
        Set.InjOn π_ext N_ext.carrier ∧
        π_ext '' N_ext.carrier =
          N.carrier \ (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)) ∧
        π_ext '' N_ext.bdryCarrier =
          N.bdryCarrier ∪ (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ))) :=
by
  have ax_s2 : ∀ (N : ZHCombMan3)
      (keepB : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Bool),
      (N.tets.map zhTetFinset).Nodup →
      (∀ t ∈ N.tets, (zhTetFinset t).card = 4) →
      (∀ f : Finset (Fin N.n), f.card = 3 → (∃ t ∈ N.tets, f ⊆ zhTetFinset t) →
        (N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      (∀ t₁ ∈ N.tets, ∀ t₂ ∈ N.tets, t₁ ≠ t₂ → ∀ a b c : Fin N.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
      (∃ t₀ ∈ N.tets, keepB t₀ = true) →
      ∃ (N_ext : ZHCombMan3) (ι_ext : Fin N_ext.n → Fin N.n),
        let T_ext := N.tets.filter keepB
        let π_ext := pbtcPushLinear ι_ext
        Function.Injective ι_ext ∧
        Function.Injective π_ext ∧
        (Finset.univ : Finset (Fin N_ext.n)).image ι_ext = T_ext.toFinset.biUnion zhTetFinset ∧
        N_ext.tets ≠ [] ∧
        (N_ext.tets.map zhTetFinset).Nodup ∧
        (∀ t' ∈ N_ext.tets, (zhTetFinset t').card = 4) ∧
        (∀ v' : Fin N_ext.n, ∃ t' ∈ N_ext.tets, v' ∈ zhTetFinset t') ∧
        (∀ f' : Finset (Fin N_ext.n), f'.card = 3 → (∃ t' ∈ N_ext.tets, f' ⊆ zhTetFinset t') →
          (N_ext.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
          (N_ext.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
        (∀ t₁' ∈ N_ext.tets, ∀ t₂' ∈ N_ext.tets, t₁' ≠ t₂' → ∀ a' b' c' : Fin N_ext.n,
          ¬ (zhTetHasOrientedFace t₁' a' b' c' = true ∧ zhTetHasOrientedFace t₂' a' b' c' = true)) ∧
        π_ext '' N_ext.carrier =
          {w : Fin N.n → ℝ | ∃ t ∈ T_ext, w ∈ zhSimplexCarrier N.n (zhTetFinset t)} ∧
        (∀ v' : Fin N_ext.n, π_ext '' N_ext.closedStar v' =
          {w : Fin N.n → ℝ | ∃ t ∈ T_ext,
            ι_ext v' ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}) ∧
        (∀ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' ↔
          (f'.image ι_ext).card = 3 ∧
          (T_ext.filter (fun t => decide (f'.image ι_ext ⊆ zhTetFinset t))).length = 1) ∧
        (∀ f : Finset (Fin N.n), f.card = 3 →
          (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 →
          ∃ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' ∧ f'.image ι_ext = f) ∧
        π_ext '' N_ext.bdryCarrier =
          {w : Fin N.n → ℝ | ∃ f : Finset (Fin N.n),
            f.card = 3 ∧
            (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∧
            w ∈ zhSimplexCarrier N.n f} := by
    intro N keepB hNodupN hCard4N hMultN hNoClashN hKeepNonempty
    classical
    rcases hKeepNonempty with ⟨t₀, ht₀_mem, ht₀_keep⟩
    let T_ext : List (Fin N.n × Fin N.n × Fin N.n × Fin N.n) := N.tets.filter keepB
    have ht₀_ext : t₀ ∈ T_ext := List.mem_filter.mpr ⟨ht₀_mem, ht₀_keep⟩
    let V_ext : Finset (Fin N.n) := T_ext.toFinset.biUnion zhTetFinset
    have hMemV : ∀ u : Fin N.n, u ∈ V_ext ↔ ∃ t ∈ T_ext, u ∈ zhTetFinset t := by
      intro u
      simp only [V_ext, Finset.mem_biUnion, List.mem_toFinset]
    have ht₀_1_mem : t₀.1 ∈ V_ext :=
      (hMemV t₀.1).mpr ⟨t₀, ht₀_ext, by simp [zhTetFinset]⟩
    let v_def : ↥V_ext := ⟨t₀.1, ht₀_1_mem⟩
    let e_V : ↥V_ext ≃ Fin V_ext.card := V_ext.equivFin
    let n_ext : ℕ := V_ext.card
    let ι_ext : Fin n_ext → Fin N.n := fun v' => (e_V.symm v').1
    let toExt : Fin N.n → Fin n_ext := fun v => if hv : v ∈ V_ext then e_V ⟨v, hv⟩ else e_V v_def
    let N_ext : ZHCombMan3 := { n := n_ext, tets := T_ext.map (pbtcMapTet toExt) }
    let π_ext : (Fin N_ext.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) := pbtcPushLinear ι_ext

    have hInj_ι : Function.Injective ι_ext := by
      intro x y hxy
      exact e_V.symm.injective (Subtype.ext hxy)
    have hι_mem : ∀ v' : Fin N_ext.n, ι_ext v' ∈ V_ext := fun v' => (e_V.symm v').2
    have hι_to : ∀ v : Fin N.n, v ∈ V_ext → ι_ext (toExt v) = v := by
      intro v hv
      simp only [toExt, ι_ext, hv, ↓reduceDIte, e_V.symm_apply_apply]

    have hImg_univ : (Finset.univ : Finset (Fin N_ext.n)).image ι_ext = V_ext := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v', rfl⟩; exact hι_mem v'
      · intro hv; exact ⟨toExt v, hι_to v hv⟩

    have hTetRound : ∀ t ∈ T_ext, pbtcMapTet ι_ext (pbtcMapTet toExt t) = t := by
      intro t ht
      have h1 : t.1 ∈ V_ext := (hMemV t.1).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      have h2 : t.2.1 ∈ V_ext := (hMemV t.2.1).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      have h3 : t.2.2.1 ∈ V_ext := (hMemV t.2.2.1).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      have h4 : t.2.2.2 ∈ V_ext := (hMemV t.2.2.2).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      dsimp [pbtcMapTet]
      rw [hι_to t.1 h1, hι_to t.2.1 h2, hι_to t.2.2.1 h3, hι_to t.2.2.2 h4]

    have hTetImg : ∀ t ∈ T_ext, (zhTetFinset (pbtcMapTet toExt t)).image ι_ext = zhTetFinset t := by
      intro t ht
      have h1 : t.1 ∈ V_ext := (hMemV t.1).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      have h2 : t.2.1 ∈ V_ext := (hMemV t.2.1).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      have h3 : t.2.2.1 ∈ V_ext := (hMemV t.2.2.1).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      have h4 : t.2.2.2 ∈ V_ext := (hMemV t.2.2.2).mpr ⟨t, ht, by simp [zhTetFinset]⟩
      dsimp [zhTetFinset, pbtcMapTet]
      simp only [Finset.image_insert, Finset.image_singleton,
        hι_to t.1 h1, hι_to t.2.1 h2, hι_to t.2.2.1 h3, hι_to t.2.2.2 h4]

    have hNext_ne : N_ext.tets ≠ [] :=
      List.ne_nil_of_mem (List.mem_map_of_mem ht₀_ext)

    have hNodup_ext : (N_ext.tets.map zhTetFinset).Nodup := by
      have hMapEq : (N_ext.tets.map zhTetFinset).map (Finset.image ι_ext) = T_ext.map zhTetFinset := by
        dsimp [N_ext]
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun t ht => hTetImg t ht
      have hSub : List.Sublist (T_ext.map zhTetFinset) (N.tets.map zhTetFinset) :=
        List.Sublist.map zhTetFinset List.filter_sublist
      have hNodupImg : ((N_ext.tets.map zhTetFinset).map (Finset.image ι_ext)).Nodup := by
        rw [hMapEq]
        exact hNodupN.sublist hSub
      exact List.Nodup.of_map _ hNodupImg

    have hCard4_ext : ∀ t' ∈ N_ext.tets, (zhTetFinset t').card = 4 := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      have htN : t ∈ N.tets := (List.mem_filter.mp ht).1
      rw [← Finset.card_image_of_injective _ hInj_ι, hTetImg t ht]
      exact hCard4N t htN

    have hVert_ext : ∀ v' : Fin N_ext.n, ∃ t' ∈ N_ext.tets, v' ∈ zhTetFinset t' := by
      intro v'
      rcases (hMemV (ι_ext v')).mp (hι_mem v') with ⟨t, ht, hv_t⟩
      refine ⟨pbtcMapTet toExt t, List.mem_map_of_mem ht, ?_⟩
      rw [← hTetImg t ht] at hv_t
      rcases Finset.mem_image.mp hv_t with ⟨u', hu', hEq⟩
      exact hInj_ι hEq ▸ hu'

    have hFilterLen : ∀ f' : Finset (Fin N_ext.n),
        (N_ext.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
        (T_ext.filter (fun t => decide (f'.image ι_ext ⊆ zhTetFinset t))).length := by
      intro f'
      dsimp [N_ext]
      rw [List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun t ht => ?_)
      dsimp [Function.comp]
      rw [decide_eq_decide, ← Finset.image_subset_image_iff hInj_ι, hTetImg t ht]

    have hMult_ext : ∀ f' : Finset (Fin N_ext.n), f'.card = 3 →
        (∃ t' ∈ N_ext.tets, f' ⊆ zhTetFinset t') →
        (N_ext.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (N_ext.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
      rintro f' hf'_card ⟨t', ht', hf'_sub⟩
      rw [hFilterLen f']
      let f : Finset (Fin N.n) := f'.image ι_ext
      have hf_card : f.card = 3 := by
        dsimp [f]; rw [Finset.card_image_of_injective _ hInj_ι]; exact hf'_card
      rcases List.mem_map.mp ht' with ⟨t₀', ht₀'_ext, rfl⟩
      have hf_sub : f ⊆ zhTetFinset t₀' := by
        dsimp [f]; rw [← hTetImg t₀' ht₀'_ext]; exact Finset.image_subset_image hf'_sub
      have ht₀'_N : t₀' ∈ N.tets := (List.mem_filter.mp ht₀'_ext).1
      have hMemFilt : t₀' ∈ T_ext.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht₀'_ext, decide_eq_true hf_sub⟩
      have hPos : 0 < (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
        List.length_pos_of_mem hMemFilt
      have hLe : (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length ≤
          (N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
        ((List.filter_sublist (l := N.tets) (p := keepB)).filter _).length_le
      change (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2
      rcases hMultN f hf_card ⟨t₀', ht₀'_N, hf_sub⟩ with h1 | h2 <;> omega

    have hCycleInj : ∀ (x y z a b c : Fin N_ext.n),
        zhEvenCycle3 (ι_ext x) (ι_ext y) (ι_ext z) (ι_ext a) (ι_ext b) (ι_ext c) =
        zhEvenCycle3 x y z a b c := by
      intro x y z a b c
      simp only [zhEvenCycle3, hInj_ι.eq_iff]

    have hNoClash_ext : ∀ t₁' ∈ N_ext.tets, ∀ t₂' ∈ N_ext.tets, t₁' ≠ t₂' →
        ∀ a' b' c' : Fin N_ext.n,
        ¬ (zhTetHasOrientedFace t₁' a' b' c' = true ∧ zhTetHasOrientedFace t₂' a' b' c' = true) := by
      rintro t₁' ht₁' t₂' ht₂' hne' a' b' c' ⟨hF₁, hF₂⟩
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁_ext, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂_ext, rfl⟩
      have hne : t₁ ≠ t₂ := fun hEq => hne' (hEq ▸ rfl)
      have ht₁_N : t₁ ∈ N.tets := (List.mem_filter.mp ht₁_ext).1
      have ht₂_N : t₂ ∈ N.tets := (List.mem_filter.mp ht₂_ext).1
      have hTr : ∀ t ∈ T_ext,
          zhTetHasOrientedFace t (ι_ext a') (ι_ext b') (ι_ext c') =
          zhTetHasOrientedFace (pbtcMapTet toExt t) a' b' c' := by
        intro t ht
        conv_lhs => rw [← hTetRound t ht]
        dsimp [zhTetHasOrientedFace, pbtcMapTet]
        rw [hCycleInj, hCycleInj, hCycleInj, hCycleInj]
      rw [← hTr t₁ ht₁_ext] at hF₁
      rw [← hTr t₂ ht₂_ext] at hF₂
      exact hNoClashN t₁ ht₁_N t₂ ht₂_N hne (ι_ext a') (ι_ext b') (ι_ext c') ⟨hF₁, hF₂⟩

    have hEval_ι : ∀ (u : Fin N_ext.n → ℝ) (j : Fin N_ext.n), π_ext u (ι_ext j) = u j := by
      intro u j
      dsimp [π_ext, pbtcPushLinear]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij
        have hne : ι_ext j ≠ ι_ext i := fun hEq => hij (hInj_ι hEq.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))

    have hEval_out : ∀ (u : Fin N_ext.n → ℝ) (k : Fin N.n), k ∉ V_ext → π_ext u k = 0 := by
      intro u k hk
      dsimp [π_ext, pbtcPushLinear]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ ι_ext i := fun hEq => hk (hEq ▸ hι_mem i)
      simp [Pi.single_eq_of_ne hne]

    have hInj_π : Function.Injective π_ext := by
      intro u₁ u₂ hEq
      funext j
      rw [← hEval_ι u₁ j, hEq, hEval_ι u₂ j]

    have hSum_π : ∀ u : Fin N_ext.n → ℝ, ∑ k : Fin N.n, π_ext u k = ∑ i : Fin N_ext.n, u i := by
      intro u
      dsimp [π_ext, pbtcPushLinear]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      simp

    have hSimpImg : ∀ s' : Finset (Fin N_ext.n),
        π_ext '' zhSimplexCarrier N_ext.n s' = zhSimplexCarrier N.n (s'.image ι_ext) := by
      intro s'
      ext w
      constructor
      · rintro ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro k
          dsimp [π_ext, pbtcPushLinear]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_nonneg fun i _ => mul_nonneg (hu0 i) ?_
          by_cases h : k = ι_ext i <;> simp [h]
        · rw [hSum_π, hu1]
        · intro k hk
          dsimp [π_ext, pbtcPushLinear]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ s'
          · have hne : k ≠ ι_ext i := fun hEq => hk (hEq ▸ Finset.mem_image_of_mem ι_ext hi)
            simp [Pi.single_eq_of_ne hne]
          · rw [hus i hi, zero_mul]
      · rintro ⟨hw0, hw1, hws⟩
        let u : Fin N_ext.n → ℝ := fun i => w (ι_ext i)
        have hπu : π_ext u = w := by
          funext k
          by_cases hk : k ∈ V_ext
          · conv_lhs => rw [← hι_to k hk]
            rw [hEval_ι u (toExt k)]
            dsimp [u]
            rw [hι_to k hk]
          · rw [hEval_out u k hk]
            have hk_not : k ∉ s'.image ι_ext := by
              intro hm
              rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
              exact hk (hι_mem i)
            exact (hws k hk_not).symm
        refine ⟨u, ⟨?_, ?_, ?_⟩, hπu⟩
        · intro i; exact hw0 (ι_ext i)
        · rw [← hSum_π u, hπu, hw1]
        · intro i hi
          have hnot : ι_ext i ∉ s'.image ι_ext := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, hEq⟩
            exact hi (hInj_ι hEq ▸ hj)
          exact hws (ι_ext i) hnot

    have hCarr_ext : π_ext '' N_ext.carrier =
        {w : Fin N.n → ℝ | ∃ t ∈ T_ext, w ∈ zhSimplexCarrier N.n (zhTetFinset t)} := by
      ext w
      constructor
      · rintro ⟨u, ⟨t', ht', hu_t'⟩, rfl⟩
        rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
        refine ⟨t, ht, ?_⟩
        rw [← hTetImg t ht, ← hSimpImg]
        exact Set.mem_image_of_mem _ hu_t'
      · rintro ⟨t, ht, hw_t⟩
        rw [← hTetImg t ht, ← hSimpImg] at hw_t
        rcases hw_t with ⟨u, hu_t', rfl⟩
        exact ⟨u, ⟨pbtcMapTet toExt t, List.mem_map_of_mem ht, hu_t'⟩, rfl⟩

    have hStar_ext : ∀ v' : Fin N_ext.n, π_ext '' N_ext.closedStar v' =
        {w : Fin N.n → ℝ | ∃ t ∈ T_ext,
          ι_ext v' ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)} := by
      intro v'
      ext w
      constructor
      · rintro ⟨u, ⟨t', ht', hv'_t', hu_t'⟩, rfl⟩
        rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
        refine ⟨t, ht, ?_, ?_⟩
        · rw [← hTetImg t ht]; exact Finset.mem_image_of_mem ι_ext hv'_t'
        · rw [← hTetImg t ht, ← hSimpImg]; exact Set.mem_image_of_mem _ hu_t'
      · rintro ⟨t, ht, hv_t, hw_t⟩
        rw [← hTetImg t ht] at hv_t
        rcases Finset.mem_image.mp hv_t with ⟨v'', hv''_t', hEq⟩
        have hv'_t' : v' ∈ zhTetFinset (pbtcMapTet toExt t) := hInj_ι hEq ▸ hv''_t'
        rw [← hTetImg t ht, ← hSimpImg] at hw_t
        rcases hw_t with ⟨u, hu_t', rfl⟩
        exact ⟨u, ⟨pbtcMapTet toExt t, List.mem_map_of_mem ht, hv'_t', hu_t'⟩, rfl⟩

    have hBdryFace_iff : ∀ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' ↔
        (f'.image ι_ext).card = 3 ∧
        (T_ext.filter (fun t => decide (f'.image ι_ext ⊆ zhTetFinset t))).length = 1 := by
      intro f'
      dsimp [ZHCombMan3.isBdryFace]
      rw [Finset.card_image_of_injective _ hInj_ι, hFilterLen f']

    have hLiftBdryFace : ∀ f : Finset (Fin N.n), f.card = 3 →
        (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 →
        ∃ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' ∧ f'.image ι_ext = f := by
      intro f hf_card hf_len
      have hne : (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
        intro hnil; rw [hnil] at hf_len; exact Nat.zero_ne_one hf_len
      obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_ne_nil _ hne
      rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_ext, hf_sub_dec⟩
      have hf_sub : f ⊆ zhTetFinset t₁ := of_decide_eq_true hf_sub_dec
      have hf_V : ∀ u ∈ f, u ∈ V_ext := fun u hu => (hMemV u).mpr ⟨t₁, ht₁_ext, hf_sub hu⟩
      let f' : Finset (Fin N_ext.n) := f.image toExt
      have hf'_img : f'.image ι_ext = f := by
        ext u
        simp only [f', Finset.mem_image]
        constructor
        · rintro ⟨v', ⟨x, hx, rfl⟩, rfl⟩
          rw [hι_to x (hf_V x hx)]; exact hx
        · intro hu
          exact ⟨toExt u, ⟨u, hu, rfl⟩, hι_to u (hf_V u hu)⟩
      refine ⟨f', ?_, hf'_img⟩
      rw [hBdryFace_iff, hf'_img]
      exact ⟨hf_card, hf_len⟩

    have hBdryCarr_ext : π_ext '' N_ext.bdryCarrier =
        {w : Fin N.n → ℝ | ∃ f : Finset (Fin N.n),
          f.card = 3 ∧
          (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∧
          w ∈ zhSimplexCarrier N.n f} := by
      ext w
      constructor
      · rintro ⟨u, ⟨f', hf'_bdry, hu_f'⟩, rfl⟩
        rcases (hBdryFace_iff f').mp hf'_bdry with ⟨hf_card, hf_len⟩
        refine ⟨f'.image ι_ext, hf_card, hf_len, ?_⟩
        rw [← hSimpImg f']
        exact Set.mem_image_of_mem _ hu_f'
      · rintro ⟨f, hf_card, hf_len, hw_f⟩
        obtain ⟨f', hf'_bdry, hf'_img⟩ := hLiftBdryFace f hf_card hf_len
        rw [← hf'_img, ← hSimpImg f'] at hw_f
        rcases hw_f with ⟨u, hu_f', rfl⟩
        exact ⟨u, ⟨f', hf'_bdry, hu_f'⟩, rfl⟩

    exact ⟨N_ext, ι_ext, hInj_ι, hInj_π, hImg_univ, hNext_ne, hNodup_ext, hCard4_ext,
      hVert_ext, hMult_ext, hNoClash_ext, hCarr_ext, hStar_ext, hBdryFace_iff,
      hLiftBdryFace, hBdryCarr_ext⟩

  have ax_s3 : ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ)),
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∃ w₀ ∈ N.carrier,
        w₀ ∉ ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
      let O_bic := ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)
      let K_bic := ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)
      let S_bdry := ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ))
      (∃ t₀ ∈ N.tets, pecsTetBary N.n t₀ ∉ K_bic) ∧
      K_bic = O_bic ∪ S_bdry ∧
      K_bic \ O_bic = S_bdry ∧
      Disjoint K_bic N.bdryCarrier ∧
      (∀ t ∈ N.tets,
        (pecsTetBary N.n t ∉ K_bic → zhSimplexCarrier N.n (zhTetFinset t) ⊆ N.carrier \ O_bic) ∧
        (pecsTetBary N.n t ∈ K_bic →
          zhSimplexCarrier N.n (zhTetFinset t) ⊆ K_bic ∧ pecsTetBary N.n t ∈ O_bic)) ∧
      {w : Fin N.n → ℝ | ∃ t ∈ N.tets,
        pecsTetBary N.n t ∉ K_bic ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)} = N.carrier \ O_bic ∧
      (∀ (j : Fin m) (s₀ : ℝ), (s₀ = -1 ∨ s₀ = 1) →
        ∀ p ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}),
        ∀ v : Fin N.n, 0 < p v →
          Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})) := by
    intro N B_in B_out m S_fam ι_fam bic_fam U_in U_out hSep hw₀_ex
    classical
    let O_bic : Set (Fin N.n → ℝ) :=
      ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)
    let K_bic : Set (Fin N.n → ℝ) :=
      ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)
    let S_bdry : Set (Fin N.n → ℝ) :=
      ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ))

    have ⟨_, _, _, _, _, _, _, _, _, hSurf10, hDisj_bic, _⟩ := hSep

    have hCont_bic : ∀ j : Fin m,
        ContinuousOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
      fun j => (hSurf10 j).2.2.2.2.1
    have hInj_bic : ∀ j : Fin m,
        Set.InjOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
      fun j => (hSurf10 j).2.2.2.2.2.1
    have hMaps_bic : ∀ j : Fin m,
        Set.MapsTo (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)
          (N.carrier \ N.bdryCarrier) :=
      fun j => (hSurf10 j).2.2.2.2.2.2.1
    have hObic1 : ∀ j : Fin m, ∃ O_bic1 : Set (Fin N.n → ℝ), IsOpen O_bic1 ∧
        O_bic1 ∩ N.carrier = bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      fun j => (hSurf10 j).2.2.2.2.2.2.2.2.1
    have hSlice : ∀ j : Fin m, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
        (∀ t ∈ N.tets,
          Disjoint {w ∈ zhSimplexCarrier N.n (zhTetFinset t) | ∀ v ∈ zhTetFinset t, 0 < w v}
            (bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}))) ∧
        (∀ v : Fin N.n, Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) →
          N.closedStar v ⊆ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
          ∃ slicePos : Fin N.n → R3,
            let sliceMap : (Fin N.n → ℝ) → R3 := fun w => ∑ i : Fin N.n, w i • slicePos i
            slicePos v = 0 ∧
            Set.InjOn sliceMap (N.closedStar v) ∧
            (∀ w ∈ N.closedStar v,
              (sliceMap w) 2 = 0 ↔ w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})) ∧
            (∀ w ∈ N.closedStar v,
              0 ≤ (sliceMap w) 2 ↔ w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc s₀ (s₀ + 1))) ∧
            (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N.closedStar v)) :=
      fun j => (hSurf10 j).2.2.2.2.2.2.2.2.2.2.2

    have hBicCoordEq : ∀ {j₁ j₂ : Fin m} {u₁ : Fin (S_fam j₁).n → ℝ} {u₂ : Fin (S_fam j₂).n → ℝ}
        {s₁ s₂ : ℝ},
        u₁ ∈ (S_fam j₁).carrier → s₁ ∈ Set.Icc (-2 : ℝ) 2 →
        u₂ ∈ (S_fam j₂).carrier → s₂ ∈ Set.Icc (-2 : ℝ) 2 →
        bic_fam j₁ (u₁, s₁) = bic_fam j₂ (u₂, s₂) → j₁ = j₂ ∧ s₁ = s₂ := by
      intro j₁ j₂ u₁ u₂ s₁ s₂ hu₁ hs₁ hu₂ hs₂ hEq
      have hj : j₁ = j₂ := by
        by_contra hne
        have hz₁ : bic_fam j₁ (u₁, s₁) ∈ bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
          ⟨(u₁, s₁), ⟨hu₁, hs₁⟩, rfl⟩
        have hz₂ : bic_fam j₁ (u₁, s₁) ∈ bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
          ⟨(u₂, s₂), ⟨hu₂, hs₂⟩, hEq.symm⟩
        exact Set.disjoint_left.mp (hDisj_bic j₁ j₂ hne) hz₁ hz₂
      subst hj
      have hp := hInj_bic j₁ ⟨hu₁, hs₁⟩ ⟨hu₂, hs₂⟩ hEq
      exact ⟨rfl, congrArg Prod.snd hp⟩

    have hK_union : K_bic = O_bic ∪ S_bdry := by
      ext z
      simp only [K_bic, O_bic, S_bdry, Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_prod,
        Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, ⟨u, s⟩, ⟨hu, hs_lo, hs_hi⟩, rfl⟩
        rcases lt_or_eq_of_le hs_lo with hgt | rfl
        · rcases lt_or_eq_of_le hs_hi with hlt | rfl
          · exact Or.inl ⟨j, (u, s), ⟨hu, hgt, hlt⟩, rfl⟩
          · exact Or.inr ⟨j, (u, 1), ⟨hu, Or.inr rfl⟩, rfl⟩
        · exact Or.inr ⟨j, (u, -1), ⟨hu, Or.inl rfl⟩, rfl⟩
      · rintro (⟨j, ⟨u, s⟩, ⟨hu, hs_lo, hs_hi⟩, rfl⟩ | ⟨j, ⟨u, s⟩, ⟨hu, rfl | rfl⟩, rfl⟩)
        · exact ⟨j, (u, s), ⟨hu, le_of_lt hs_lo, le_of_lt hs_hi⟩, rfl⟩
        · exact ⟨j, (u, -1), ⟨hu, by norm_num, by norm_num⟩, rfl⟩
        · exact ⟨j, (u, 1), ⟨hu, by norm_num, by norm_num⟩, rfl⟩

    have hDisj_OS : Disjoint O_bic S_bdry := by
      rw [Set.disjoint_left]
      intro z hzO hzS
      rcases Set.mem_iUnion.mp hzO with ⟨j₁, ⟨u₁, s₁⟩, ⟨hu₁, hs₁⟩, rfl⟩
      rcases Set.mem_iUnion.mp hzS with ⟨j₂, ⟨u₂, s₂⟩, ⟨hu₂, hs₂⟩, hEq⟩
      have hs₁_2 : s₁ ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      have hs₂_2 : s₂ ∈ Set.Icc (-2 : ℝ) 2 := by
        rcases hs₂ with rfl | h1
        · exact ⟨by norm_num, by norm_num⟩
        · rw [Set.mem_singleton_iff] at h1; subst h1; exact ⟨by norm_num, by norm_num⟩
      have ⟨_, hs_eq⟩ := hBicCoordEq hu₂ hs₂_2 hu₁ hs₁_2 hEq
      rcases hs₂ with rfl | h1
      · linarith [hs₁.1]
      · rw [Set.mem_singleton_iff] at h1; subst h1; linarith [hs₁.2]

    have hDiff_eq : K_bic \ O_bic = S_bdry := by
      ext z
      rw [hK_union]
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨hzO | hzS, hnotO⟩
        · exact False.elim (hnotO hzO)
        · exact hzS
      · intro hzS
        exact ⟨Or.inr hzS, fun hzO => Set.disjoint_left.mp hDisj_OS hzO hzS⟩

    have hK_sub : K_bic ⊆ N.carrier \ N.bdryCarrier := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨j, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      exact hMaps_bic j ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩

    have hDisj_KB : Disjoint K_bic N.bdryCarrier := by
      rw [Set.disjoint_left]
      intro z hzK hzB
      exact (hK_sub hzK).2 hzB

    have hCompSimp : ∀ (k : ℕ) (s : Finset (Fin k)), IsCompact (zhSimplexCarrier k s) := by
      intro k s
      have hClosed : IsClosed (zhSimplexCarrier k s) := by
        have h1 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, 0 ≤ w i} := by
          have hEq : {w : Fin k → ℝ | ∀ i : Fin k, 0 ≤ w i} =
              ⋂ i : Fin k, {w : Fin k → ℝ | 0 ≤ w i} := by ext w; simp
          rw [hEq]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {w : Fin k → ℝ | ∑ i : Fin k, w i = 1} :=
          isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
        have h3 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, i ∉ s → w i = 0} := by
          have hEq : {w : Fin k → ℝ | ∀ i : Fin k, i ∉ s → w i = 0} =
              ⋂ i : Fin k, {w : Fin k → ℝ | i ∉ s → w i = 0} := by ext w; simp
          rw [hEq]
          refine isClosed_iInter fun i => ?_
          by_cases hi : i ∈ s
          · have hEq' : {w : Fin k → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
            rw [hEq']; exact isClosed_univ
          · have hEq' : {w : Fin k → ℝ | i ∉ s → w i = 0} = {w : Fin k → ℝ | w i = 0} := by
              ext w; simp [hi]
            rw [hEq']; exact isClosed_eq (continuous_apply i) continuous_const
        exact h1.inter (h2.inter h3)
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
      rintro w ⟨hw0, hw1, _⟩ i _
      exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

    have hCompSurf : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
      intro S
      have hEq : S.carrier = ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
        ext w; simp [PBTCCombSurf2.carrier]
      rw [hEq]
      exact S.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hCompSimp S.n (pbtcTriFinset f)

    have hCompK : IsCompact K_bic := by
      refine isCompact_iUnion fun j => ?_
      have hSub : (S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1 ⊆
          (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
        fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      exact ((hCompSurf (S_fam j)).prod isCompact_Icc).image_of_continuousOn
        ((hCont_bic j).mono hSub)

    let U_2 : Set (Fin N.n → ℝ) := K_bicᶜ
    have hOpen_U2 : IsOpen U_2 := isOpen_compl_iff.mpr hCompK.isClosed

    choose O_fn hOpen_O hInter_O using hObic1
    let U_1 : Set (Fin N.n → ℝ) := ⋃ j : Fin m, O_fn j
    have hOpen_U1 : IsOpen U_1 := isOpen_iUnion hOpen_O
    have hInter_U1 : U_1 ∩ N.carrier = O_bic := by
      dsimp [U_1, O_bic]
      rw [Set.iUnion_inter]
      exact Set.iUnion_congr hInter_O

    have hSingleSimp : ∀ {s : Finset (Fin N.n)} {v : Fin N.n},
        v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N.n s := by
      intro s v hv
      refine ⟨?_, ?_, ?_⟩
      · intro i; by_cases h : i = v <;> simp [h]
      · simp
      · intro i hi
        have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
        simp [Pi.single_eq_of_ne hne]

    have hSimpConv : ∀ s : Finset (Fin N.n), Convex ℝ (zhSimplexCarrier N.n s) := by
      intro s x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hx.2.1, hy.2.1]; linarith
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hx.2.2 i hi, hy.2.2 i hi]; ring

    have hBaryRelint : ∀ t : Fin N.n × Fin N.n × Fin N.n × Fin N.n,
        pecsTetBary N.n t ∈ {w ∈ zhSimplexCarrier N.n (zhTetFinset t) |
          ∀ v ∈ zhTetFinset t, 0 < w v} := by
      intro t
      have hPi0 : ∀ u i : Fin N.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i := by
        intro u i; by_cases h : i = u <;> simp [h]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        dsimp [pecsTetBary, zhTetBaryComb]
        nlinarith [hPi0 t.1 i, hPi0 t.2.1 i, hPi0 t.2.2.1 i, hPi0 t.2.2.2 i]
      · dsimp [pecsTetBary, zhTetBaryComb]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hS : ∀ u : Fin N.n, ∑ i : Fin N.n, (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i = 1 :=
          fun _ => by simp
        rw [hS, hS, hS, hS]; norm_num
      · intro i hi
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨h1, h2, h3, h4⟩
        dsimp [pecsTetBary, zhTetBaryComb]
        simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
          Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
      · intro v hv
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        dsimp [pecsTetBary, zhTetBaryComb]
        have h01 := hPi0 t.1 v
        have h02 := hPi0 t.2.1 v
        have h03 := hPi0 t.2.2.1 v
        have h04 := hPi0 t.2.2.2 v
        rcases hv with hEq | hEq | hEq | hEq <;> {
          rw [← hEq]
          have hsame : (Pi.single v (1 : ℝ) : Fin N.n → ℝ) v = 1 := Pi.single_eq_same v 1
          linarith
        }

    have hDich : ∀ t ∈ N.tets,
        (pecsTetBary N.n t ∉ K_bic → zhSimplexCarrier N.n (zhTetFinset t) ⊆ N.carrier \ O_bic) ∧
        (pecsTetBary N.n t ∈ K_bic →
          zhSimplexCarrier N.n (zhTetFinset t) ⊆ K_bic ∧ pecsTetBary N.n t ∈ O_bic) := by
      intro t ht
      let Δ_t := zhSimplexCarrier N.n (zhTetFinset t)
      let relint_t := {w ∈ Δ_t | ∀ v ∈ zhTetFinset t, 0 < w v}
      have hΔ_sub : Δ_t ⊆ N.carrier := fun w hw => ⟨t, ht, hw⟩
      have hb_rel : pecsTetBary N.n t ∈ relint_t := hBaryRelint t
      have hConv_rel : Convex ℝ relint_t := by
        intro x hx y hy a b ha hb hab
        refine ⟨hSimpConv (zhTetFinset t) hx.1 hy.1 ha hb hab, fun v hv => ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hxv := hx.2 v hv
        have hyv := hy.2 v hv
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · have hax : 0 < a * x v := mul_pos ha_pos hxv
          have hby : 0 ≤ b * y v := mul_nonneg hb (le_of_lt hyv)
          linarith
      have hDisj_rel_S : Disjoint relint_t S_bdry := by
        rw [Set.disjoint_left]
        intro w hw hzS
        rcases Set.mem_iUnion.mp hzS with ⟨j, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        rcases hs with rfl | h1
        · exact Set.disjoint_left.mp
            ((hSlice j (-1) (by simp)).1 t ht) hw ⟨(u, -1), ⟨hu, rfl⟩, rfl⟩
        · rw [Set.mem_singleton_iff] at h1; subst h1
          exact Set.disjoint_left.mp
            ((hSlice j 1 (by simp)).1 t ht) hw ⟨(u, 1), ⟨hu, rfl⟩, rfl⟩
      have hCov_rel : relint_t ⊆ U_1 ∪ U_2 := by
        intro w hw
        by_cases hwK : w ∈ K_bic
        · left
          have hw_notS : w ∉ S_bdry := Set.disjoint_left.mp hDisj_rel_S hw
          rw [← hDiff_eq] at hw_notS
          have hwO : w ∈ O_bic := by by_contra hnO; exact hw_notS ⟨hwK, hnO⟩
          rw [← hInter_U1] at hwO
          exact hwO.1
        · exact Or.inr hwK
      have hInterEmpty_rel : relint_t ∩ (U_1 ∩ U_2) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw hwU1 hwU2
        have hwO : w ∈ O_bic := by rw [← hInter_U1]; exact ⟨hwU1, hΔ_sub hw.1⟩
        have hwK : w ∈ K_bic := by rw [hK_union]; exact Or.inl hwO
        exact hwU2 hwK
      have hOr_rel : relint_t ⊆ U_1 ∨ relint_t ⊆ U_2 :=
        (isPreconnected_iff_subset_of_disjoint.mp hConv_rel.isPreconnected)
          U_1 U_2 hOpen_U1 hOpen_U2 hCov_rel hInterEmpty_rel
      have hSeg_rel : ∀ w ∈ Δ_t, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          (1 - θ) • w + θ • pecsTetBary N.n t ∈ relint_t := by
        intro w hw θ hθ
        refine ⟨hSimpConv (zhTetFinset t) hw hb_rel.1
          (by linarith [hθ.2]) (le_of_lt hθ.1) (by ring), fun v hv => ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ (1 - θ) * w v := mul_nonneg (by linarith [hθ.2]) (hw.1 v)
        have h2 : 0 < θ * pecsTetBary N.n t v := mul_pos hθ.1 (hb_rel.2 v hv)
        linarith
      have hSeg_cont : ∀ w : Fin N.n → ℝ,
          Continuous (fun θ : ℝ => (1 - θ) • w + θ • pecsTetBary N.n t) := fun w =>
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      constructor
      · intro hb_notK
        have hRel_U2 : relint_t ⊆ U_2 := by
          rcases hOr_rel with hU1 | hU2
          · exfalso
            have hb_O : pecsTetBary N.n t ∈ O_bic := by
              rw [← hInter_U1]; exact ⟨hU1 hb_rel, hΔ_sub hb_rel.1⟩
            exact hb_notK (hK_union ▸ Or.inl hb_O)
          · exact hU2
        intro w hw
        refine ⟨hΔ_sub hw, fun hwO => ?_⟩
        have hwU1 : w ∈ U_1 := by rw [← hInter_U1] at hwO; exact hwO.1
        have hOpenPre : IsOpen ((fun θ : ℝ => (1 - θ) • w + θ • pecsTetBary N.n t) ⁻¹' U_1) :=
          hOpen_U1.preimage (hSeg_cont w)
        have h0Mem : (0 : ℝ) ∈ (fun θ : ℝ => (1 - θ) • w + θ • pecsTetBary N.n t) ⁻¹' U_1 := by
          simpa using hwU1
        rcases Metric.isOpen_iff.mp hOpenPre 0 h0Mem with ⟨δ, hδ, hBall⟩
        let θ : ℝ := min (1 / 2) (δ / 2)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
        have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hz_rel : (1 - θ) • w + θ • pecsTetBary N.n t ∈ relint_t :=
          hSeg_rel w hw θ ⟨hθ_pos, hθ_lt1⟩
        have hz_U1 : (1 - θ) • w + θ • pecsTetBary N.n t ∈ U_1 := hBall hθ_ball
        have hz_U2 : (1 - θ) • w + θ • pecsTetBary N.n t ∈ U_2 := hRel_U2 hz_rel
        have hz_O : (1 - θ) • w + θ • pecsTetBary N.n t ∈ O_bic := by
          rw [← hInter_U1]; exact ⟨hz_U1, hΔ_sub hz_rel.1⟩
        exact hz_U2 (hK_union ▸ Or.inl hz_O)
      · intro hb_K
        have hRel_U1 : relint_t ⊆ U_1 := by
          rcases hOr_rel with hU1 | hU2
          · exact hU1
          · exact False.elim (hU2 hb_rel hb_K)
        have hb_O : pecsTetBary N.n t ∈ O_bic := by
          rw [← hInter_U1]; exact ⟨hRel_U1 hb_rel, hΔ_sub hb_rel.1⟩
        refine ⟨fun w hw => ?_, hb_O⟩
        by_contra hw_notK
        have hwU2 : w ∈ U_2 := hw_notK
        have hOpenPre : IsOpen ((fun θ : ℝ => (1 - θ) • w + θ • pecsTetBary N.n t) ⁻¹' U_2) :=
          hOpen_U2.preimage (hSeg_cont w)
        have h0Mem : (0 : ℝ) ∈ (fun θ : ℝ => (1 - θ) • w + θ • pecsTetBary N.n t) ⁻¹' U_2 := by
          simpa using hwU2
        rcases Metric.isOpen_iff.mp hOpenPre 0 h0Mem with ⟨δ, hδ, hBall⟩
        let θ : ℝ := min (1 / 2) (δ / 2)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
        have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hz_rel : (1 - θ) • w + θ • pecsTetBary N.n t ∈ relint_t :=
          hSeg_rel w hw θ ⟨hθ_pos, hθ_lt1⟩
        have hz_U2 : (1 - θ) • w + θ • pecsTetBary N.n t ∈ U_2 := hBall hθ_ball
        have hz_O : (1 - θ) • w + θ • pecsTetBary N.n t ∈ O_bic := by
          rw [← hInter_U1]; exact ⟨hRel_U1 hz_rel, hΔ_sub hz_rel.1⟩
        exact hz_U2 (hK_union ▸ Or.inl hz_O)

    have ht₀_ex : ∃ t₀ ∈ N.tets, pecsTetBary N.n t₀ ∉ K_bic := by
      rcases hw₀_ex with ⟨w₀, ⟨t₀, ht₀, hw₀_t₀⟩, hw₀_not2⟩
      refine ⟨t₀, ht₀, fun hb_K => ?_⟩
      have hw₀_K : w₀ ∈ K_bic := ((hDich t₀ ht₀).2 hb_K).1 hw₀_t₀
      rcases Set.mem_iUnion.mp hw₀_K with ⟨j, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      exact hw₀_not2 (Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩⟩)

    let C_ext : Set (Fin N.n → ℝ) :=
      {w : Fin N.n → ℝ | ∃ t ∈ N.tets,
        pecsTetBary N.n t ∉ K_bic ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}
    let C_in : Set (Fin N.n → ℝ) :=
      {w : Fin N.n → ℝ | ∃ t ∈ N.tets,
        pecsTetBary N.n t ∈ K_bic ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}

    have hClosed_Cext : IsClosed C_ext := by
      let F_ext := N.tets.toFinset.filter (fun t => pecsTetBary N.n t ∉ K_bic)
      have hEq : C_ext = ⋃ t ∈ F_ext, zhSimplexCarrier N.n (zhTetFinset t) := by
        ext w
        simp only [C_ext, F_ext, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          List.mem_toFinset, exists_prop, and_assoc]
      rw [hEq]
      exact (F_ext.finite_toSet.isCompact_biUnion fun t _ =>
        hCompSimp N.n (zhTetFinset t)).isClosed

    have hClosed_Cin : IsClosed C_in := by
      let F_in := N.tets.toFinset.filter (fun t => pecsTetBary N.n t ∈ K_bic)
      have hEq : C_in = ⋃ t ∈ F_in, zhSimplexCarrier N.n (zhTetFinset t) := by
        ext w
        simp only [C_in, F_in, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
          List.mem_toFinset, exists_prop, and_assoc]
      rw [hEq]
      exact (F_in.finite_toSet.isCompact_biUnion fun t _ =>
        hCompSimp N.n (zhTetFinset t)).isClosed

    have hNotK_sub_Cext : N.carrier \ K_bic ⊆ C_ext := by
      rintro z ⟨⟨t, ht, hz_t⟩, hz_notK⟩
      refine ⟨t, ht, fun hb_K => ?_, hz_t⟩
      exact hz_notK (((hDich t ht).2 hb_K).1 hz_t)

    have hObic_sub_Cin : O_bic ⊆ C_in := by
      intro z hzO
      have hz_carr : z ∈ N.carrier := (hK_sub (hK_union ▸ Or.inl hzO)).1
      rcases hz_carr with ⟨t, ht, hz_t⟩
      refine ⟨t, ht, ?_, hz_t⟩
      by_contra hb_notK
      exact (((hDich t ht).1 hb_notK) hz_t).2 hzO

    have hSlice_in_both : ∀ (j : Fin m) (s₀ : ℝ), (s₀ = -1 ∨ s₀ = 1) →
        ∀ p ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}), p ∈ C_ext ∧ p ∈ C_in := by
      rintro j s₀ hs₀ _ ⟨⟨u, s⟩, ⟨hu, hs_eq⟩, rfl⟩
      dsimp only at hu hs_eq
      rw [Set.mem_singleton_iff] at hs_eq; subst s
      constructor
      · let γ : ℝ → (Fin N.n → ℝ) := fun δ => bic_fam j (u, s₀ + δ * s₀)
        have hMaps_dom : Set.MapsTo (fun δ : ℝ => (u, s₀ + δ * s₀)) (Set.Icc (0 : ℝ) 1)
            ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
          rintro δ ⟨hδ0, hδ1⟩
          refine ⟨hu, ?_, ?_⟩
          · rcases hs₀ with rfl | rfl <;> linarith
          · rcases hs₀ with rfl | rfl <;> linarith
        have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
          (hCont_bic j).comp
            (continuous_const.prodMk
              (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
            hMaps_dom
        have hMem_pos : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, γ δ ∈ C_ext := by
          rintro δ ⟨hδ0, hδ1⟩
          have hq : (u, s₀ + δ * s₀) ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
            hMaps_dom ⟨le_of_lt hδ0, hδ1⟩
          have hcarr : γ δ ∈ N.carrier := (hMaps_bic j hq).1
          have hnotK : γ δ ∉ K_bic := by
            intro hmK
            rcases Set.mem_iUnion.mp hmK with ⟨j', ⟨u', s'⟩, ⟨hu', hs'⟩, hEq⟩
            have hs'_2 : s' ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
            have ⟨_, hs_eq⟩ := hBicCoordEq hu' hs'_2 hu hq.2 hEq
            rcases hs₀ with rfl | rfl <;> linarith [hs'.1, hs'.2]
          exact hNotK_sub_Cext ⟨hcarr, hnotK⟩
        by_contra hp_not
        have hp_compl : γ 0 ∈ C_extᶜ := by simpa [γ] using hp_not
        rcases Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_Cext) (γ 0) hp_compl with
          ⟨ε, hε, hBall⟩
        rcases (Metric.continuousOn_iff.mp hCont_γ) 0 ⟨by norm_num, by norm_num⟩ ε hε with
          ⟨r, hr, hClose⟩
        let δ : ℝ := min (1 / 2) (r / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        have hδ_dist : dist δ 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hγ_ball : γ δ ∈ Metric.ball (γ 0) ε := hClose δ ⟨le_of_lt hδ_pos, hδ_le1⟩ hδ_dist
        exact hBall hγ_ball (hMem_pos δ ⟨hδ_pos, hδ_le1⟩)
      · let γ : ℝ → (Fin N.n → ℝ) := fun δ => bic_fam j (u, (1 - δ) * s₀)
        have hMaps_dom : Set.MapsTo (fun δ : ℝ => (u, (1 - δ) * s₀)) (Set.Icc (0 : ℝ) 1)
            ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
          rintro δ ⟨hδ0, hδ1⟩
          refine ⟨hu, ?_, ?_⟩
          · rcases hs₀ with rfl | rfl <;> linarith
          · rcases hs₀ with rfl | rfl <;> linarith
        have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
          (hCont_bic j).comp
            (continuous_const.prodMk
              ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
            hMaps_dom
        have hMem_pos : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, γ δ ∈ C_in := by
          rintro δ ⟨hδ0, hδ1⟩
          have hs_ioo : (1 - δ) * s₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
            rcases hs₀ with rfl | rfl <;> constructor <;> linarith
          exact hObic_sub_Cin (Set.mem_iUnion.mpr ⟨j, ⟨(u, (1 - δ) * s₀), ⟨hu, hs_ioo⟩, rfl⟩⟩)
        by_contra hp_not
        have hp_compl : γ 0 ∈ C_inᶜ := by simpa [γ] using hp_not
        rcases Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_Cin) (γ 0) hp_compl with
          ⟨ε, hε, hBall⟩
        rcases (Metric.continuousOn_iff.mp hCont_γ) 0 ⟨by norm_num, by norm_num⟩ ε hε with
          ⟨r, hr, hClose⟩
        let δ : ℝ := min (1 / 2) (r / 2)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hδ_dist : dist δ 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hγ_ball : γ δ ∈ Metric.ball (γ 0) ε :=
          hClose δ ⟨le_of_lt hδ_pos, le_of_lt hδ_lt1⟩ hδ_dist
        exact hBall hγ_ball (hMem_pos δ ⟨hδ_pos, hδ_lt1⟩)

    have hCarr_union : C_ext = N.carrier \ O_bic := by
      ext z
      constructor
      · rintro ⟨t, ht, hb_notK, hz_t⟩
        exact (hDich t ht).1 hb_notK hz_t
      · rintro ⟨hz_carr, hz_notO⟩
        by_cases hz_K : z ∈ K_bic
        · have hz_S : z ∈ S_bdry := by rw [← hDiff_eq]; exact ⟨hz_K, hz_notO⟩
          rcases Set.mem_iUnion.mp hz_S with ⟨j, ⟨u, s₀⟩, ⟨hu, hs₀⟩, rfl⟩
          have hs₀' : s₀ = -1 ∨ s₀ = 1 := by simpa using hs₀
          exact (hSlice_in_both j s₀ hs₀' _ ⟨(u, s₀), ⟨hu, rfl⟩, rfl⟩).1
        · exact hNotK_sub_Cext ⟨hz_carr, hz_K⟩

    have hSupp : ∀ (j : Fin m) (s₀ : ℝ), (s₀ = -1 ∨ s₀ = 1) →
        ∀ p ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}),
        ∀ v : Fin N.n, 0 < p v →
          Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) := by
      intro j s₀ hs₀ p hp v hpv
      have ⟨hp_ext, hp_in⟩ := hSlice_in_both j s₀ hs₀ p hp
      rcases hp with ⟨⟨u, s_tmp⟩, ⟨hu, hs_eq⟩, rfl⟩
      dsimp only at hu hs_eq
      rw [Set.mem_singleton_iff] at hs_eq; subst s_tmp
      rcases hp_ext with ⟨t_ext, ht_ext, hb_ext, hp_text⟩
      rcases hp_in with ⟨t_in, ht_in, hb_in, hp_tin⟩
      have hv_text : v ∈ zhTetFinset t_ext := by
        by_contra hnot
        linarith [hp_text.2.2 v hnot]
      have hv_tin : v ∈ zhTetFinset t_in := by
        by_contra hnot
        linarith [hp_tin.2.2 v hnot]
      have hev_notO : Pi.single v (1 : ℝ) ∉ O_bic :=
        (((hDich t_ext ht_ext).1 hb_ext) (hSingleSimp hv_text)).2
      have hev_K : Pi.single v (1 : ℝ) ∈ K_bic :=
        ((hDich t_in ht_in).2 hb_in).1 (hSingleSimp hv_tin)
      have hev_S : Pi.single v (1 : ℝ) ∈ S_bdry := by
        rw [← hDiff_eq]; exact ⟨hev_K, hev_notO⟩
      rcases Set.mem_iUnion.mp hev_S with ⟨j', ⟨u', s₀'⟩, ⟨hu', hs₀'_mem⟩, hev_eq⟩
      dsimp only at hu' hs₀'_mem
      have hs₀' : s₀' = -1 ∨ s₀' = 1 := by simpa using hs₀'_mem
      have hs₀'_3 : s₀' ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
        rcases hs₀' with rfl | rfl <;> simp
      have hev_slice' : Pi.single v (1 : ℝ) ∈ bic_fam j' '' ((S_fam j').carrier ×ˢ {s₀'}) :=
        ⟨(u', s₀'), ⟨hu', rfl⟩, hev_eq⟩
      have hSub_star := ((hSlice j' s₀' hs₀'_3).2 v hev_slice').1
      have hp_star : bic_fam j (u, s₀) ∈ N.closedStar v := ⟨t_ext, ht_ext, hv_text, hp_text⟩
      rcases hSub_star hp_star with ⟨⟨u'', s''⟩, ⟨hu'', hs''⟩, hEq_p⟩
      dsimp only at hu'' hs''
      have hs₀_2 : s₀ ∈ Set.Icc (-2 : ℝ) 2 := by
        rcases hs₀ with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
      have hs''_2 : s'' ∈ Set.Icc (-2 : ℝ) 2 := by
        rcases hs₀' with rfl | rfl <;> exact ⟨by linarith [hs''.1], by linarith [hs''.2]⟩
      have ⟨hj_eq, hs_eq'⟩ := hBicCoordEq hu'' hs''_2 hu hs₀_2 hEq_p
      subst hj_eq
      have hs₀'_eq : s₀' = s₀ := by
        rcases hs₀ with h1 | h1 <;> rcases hs₀' with h2 | h2 <;>
          linarith [hs''.1, hs''.2, hs_eq', h1, h2]
      subst s₀'
      exact hev_slice'

    exact ⟨ht₀_ex, hK_union, hDiff_eq, hDisj_KB, hDich, hCarr_union, hSupp⟩

  have ax_s4 : ∀ (N : ZHCombMan3)
      (keepB : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Bool)
      (v : Fin N.n)
      (L_v : (Fin N.n → ℝ) →ₗ[ℝ] R3)
      (ε : ℝ),
      (N.tets.map zhTetFinset).Nodup →
      (∀ t ∈ N.tets, (zhTetFinset t).card = 4) →
      0 < ε →
      L_v (Pi.single v 1) = 0 →
      Set.InjOn L_v (N.closedStar v) →
      Metric.ball (0 : R3) ε ⊆ L_v '' N.closedStar v →
      (∀ t ∈ N.tets, v ∈ zhTetFinset t →
        (keepB t = true →
          (∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t), 0 ≤ (L_v w) 2) ∧
          0 < (L_v (pecsTetBary N.n t)) 2) ∧
        (keepB t = false →
          ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t), (L_v w) 2 ≤ 0)) →
      let S_ext := {w : Fin N.n → ℝ | ∃ t ∈ N.tets.filter keepB,
        v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}
      S_ext = {w ∈ N.closedStar v | 0 ≤ (L_v w) 2} ∧
      {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ L_v '' S_ext ∧
      (∀ p ∈ N.closedStar v, (L_v p) 2 = 0 →
        ∃ f : Finset (Fin N.n),
          f.card = 3 ∧
          v ∈ f ∧
          p ∈ zhSimplexCarrier N.n f ∧
          ((N.tets.filter keepB).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) := by
    intro N keepB v L_v ε hNodupN hCard4N hε hLv0 hInj_Lv hBall_Lv hSign_Lv
    classical
    let T_ext := N.tets.filter keepB
    let S_ext : Set (Fin N.n → ℝ) := {w : Fin N.n → ℝ | ∃ t ∈ T_ext,
      v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}
    let P : Fin N.n → R3 := fun u => L_v (Pi.single u 1)
    have hPv : P v = 0 := hLv0
    have hCont_Lv : Continuous L_v := LinearMap.continuous_of_finiteDimensional L_v

    have hSext_sub_star : S_ext ⊆ N.closedStar v := by
      rintro w ⟨t, ht, hv, hw⟩
      exact ⟨t, (List.mem_filter.mp ht).1, hv, hw⟩

    have hCompSimp : ∀ s : Finset (Fin N.n), IsCompact (zhSimplexCarrier N.n s) := by
      intro s
      have hClosed : IsClosed (zhSimplexCarrier N.n s) := by
        have h1 : IsClosed {w : Fin N.n → ℝ | ∀ i : Fin N.n, 0 ≤ w i} := by
          have hEq : {w : Fin N.n → ℝ | ∀ i : Fin N.n, 0 ≤ w i} =
              ⋂ i : Fin N.n, {w : Fin N.n → ℝ | 0 ≤ w i} := by ext w; simp
          rw [hEq]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {w : Fin N.n → ℝ | ∑ i : Fin N.n, w i = 1} :=
          isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
        have h3 : IsClosed {w : Fin N.n → ℝ | ∀ i : Fin N.n, i ∉ s → w i = 0} := by
          have hEq : {w : Fin N.n → ℝ | ∀ i : Fin N.n, i ∉ s → w i = 0} =
              ⋂ i : Fin N.n, {w : Fin N.n → ℝ | i ∉ s → w i = 0} := by ext w; simp
          rw [hEq]
          refine isClosed_iInter fun i => ?_
          by_cases hi : i ∈ s
          · have hEq' : {w : Fin N.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
            rw [hEq']; exact isClosed_univ
          · have hEq' : {w : Fin N.n → ℝ | i ∉ s → w i = 0} = {w : Fin N.n → ℝ | w i = 0} := by
              ext w; simp [hi]
            rw [hEq']; exact isClosed_eq (continuous_apply i) continuous_const
        exact h1.inter (h2.inter h3)
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin N.n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
      rintro w ⟨hw0, hw1, _⟩ i _
      exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

    have hSingleSimp : ∀ {s : Finset (Fin N.n)} {u : Fin N.n},
        u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier N.n s := by
      intro s u hu
      refine ⟨?_, ?_, ?_⟩
      · intro i; by_cases h : i = u <;> simp [h]
      · simp
      · intro i hi
        have hne : i ≠ u := fun hEq => hi (hEq ▸ hu)
        simp [Pi.single_eq_of_ne hne]

    have hSimpConv : ∀ s : Finset (Fin N.n), Convex ℝ (zhSimplexCarrier N.n s) := by
      intro s x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hx.2.1, hy.2.1]; linarith
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hx.2.2 i hi, hy.2.2 i hi]; ring

    have hExtR3 : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
      intro x y h0 h1 h2
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2

    have hR3SumApply : ∀ (s : Finset (Fin N.n)) (g : Fin N.n → R3) (k : Fin 3),
        (∑ u ∈ s, g u) k = ∑ u ∈ s, (g u) k := by
      intro s g k
      induction s using Finset.induction_on with
      | empty => simp [PiLp.zero_apply]
      | @insert a s' ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

    have hLv_sum : ∀ {s : Finset (Fin N.n)} {w : Fin N.n → ℝ},
        (∀ i ∉ s, w i = 0) → L_v w = ∑ u ∈ s, w u • P u := by
      intro s w hw_out
      have hw_eq : w = ∑ u : Fin N.n, w u • Pi.single u (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      have hMap : (∑ u : Fin N.n, L_v (w u • Pi.single u 1)) = ∑ u : Fin N.n, w u • P u :=
        Finset.sum_congr rfl fun u _ => L_v.map_smul (w u) (Pi.single u 1)
      rw [hMap]
      exact (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => by
        rw [hw_out u hu, zero_smul])).symm

    have hLv_bary : ∀ t : Fin N.n × Fin N.n × Fin N.n × Fin N.n,
        L_v (pecsTetBary N.n t) =
        (1 / 4 : ℝ) • (P t.1 + P t.2.1 + P t.2.2.1 + P t.2.2.2) := by
      intro t
      dsimp [pecsTetBary, zhTetBaryComb, P]
      simp only [map_add, map_smul]
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hClosed_imgSext : IsClosed (L_v '' S_ext) := by
      let F_v := (T_ext.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
      have hEq : S_ext = ⋃ t ∈ F_v, zhSimplexCarrier N.n (zhTetFinset t) := by
        ext w
        simp only [S_ext, F_v, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq, exists_prop, and_assoc]
      have hCompS : IsCompact S_ext := by
        rw [hEq]
        exact F_v.finite_toSet.isCompact_biUnion fun t _ => hCompSimp (zhTetFinset t)
      exact (hCompS.image hCont_Lv).isClosed

    have hHalfBall : {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ L_v '' S_ext := by
      have hStrict : ∀ x : R3, ‖x‖ < ε → 0 < x 2 → x ∈ L_v '' S_ext := by
        intro x hx_norm hx2_pos
        have hx_ball : x ∈ Metric.ball (0 : R3) ε := by
          rw [Metric.mem_ball, dist_zero_right]; exact hx_norm
        rcases hBall_Lv hx_ball with ⟨w, ⟨t, ht, hv, hw⟩, hLw⟩
        cases hb : keepB t with
        | false =>
            have hle : (L_v w) 2 ≤ 0 := (hSign_Lv t ht hv).2 hb w hw
            rw [hLw] at hle
            linarith
        | true =>
            exact ⟨w, ⟨t, List.mem_filter.mpr ⟨ht, hb⟩, hv, hw⟩, hLw⟩
      rintro x ⟨hx_norm, hx2_nonneg⟩
      rcases lt_or_eq_of_le hx2_nonneg with hx2_pos | hx2_zero
      · exact hStrict x hx_norm hx2_pos
      · by_contra hx_not
        have hx_compl : x ∈ (L_v '' S_ext)ᶜ := hx_not
        rcases Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_imgSext) x hx_compl with
          ⟨r, hr, hBall_r⟩
        let e₃ : R3 := BraidClosure.mkR3 0 0 1
        have he₃_norm : ‖e₃‖ = 1 := by
          have hsq : ‖e₃‖ ^ 2 = ∑ i : Fin 3, ‖e₃.ofLp i‖ ^ 2 :=
            PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₃
          rw [Fin.sum_univ_three] at hsq
          have h0 : ‖e₃.ofLp 0‖ ^ 2 = 0 := by simp [e₃, BraidClosure.mkR3]
          have h1 : ‖e₃.ofLp 1‖ ^ 2 = 0 := by simp [e₃, BraidClosure.mkR3]
          have h2 : ‖e₃.ofLp 2‖ ^ 2 = 1 := by simp [e₃, BraidClosure.mkR3]
          have hnn : 0 ≤ ‖e₃‖ := norm_nonneg e₃
          nlinarith
        let δ : ℝ := min (r / 2) ((ε - ‖x‖) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ_lt_rem : δ < ε - ‖x‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let y : R3 := x + δ • e₃
        have hy_dist : dist y x < r := by
          rw [dist_eq_norm, show y - x = δ • e₃ by dsimp [y]; abel, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ_pos), he₃_norm, mul_one]
          exact hδ_lt_r
        have hy_norm : ‖y‖ < ε := by
          have htri : ‖y‖ ≤ ‖x‖ + ‖δ • e₃‖ := norm_add_le x (δ • e₃)
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), he₃_norm, mul_one] at htri
          linarith
        have hy2 : 0 < y 2 := by
          have hy2_eq : y 2 = x 2 + δ * e₃ 2 := by
            simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have he₃_2 : e₃ 2 = 1 := by simp [e₃, BraidClosure.mkR3]
          rw [hy2_eq, ← hx2_zero, he₃_2]
          linarith
        exact hBall_r hy_dist (hStrict y hy_norm hy2)

    have hSext_eq : S_ext = {w ∈ N.closedStar v | 0 ≤ (L_v w) 2} := by
      ext w
      constructor
      · rintro ⟨t, ht, hv, hw⟩
        rcases List.mem_filter.mp ht with ⟨htN, hkeep⟩
        exact ⟨⟨t, htN, hv, hw⟩, ((hSign_Lv t htN hv).1 hkeep).1 w hw⟩
      · rintro ⟨⟨t₀, ht₀, hv₀, hw₀⟩, hw2_nonneg⟩
        let θ : ℝ := min (1 / 2) (ε / (2 * (‖L_v w‖ + 1)))
        have hDen_pos : 0 < 2 * (‖L_v w‖ + 1) := by linarith [norm_nonneg (L_v w)]
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε hDen_pos)
        have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
        let w_θ : Fin N.n → ℝ := (1 - θ) • Pi.single v (1 : ℝ) + θ • w
        have hwθ_star : w_θ ∈ N.closedStar v :=
          ⟨t₀, ht₀, hv₀, hSimpConv (zhTetFinset t₀) (hSingleSimp hv₀) hw₀
            (by linarith) (le_of_lt hθ_pos) (by ring)⟩
        have hLwθ : L_v w_θ = θ • L_v w := by
          dsimp [w_θ]; rw [map_add, map_smul, map_smul, hLv0, smul_zero, zero_add]
        have hLwθ_norm : ‖L_v w_θ‖ < ε := by
          rw [hLwθ, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
          have hle_div : θ ≤ ε / (2 * (‖L_v w‖ + 1)) := min_le_right _ _
          have hmul : θ * (2 * (‖L_v w‖ + 1)) ≤ ε := (le_div_iff₀ hDen_pos).mp hle_div
          nlinarith [norm_nonneg (L_v w)]
        have hLwθ_2 : 0 ≤ (L_v w_θ) 2 := by
          rw [hLwθ]; simp only [PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg (le_of_lt hθ_pos) hw2_nonneg
        rcases hHalfBall ⟨hLwθ_norm, hLwθ_2⟩ with ⟨w', hw'_S, hEq_L⟩
        have hw'_eq : w' = w_θ := hInj_Lv (hSext_sub_star hw'_S) hwθ_star hEq_L
        subst hw'_eq
        rcases hw'_S with ⟨t, ht, hv_t, hwθ_t⟩
        refine ⟨t, ht, hv_t, ⟨hw₀.1, hw₀.2.1, fun i hi => ?_⟩⟩
        have hne : i ≠ v := fun hEq => hi (hEq ▸ hv_t)
        have hi0 : w_θ i = 0 := hwθ_t.2.2 i hi
        dsimp [w_θ] at hi0
        simp only [Pi.single_eq_of_ne hne, mul_zero, zero_add] at hi0
        rcases mul_eq_zero.mp hi0 with hθ0 | hwi0
        · linarith
        · exact hwi0

    have hBdryExtract : ∀ p ∈ N.closedStar v, (L_v p) 2 = 0 →
        ∃ f : Finset (Fin N.n),
          f.card = 3 ∧
          v ∈ f ∧
          p ∈ zhSimplexCarrier N.n f ∧
          (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := by
      intro p hp_star hp2_zero
      let F₀ : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Finset (Fin N.n) :=
        fun t => (zhTetFinset t).filter (fun u => decide ((P u) 2 = 0))

      have hF₀_props : ∀ t ∈ T_ext, v ∈ zhTetFinset t →
          v ∈ F₀ t ∧ (F₀ t).card ≤ 3 ∧
          (∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t),
            (L_v w) 2 = 0 ↔ w ∈ zhSimplexCarrier N.n (F₀ t)) := by
        intro t ht hv_t
        rcases List.mem_filter.mp ht with ⟨htN, hkeep⟩
        have hSign_t := (hSign_Lv t htN hv_t).1 hkeep
        have hPu_nonneg : ∀ u ∈ zhTetFinset t, 0 ≤ (P u) 2 :=
          fun u hu => hSign_t.1 (Pi.single u 1) (hSingleSimp hu)
        have hv_F₀ : v ∈ F₀ t := Finset.mem_filter.mpr ⟨hv_t, decide_eq_true (by simp [hPv, PiLp.zero_apply])⟩
        have hCard_le3 : (F₀ t).card ≤ 3 := by
          have hle4 : (F₀ t).card ≤ 4 := by
            rw [← hCard4N t htN]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          by_contra hgt3
          have hEq4 : (zhTetFinset t).card ≤ (F₀ t).card := by rw [hCard4N t htN]; omega
          have hAll : F₀ t = zhTetFinset t :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hEq4
          have hZero_u : ∀ u ∈ zhTetFinset t, (P u) 2 = 0 := by
            intro u hu
            rw [← hAll] at hu
            exact of_decide_eq_true (Finset.mem_filter.mp hu).2
          have hbary2 : (L_v (pecsTetBary N.n t)) 2 = 0 := by
            rw [hLv_bary t]
            simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
            rw [hZero_u t.1 (by simp [zhTetFinset]),
                hZero_u t.2.1 (by simp [zhTetFinset]),
                hZero_u t.2.2.1 (by simp [zhTetFinset]),
                hZero_u t.2.2.2 (by simp [zhTetFinset])]
            ring
          linarith [hSign_t.2]
        refine ⟨hv_F₀, hCard_le3, fun w hw => ?_⟩
        have hLw2 : (L_v w) 2 = ∑ u ∈ zhTetFinset t, w u * (P u) 2 := by
          rw [hLv_sum hw.2.2]
          rw [hR3SumApply (zhTetFinset t) (fun u => w u • P u) 2]
          exact Finset.sum_congr rfl fun u _ => by simp [PiLp.smul_apply, smul_eq_mul]
        have hTerm0 : ∀ u ∈ zhTetFinset t, 0 ≤ w u * (P u) 2 :=
          fun u hu => mul_nonneg (hw.1 u) (hPu_nonneg u hu)
        rw [hLw2, Finset.sum_eq_zero_iff_of_nonneg hTerm0]
        constructor
        · intro hAll0
          refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
          by_cases hit : i ∈ zhTetFinset t
          · have hp_ne : (P i) 2 ≠ 0 := fun h0 =>
              hi (Finset.mem_filter.mpr ⟨hit, decide_eq_true h0⟩)
            rcases mul_eq_zero.mp (hAll0 i hit) with hwi0 | hpi0
            · exact hwi0
            · exact False.elim (hp_ne hpi0)
          · exact hw.2.2 i hit
        · intro hwF u hu
          by_cases huF : u ∈ F₀ t
          · rw [of_decide_eq_true (Finset.mem_filter.mp huF).2, mul_zero]
          · rw [hwF.2.2 u huF, zero_mul]

      rcases hp_star with ⟨t_p, ht_p, hv_tp, hp_tp⟩
      let α : ℝ := min (1 / 2) (ε / (4 * (‖L_v p‖ + 1)))
      have hDen_p : 0 < 4 * (‖L_v p‖ + 1) := by linarith [norm_nonneg (L_v p)]
      have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε hDen_p)
      have hα_le : α ≤ 1 / 2 := min_le_left _ _
      let p_α : Fin N.n → ℝ := (1 - α) • Pi.single v (1 : ℝ) + α • p
      have hpα_star : p_α ∈ N.closedStar v :=
        ⟨t_p, ht_p, hv_tp, hSimpConv (zhTetFinset t_p) (hSingleSimp hv_tp) hp_tp
          (by linarith) (le_of_lt hα_pos) (by ring)⟩
      let q₀ : R3 := L_v p_α
      have hq₀_eq : q₀ = α • L_v p := by
        dsimp [q₀, p_α]; rw [map_add, map_smul, map_smul, hLv0, smul_zero, zero_add]
      have hq₀_norm : ‖q₀‖ < ε / 4 := by
        rw [hq₀_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
        have hle_div : α ≤ ε / (4 * (‖L_v p‖ + 1)) := min_le_right _ _
        have hmul : α * (4 * (‖L_v p‖ + 1)) ≤ ε := (le_div_iff₀ hDen_p).mp hle_div
        nlinarith [norm_nonneg (L_v p)]
      have hq₀_2 : q₀ 2 = 0 := by
        rw [hq₀_eq]; simp [PiLp.smul_apply, smul_eq_mul, hp2_zero]

      let badSlopes : Finset ℝ := Finset.univ.image (fun u : Fin N.n => (P u) 1 / (P u) 0)
      obtain ⟨μ, hμ_ioo, hμ_not⟩ :=
        (Set.Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finset badSlopes
      let η : R3 := BraidClosure.mkR3 1 μ 0
      have hη_norm : ‖η‖ < 2 := by
        have hsq : ‖η‖ ^ 2 = ∑ i : Fin 3, ‖η.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) η
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖η.ofLp 0‖ ^ 2 = 1 := by simp [η, BraidClosure.mkR3]
        have h1 : ‖η.ofLp 1‖ ^ 2 = μ ^ 2 := by simp [η, BraidClosure.mkR3, Real.norm_eq_abs]
        have h2 : ‖η.ofLp 2‖ ^ 2 = 0 := by simp [η, BraidClosure.mkR3]
        have hnn : 0 ≤ ‖η‖ := norm_nonneg η
        nlinarith [hμ_ioo.1, hμ_ioo.2]
      have hSlope_ne : ∀ u : Fin N.n, P u ≠ 0 → (P u) 2 = 0 → (P u) 1 - μ * (P u) 0 ≠ 0 := by
        intro u hPu_ne hPu2 hEq0
        by_cases hPu0 : (P u) 0 = 0
        · have hPu1 : (P u) 1 = 0 := by linarith [mul_zero μ ▸ hPu0 ▸ hEq0]
          apply hPu_ne
          ext i; fin_cases i
          · simpa [PiLp.zero_apply] using hPu0
          · simpa [PiLp.zero_apply] using hPu1
          · simpa [PiLp.zero_apply] using hPu2
        · have hμ_eq : μ = (P u) 1 / (P u) 0 := by
            rw [eq_div_iff hPu0]; linarith
          exact hμ_not (hμ_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))

      let badTaus : Finset ℝ := insert (- q₀ 0)
        (Finset.univ.image (fun u : Fin N.n =>
          - ((P u) 1 * q₀ 0 - (P u) 0 * q₀ 1) / ((P u) 1 - μ * (P u) 0)))
      have hEx_tau : ∀ k : ℕ, ∃ τ : ℝ,
          τ ∈ Set.Ioo (0 : ℝ) (min (ε / 4) (1 / ((k : ℝ) + 1))) ∧ τ ∉ badTaus := by
        intro k
        have hk_pos : (0 : ℝ) < min (ε / 4) (1 / ((k : ℝ) + 1)) :=
          lt_min (by linarith) (div_pos zero_lt_one (by positivity))
        exact (Set.Ioo_infinite hk_pos).exists_notMem_finset badTaus
      choose τ_fn hτ_ioo hτ_not using hEx_tau

      let x_k : ℕ → R3 := fun k => q₀ + (τ_fn k) • η
      let F_v : Finset (Fin N.n × Fin N.n × Fin N.n × Fin N.n) :=
        (T_ext.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset

      have hEx_tk : ∀ k : ℕ, ∃ t_k ∈ F_v,
          x_k k ∈ L_v '' zhSimplexCarrier N.n (F₀ t_k) ∧ (F₀ t_k).card = 3 := by
        intro k
        have hτ_pos : 0 < τ_fn k := (hτ_ioo k).1
        have hτ_lt_e4 : τ_fn k < ε / 4 := lt_of_lt_of_le (hτ_ioo k).2 (min_le_left _ _)
        have hxk_norm : ‖x_k k‖ < ε := by
          have htri : ‖x_k k‖ ≤ ‖q₀‖ + ‖(τ_fn k) • η‖ := norm_add_le q₀ ((τ_fn k) • η)
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)] at htri
          nlinarith [norm_nonneg η]
        have hxk_2 : (x_k k) 2 = 0 := by
          have hη2 : η 2 = 0 := by simp [η, BraidClosure.mkR3]
          simp [x_k, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq₀_2, hη2]
        have hxk_0_ne : (x_k k) 0 ≠ 0 := by
          have hη0 : η 0 = 1 := by simp [η, BraidClosure.mkR3]
          have hx0 : (x_k k) 0 = q₀ 0 + τ_fn k := by
            simp [x_k, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hη0]
          intro h0
          have hτ_eq : τ_fn k = - q₀ 0 := by linarith
          exact hτ_not k (hτ_eq ▸ Finset.mem_insert_self _ _)
        rcases hHalfBall ⟨hxk_norm, le_of_eq hxk_2.symm⟩ with ⟨w_k, ⟨t_k, ht_k, hv_tk, hw_tk⟩, hLwk⟩
        have htk_Fv : t_k ∈ F_v :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_k, decide_eq_true hv_tk⟩)
        have ⟨hv_F, hCard_le3, hZero_iff⟩ := hF₀_props t_k ht_k hv_tk
        have hwk_F : w_k ∈ zhSimplexCarrier N.n (F₀ t_k) :=
          (hZero_iff w_k hw_tk).mp (by rw [hLwk, hxk_2])
        refine ⟨t_k, htk_Fv, ⟨w_k, hwk_F, hLwk⟩, ?_⟩
        by_contra hne3
        have hle2 : (F₀ t_k).card ≤ 2 := by omega
        have her_le1 : ((F₀ t_k).erase v).card ≤ 1 := by
          have hc := Finset.card_erase_of_mem hv_F
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp her_le1 with her0 | her1
        · have her_emp : (F₀ t_k).erase v = ∅ := Finset.card_eq_zero.mp her0
          have hF_sub : F₀ t_k = {v} := by
            rw [← Finset.insert_erase hv_F, her_emp]; rfl
          have hLwk_0 : L_v w_k = 0 := by
            rw [hLv_sum hwk_F.2.2, hF_sub, Finset.sum_singleton, hPv, smul_zero]
          rw [hLwk] at hLwk_0
          exact hxk_0_ne (by simp [hLwk_0, PiLp.zero_apply])
        · obtain ⟨u, her_eq⟩ := Finset.card_eq_one.mp her1
          have hu_mem_er : u ∈ (F₀ t_k).erase v := by rw [her_eq]; exact Finset.mem_singleton_self u
          have huv : u ≠ v := (Finset.mem_erase.mp hu_mem_er).1
          have hu_F : u ∈ F₀ t_k := (Finset.mem_erase.mp hu_mem_er).2
          have hPu2 : (P u) 2 = 0 := of_decide_eq_true (Finset.mem_filter.mp hu_F).2
          have hF_pair : F₀ t_k = {v, u} := by
            rw [← Finset.insert_erase hv_F, her_eq]
          have hLwk_u : x_k k = w_k u • P u := by
            rw [← hLwk, hLv_sum hwk_F.2.2, hF_pair, Finset.sum_pair huv.symm, hPv,
              smul_zero, zero_add]
          have hPu_ne : P u ≠ 0 := by
            intro hPu0
            rw [hPu0, smul_zero] at hLwk_u
            exact hxk_0_ne (by simp [hLwk_u, PiLp.zero_apply])
          have hCross0 : (P u) 1 * (x_k k) 0 - (P u) 0 * (x_k k) 1 = 0 := by
            rw [hLwk_u]
            simp only [PiLp.smul_apply, smul_eq_mul]
            ring
          have hη0 : η 0 = 1 := by simp [η, BraidClosure.mkR3]
          have hη1 : η 1 = μ := by simp [η, BraidClosure.mkR3]
          have hx0 : (x_k k) 0 = q₀ 0 + τ_fn k := by
            simp [x_k, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hη0]
          have hx1 : (x_k k) 1 = q₀ 1 + τ_fn k * μ := by
            simp [x_k, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hη1]
          rw [hx0, hx1] at hCross0
          have hDen_u : (P u) 1 - μ * (P u) 0 ≠ 0 := hSlope_ne u hPu_ne hPu2
          have hτ_eq : τ_fn k = - ((P u) 1 * q₀ 0 - (P u) 0 * q₀ 1) / ((P u) 1 - μ * (P u) 0) := by
            rw [eq_div_iff hDen_u]; linarith
          exact hτ_not k (Finset.mem_insert_of_mem
            (hτ_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)))

      choose t_fn ht_Fv hxk_mem_f hcard_f3 using hEx_tk
      let idx : ℕ → ↥F_v := fun k => ⟨t_fn k, ht_Fv k⟩
      obtain ⟨t_sub, hInf_coe⟩ := Finite.exists_infinite_fiber idx
      have hInf : (idx ⁻¹' {t_sub}).Infinite := Set.infinite_coe_iff.mp hInf_coe
      let t_star := t_sub.1
      have ht_star_Fv : t_star ∈ F_v := t_sub.2
      rcases List.mem_filter.mp (List.mem_toFinset.mp ht_star_Fv) with ⟨ht_star_ext, hv_tstar_dec⟩
      have hv_tstar : v ∈ zhTetFinset t_star := of_decide_eq_true hv_tstar_dec
      obtain ⟨k₀, hk₀_mem, _⟩ := hInf.exists_gt 0
      have htk₀ : t_fn k₀ = t_star := congrArg Subtype.val hk₀_mem
      let f : Finset (Fin N.n) := F₀ t_star
      have hf_card : f.card = 3 := by dsimp [f]; rw [← htk₀]; exact hcard_f3 k₀
      have hv_f : v ∈ f := (hF₀_props t_star ht_star_ext hv_tstar).1
      have hf_sub_tstar : f ⊆ zhTetFinset t_star := Finset.filter_subset _ _

      have hq₀_in_Kf : q₀ ∈ L_v '' zhSimplexCarrier N.n f := by
        have hClosed_Kf : IsClosed (L_v '' zhSimplexCarrier N.n f) :=
          ((hCompSimp f).image hCont_Lv).isClosed
        by_contra hq_not
        have hq_compl : q₀ ∈ (L_v '' zhSimplexCarrier N.n f)ᶜ := hq_not
        rcases Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_Kf) q₀ hq_compl with
          ⟨r, hr, hBall_q⟩
        let N_big : ℕ := Nat.ceil (2 / r) + 1
        obtain ⟨k, hk_pre, hk_gt⟩ := hInf.exists_gt N_big
        have htk_eq : t_fn k = t_star := congrArg Subtype.val hk_pre
        have hxk_in : x_k k ∈ L_v '' zhSimplexCarrier N.n f := by
          dsimp [f]; rw [← htk_eq]; exact hxk_mem_f k
        have hτ_pos : 0 < τ_fn k := (hτ_ioo k).1
        have hτ_lt_inv : τ_fn k < 1 / ((k : ℝ) + 1) := lt_of_lt_of_le (hτ_ioo k).2 (min_le_right _ _)
        have hk1_gt : 2 / r < (k : ℝ) + 1 := by
          have hceil : 2 / r ≤ (Nat.ceil (2 / r) : ℝ) := Nat.le_ceil (2 / r)
          have hN_lt : (N_big : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
          have hN_eq : (N_big : ℝ) = (Nat.ceil (2 / r) : ℝ) + 1 := by dsimp [N_big]; push_cast; rfl
          linarith
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h2_lt : 2 / ((k : ℝ) + 1) < r := by
          rw [div_lt_iff₀ hk1_pos]
          have hmul : (2 / r) * r < ((k : ℝ) + 1) * r := mul_lt_mul_of_pos_right hk1_gt hr
          rw [div_mul_cancel₀ 2 (ne_of_gt hr)] at hmul
          linarith
        have hdist : dist (x_k k) q₀ < r := by
          rw [dist_eq_norm, show x_k k - q₀ = (τ_fn k) • η by dsimp [x_k]; abel, norm_smul,
            Real.norm_of_nonneg (le_of_lt hτ_pos)]
          have h1 : τ_fn k * ‖η‖ < (1 / ((k : ℝ) + 1)) * 2 := by
            nlinarith [norm_nonneg η, hη_norm, hτ_lt_inv]
          have h2 : (1 / ((k : ℝ) + 1)) * 2 = 2 / ((k : ℝ) + 1) := by ring
          linarith
        exact hBall_q hdist hxk_in

      rcases hq₀_in_Kf with ⟨w_f, hwf_mem, hLwf⟩
      have hwf_star : w_f ∈ N.closedStar v :=
        ⟨t_star, (List.mem_filter.mp ht_star_ext).1, hv_tstar,
          ⟨hwf_mem.1, hwf_mem.2.1, fun i hi => hwf_mem.2.2 i (fun hif => hi (hf_sub_tstar hif))⟩⟩
      have hwf_eq : w_f = p_α := hInj_Lv hwf_star hpα_star hLwf
      subst hwf_eq
      have hp_f : p ∈ zhSimplexCarrier N.n f := by
        refine ⟨hp_tp.1, hp_tp.2.1, fun i hi => ?_⟩
        have hne : i ≠ v := fun hEq => hi (hEq ▸ hv_f)
        have hi0 : p_α i = 0 := hwf_mem.2.2 i hi
        dsimp [p_α] at hi0
        simp only [Pi.single_eq_of_ne hne, mul_zero, zero_add] at hi0
        rcases mul_eq_zero.mp hi0 with hα0 | hpi0
        · linarith
        · exact hpi0

      have her_card2 : (f.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hv_f, hf_card]
      obtain ⟨a, b, hab_ne, her_ab⟩ := Finset.card_eq_two.mp her_card2
      have ha_er : a ∈ f.erase v := by rw [her_ab]; simp
      have hb_er : b ∈ f.erase v := by rw [her_ab]; simp
      have hav : a ≠ v := (Finset.mem_erase.mp ha_er).1
      have hbv : b ≠ v := (Finset.mem_erase.mp hb_er).1
      have ha_f : a ∈ f := (Finset.mem_erase.mp ha_er).2
      have hb_f : b ∈ f := (Finset.mem_erase.mp hb_er).2
      have hPa2 : (P a) 2 = 0 := of_decide_eq_true (Finset.mem_filter.mp ha_f).2
      have hPb2 : (P b) 2 = 0 := of_decide_eq_true (Finset.mem_filter.mp hb_f).2
      have hf_vab : f = {v, a, b} := by
        rw [← Finset.insert_erase hv_f, her_ab]

      let D_ab : ℝ := (P a) 0 * (P b) 1 - (P a) 1 * (P b) 0
      have hD_ne : D_ab ≠ 0 := by
        intro hD0
        have ht_star_N : t_star ∈ N.tets := (List.mem_filter.mp ht_star_ext).1
        have hPa_ne : P a ≠ 0 := by
          intro hPa0
          have ha_star : Pi.single a (1 : ℝ) ∈ N.closedStar v :=
            ⟨t_star, ht_star_N, hv_tstar, hSingleSimp (hf_sub_tstar ha_f)⟩
          have hv_star : Pi.single v (1 : ℝ) ∈ N.closedStar v :=
            ⟨t_star, ht_star_N, hv_tstar, hSingleSimp hv_tstar⟩
          have hEq_av : (Pi.single a (1 : ℝ) : Fin N.n → ℝ) = Pi.single v 1 :=
            hInj_Lv ha_star hv_star (by dsimp [P] at hPa0; rw [hPa0, hLv0])
          have h10 := congrFun hEq_av a
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hav] at h10
        let c_a : ℝ := if (P a) 0 ≠ 0 then - (P b) 0 / (P a) 0 else - (P b) 1 / (P a) 1
        let c_b : ℝ := 1
        have hLinRel : c_a • P a + c_b • P b = 0 := by
          by_cases hPa0 : (P a) 0 ≠ 0
          · have hca : c_a = - (P b) 0 / (P a) 0 := if_pos hPa0
            refine hExtR3 _ _ ?_ ?_ ?_
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hca, c_b]
              field_simp [hPa0]; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hca, c_b]
              have hEqD : -((P b) 0 * (P a) 1) + (P a) 0 * (P b) 1 = D_ab := by dsimp [D_ab]; ring
              field_simp [hPa0]; linarith [hEqD, hD0]
            · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hPa2, hPb2]
          · push_neg at hPa0
            have hPa1_ne : (P a) 1 ≠ 0 := by
              intro hPa1
              apply hPa_ne
              refine hExtR3 _ _ ?_ ?_ ?_
              · simpa [PiLp.zero_apply] using hPa0
              · simpa [PiLp.zero_apply] using hPa1
              · simpa [PiLp.zero_apply] using hPa2
            have hPb0 : (P b) 0 = 0 := by
              dsimp [D_ab] at hD0
              rw [hPa0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hD0
              rcases hD0 with h1 | h2
              · exact False.elim (hPa1_ne h1)
              · exact h2
            have hca : c_a = - (P b) 1 / (P a) 1 := if_neg (by simp [hPa0])
            refine hExtR3 _ _ ?_ ?_ ?_
            · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hPa0, hPb0]
            · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hca, c_b]
              field_simp [hPa1_ne]; ring
            · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hPa2, hPb2]
        let γ : ℝ := 1 / (6 * (1 + |c_a| + |c_b|))
        have hDen_γ : 0 < 6 * (1 + |c_a| + |c_b|) := by linarith [abs_nonneg c_a, abs_nonneg c_b]
        have hγ_pos : 0 < γ := div_pos zero_lt_one hDen_γ
        have hγ_mul : γ * (1 + |c_a| + |c_b|) = 1 / 6 := by
          dsimp [γ]; field_simp [ne_of_gt hDen_γ]
        let z_pos : Fin N.n → ℝ :=
          (1 / 3 - γ * (c_a + c_b)) • Pi.single v (1 : ℝ) +
          (1 / 3 + γ * c_a) • Pi.single a (1 : ℝ) +
          (1 / 3 + γ * c_b) • Pi.single b (1 : ℝ)
        let z_neg : Fin N.n → ℝ :=
          (1 / 3 + γ * (c_a + c_b)) • Pi.single v (1 : ℝ) +
          (1 / 3 - γ * c_a) • Pi.single a (1 : ℝ) +
          (1 / 3 - γ * c_b) • Pi.single b (1 : ℝ)
        have hMem3 : ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
            w₀ • Pi.single v (1 : ℝ) + w₁ • Pi.single a (1 : ℝ) + w₂ • Pi.single b (1 : ℝ) ∈
              N.closedStar v := by
          intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
          have hPi0 : ∀ u i : Fin N.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i := by
            intro u i; by_cases h : i = u <;> simp [h]
          refine ⟨t_star, ht_star_N, hv_tstar, ?_, ?_, ?_⟩
          · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [hPi0 v i, hPi0 a i, hPi0 b i]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            have hS : ∀ u : Fin N.n, ∑ i : Fin N.n, (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i = 1 :=
              fun _ => by simp
            rw [hS, hS, hS]; linarith
          · intro i hi
            have hnot_f : i ∉ f := fun hif => hi (hf_sub_tstar hif)
            rw [hf_vab] at hnot_f
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_f
            rcases hnot_f with ⟨hiv, hia, hib⟩
            simp [Pi.single_eq_of_ne hiv, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
        have hca_le : -(1 / 6) ≤ γ * c_a ∧ γ * c_a ≤ 1 / 6 := by
          have h1 : |γ * c_a| ≤ 1 / 6 := by
            rw [abs_mul, abs_of_pos hγ_pos]
            nlinarith [abs_nonneg c_b, hγ_mul]
          exact abs_le.mp h1
        have hcb_le : -(1 / 6) ≤ γ * c_b ∧ γ * c_b ≤ 1 / 6 := by
          have h1 : |γ * c_b| ≤ 1 / 6 := by
            rw [abs_mul, abs_of_pos hγ_pos]
            nlinarith [abs_nonneg c_a, hγ_mul]
          exact abs_le.mp h1
        have hz_pos_star : z_pos ∈ N.closedStar v :=
          hMem3 _ _ _ (by linarith [hca_le.2, hcb_le.2]) (by linarith [hca_le.1])
            (by linarith [hcb_le.1]) (by ring)
        have hz_neg_star : z_neg ∈ N.closedStar v :=
          hMem3 _ _ _ (by linarith [hca_le.1, hcb_le.1]) (by linarith [hca_le.2])
            (by linarith [hcb_le.2]) (by ring)
        have hLz_eq : L_v z_pos = L_v z_neg := by
          dsimp [z_pos, z_neg]
          simp only [map_add, map_smul, hLv0, smul_zero, zero_add]
          change (1 / 3 + γ * c_a) • P a + (1 / 3 + γ * c_b) • P b =
            (1 / 3 - γ * c_a) • P a + (1 / 3 - γ * c_b) • P b
          ext k
          have hk := congrArg (fun x : R3 => x k) hLinRel
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢
          calc (1 / 3 + γ * c_a) * (P a) k + (1 / 3 + γ * c_b) * (P b) k
              = (1 / 3 - γ * c_a) * (P a) k + (1 / 3 - γ * c_b) * (P b) k +
                (2 * γ) * (c_a * (P a) k + c_b * (P b) k) := by ring
            _ = (1 / 3 - γ * c_a) * (P a) k + (1 / 3 - γ * c_b) * (P b) k := by rw [hk]; ring
        have hz_eq : z_pos = z_neg := hInj_Lv hz_pos_star hz_neg_star hLz_eq
        have hzb := congrFun hz_eq b
        dsimp [z_pos, z_neg, c_b] at hzb
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hbv,
          Pi.single_eq_of_ne hab_ne.symm, mul_zero, mul_one, zero_add] at hzb
        linarith

      have hUniqTet : ∀ t₁ ∈ T_ext, ∀ t₂ ∈ T_ext,
          f ⊆ zhTetFinset t₁ → f ⊆ zhTetFinset t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ hf₁ hf₂
        rcases List.mem_filter.mp ht₁ with ⟨ht₁_N, hkeep₁⟩
        rcases List.mem_filter.mp ht₂ with ⟨ht₂_N, hkeep₂⟩
        have hv₁ : v ∈ zhTetFinset t₁ := hf₁ hv_f
        have hv₂ : v ∈ zhTetFinset t₂ := hf₂ hv_f
        have hsdiff₁ : (zhTetFinset t₁ \ f).card = 1 := by
          rw [Finset.card_sdiff_of_subset hf₁, hCard4N t₁ ht₁_N, hf_card]
        have hsdiff₂ : (zhTetFinset t₂ \ f).card = 1 := by
          rw [Finset.card_sdiff_of_subset hf₂, hCard4N t₂ ht₂_N, hf_card]
        obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hsdiff₁
        obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hsdiff₂
        have hu₁_sdiff : u₁ ∈ zhTetFinset t₁ \ f := by rw [hu₁_eq]; simp
        have hu₂_sdiff : u₂ ∈ zhTetFinset t₂ \ f := by rw [hu₂_eq]; simp
        have hu₁_not_f : u₁ ∉ f := (Finset.mem_sdiff.mp hu₁_sdiff).2
        have hu₂_not_f : u₂ ∉ f := (Finset.mem_sdiff.mp hu₂_sdiff).2
        have htet₁_eq : zhTetFinset t₁ = f ∪ {u₁} := by
          rw [← hu₁_eq, Finset.union_sdiff_of_subset hf₁]
        have htet₂_eq : zhTetFinset t₂ = f ∪ {u₂} := by
          rw [← hu₂_eq, Finset.union_sdiff_of_subset hf₂]

        have hApexPos : ∀ (t_r : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u_r : Fin N.n),
            t_r ∈ N.tets → keepB t_r = true → v ∈ zhTetFinset t_r →
            zhTetFinset t_r = f ∪ {u_r} → 0 < (P u_r) 2 := by
          intro t_r u_r htr_N hkeep_r hvr htet_r
          by_contra hle0
          push_neg at hle0
          have hAllLe0 : ∀ x ∈ zhTetFinset t_r, (P x) 2 ≤ 0 := by
            intro x hx
            rw [htet_r, Finset.mem_union, Finset.mem_singleton] at hx
            rcases hx with hxf | rfl
            · exact le_of_eq (of_decide_eq_true (Finset.mem_filter.mp hxf).2)
            · exact hle0
          have hbary_pos : 0 < (L_v (pecsTetBary N.n t_r)) 2 :=
            ((hSign_Lv t_r htr_N hvr).1 hkeep_r).2
          rw [hLv_bary t_r] at hbary_pos
          simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hbary_pos
          linarith [hAllLe0 t_r.1 (by simp [zhTetFinset]),
                    hAllLe0 t_r.2.1 (by simp [zhTetFinset]),
                    hAllLe0 t_r.2.2.1 (by simp [zhTetFinset]),
                    hAllLe0 t_r.2.2.2 (by simp [zhTetFinset])]

        let Q₁ : R3 := P u₁
        let Q₂ : R3 := P u₂
        have hQ₁_pos : 0 < Q₁ 2 := hApexPos t₁ u₁ ht₁_N hkeep₁ hv₁ htet₁_eq
        have hQ₂_pos : 0 < Q₂ 2 := hApexPos t₂ u₂ ht₂_N hkeep₂ hv₂ htet₂_eq

        let α₁ : ℝ := (Q₁ 0 * (P b) 1 - Q₁ 1 * (P b) 0) / D_ab
        let β₁ : ℝ := ((P a) 0 * Q₁ 1 - (P a) 1 * Q₁ 0) / D_ab
        let α₂ : ℝ := (Q₂ 0 * (P b) 1 - Q₂ 1 * (P b) 0) / D_ab
        let β₂ : ℝ := ((P a) 0 * Q₂ 1 - (P a) 1 * Q₂ 0) / D_ab

        have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x :=
          fun _ _ _ => by simp [BraidClosure.mkR3]
        have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y :=
          fun _ _ _ => by simp [BraidClosure.mkR3]
        have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z :=
          fun _ _ _ => by simp [BraidClosure.mkR3]

        have hCramer : ∀ (Q : R3),
            let α_q := (Q 0 * (P b) 1 - Q 1 * (P b) 0) / D_ab
            let β_q := ((P a) 0 * Q 1 - (P a) 1 * Q 0) / D_ab
            Q - α_q • P a - β_q • P b = BraidClosure.mkR3 0 0 (Q 2) := by
          intro Q
          refine hExtR3 _ _ ?_ ?_ ?_
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
            field_simp [hD_ne]; dsimp [D_ab]; ring
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
            field_simp [hD_ne]; dsimp [D_ab]; ring
          · simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMk2, hPa2, hPb2]

        let M_bound : ℝ := (1 + |α₁| + |β₁|) + (Q₁ 2 / Q₂ 2) * (1 + |α₂| + |β₂|)
        have hRatio_pos : 0 < Q₁ 2 / Q₂ 2 := div_pos hQ₁_pos hQ₂_pos
        have hTerm2_pos : 0 < (Q₁ 2 / Q₂ 2) * (1 + |α₂| + |β₂|) :=
          mul_pos hRatio_pos (by linarith [abs_nonneg α₂, abs_nonneg β₂])
        have hM_pos : 0 < M_bound := by dsimp [M_bound]; linarith [abs_nonneg α₁, abs_nonneg β₁]
        let lam₁ : ℝ := 1 / (24 * M_bound)
        let lam₂ : ℝ := (Q₁ 2 / Q₂ 2) * lam₁
        have hlam₁_pos : 0 < lam₁ := div_pos zero_lt_one (by linarith)
        have hlam₂_pos : 0 < lam₂ := mul_pos hRatio_pos hlam₁_pos
        have hlam_M : lam₁ * M_bound = 1 / 24 := by
          dsimp [lam₁]; field_simp [ne_of_gt hM_pos]
        have hlam₁_bd : lam₁ * (1 + |α₁| + |β₁|) ≤ 1 / 24 := by
          have hle : 1 + |α₁| + |β₁| ≤ M_bound := by dsimp [M_bound]; linarith
          nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hlam₁_pos), hlam_M]
        have hlam₂_bd : lam₂ * (1 + |α₂| + |β₂|) ≤ 1 / 24 := by
          have hEq : lam₂ * (1 + |α₂| + |β₂|) =
              lam₁ * ((Q₁ 2 / Q₂ 2) * (1 + |α₂| + |β₂|)) := by dsimp [lam₂]; ring
          have hle : (Q₁ 2 / Q₂ 2) * (1 + |α₂| + |β₂|) ≤ M_bound := by
            dsimp [M_bound]; linarith [abs_nonneg α₁, abs_nonneg β₁]
          rw [hEq]
          nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hlam₁_pos), hlam_M]
        have hHeightEq : lam₁ * Q₁ 2 = lam₂ * Q₂ 2 := by
          dsimp [lam₂]; field_simp [ne_of_gt hQ₂_pos]

        let w₁ : Fin N.n → ℝ :=
          (1 / 3 - lam₁ * (1 - α₁ - β₁)) • Pi.single v (1 : ℝ) +
          (1 / 3 - lam₁ * α₁) • Pi.single a (1 : ℝ) +
          (1 / 3 - lam₁ * β₁) • Pi.single b (1 : ℝ) +
          lam₁ • Pi.single u₁ (1 : ℝ)
        let w₂ : Fin N.n → ℝ :=
          (1 / 3 - lam₂ * (1 - α₂ - β₂)) • Pi.single v (1 : ℝ) +
          (1 / 3 - lam₂ * α₂) • Pi.single a (1 : ℝ) +
          (1 / 3 - lam₂ * β₂) • Pi.single b (1 : ℝ) +
          lam₂ • Pi.single u₂ (1 : ℝ)

        have hBuildStar : ∀ (t_r : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u_r : Fin N.n)
            (lam α_r β_r : ℝ),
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

        have hw₁_star : w₁ ∈ N.closedStar v :=
          hBuildStar t₁ u₁ lam₁ α₁ β₁ ht₁_N hv₁ htet₁_eq hlam₁_pos hlam₁_bd
        have hw₂_star : w₂ ∈ N.closedStar v :=
          hBuildStar t₂ u₂ lam₂ α₂ β₂ ht₂_N hv₂ htet₂_eq hlam₂_pos hlam₂_bd

        have hEvalLv : ∀ (u_r : Fin N.n) (lam : ℝ),
            let Q := P u_r
            let α_q := (Q 0 * (P b) 1 - Q 1 * (P b) 0) / D_ab
            let β_q := ((P a) 0 * Q 1 - (P a) 1 * Q 0) / D_ab
            L_v ((1 / 3 - lam * (1 - α_q - β_q)) • Pi.single v (1 : ℝ) +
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
          have hCr : Q - α_q • P a - β_q • P b = BraidClosure.mkR3 0 0 (Q 2) := hCramer Q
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

        have hLw_eq : L_v w₁ = L_v w₂ := by
          dsimp [w₁, w₂, α₁, β₁, α₂, β₂, Q₁, Q₂]
          rw [hEvalLv u₁ lam₁, hEvalLv u₂ lam₂, hHeightEq]

        have hw_eq : w₁ = w₂ := hInj_Lv hw₁_star hw₂_star hLw_eq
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

      let L_f := T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))
      have ht_star_Lf : t_star ∈ L_f :=
        List.mem_filter.mpr ⟨ht_star_ext, decide_eq_true hf_sub_tstar⟩
      have hNodup_Lf : L_f.Nodup :=
        ((List.Nodup.of_map _ hNodupN).sublist List.filter_sublist).sublist List.filter_sublist
      have hLen1 : L_f.length = 1 := by
        rcases hLf_cases : L_f with _ | ⟨x, _ | ⟨y, tl⟩⟩
        · rw [hLf_cases] at ht_star_Lf; cases ht_star_Lf
        · rfl
        · exfalso
          rw [hLf_cases] at hNodup_Lf
          have hx_Lf : x ∈ L_f := by rw [hLf_cases]; simp
          have hy_Lf : y ∈ L_f := by rw [hLf_cases]; simp
          rcases List.mem_filter.mp hx_Lf with ⟨hx_ext, hfx⟩
          rcases List.mem_filter.mp hy_Lf with ⟨hy_ext, hfy⟩
          have hxy : x = y :=
            hUniqTet x hx_ext y hy_ext (of_decide_eq_true hfx) (of_decide_eq_true hfy)
          subst hxy
          exact (List.nodup_cons.mp hNodup_Lf).1 (by simp)

      exact ⟨f, hf_card, hv_f, hp_f, hLen1⟩

    exact ⟨hSext_eq, hHalfBall, hBdryExtract⟩

  intro N B_in B_out m S_fam ι_fam bic_fam U_in U_out hStarN hSep hw₀_ex
  classical
  let O_bic : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)
  let K_bic : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)
  let S_bdry : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ))
  let keepB : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → Bool :=
    fun t => decide (pecsTetBary N.n t ∉ K_bic)
  let T_ext := N.tets.filter keepB

  rcases hStarN with ⟨⟨_, hNodupN, hCard4N, _, hMultN, hNoClashN, _⟩, hStarChartsN⟩
  have ⟨_, _, _, _, _, _, _, _, _, hSurf10, hDisj_bic, _⟩ := hSep

  obtain ⟨⟨t₀, ht₀_mem, ht₀_notK⟩, hK_union₀, hDiff_eq₀, hDisj_KB, hDich, hCarr_union, hSupp⟩ :=
    ax_s3 N B_in B_out m S_fam ι_fam bic_fam U_in U_out hSep hw₀_ex
  have hK_union : K_bic = O_bic ∪ S_bdry := hK_union₀
  have hDiff_eq : K_bic \ O_bic = S_bdry := hDiff_eq₀

  have ht₀_keep : keepB t₀ = true := decide_eq_true ht₀_notK
  obtain ⟨N_ext, ι_ext, hInj_ι, hInj_π, hImg_univ, hNext_ne, hNodup_ext, hCard4_ext,
      hVert_ext, hMult_ext, hNoClash_ext, hCarr_ext, hStar_ext, hBdryFace_iff,
      hLiftBdryFace, hBdryCarr_ext⟩ :=
    ax_s2 N keepB hNodupN hCard4N hMultN hNoClashN ⟨t₀, ht₀_mem, ht₀_keep⟩

  let π_ext : (Fin N_ext.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) := pbtcPushLinear ι_ext

  have hExtR3 : ∀ x y : R3, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hSingleSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {u : Fin k},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier k s := by
    intro k s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = u <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ u := fun hEq => hi (hEq ▸ hu)
      simp [Pi.single_eq_of_ne hne]

  have hBaryMem : ∀ t : Fin N.n × Fin N.n × Fin N.n × Fin N.n,
      pecsTetBary N.n t ∈ zhSimplexCarrier N.n (zhTetFinset t) := by
    intro t
    have hPi0 : ∀ u i : Fin N.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i := by
      intro u i; by_cases h : i = u <;> simp [h]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [pecsTetBary, zhTetBaryComb]
      nlinarith [hPi0 t.1 i, hPi0 t.2.1 i, hPi0 t.2.2.1 i, hPi0 t.2.2.2 i]
    · dsimp [pecsTetBary, zhTetBaryComb]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hS : ∀ u : Fin N.n, ∑ i : Fin N.n, (Pi.single u (1 : ℝ) : Fin N.n → ℝ) i = 1 :=
        fun _ => by simp
      rw [hS, hS, hS, hS]; norm_num
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h1, h2, h3, h4⟩
      dsimp [pecsTetBary, zhTetBaryComb]
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]

  have hPushSingle : ∀ v' : Fin N_ext.n, π_ext (Pi.single v' 1) = Pi.single (ι_ext v') 1 := by
    intro v'
    dsimp [π_ext, pbtcPushLinear]
    rw [Finset.sum_eq_single v']
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv'; exact False.elim (hv' (Finset.mem_univ v'))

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

  have hPullStarMap : ∀ (pos : Fin N.n → R3) (w' : Fin N_ext.n → ℝ),
      (∑ i : Fin N_ext.n, w' i • pos (ι_ext i)) = mkStarLin N.n pos (π_ext w') := by
    intro pos w'
    have hw'_eq : π_ext w' = ∑ i : Fin N_ext.n, w' i • Pi.single (ι_ext i) (1 : ℝ) := rfl
    rw [hw'_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(mkStarLin N.n pos).map_smul, hStarLinSingle]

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
    nlinarith [norm_nonneg (reflectZ x), norm_nonneg x]

  have hBicCoordEq : ∀ {j₁ j₂ : Fin m} {u₁ : Fin (S_fam j₁).n → ℝ} {u₂ : Fin (S_fam j₂).n → ℝ}
      {s₁ s₂ : ℝ},
      u₁ ∈ (S_fam j₁).carrier → s₁ ∈ Set.Icc (-2 : ℝ) 2 →
      u₂ ∈ (S_fam j₂).carrier → s₂ ∈ Set.Icc (-2 : ℝ) 2 →
      bic_fam j₁ (u₁, s₁) = bic_fam j₂ (u₂, s₂) → j₁ = j₂ ∧ s₁ = s₂ := by
    intro j₁ j₂ u₁ u₂ s₁ s₂ hu₁ hs₁ hu₂ hs₂ hEq
    have hj : j₁ = j₂ := by
      by_contra hne
      have hz₁ : bic_fam j₁ (u₁, s₁) ∈ bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
        ⟨(u₁, s₁), ⟨hu₁, hs₁⟩, rfl⟩
      have hz₂ : bic_fam j₁ (u₁, s₁) ∈ bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
        ⟨(u₂, s₂), ⟨hu₂, hs₂⟩, hEq.symm⟩
      exact Set.disjoint_left.mp (hDisj_bic j₁ j₂ hne) hz₁ hz₂
    subst hj
    have hp := (hSurf10 j₁).2.2.2.2.2.1 ⟨hu₁, hs₁⟩ ⟨hu₂, hs₂⟩ hEq
    exact ⟨rfl, congrArg Prod.snd hp⟩

  have hSliceStarNorm : ∀ (j : Fin m) (s₀ : ℝ), (s₀ = -1 ∨ s₀ = 1) →
      ∀ (v : Fin N.n), Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) →
      ∃ (pos_v : Fin N.n → R3) (ε : ℝ),
        let L_v := mkStarLin N.n pos_v
        let S_ext := {w : Fin N.n → ℝ | ∃ t ∈ T_ext,
          v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)}
        0 < ε ∧
        pos_v v = 0 ∧
        Set.InjOn L_v (N.closedStar v) ∧
        N.closedStar v ⊆ N.carrier \ N.bdryCarrier ∧
        (∀ w ∈ N.closedStar v, (L_v w) 2 = 0 ↔ w ∈ S_bdry) ∧
        S_ext = {w ∈ N.closedStar v | 0 ≤ (L_v w) 2} ∧
        {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ L_v '' S_ext ∧
        (∀ p ∈ N.closedStar v, (L_v p) 2 = 0 →
          ∃ f : Finset (Fin N.n),
            f.card = 3 ∧ v ∈ f ∧ p ∈ zhSimplexCarrier N.n f ∧
            (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) := by
    intro j s₀ hs₀ v hv_slice
    have hs₀_3 : s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by rcases hs₀ with rfl | rfl <;> simp
    have ⟨hSub_star, slicePos, hv0_sl, hInj_sl, hZero_sl, hPos_sl, ε, hε, hBall_sl⟩ :=
      ((hSurf10 j).2.2.2.2.2.2.2.2.2.2.2 s₀ hs₀_3).2 v hv_slice
    let sliceLin := mkStarLin N.n slicePos
    let pos_v : Fin N.n → R3 := fun i => if s₀ = 1 then slicePos i else reflectZ (slicePos i)
    let L_v := mkStarLin N.n pos_v
    have hLv_eq_sl : ∀ w : Fin N.n → ℝ,
        L_v w = if s₀ = 1 then sliceLin w else reflectZ (sliceLin w) := by
      intro w
      by_cases h1 : s₀ = 1
      · simp [L_v, sliceLin, mkStarLin, pos_v, h1]
      · change (∑ i : Fin N.n, w i • (if s₀ = 1 then slicePos i else reflectZ (slicePos i))) =
          if s₀ = 1 then sliceLin w else reflectZ (sliceLin w)
        simp only [h1, ↓reduceIte]
        change (∑ i : Fin N.n, w i • reflectZ (slicePos i)) = reflZLin (∑ i : Fin N.n, w i • slicePos i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [reflZLin.map_smul]; rfl
    have hpos_v0 : pos_v v = 0 := by
      dsimp [pos_v]; rw [hv0_sl]
      split_ifs with h1
      · rfl
      · exact reflZLin.map_zero
    have hLv0 : L_v (Pi.single v 1) = 0 := by rw [hStarLinSingle, hpos_v0]
    have hInj_Lv : Set.InjOn L_v (N.closedStar v) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [hLv_eq_sl w₁, hLv_eq_sl w₂] at hEq
      by_cases h1 : s₀ = 1
      · simp only [h1, ↓reduceIte] at hEq
        exact hInj_sl hw₁ hw₂ hEq
      · simp only [h1, ↓reduceIte] at hEq
        have hEq' : sliceLin w₁ = sliceLin w₂ := by
          rw [← hReflInv (sliceLin w₁), hEq, hReflInv]
        exact hInj_sl hw₁ hw₂ hEq'
    have hBall_Lv : Metric.ball (0 : R3) ε ⊆ L_v '' N.closedStar v := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      let y : R3 := if s₀ = 1 then x else reflectZ x
      have hy_ball : y ∈ Metric.ball (0 : R3) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [y]; split_ifs with h1
        · exact hx
        · rwa [hReflNorm]
      rcases hBall_sl hy_ball with ⟨w, hw, hSlw⟩
      refine ⟨w, hw, ?_⟩
      rw [hLv_eq_sl w, show sliceLin w = y from hSlw]
      dsimp [y]; split_ifs with h1
      · rfl
      · exact hReflInv x
    have hStar_sub_int : N.closedStar v ⊆ N.carrier \ N.bdryCarrier := by
      intro w hw
      rcases hSub_star hw with ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      dsimp only at hu hs
      have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := by
        rcases hs₀ with rfl | rfl <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hSurf10 j).2.2.2.2.2.2.1 ⟨hu, hs2⟩
    have hStarCoord : ∀ w ∈ N.closedStar v,
        ((L_v w) 2 = 0 ↔ w ∈ S_bdry) ∧
        (0 ≤ (L_v w) 2 ↔ w ∉ O_bic) ∧
        ((L_v w) 2 ≤ 0 ↔ w ∈ K_bic) := by
      intro w hw
      rcases hSub_star hw with ⟨⟨u, s⟩, ⟨hu, hs⟩, hEq_w⟩
      dsimp only at hu hs
      have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := by
        rcases hs₀ with rfl | rfl <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hw_S_iff : w ∈ S_bdry ↔ (s = -1 ∨ s = 1) := by
        constructor
        · intro hwS
          rcases Set.mem_iUnion.mp hwS with ⟨j', ⟨u', s'⟩, ⟨hu', hs'⟩, hEq'⟩
          dsimp only at hu' hs'
          have hs'2 : s' ∈ Set.Icc (-2 : ℝ) 2 := by
            rcases hs' with rfl | h1
            · exact ⟨by norm_num, by norm_num⟩
            · rw [Set.mem_singleton_iff] at h1; subst s'; exact ⟨by norm_num, by norm_num⟩
          have ⟨_, hseq⟩ := hBicCoordEq hu' hs'2 hu hs2 (hEq'.trans hEq_w.symm)
          rcases hs' with rfl | h1
          · exact Or.inl hseq.symm
          · rw [Set.mem_singleton_iff] at h1; exact Or.inr (hseq.symm.trans h1)
        · intro hs_or
          refine Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, ?_⟩, hEq_w⟩⟩
          rcases hs_or with rfl | rfl <;> simp
      have hw_O_iff : w ∈ O_bic ↔ (-1 < s ∧ s < 1) := by
        constructor
        · intro hwO
          rcases Set.mem_iUnion.mp hwO with ⟨j', ⟨u', s'⟩, ⟨hu', hs'⟩, hEq'⟩
          dsimp only at hu' hs'
          have hs'2 : s' ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
          have ⟨_, hseq⟩ := hBicCoordEq hu' hs'2 hu hs2 (hEq'.trans hEq_w.symm)
          exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        · intro hs_ioo
          exact Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, hs_ioo⟩, hEq_w⟩⟩
      have hw_K_iff : w ∈ K_bic ↔ (-1 ≤ s ∧ s ≤ 1) := by
        constructor
        · intro hwK
          rcases Set.mem_iUnion.mp hwK with ⟨j', ⟨u', s'⟩, ⟨hu', hs'⟩, hEq'⟩
          dsimp only at hu' hs'
          have hs'2 : s' ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
          have ⟨_, hseq⟩ := hBicCoordEq hu' hs'2 hu hs2 (hEq'.trans hEq_w.symm)
          exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        · intro hs_icc
          exact Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, hs_icc⟩, hEq_w⟩⟩
      have hw_s₀_iff : w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) ↔ s = s₀ := by
        constructor
        · rintro ⟨⟨u', s'⟩, ⟨hu', hs'⟩, hEq'⟩
          dsimp only at hu' hs'
          rw [Set.mem_singleton_iff] at hs'; subst s'
          have ⟨_, hseq⟩ := hBicCoordEq hu'
            (by rcases hs₀ with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
            hu hs2 (hEq'.trans hEq_w.symm)
          exact hseq.symm
        · intro hseq; subst hseq; exact ⟨(u, s), ⟨hu, rfl⟩, hEq_w⟩
      have hw_pos_iff : w ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc s₀ (s₀ + 1)) ↔
          (s₀ ≤ s ∧ s ≤ s₀ + 1) := by
        constructor
        · rintro ⟨⟨u', s'⟩, ⟨hu', hs'⟩, hEq'⟩
          dsimp only at hu' hs'
          have hs'2 : s' ∈ Set.Icc (-2 : ℝ) 2 := by
            rcases hs₀ with rfl | rfl <;> exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
          have ⟨_, hseq⟩ := hBicCoordEq hu' hs'2 hu hs2 (hEq'.trans hEq_w.symm)
          exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        · intro hs_sub; exact ⟨(u, s), ⟨hu, hs_sub⟩, hEq_w⟩
      have hSl0 : (sliceLin w) 2 = 0 ↔ s = s₀ := (hZero_sl w hw).trans hw_s₀_iff
      have hSlPos : 0 ≤ (sliceLin w) 2 ↔ (s₀ ≤ s ∧ s ≤ s₀ + 1) := (hPos_sl w hw).trans hw_pos_iff
      rcases hs₀ with rfl | rfl
      · have hLv2 : (L_v w) 2 = - (sliceLin w) 2 := by
          rw [hLv_eq_sl w, if_neg (by norm_num)]
          simp [reflectZ]
        refine ⟨?_, ?_, ?_⟩
        · rw [hLv2, neg_eq_zero, hSl0, hw_S_iff]
          constructor
          · intro h; exact Or.inl h
          · rintro (h | h); exact h; linarith [hs.2]
        · rw [hLv2, hw_O_iff]
          constructor
          · intro h0
            have hle : (sliceLin w) 2 ≤ 0 := by linarith
            rcases lt_or_eq_of_le hle with hlt | heq
            · have hnot : ¬ (-1 ≤ s ∧ s ≤ -1 + 1) := fun hc => by linarith [hSlPos.mpr hc]
              intro hO; exact hnot ⟨le_of_lt hO.1, by linarith [hs.2]⟩
            · have hs_m1 : s = -1 := hSl0.mp heq
              intro hO; linarith [hO.1]
          · intro hnotO
            have hs_le : s ≤ -1 := by
              by_contra hgt; push_neg at hgt
              exact hnotO ⟨hgt, by linarith [hs.2]⟩
            rcases lt_or_eq_of_le hs_le with hlt | heq
            · have hnotPos : ¬ (0 ≤ (sliceLin w) 2) := fun hp => by linarith [(hSlPos.mp hp).1]
              linarith
            · have hz0 : (sliceLin w) 2 = 0 := hSl0.mpr heq
              linarith
        · rw [hLv2, hw_K_iff]
          constructor
          · intro hle
            have hge : 0 ≤ (sliceLin w) 2 := by linarith
            have hc := hSlPos.mp hge
            exact ⟨hc.1, by linarith [hc.2]⟩
          · intro hK
            have hge : 0 ≤ (sliceLin w) 2 := hSlPos.mpr ⟨hK.1, by linarith [hs.2]⟩
            linarith
      · have hLv2 : (L_v w) 2 = (sliceLin w) 2 := by
          rw [hLv_eq_sl w, if_pos rfl]
        refine ⟨?_, ?_, ?_⟩
        · rw [hLv2, hSl0, hw_S_iff]
          constructor
          · intro h; exact Or.inr h
          · rintro (h | h); linarith [hs.1]; exact h
        · rw [hLv2, hSlPos, hw_O_iff]
          constructor
          · intro hc hO; linarith [hc.1, hO.2]
          · intro hnotO
            refine ⟨?_, by linarith [hs.2]⟩
            by_contra hlt; push_neg at hlt
            exact hnotO ⟨by linarith [hs.1], hlt⟩
        · rw [hLv2, hw_K_iff]
          constructor
          · intro hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · have hnot : ¬ (1 ≤ s ∧ s ≤ 1 + 1) := fun hc => by linarith [hSlPos.mpr hc]
              have hs_lt : s < 1 := by
                by_contra hge; push_neg at hge
                exact hnot ⟨hge, by linarith [hs.2]⟩
              exact ⟨by linarith [hs.1], le_of_lt hs_lt⟩
            · have hs1 : s = 1 := hSl0.mp heq
              exact ⟨by linarith, le_of_eq hs1⟩
          · intro hK
            rcases lt_or_eq_of_le hK.2 with hlt | heq
            · have hnotPos : ¬ (0 ≤ (sliceLin w) 2) := fun hp => by linarith [(hSlPos.mp hp).1]
              linarith
            · exact le_of_eq (hSl0.mpr heq)

    have hSign_Lv : ∀ t ∈ N.tets, v ∈ zhTetFinset t →
        (keepB t = true →
          (∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t), 0 ≤ (L_v w) 2) ∧
          0 < (L_v (pecsTetBary N.n t)) 2) ∧
        (keepB t = false →
          ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t), (L_v w) 2 ≤ 0) := by
      intro t ht hv_t
      constructor
      · intro hkeep
        have hb_notK : pecsTetBary N.n t ∉ K_bic := of_decide_eq_true hkeep
        refine ⟨fun w hw => ?_, ?_⟩
        · have hw_star : w ∈ N.closedStar v := ⟨t, ht, hv_t, hw⟩
          have hw_notO : w ∉ O_bic := (((hDich t ht).1 hb_notK) hw).2
          exact (hStarCoord w hw_star).2.1.mpr hw_notO
        · have hb_star : pecsTetBary N.n t ∈ N.closedStar v := ⟨t, ht, hv_t, hBaryMem t⟩
          by_contra hle
          push_neg at hle
          exact hb_notK ((hStarCoord _ hb_star).2.2.mp hle)
      · intro hdrop w hw
        have hb_K : pecsTetBary N.n t ∈ K_bic := by
          by_contra hnot
          have hk : keepB t = true := decide_eq_true hnot
          rw [hk] at hdrop; cases hdrop
        have hw_star : w ∈ N.closedStar v := ⟨t, ht, hv_t, hw⟩
        exact (hStarCoord w hw_star).2.2.mpr (((hDich t ht).2 hb_K).1 hw)

    obtain ⟨hSext_eq, hHalfBall, hBdryExtract⟩ :=
      ax_s4 N keepB v L_v ε hNodupN hCard4N hε hLv0 hInj_Lv hBall_Lv hSign_Lv
    exact ⟨pos_v, ε, hε, hpos_v0, hInj_Lv, hStar_sub_int,
      fun w hw => (hStarCoord w hw).1, hSext_eq, hHalfBall, hBdryExtract⟩

  have hBdry_goal : π_ext '' N_ext.bdryCarrier = N.bdryCarrier ∪ S_bdry := by
    rw [hBdryCarr_ext]
    ext z
    constructor
    · rintro ⟨f, hf_card, hf_len1, hz_f⟩
      have hne_ext : (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
        intro hnil; rw [hnil] at hf_len1; exact Nat.zero_ne_one hf_len1
      obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_ne_nil _ hne_ext
      rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_ext, hf_sub₁_dec⟩
      have hf_sub₁ : f ⊆ zhTetFinset t₁ := of_decide_eq_true hf_sub₁_dec
      rcases List.mem_filter.mp ht₁_ext with ⟨ht₁_N, hkeep₁⟩
      have hb₁_notK : pecsTetBary N.n t₁ ∉ K_bic := of_decide_eq_true hkeep₁
      have hz_t₁ : z ∈ zhSimplexCarrier N.n (zhTetFinset t₁) :=
        ⟨hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub₁ hif))⟩
      have hz_notO : z ∉ O_bic := (((hDich t₁ ht₁_N).1 hb₁_notK) hz_t₁).2
      rcases hMultN f hf_card ⟨t₁, ht₁_N, hf_sub₁⟩ with hLN1 | hLN2
      · exact Or.inl ⟨f, ⟨hf_card, hLN1⟩, hz_f⟩
      · right
        let F_all := N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))
        have hSplit := List.length_eq_length_filter_add keepB (l := F_all)
        have hFiltEq : F_all.filter keepB = T_ext.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          dsimp [F_all, T_ext]
          rw [List.filter_filter, List.filter_filter]
          exact List.filter_congr fun t _ => Bool.and_comm _ _
        rw [hFiltEq, hf_len1] at hSplit
        have hFall_len : F_all.length = 2 := hLN2
        have hDropLen : (F_all.filter (fun x => !keepB x)).length = 1 := by omega
        have hDropNe : F_all.filter (fun x => !keepB x) ≠ [] := by
          intro hnil; rw [hnil] at hDropLen; exact Nat.zero_ne_one hDropLen
        obtain ⟨t₂, ht₂_drop⟩ := List.exists_mem_of_ne_nil _ hDropNe
        rcases List.mem_filter.mp ht₂_drop with ⟨ht₂_Fall, hnot_keep₂⟩
        rcases List.mem_filter.mp ht₂_Fall with ⟨ht₂_N, hf_sub₂_dec⟩
        have hf_sub₂ : f ⊆ zhTetFinset t₂ := of_decide_eq_true hf_sub₂_dec
        have hb₂_K : pecsTetBary N.n t₂ ∈ K_bic := by
          by_contra hnot
          have hk : keepB t₂ = true := decide_eq_true hnot
          rw [hk] at hnot_keep₂; cases hnot_keep₂
        have hz_t₂ : z ∈ zhSimplexCarrier N.n (zhTetFinset t₂) :=
          ⟨hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub₂ hif))⟩
        have hz_K : z ∈ K_bic := ((hDich t₂ ht₂_N).2 hb₂_K).1 hz_t₂
        rw [← hDiff_eq]
        exact ⟨hz_K, hz_notO⟩
    · rintro (⟨f, ⟨hf_card, hLN1⟩, hz_f⟩ | hz_S)
      · have hne_N : (N.tets.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
          intro hnil; rw [hnil] at hLN1; exact Nat.zero_ne_one hLN1
        obtain ⟨t₁, ht₁_filt⟩ := List.exists_mem_of_ne_nil _ hne_N
        rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_N, hf_sub₁_dec⟩
        have hf_sub₁ : f ⊆ zhTetFinset t₁ := of_decide_eq_true hf_sub₁_dec
        have hz_bdryN : z ∈ N.bdryCarrier := ⟨f, ⟨hf_card, hLN1⟩, hz_f⟩
        have hz_t₁ : z ∈ zhSimplexCarrier N.n (zhTetFinset t₁) :=
          ⟨hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub₁ hif))⟩
        have hb₁_notK : pecsTetBary N.n t₁ ∉ K_bic := fun hb_K =>
          Set.disjoint_left.mp hDisj_KB (((hDich t₁ ht₁_N).2 hb_K).1 hz_t₁) hz_bdryN
        have ht₁_ext_filt : t₁ ∈ T_ext.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht₁_N, decide_eq_true hb₁_notK⟩, hf_sub₁_dec⟩
        have hPos : 0 < (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
          List.length_pos_of_mem ht₁_ext_filt
        have hLe : (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length ≤ 1 := by
          rw [← hLN1]
          exact ((List.filter_sublist (l := N.tets) (p := keepB)).filter _).length_le
        have hEq1 : (T_ext.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 :=
          Nat.le_antisymm hLe hPos
        exact ⟨f, hf_card, hEq1, hz_f⟩
      · rcases Set.mem_iUnion.mp hz_S with ⟨j, ⟨u, s₀⟩, ⟨hu, hs₀_mem⟩, rfl⟩
        dsimp only at hu hs₀_mem
        have hs₀ : s₀ = -1 ∨ s₀ = 1 := by simpa using hs₀_mem
        let p := bic_fam j (u, s₀)
        have hp_slice : p ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) := ⟨(u, s₀), ⟨hu, rfl⟩, rfl⟩
        have hp_S : p ∈ S_bdry := hz_S
        have hp_notO : p ∉ O_bic := by rw [← hDiff_eq] at hp_S; exact hp_S.2
        have hp_carr : p ∈ N.carrier := by
          have hs₀_2 : s₀ ∈ Set.Icc (-2 : ℝ) 2 := by
            rcases hs₀ with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
          exact ((hSurf10 j).2.2.2.2.2.2.1 ⟨hu, hs₀_2⟩).1
        have hp_Cext : p ∈ {w : Fin N.n → ℝ | ∃ t ∈ N.tets,
            pecsTetBary N.n t ∉ K_bic ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)} := by
          rw [hCarr_union]; exact ⟨hp_carr, hp_notO⟩
        rcases hp_Cext with ⟨t_p, ht_p, _, hp_tp⟩
        have hEx_pos : ∃ v : Fin N.n, 0 < p v := by
          by_contra hAllLe
          push_neg at hAllLe
          have hAll0 : ∀ i : Fin N.n, p i = 0 := fun i => le_antisymm (hAllLe i) (hp_tp.1 i)
          have hsum := hp_tp.2.1
          simp [hAll0] at hsum
        rcases hEx_pos with ⟨v, hpv⟩
        have hv_tp : v ∈ zhTetFinset t_p := by
          by_contra hnot; linarith [hp_tp.2.2 v hnot]
        have hp_star : p ∈ N.closedStar v := ⟨t_p, ht_p, hv_tp, hp_tp⟩
        have hv_slice : Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) :=
          hSupp j s₀ hs₀ p hp_slice v hpv
        obtain ⟨pos_v, ε, _, _, _, _, hZero_S, _, _, hExtract⟩ :=
          hSliceStarNorm j s₀ hs₀ v hv_slice
        obtain ⟨f, hf_card, _, hp_f, hf_len1⟩ :=
          hExtract p hp_star ((hZero_S p hp_star).mpr hp_S)
        exact ⟨f, hf_card, hf_len1, hp_f⟩

  have hMemBdryExt : ∀ w' : Fin N_ext.n → ℝ,
      w' ∈ N_ext.bdryCarrier ↔ π_ext w' ∈ N.bdryCarrier ∪ S_bdry := by
    intro w'
    rw [← hBdry_goal]
    exact hInj_π.mem_set_image.symm

  have hStarCharts_ext : ∀ v' : Fin N_ext.n, ∃ starPos : Fin N_ext.n → R3,
      let starMap : (Fin N_ext.n → ℝ) → R3 := fun w => ∑ i : Fin N_ext.n, w i • starPos i
      starPos v' = 0 ∧
      Set.InjOn starMap (N_ext.closedStar v') ∧
      ((∀ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' → v' ∉ f') →
        ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap '' N_ext.closedStar v') ∧
      ((∃ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' ∧ v' ∈ f') →
        (∀ w' ∈ N_ext.closedStar v', 0 ≤ (starMap w') 2) ∧
        (∀ w' ∈ N_ext.closedStar v', (starMap w') 2 = 0 ↔ w' ∈ N_ext.bdryCarrier) ∧
        ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap '' N_ext.closedStar v') := by
    intro v'
    let v : Fin N.n := ι_ext v'
    have hv_Vext : v ∈ T_ext.toFinset.biUnion zhTetFinset := by
      rw [← hImg_univ]; exact Finset.mem_image_of_mem ι_ext (Finset.mem_univ v')
    rcases Finset.mem_biUnion.mp hv_Vext with ⟨t_v, ht_v_fin, hv_tv⟩
    have ht_v_ext : t_v ∈ T_ext := List.mem_toFinset.mp ht_v_fin
    rcases List.mem_filter.mp ht_v_ext with ⟨ht_v_N, hkeep_tv⟩
    have hev_starN : Pi.single v (1 : ℝ) ∈ N.closedStar v :=
      ⟨t_v, ht_v_N, hv_tv, hSingleSimp hv_tv⟩
    have hev_notO : Pi.single v (1 : ℝ) ∉ O_bic :=
      (((hDich t_v ht_v_N).1 (of_decide_eq_true hkeep_tv)) (hSingleSimp hv_tv)).2

    by_cases hv_S : Pi.single v (1 : ℝ) ∈ S_bdry
    · rcases Set.mem_iUnion.mp hv_S with ⟨j, ⟨u, s₀⟩, ⟨hu, hs₀_mem⟩, hev_eq⟩
      dsimp only at hu hs₀_mem
      have hs₀ : s₀ = -1 ∨ s₀ = 1 := by simpa using hs₀_mem
      have hv_slice : Pi.single v (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) :=
        ⟨(u, s₀), ⟨hu, rfl⟩, hev_eq⟩
      obtain ⟨pos_v, ε, hε, hpos_v0, hInj_Lv, hStar_sub_int, hZero_S, hSext_eq, hHalfBall, hExtract⟩ :=
        hSliceStarNorm j s₀ hs₀ v hv_slice
      let L_v := mkStarLin N.n pos_v
      let starPos_ext : Fin N_ext.n → R3 := fun i => pos_v (ι_ext i)
      let starMap_ext : (Fin N_ext.n → ℝ) → R3 := fun w' => ∑ i : Fin N_ext.n, w' i • starPos_ext i
      have hMapEq : ∀ w' : Fin N_ext.n → ℝ, starMap_ext w' = L_v (π_ext w') :=
        fun w' => hPullStarMap pos_v w'
      have hImgStar : starMap_ext '' N_ext.closedStar v' =
          L_v '' {w : Fin N.n → ℝ | ∃ t ∈ T_ext,
            v ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)} := by
        have h1 : starMap_ext = L_v ∘ π_ext := funext hMapEq
        rw [h1, Set.image_comp, hStar_ext v']
      refine ⟨starPos_ext, hpos_v0, ?_, ?_, ?_⟩
      · intro w₁' hw₁' w₂' hw₂' hEq
        change starMap_ext w₁' = starMap_ext w₂' at hEq
        rw [hMapEq w₁', hMapEq w₂'] at hEq
        have hw₁_N : π_ext w₁' ∈ N.closedStar v := by
          have hm : π_ext w₁' ∈ π_ext '' N_ext.closedStar v' := Set.mem_image_of_mem _ hw₁'
          rw [hStar_ext v', hSext_eq] at hm; exact hm.1
        have hw₂_N : π_ext w₂' ∈ N.closedStar v := by
          have hm : π_ext w₂' ∈ π_ext '' N_ext.closedStar v' := Set.mem_image_of_mem _ hw₂'
          rw [hStar_ext v', hSext_eq] at hm; exact hm.1
        exact hInj_π (hInj_Lv hw₁_N hw₂_N hEq)
      · intro hNoBdry
        exfalso
        have hLv_ev0 : (L_v (Pi.single v 1)) 2 = 0 := by
          rw [hStarLinSingle, hpos_v0]; simp [PiLp.zero_apply]
        obtain ⟨f, hf_card, hv_f, _, hf_len1⟩ := hExtract (Pi.single v 1) hev_starN hLv_ev0
        obtain ⟨f', hf'_bdry, hf'_img⟩ := hLiftBdryFace f hf_card hf_len1
        rw [← hf'_img] at hv_f
        rcases Finset.mem_image.mp hv_f with ⟨u', hu'_f', hEq_u⟩
        exact hNoBdry f' hf'_bdry (hInj_ι hEq_u ▸ hu'_f')
      · intro _
        refine ⟨fun w' hw' => ?_, fun w' hw' => ?_, ε, hε, ?_⟩
        · change 0 ≤ (starMap_ext w') 2
          rw [hMapEq w']
          have hm : π_ext w' ∈ π_ext '' N_ext.closedStar v' := Set.mem_image_of_mem _ hw'
          rw [hStar_ext v', hSext_eq] at hm
          exact hm.2
        · change (starMap_ext w') 2 = 0 ↔ w' ∈ N_ext.bdryCarrier
          rw [hMapEq w', hMemBdryExt w']
          have hm : π_ext w' ∈ π_ext '' N_ext.closedStar v' := Set.mem_image_of_mem _ hw'
          rw [hStar_ext v', hSext_eq] at hm
          have hnotBdryN : π_ext w' ∉ N.bdryCarrier := (hStar_sub_int hm.1).2
          rw [hZero_S (π_ext w') hm.1]
          constructor
          · intro hS; exact Or.inr hS
          · rintro (hB | hS); exact False.elim (hnotBdryN hB); exact hS
        · rw [hImgStar]; exact hHalfBall
    · have hv_notK : Pi.single v (1 : ℝ) ∉ K_bic := by
        rw [hK_union]; rintro (hO | hS); exact hev_notO hO; exact hv_S hS
      have hAllKeep : ∀ t ∈ N.tets, v ∈ zhTetFinset t → keepB t = true := by
        intro t ht hv_t
        refine decide_eq_true (fun hb_K => ?_)
        exact hv_notK (((hDich t ht).2 hb_K).1 (hSingleSimp hv_t))
      have hStar_full : π_ext '' N_ext.closedStar v' = N.closedStar v := by
        rw [hStar_ext v']
        ext w
        constructor
        · rintro ⟨t, ht_ext, hv_t, hw_t⟩
          exact ⟨t, (List.mem_filter.mp ht_ext).1, hv_t, hw_t⟩
        · rintro ⟨t, ht_N, hv_t, hw_t⟩
          exact ⟨t, List.mem_filter.mpr ⟨ht_N, hAllKeep t ht_N hv_t⟩, hv_t, hw_t⟩
      have hBdryVert_iff :
          (∃ f' : Finset (Fin N_ext.n), N_ext.isBdryFace f' ∧ v' ∈ f') ↔
          (∃ f : Finset (Fin N.n), N.isBdryFace f ∧ v ∈ f) := by
        constructor
        · rintro ⟨f', hf'_bdry, hv'_f'⟩
          have hev'_bdry : Pi.single v' (1 : ℝ) ∈ N_ext.bdryCarrier :=
            ⟨f', hf'_bdry, hSingleSimp hv'_f'⟩
          have hev_mem : Pi.single v (1 : ℝ) ∈ N.bdryCarrier ∪ S_bdry := by
            rw [← hPushSingle v']; exact (hMemBdryExt _).mp hev'_bdry
          rcases hev_mem with ⟨f, hf_bdry, hev_f⟩ | hS
          · refine ⟨f, hf_bdry, ?_⟩
            by_contra hnot
            have h10 := hev_f.2.2 v hnot
            simp [Pi.single_eq_same] at h10
          · exact False.elim (hv_S hS)
        · rintro ⟨f, hf_bdry, hv_f⟩
          have hev_bdryN : Pi.single v (1 : ℝ) ∈ N.bdryCarrier :=
            ⟨f, hf_bdry, hSingleSimp hv_f⟩
          have hev'_bdry : Pi.single v' (1 : ℝ) ∈ N_ext.bdryCarrier := by
            apply (hMemBdryExt _).mpr
            rw [hPushSingle v']
            exact Or.inl hev_bdryN
          rcases hev'_bdry with ⟨f', hf'_bdry, hev'_f'⟩
          refine ⟨f', hf'_bdry, ?_⟩
          by_contra hnot
          have h10 := hev'_f'.2.2 v' hnot
          simp [Pi.single_eq_same] at h10

      obtain ⟨starPos_N, hv0_N, hInj_N, hInt_N, hBdry_N⟩ := hStarChartsN v
      let L_N := mkStarLin N.n starPos_N
      let starPos_ext : Fin N_ext.n → R3 := fun i => starPos_N (ι_ext i)
      let starMap_ext : (Fin N_ext.n → ℝ) → R3 := fun w' => ∑ i : Fin N_ext.n, w' i • starPos_ext i
      have hMapEq : ∀ w' : Fin N_ext.n → ℝ, starMap_ext w' = L_N (π_ext w') :=
        fun w' => hPullStarMap starPos_N w'
      have hImgStar : starMap_ext '' N_ext.closedStar v' = L_N '' N.closedStar v := by
        have h1 : starMap_ext = L_N ∘ π_ext := funext hMapEq
        rw [h1, Set.image_comp, hStar_full]
      refine ⟨starPos_ext, hv0_N, ?_, ?_, ?_⟩
      · intro w₁' hw₁' w₂' hw₂' hEq
        change starMap_ext w₁' = starMap_ext w₂' at hEq
        rw [hMapEq w₁', hMapEq w₂'] at hEq
        have hw₁_N : π_ext w₁' ∈ N.closedStar v := by
          rw [← hStar_full]; exact Set.mem_image_of_mem _ hw₁'
        have hw₂_N : π_ext w₂' ∈ N.closedStar v := by
          rw [← hStar_full]; exact Set.mem_image_of_mem _ hw₂'
        exact hInj_π (hInj_N hw₁_N hw₂_N hEq)
      · intro hNoBdry_ext
        have hNoBdry_N : ∀ f : Finset (Fin N.n), N.isBdryFace f → v ∉ f := by
          intro f hf hv_f
          rcases hBdryVert_iff.mpr ⟨f, hf, hv_f⟩ with ⟨f', hf', hv'_f'⟩
          exact hNoBdry_ext f' hf' hv'_f'
        obtain ⟨ε, hε, hBall_N⟩ := hInt_N hNoBdry_N
        exact ⟨ε, hε, by rw [hImgStar]; exact hBall_N⟩
      · intro hExBdry_ext
        have hExBdry_N : ∃ f : Finset (Fin N.n), N.isBdryFace f ∧ v ∈ f :=
          hBdryVert_iff.mp hExBdry_ext
        obtain ⟨hPos_N, hZero_N, ε, hε, hHalfBall_N⟩ := hBdry_N hExBdry_N
        rcases hExBdry_N with ⟨f_v, hfv_bdry, hv_fv⟩
        have hev_bdryN : Pi.single v (1 : ℝ) ∈ N.bdryCarrier :=
          ⟨f_v, hfv_bdry, hSingleSimp hv_fv⟩
        have hDisj_star_S : Disjoint (N.closedStar v) S_bdry := by
          rw [Set.disjoint_left]
          rintro w ⟨t, ht, hv_t, hw_t⟩ hw_S
          rcases Set.mem_iUnion.mp hw_S with ⟨j, ⟨u_s, s₀⟩, ⟨hu_s, hs₀_mem⟩, hEq_w⟩
          dsimp only at hu_s hs₀_mem
          have hs₀ : s₀ = -1 ∨ s₀ = 1 := by simpa using hs₀_mem
          have hEx_pos : ∃ u : Fin N.n, 0 < w u := by
            by_contra hAllLe
            push_neg at hAllLe
            have hAll0 : ∀ i : Fin N.n, w i = 0 := fun i => le_antisymm (hAllLe i) (hw_t.1 i)
            have hsum := hw_t.2.1
            simp [hAll0] at hsum
          rcases hEx_pos with ⟨u, hwu⟩
          have hu_t : u ∈ zhTetFinset t := by
            by_contra hnot; linarith [hw_t.2.2 u hnot]
          have hu_slice : Pi.single u (1 : ℝ) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ {s₀}) :=
            hSupp j s₀ hs₀ w ⟨(u_s, s₀), ⟨hu_s, rfl⟩, hEq_w⟩ u hwu
          obtain ⟨_, _, _, _, _, hStar_u_int, _, _, _, _⟩ :=
            hSliceStarNorm j s₀ hs₀ u hu_slice
          have hev_star_u : Pi.single v (1 : ℝ) ∈ N.closedStar u :=
            ⟨t, ht, hu_t, hSingleSimp hv_t⟩
          exact (hStar_u_int hev_star_u).2 hev_bdryN
        refine ⟨fun w' hw' => ?_, fun w' hw' => ?_, ε, hε, ?_⟩
        · change 0 ≤ (starMap_ext w') 2
          rw [hMapEq w']
          have hw_N : π_ext w' ∈ N.closedStar v := by
            rw [← hStar_full]; exact Set.mem_image_of_mem _ hw'
          exact hPos_N (π_ext w') hw_N
        · change (starMap_ext w') 2 = 0 ↔ w' ∈ N_ext.bdryCarrier
          rw [hMapEq w', hMemBdryExt w']
          have hw_N : π_ext w' ∈ N.closedStar v := by
            rw [← hStar_full]; exact Set.mem_image_of_mem _ hw'
          have hnotS : π_ext w' ∉ S_bdry := Set.disjoint_left.mp hDisj_star_S hw_N
          have hZ : (L_N (π_ext w')) 2 = 0 ↔ π_ext w' ∈ N.bdryCarrier := hZero_N (π_ext w') hw_N
          rw [hZ]
          constructor
          · intro hB; exact Or.inl hB
          · rintro (hB | hS); exact hB; exact False.elim (hnotS hS)
        · rw [hImgStar]; exact hHalfBall_N

  have hCarr_goal : π_ext '' N_ext.carrier = N.carrier \ O_bic := by
    rw [hCarr_ext]
    have hSetEq : {w : Fin N.n → ℝ | ∃ t ∈ List.filter keepB N.tets,
        w ∈ zhSimplexCarrier N.n (zhTetFinset t)} =
      {w : Fin N.n → ℝ | ∃ t ∈ N.tets,
        pecsTetBary N.n t ∉ K_bic ∧ w ∈ zhSimplexCarrier N.n (zhTetFinset t)} := by
      ext w
      simp only [Set.mem_ofPred_eq, List.mem_filter, keepB, decide_eq_true_eq, and_assoc]
    rw [hSetEq]; exact hCarr_union

  refine ⟨N_ext, π_ext, ?_, hInj_π.injOn, hCarr_goal, hBdry_goal⟩
  exact ⟨hNext_ne, hNodup_ext, hCard4_ext, hVert_ext, hMult_ext, hNoClash_ext, hStarCharts_ext⟩


theorem ssbc_iterated_edge_bisect_functional_osc : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (δ : ℝ),
      IsSSBCCombStarAffineMan3 M →
      0 < δ →
      ∃ (M_fine : ZHCombMan3) (π_fine : (Fin M_fine.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
        IsSSBCCombStarAffineMan3 M_fine ∧
        Set.InjOn π_fine M_fine.carrier ∧
        π_fine '' M_fine.carrier = M.carrier ∧
        π_fine '' M_fine.bdryCarrier = M.bdryCarrier ∧
        (∀ t ∈ M_fine.tets,
          ∀ w₁ ∈ zhSimplexCarrier M_fine.n (zhTetFinset t),
          ∀ w₂ ∈ zhSimplexCarrier M_fine.n (zhTetFinset t),
            |pecsLinEval u (π_fine w₁) - pecsLinEval u (π_fine w₂)| < δ) :=
by
  classical
  intro M u δ hM hδ

  
  
  
  have hAB : ∀ (K : ZHCombMan3) (a b : Fin K.n),
      IsSSBCCombStarAffineMan3 K →
      a ≠ b →
      (∃ t₀ ∈ K.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) →
      let K' := fc1iMidBisect K a b
      let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      K'.tets ≠ [] ∧
      (K'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
      (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      (∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ p q r : Fin K'.n,
        ¬ (zhTetHasOrientedFace t₁' p q r = true ∧ zhTetHasOrientedFace t₂' p q r = true)) ∧
      (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ ¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f ∧
          (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)))) ∧
      Set.InjOn π_mid K'.carrier ∧
      π_mid '' K'.carrier = K.carrier ∧
      π_mid '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ v₀ : Fin K.n,
        π_mid '' K'.closedStar (Fin.castSucc v₀) ⊆ K.closedStar v₀ ∧
        {z ∈ K.closedStar v₀ | (1 / 2 : ℝ) ≤ z v₀} ⊆ π_mid '' K'.closedStar (Fin.castSucc v₀)) ∧
      π_mid '' K'.closedStar (Fin.last K.n) =
        {z : Fin K.n → ℝ | ∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
          z ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
    intro K a b hK hab hab_tet
    rcases hK with ⟨hNe, hNodup, hCard4, hVert, hMult, hNoClash, _⟩
    let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
    let m : Fin (K.n + 1) := Fin.last K.n
    let emit : Fin K.n × Fin K.n × Fin K.n × Fin K.n →
        List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
      fun t =>
        if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
        else
          [fc1iMapTet4 Fin.castSucc t]
    let K' : ZHCombMan3 := ⟨K.n + 1, K.tets.flatMap emit⟩
    change
      K'.tets ≠ [] ∧
      (K'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
      (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      (∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ p q r : Fin K'.n,
        ¬ (zhTetHasOrientedFace t₁' p q r = true ∧ zhTetHasOrientedFace t₂' p q r = true)) ∧
      (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ ¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f ∧
          (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)))) ∧
      Set.InjOn π_mid K'.carrier ∧
      π_mid '' K'.carrier = K.carrier ∧
      π_mid '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ v₀ : Fin K.n,
        π_mid '' K'.closedStar (Fin.castSucc v₀) ⊆ K.closedStar v₀ ∧
        {z ∈ K.closedStar v₀ | (1 / 2 : ℝ) ≤ z v₀} ⊆ π_mid '' K'.closedStar (Fin.castSucc v₀)) ∧
      π_mid '' K'.closedStar (Fin.last K.n) =
        {z : Fin K.n → ℝ | ∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
          z ∈ zhSimplexCarrier K.n (zhTetFinset t)}

    have hInj_cast : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n

    have hInj_rep : ∀ target : Fin K.n, Function.Injective (fc1iRepVert target) := by
      intro target x y hxy
      dsimp [fc1iRepVert] at hxy
      split_ifs at hxy with hx hy hy
      · rw [hx, hy]
      · exact False.elim ((Fin.castSucc_ne_last y) hxy.symm)
      · exact False.elim ((Fin.castSucc_ne_last x) hxy)
      · exact hInj_cast hxy

    have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
        (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
        zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
      intro m₁ m₂ g t
      simp [zhTetFinset, fc1iMapTet4]

    have hEvenCycleInj : ∀ {m₁ m₂ : ℕ} {g : Fin m₁ → Fin m₂}, Function.Injective g →
        ∀ x y z p q r : Fin m₁,
          zhEvenCycle3 (g x) (g y) (g z) (g p) (g q) (g r) = zhEvenCycle3 x y z p q r := by
      intro m₁ m₂ g hg x y z p q r
      simp only [zhEvenCycle3, hg.eq_iff]

    have hOriMapInj : ∀ {m₁ m₂ : ℕ} {g : Fin m₁ → Fin m₂}, Function.Injective g →
        ∀ (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (p q r : Fin m₁),
          zhTetHasOrientedFace (fc1iMapTet4 g t) (g p) (g q) (g r) =
            zhTetHasOrientedFace t p q r := by
      intro m₁ m₂ g hg t p q r
      simp only [zhTetHasOrientedFace, fc1iMapTet4, hEvenCycleInj hg]

    have hRepImage : ∀ (S : Finset (Fin K.n)) (target : Fin K.n), target ∈ S →
        S.image (fc1iRepVert target) = insert m ((S.erase target).image Fin.castSucc) := by
      intro S target htar
      ext u
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, fc1iRepVert]
      constructor
      · rintro ⟨x, hxS, hEq⟩
        rw [← hEq]
        by_cases hxt : x = target
        · rw [if_pos hxt]; exact Or.inl rfl
        · rw [if_neg hxt]; exact Or.inr ⟨x, ⟨hxt, hxS⟩, rfl⟩
      · rintro (rfl | ⟨x, ⟨hxt, hxS⟩, rfl⟩)
        · exact ⟨target, htar, if_pos rfl⟩
        · exact ⟨x, hxS, if_neg hxt⟩

    have hLastNotCastImg : ∀ (S : Finset (Fin K.n)), m ∉ S.image Fin.castSucc := by
      intro S hm
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx

    have hCastMemCastImg : ∀ (S : Finset (Fin K.n)) (x : Fin K.n),
        Fin.castSucc x ∈ S.image Fin.castSucc ↔ x ∈ S :=
      fun S x => hInj_cast.mem_finset_image

    have hLastMemRepImg : ∀ (S : Finset (Fin K.n)) (target : Fin K.n),
        target ∈ S → m ∈ S.image (fc1iRepVert target) := by
      intro S target htar
      rw [hRepImage S target htar]
      exact Finset.mem_insert_self _ _

    have hCastMemRepImg : ∀ (S : Finset (Fin K.n)) (target x : Fin K.n), target ∈ S →
        (Fin.castSucc x ∈ S.image (fc1iRepVert target) ↔ x ∈ S ∧ x ≠ target) := by
      intro S target x htar
      have hne_m : Fin.castSucc x ≠ m := Fin.castSucc_ne_last x
      rw [hRepImage S target htar, Finset.mem_insert]
      simp only [hne_m, false_or, hCastMemCastImg, Finset.mem_erase, and_comm]

    have hNoBothAB : ∀ t ∈ K.tets, ∀ t' ∈ emit t,
        ¬ (Fin.castSucc a ∈ zhTetFinset t' ∧ Fin.castSucc b ∈ zhTetFinset t') := by
      intro t _ t' ht'
      dsimp [emit] at ht'
      split_ifs at ht' with hsplit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
        rcases ht' with rfl | rfl
        · rw [hMapTetFinset, hCastMemRepImg _ b a hsplit.2, hCastMemRepImg _ b b hsplit.2]
          rintro ⟨_, _, hne⟩; exact hne rfl
        · rw [hMapTetFinset, hCastMemRepImg _ a a hsplit.1, hCastMemRepImg _ a b hsplit.1]
          rintro ⟨⟨_, hne⟩, _⟩; exact hne rfl
      · simp only [List.mem_singleton] at ht'
        subst ht'
        rw [hMapTetFinset, hCastMemCastImg, hCastMemCastImg]
        exact hsplit

    have hC1 : K'.tets ≠ [] := by
      obtain ⟨t₁, ht₁⟩ := List.exists_mem_of_ne_nil K.tets hNe
      intro hEmpty
      have hmem : fc1iMapTet4 (if a ∈ zhTetFinset t₁ ∧ b ∈ zhTetFinset t₁ then fc1iRepVert b else Fin.castSucc) t₁ ∈ K'.tets := by
        rw [List.mem_flatMap]
        refine ⟨t₁, ht₁, ?_⟩
        dsimp [emit]
        split_ifs <;> simp
      rw [hEmpty] at hmem
      nomatch hmem

    have hC3 : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := by
      intro t' ht'
      rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht, ht'_em⟩
      dsimp [emit] at ht'_em
      split_ifs at ht'_em with hsplit
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
        rcases ht'_em with rfl | rfl
        · rw [hMapTetFinset, Finset.card_image_of_injective _ (hInj_rep b), hCard4 t ht]
        · rw [hMapTetFinset, Finset.card_image_of_injective _ (hInj_rep a), hCard4 t ht]
      · simp only [List.mem_singleton] at ht'_em
        subst ht'_em
        rw [hMapTetFinset, Finset.card_image_of_injective _ hInj_cast, hCard4 t ht]

    have hTetsNodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup
    have hTetSetInj : ∀ {t₁ t₂}, t₁ ∈ K.tets → t₂ ∈ K.tets →
        zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
      fun ht₁ ht₂ hEq => (List.nodup_map_iff_inj_on hTetsNodup).mp hNodup _ ht₁ _ ht₂ hEq

    have hParentEqOfChild : ∀ {t₁ t₂}, t₁ ∈ K.tets → t₂ ∈ K.tets →
        ∀ S', S' ∈ (emit t₁).map zhTetFinset → S' ∈ (emit t₂).map zhTetFinset →
          zhTetFinset t₁ = zhTetFinset t₂ := by
      intro t₁ t₂ _ _ S' hS1 hS2
      dsimp [emit] at hS1 hS2
      split_ifs at hS1 with hs1 <;> split_ifs at hS2 with hs2
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hMapTetFinset] at hS1 hS2
        rcases hS1 with rfl | rfl <;> rcases hS2 with hEq | hEq
        · ext x
          by_cases hxb : x = b
          · subst hxb; exact ⟨fun _ => hs2.2, fun _ => hs1.2⟩
          · have h1 := hCastMemRepImg (zhTetFinset t₁) b x hs1.2
            have h2 := hCastMemRepImg (zhTetFinset t₂) b x hs2.2
            rw [hEq] at h1
            exact ⟨fun hx => (h2.mp (h1.mpr ⟨hx, hxb⟩)).1,
                   fun hx => (h1.mp (h2.mpr ⟨hx, hxb⟩)).1⟩
        · exfalso
          have ha_mem : Fin.castSucc a ∈ (zhTetFinset t₁).image (fc1iRepVert b) :=
            (hCastMemRepImg _ b a hs1.2).mpr ⟨hs1.1, hab⟩
          rw [hEq, hCastMemRepImg _ a a hs2.1] at ha_mem
          exact ha_mem.2 rfl
        · exfalso
          have ha_mem : Fin.castSucc a ∈ (zhTetFinset t₂).image (fc1iRepVert b) :=
            (hCastMemRepImg _ b a hs2.2).mpr ⟨hs2.1, hab⟩
          rw [← hEq, hCastMemRepImg _ a a hs1.1] at ha_mem
          exact ha_mem.2 rfl
        · ext x
          by_cases hxa : x = a
          · subst hxa; exact ⟨fun _ => hs2.1, fun _ => hs1.1⟩
          · have h1 := hCastMemRepImg (zhTetFinset t₁) a x hs1.1
            have h2 := hCastMemRepImg (zhTetFinset t₂) a x hs2.1
            rw [hEq] at h1
            exact ⟨fun hx => (h2.mp (h1.mpr ⟨hx, hxa⟩)).1,
                   fun hx => (h1.mp (h2.mpr ⟨hx, hxa⟩)).1⟩
      · exfalso
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hMapTetFinset] at hS1 hS2
        have hm2 : m ∉ S' := by rw [hS2]; exact hLastNotCastImg _
        rcases hS1 with rfl | rfl
        · exact hm2 (hLastMemRepImg _ b hs1.2)
        · exact hm2 (hLastMemRepImg _ a hs1.1)
      · exfalso
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hMapTetFinset] at hS1 hS2
        have hm1 : m ∉ S' := by rw [hS1]; exact hLastNotCastImg _
        rcases hS2 with hEq | hEq <;> rw [hEq] at hm1
        · exact hm1 (hLastMemRepImg _ b hs2.2)
        · exact hm1 (hLastMemRepImg _ a hs2.1)
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hMapTetFinset] at hS1 hS2
        rw [hS1] at hS2
        ext x
        rw [← hCastMemCastImg (zhTetFinset t₁) x, ← hCastMemCastImg (zhTetFinset t₂) x, hS2]

    have hC2 : (K'.tets.map zhTetFinset).Nodup := by
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t _
        dsimp [emit]
        split_ifs with hsplit
        · simp [hMapTetFinset]
          intro hEq
          have ha_mem : Fin.castSucc a ∈ (zhTetFinset t).image (fc1iRepVert b) :=
            (hCastMemRepImg _ b a hsplit.2).mpr ⟨hsplit.1, hab⟩
          rw [hEq, hCastMemRepImg _ a a hsplit.1] at ha_mem
          exact ha_mem.2 rfl
        · simp
      · refine hTetsNodup.pairwise_of_forall_ne fun t₁ ht₁ t₂ ht₂ hne S' hS1 hS2 => ?_
        exact hne (hTetSetInj ht₁ ht₂ (hParentEqOfChild ht₁ ht₂ S' hS1 hS2))

    have hC4 : ∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := by
      intro v'
      refine Fin.lastCases ?_ ?_ v'
      · rcases hab_tet with ⟨t₀, ht₀, ha₀, hb₀⟩
        refine ⟨fc1iMapTet4 (fc1iRepVert b) t₀, ?_, ?_⟩
        · rw [List.mem_flatMap]
          exact ⟨t₀, ht₀, by dsimp [emit]; rw [if_pos ⟨ha₀, hb₀⟩]; simp⟩
        · rw [hMapTetFinset]
          exact hLastMemRepImg _ b hb₀
      · intro v
        rcases hVert v with ⟨t, ht, hv⟩
        by_cases hsplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · by_cases hvb : v = b
          · subst hvb
            refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_⟩
            · rw [List.mem_flatMap]
              exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsplit]; simp⟩
            · rw [hMapTetFinset, hCastMemRepImg _ a v hsplit.1]
              exact ⟨hv, hab.symm⟩
          · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_⟩
            · rw [List.mem_flatMap]
              exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsplit]; simp⟩
            · rw [hMapTetFinset, hCastMemRepImg _ b v hsplit.2]
              exact ⟨hv, hvb⟩
        · refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
          · rw [List.mem_flatMap]
            exact ⟨t, ht, by dsimp [emit]; rw [if_neg hsplit]; simp⟩
          · rw [hMapTetFinset, hCastMemCastImg]
            exact hv

    have hFilterLenSum : ∀ {α : Type} (L : List α) (p : α → Bool),
        (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
      intro α L p
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        by_cases hp : p hd = true
        · simp [List.filter_cons, hp, ih, Nat.add_comm]
        · simp [List.filter_cons, hp, ih]

    have hFlatMapFilterLen : ∀ {α β : Type} (L : List α) (g : α → List β) (p : β → Bool),
        ((L.flatMap g).filter p).length = (L.map (fun x => ((g x).filter p).length)).sum := by
      intro α β L g p
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

    have hSumTwoNeOne : ∀ {α : Type} (L : List α) (p : α → Bool),
        (L.map (fun x => if p x then 2 else 0)).sum ≠ 1 := by
      intro α L p
      have hEven : ∃ k, (L.map (fun x => if p x then 2 else 0)).sum = 2 * k := by
        induction L with
        | nil => exact ⟨0, rfl⟩
        | cons hd tl ih =>
          rcases ih with ⟨k, hk⟩
          by_cases hp : p hd = true
          · refine ⟨k + 1, ?_⟩; simp [hp, hk]; omega
          · refine ⟨k, ?_⟩; simp [hp, hk]
      rcases hEven with ⟨k, hk⟩
      omega

    have hNodupUniqueSumTwo : ∀ (q : Finset (Fin K.n)) (t₀ : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        t₀ ∈ K.tets → zhTetFinset t₀ = q →
        (K.tets.map (fun t => if decide (zhTetFinset t = q) then 2 else 0)).sum = 2 := by
      intro q t₀ ht₀ hq
      have hGen : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
          (L.map zhTetFinset).Nodup → t₀ ∈ L →
          (L.map (fun t => if decide (zhTetFinset t = q) then 2 else 0)).sum = 2 := by
        intro L hLNodup ht₀L
        induction L with
        | nil => cases ht₀L
        | cons hd tl ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hLNodup
          rcases List.mem_cons.mp ht₀L with rfl | htl
          · have hZero : ∀ t ∈ tl, (if decide (zhTetFinset t = q) then 2 else 0) = 0 := by
              intro t ht
              have hne : zhTetFinset t ≠ q := by
                intro hEq
                exact hLNodup.1 ⟨t, ht, hEq.trans hq.symm⟩
              simp [hne]
            simp only [List.map_cons, hq, decide_true, ↓reduceIte, List.sum_cons]
            have hMap0 : tl.map (fun t => if decide (zhTetFinset t = q) then 2 else 0) =
                tl.map (fun _ => 0) := List.map_congr_left hZero
            rw [hMap0, List.sum_map_zero]
            rfl
          · have hne_hd : zhTetFinset hd ≠ q := by
              intro hEq
              exact hLNodup.1 ⟨t₀, htl, hq.trans hEq.symm⟩
            simp only [List.map_cons, hne_hd, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.sum_cons, Nat.zero_add]
            exact ih hLNodup.2 htl
      exact hGen K.tets hNodup ht₀

    have hFaceClass : ∀ (f' : Finset (Fin K'.n)), f'.card = 3 →
        let mult' := (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length
        (Fin.castSucc a ∈ f' ∧ Fin.castSucc b ∈ f' ∧ mult' = 0 ∧ ¬ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t')) ∨
        (m ∉ f' ∧ ∃ f : Finset (Fin K.n), f.card = 3 ∧ ¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc ∧
          mult' = (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length ∧
          ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ↔ (∃ t ∈ K.tets, f ⊆ zhTetFinset t))) ∨
        (m ∈ f' ∧ ∃ f : Finset (Fin K.n), f.card = 3 ∧ a ∈ f ∧ b ∈ f ∧
          (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)) ∧
          mult' = (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length ∧
          ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ↔ (∃ t ∈ K.tets, f ⊆ zhTetFinset t))) ∨
        (m ∈ f' ∧ Fin.castSucc a ∉ f' ∧ Fin.castSucc b ∉ f' ∧
          mult' ≠ 1 ∧ ((∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') → mult' = 2)) := by
      intro f' hf'3
      let f_old : Finset (Fin K.n) := Finset.univ.filter (fun x => Fin.castSucc x ∈ f')
      have hCastMemOld : ∀ x : Fin K.n, x ∈ f_old ↔ Fin.castSucc x ∈ f' := by
        intro x; simp [f_old]
      by_cases hab_old : a ∈ f_old ∧ b ∈ f_old
      · left
        have ha_f' : Fin.castSucc a ∈ f' := (hCastMemOld a).mp hab_old.1
        have hb_f' : Fin.castSucc b ∈ f' := (hCastMemOld b).mp hab_old.2
        have hNoSub : ¬ ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := by
          rintro ⟨t', ht', hsub⟩
          rw [List.mem_flatMap] at ht'
          rcases ht' with ⟨t, ht, ht'_em⟩
          exact hNoBothAB t ht t' ht'_em ⟨hsub ha_f', hsub hb_f'⟩
        refine ⟨ha_f', hb_f', ?_, hNoSub⟩
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t' ht'
        simp only [decide_eq_true_eq]
        exact fun hsub => hNoSub ⟨t', ht', hsub⟩
      · by_cases hm_f' : m ∈ f'
        · have hf'_eq : f' = insert m (f_old.image Fin.castSucc) := by
            ext u
            refine Fin.lastCases ?_ ?_ u
            · simp [m, hm_f']
            · intro x
              simp [m, Fin.castSucc_ne_last x, hCastMemCastImg, hCastMemOld]
          have hf_old_card : f_old.card = 2 := by
            have hc := congrArg Finset.card hf'_eq
            rw [hf'3, Finset.card_insert_of_notMem (hLastNotCastImg f_old),
                Finset.card_image_of_injective _ hInj_cast] at hc
            omega
          by_cases ha_old : a ∈ f_old
          · have hb_not : b ∉ f_old := fun hb => hab_old ⟨ha_old, hb⟩
            let f : Finset (Fin K.n) := insert b f_old
            have hf_card : f.card = 3 := by
              rw [Finset.card_insert_of_notMem hb_not, hf_old_card]
            have ha_f : a ∈ f := Finset.mem_insert_of_mem ha_old
            have hb_f : b ∈ f := Finset.mem_insert_self b f_old
            have hf'_rep : f' = f.image (fc1iRepVert b) := by
              rw [hRepImage f b hb_f, Finset.erase_insert hb_not, hf'_eq]
            have hPerTet : ∀ t ∈ K.tets,
                ((emit t).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
                  if decide (f ⊆ zhTetFinset t) then 1 else 0 := by
              intro t _
              dsimp [emit]
              by_cases hsplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
              · rw [if_pos hsplit]
                have hSub1 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) ↔ f ⊆ zhTetFinset t := by
                  rw [hf'_rep, hMapTetFinset, Finset.image_subset_image_iff (hInj_rep b)]
                have hNot2 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := by
                  intro hsub2
                  have ha_in : Fin.castSucc a ∈ f' := (hCastMemOld a).mp ha_old
                  have ha_t2 := hsub2 ha_in
                  rw [hMapTetFinset, hCastMemRepImg _ a a hsplit.1] at ha_t2
                  exact ha_t2.2 rfl
                by_cases hfS : f ⊆ zhTetFinset t
                · simp [hSub1.mpr hfS, hNot2, hfS]
                · have hs1 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := fun h => hfS (hSub1.mp h)
                  simp [hs1, hNot2, hfS]
              · rw [if_neg hsplit]
                have hf_not : ¬ (f ⊆ zhTetFinset t) := fun h => hsplit ⟨h ha_f, h hb_f⟩
                have hs0 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
                  intro hsub0
                  rw [hMapTetFinset] at hsub0
                  exact hLastNotCastImg _ (hsub0 hm_f')
                simp [hs0, hf_not]
            right; right; left
            refine ⟨hm_f', f, hf_card, ha_f, hb_f, Or.inl hf'_rep, ?_, ?_⟩
            · rw [hFlatMapFilterLen, hFilterLenSum, List.map_congr_left hPerTet]
            · constructor
              · rintro ⟨t', ht', hsub'⟩
                rw [List.mem_flatMap] at ht'
                rcases ht' with ⟨t, ht, ht'_em⟩
                have hpos : 0 < ((emit t).filter (fun q => decide (f' ⊆ zhTetFinset q))).length := by
                  apply List.length_pos_of_mem
                  rw [List.mem_filter]
                  exact ⟨ht'_em, decide_eq_true hsub'⟩
                rw [hPerTet t ht] at hpos
                by_cases hfS : f ⊆ zhTetFinset t
                · exact ⟨t, ht, hfS⟩
                · simp [hfS] at hpos
              · rintro ⟨t, ht, hfS⟩
                refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_⟩
                · rw [List.mem_flatMap]
                  exact ⟨t, ht, by dsimp [emit]; rw [if_pos ⟨hfS ha_f, hfS hb_f⟩]; simp⟩
                · rw [hf'_rep, hMapTetFinset]
                  exact Finset.image_subset_image hfS
          · by_cases hb_old : b ∈ f_old
            · let f : Finset (Fin K.n) := insert a f_old
              have hf_card : f.card = 3 := by
                rw [Finset.card_insert_of_notMem ha_old, hf_old_card]
              have ha_f : a ∈ f := Finset.mem_insert_self a f_old
              have hb_f : b ∈ f := Finset.mem_insert_of_mem hb_old
              have hf'_rep : f' = f.image (fc1iRepVert a) := by
                rw [hRepImage f a ha_f, Finset.erase_insert ha_old, hf'_eq]
              have hPerTet : ∀ t ∈ K.tets,
                  ((emit t).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
                    if decide (f ⊆ zhTetFinset t) then 1 else 0 := by
                intro t _
                dsimp [emit]
                by_cases hsplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
                · rw [if_pos hsplit]
                  have hNot1 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := by
                    intro hsub1
                    have hb_in : Fin.castSucc b ∈ f' := (hCastMemOld b).mp hb_old
                    have hb_t1 := hsub1 hb_in
                    rw [hMapTetFinset, hCastMemRepImg _ b b hsplit.2] at hb_t1
                    exact hb_t1.2 rfl
                  have hSub2 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) ↔ f ⊆ zhTetFinset t := by
                    rw [hf'_rep, hMapTetFinset, Finset.image_subset_image_iff (hInj_rep a)]
                  by_cases hfS : f ⊆ zhTetFinset t
                  · simp [hNot1, hSub2.mpr hfS, hfS]
                  · have hs2 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := fun h => hfS (hSub2.mp h)
                    simp [hNot1, hs2, hfS]
                · rw [if_neg hsplit]
                  have hf_not : ¬ (f ⊆ zhTetFinset t) := fun h => hsplit ⟨h ha_f, h hb_f⟩
                  have hs0 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
                    intro hsub0
                    rw [hMapTetFinset] at hsub0
                    exact hLastNotCastImg _ (hsub0 hm_f')
                  simp [hs0, hf_not]
              right; right; left
              refine ⟨hm_f', f, hf_card, ha_f, hb_f, Or.inr hf'_rep, ?_, ?_⟩
              · rw [hFlatMapFilterLen, hFilterLenSum, List.map_congr_left hPerTet]
              · constructor
                · rintro ⟨t', ht', hsub'⟩
                  rw [List.mem_flatMap] at ht'
                  rcases ht' with ⟨t, ht, ht'_em⟩
                  have hpos : 0 < ((emit t).filter (fun q => decide (f' ⊆ zhTetFinset q))).length := by
                    apply List.length_pos_of_mem
                    rw [List.mem_filter]
                    exact ⟨ht'_em, decide_eq_true hsub'⟩
                  rw [hPerTet t ht] at hpos
                  by_cases hfS : f ⊆ zhTetFinset t
                  · exact ⟨t, ht, hfS⟩
                  · simp [hfS] at hpos
                · rintro ⟨t, ht, hfS⟩
                  refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_⟩
                  · rw [List.mem_flatMap]
                    exact ⟨t, ht, by dsimp [emit]; rw [if_pos ⟨hfS ha_f, hfS hb_f⟩]; simp⟩
                  · rw [hf'_rep, hMapTetFinset]
                    exact Finset.image_subset_image hfS
            · let q : Finset (Fin K.n) := insert a (insert b f_old)
              have ha_not_ins : a ∉ insert b f_old := by simp [hab, ha_old]
              have hq_card : q.card = 4 := by
                rw [Finset.card_insert_of_notMem ha_not_ins,
                    Finset.card_insert_of_notMem hb_old, hf_old_card]
              have ha_q : a ∈ q := Finset.mem_insert_self a _
              have hb_q : b ∈ q := Finset.mem_insert_of_mem (Finset.mem_insert_self b f_old)
              have hPerTet3 : ∀ t ∈ K.tets,
                  ((emit t).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
                    if decide (zhTetFinset t = q) then 2 else 0 := by
                intro t ht
                dsimp [emit]
                by_cases hsplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
                · rw [if_pos hsplit]
                  have hSub1 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) ↔ zhTetFinset t = q := by
                    rw [hf'_eq, hMapTetFinset]
                    constructor
                    · intro hsub
                      have hq_sub : q ⊆ zhTetFinset t := by
                        intro x hx
                        rcases Finset.mem_insert.mp hx with rfl | hx'
                        · exact hsplit.1
                        · rcases Finset.mem_insert.mp hx' with rfl | hx_old
                          · exact hsplit.2
                          · have hmem := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx_old))
                            exact ((hCastMemRepImg _ b x hsplit.2).mp hmem).1
                      exact (Finset.eq_of_subset_of_card_le hq_sub (by rw [hCard4 t ht, hq_card])).symm
                    · intro hEq u hu
                      rw [hEq]
                      rcases Finset.mem_insert.mp hu with rfl | hu_img
                      · exact hLastMemRepImg q b hb_q
                      · rcases Finset.mem_image.mp hu_img with ⟨x, hx_old, rfl⟩
                        rw [hCastMemRepImg q b x hb_q]
                        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx_old),
                               fun hxb => hb_old (hxb ▸ hx_old)⟩
                  have hSub2 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) ↔ zhTetFinset t = q := by
                    rw [hf'_eq, hMapTetFinset]
                    constructor
                    · intro hsub
                      have hq_sub : q ⊆ zhTetFinset t := by
                        intro x hx
                        rcases Finset.mem_insert.mp hx with rfl | hx'
                        · exact hsplit.1
                        · rcases Finset.mem_insert.mp hx' with rfl | hx_old
                          · exact hsplit.2
                          · have hmem := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx_old))
                            exact ((hCastMemRepImg _ a x hsplit.1).mp hmem).1
                      exact (Finset.eq_of_subset_of_card_le hq_sub (by rw [hCard4 t ht, hq_card])).symm
                    · intro hEq u hu
                      rw [hEq]
                      rcases Finset.mem_insert.mp hu with rfl | hu_img
                      · exact hLastMemRepImg q a ha_q
                      · rcases Finset.mem_image.mp hu_img with ⟨x, hx_old, rfl⟩
                        rw [hCastMemRepImg q a x ha_q]
                        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx_old),
                               fun hxa => ha_old (hxa ▸ hx_old)⟩
                  by_cases hEqQ : zhTetFinset t = q
                  · simp [hSub1.mpr hEqQ, hSub2.mpr hEqQ, hEqQ]
                  · have hn1 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := fun h => hEqQ (hSub1.mp h)
                    have hn2 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := fun h => hEqQ (hSub2.mp h)
                    simp [hn1, hn2, hEqQ]
                · rw [if_neg hsplit]
                  have hNeQ : zhTetFinset t ≠ q := fun hEq => hsplit ⟨hEq ▸ ha_q, hEq ▸ hb_q⟩
                  have hs0 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
                    intro hsub0
                    rw [hMapTetFinset] at hsub0
                    exact hLastNotCastImg _ (hsub0 hm_f')
                  simp [hs0, hNeQ]
              right; right; right
              have hMultEq : (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
                  (K.tets.map (fun t => if decide (zhTetFinset t = q) then 2 else 0)).sum := by
                rw [hFlatMapFilterLen, List.map_congr_left hPerTet3]
              refine ⟨hm_f', fun h => ha_old ((hCastMemOld a).mpr h),
                fun h => hb_old ((hCastMemOld b).mpr h), ?_, ?_⟩
              · rw [hMultEq]
                exact hSumTwoNeOne K.tets (fun t => decide (zhTetFinset t = q))
              · rintro ⟨t', ht', hsub'⟩
                rw [List.mem_flatMap] at ht'
                rcases ht' with ⟨t₀, ht₀, ht'_em⟩
                have hpos : 0 < ((emit t₀).filter (fun r => decide (f' ⊆ zhTetFinset r))).length := by
                  apply List.length_pos_of_mem
                  rw [List.mem_filter]
                  exact ⟨ht'_em, decide_eq_true hsub'⟩
                rw [hPerTet3 t₀ ht₀] at hpos
                have hEqQ : zhTetFinset t₀ = q := by
                  by_contra hne; simp [hne] at hpos
                rw [hMultEq]
                exact hNodupUniqueSumTwo q t₀ ht₀ hEqQ
        · have hf'_eq : f' = f_old.image Fin.castSucc := by
            ext u
            refine Fin.lastCases ?_ ?_ u
            · simp [m, hm_f', hLastNotCastImg f_old]
            · intro x
              simp [hCastMemCastImg, hCastMemOld]
          have hf_card : f_old.card = 3 := by
            have hc := congrArg Finset.card hf'_eq
            rw [hf'3, Finset.card_image_of_injective _ hInj_cast] at hc
            exact hc.symm
          have hPerTet1 : ∀ t ∈ K.tets,
              ((emit t).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
                if decide (f_old ⊆ zhTetFinset t) then 1 else 0 := by
            intro t ht
            dsimp [emit]
            by_cases hsplit : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
            · rw [if_pos hsplit]
              have hSub1 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) ↔
                  (f_old ⊆ zhTetFinset t ∧ b ∉ f_old) := by
                rw [hf'_eq, hMapTetFinset]
                constructor
                · intro hsub
                  refine ⟨fun x hx => ((hCastMemRepImg _ b x hsplit.2).mp (hsub (Finset.mem_image_of_mem _ hx))).1,
                          fun hb => ((hCastMemRepImg _ b b hsplit.2).mp (hsub (Finset.mem_image_of_mem _ hb))).2 rfl⟩
                · rintro ⟨hsub, hb_not⟩ u hu
                  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
                  rw [hCastMemRepImg _ b x hsplit.2]
                  exact ⟨hsub hx, fun hxb => hb_not (hxb ▸ hx)⟩
              have hSub2 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) ↔
                  (f_old ⊆ zhTetFinset t ∧ a ∉ f_old) := by
                rw [hf'_eq, hMapTetFinset]
                constructor
                · intro hsub
                  refine ⟨fun x hx => ((hCastMemRepImg _ a x hsplit.1).mp (hsub (Finset.mem_image_of_mem _ hx))).1,
                          fun ha => ((hCastMemRepImg _ a a hsplit.1).mp (hsub (Finset.mem_image_of_mem _ ha))).2 rfl⟩
                · rintro ⟨hsub, ha_not⟩ u hu
                  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
                  rw [hCastMemRepImg _ a x hsplit.1]
                  exact ⟨hsub hx, fun hxa => ha_not (hxa ▸ hx)⟩
              by_cases hfS : f_old ⊆ zhTetFinset t
              · have hAtLeastOne : a ∈ f_old ∨ b ∈ f_old := by
                  by_contra hneither
                  push_neg at hneither
                  have hSubErase : f_old ⊆ ((zhTetFinset t).erase a).erase b := by
                    intro x hx
                    rw [Finset.mem_erase, Finset.mem_erase]
                    exact ⟨fun hxb => hneither.2 (hxb ▸ hx), fun hxa => hneither.1 (hxa ▸ hx), hfS hx⟩
                  have hc_le := Finset.card_le_card hSubErase
                  have hb_mem_er : b ∈ (zhTetFinset t).erase a :=
                    Finset.mem_erase.mpr ⟨hab.symm, hsplit.2⟩
                  rw [Finset.card_erase_of_mem hb_mem_er,
                      Finset.card_erase_of_mem hsplit.1, hCard4 t ht, hf_card] at hc_le
                  omega
                rcases hAtLeastOne with ha_in | hb_in
                · have hb_not : b ∉ f_old := fun hb => hab_old ⟨ha_in, hb⟩
                  have hs1 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) := hSub1.mpr ⟨hfS, hb_not⟩
                  have hn2 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := fun h => (hSub2.mp h).2 ha_in
                  simp [hs1, hn2, hfS]
                · have ha_not : a ∉ f_old := fun ha => hab_old ⟨ha, hb_in⟩
                  have hn1 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := fun h => (hSub1.mp h).2 hb_in
                  have hs2 : f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) := hSub2.mpr ⟨hfS, ha_not⟩
                  simp [hn1, hs2, hfS]
              · have hn1 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)) := fun h => hfS (hSub1.mp h).1
                have hn2 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) := fun h => hfS (hSub2.mp h).1
                simp [hn1, hn2, hfS]
            · rw [if_neg hsplit]
              have hSub0 : f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t) ↔ f_old ⊆ zhTetFinset t := by
                rw [hf'_eq, hMapTetFinset, Finset.image_subset_image_iff hInj_cast]
              by_cases hfS : f_old ⊆ zhTetFinset t
              · simp [hSub0.mpr hfS, hfS]
              · have hn0 : ¬ (f' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := fun h => hfS (hSub0.mp h)
                simp [hn0, hfS]
          right; left
          refine ⟨hm_f', f_old, hf_card, hab_old, hf'_eq, ?_, ?_⟩
          · rw [hFlatMapFilterLen, hFilterLenSum, List.map_congr_left hPerTet1]
          · constructor
            · rintro ⟨t', ht', hsub'⟩
              rw [List.mem_flatMap] at ht'
              rcases ht' with ⟨t, ht, ht'_em⟩
              have hpos : 0 < ((emit t).filter (fun r => decide (f' ⊆ zhTetFinset r))).length := by
                apply List.length_pos_of_mem
                rw [List.mem_filter]
                exact ⟨ht'_em, decide_eq_true hsub'⟩
              rw [hPerTet1 t ht] at hpos
              by_cases hfS : f_old ⊆ zhTetFinset t
              · exact ⟨t, ht, hfS⟩
              · simp [hfS] at hpos
            · rintro ⟨t, ht, hfS⟩
              have hpos : 0 < ((emit t).filter (fun r => decide (f' ⊆ zhTetFinset r))).length := by
                rw [hPerTet1 t ht, if_pos (decide_eq_true hfS)]; omega
              obtain ⟨t', ht'_f⟩ := List.exists_mem_of_length_pos hpos
              rw [List.mem_filter, decide_eq_true_eq] at ht'_f
              exact ⟨t', by rw [List.mem_flatMap]; exact ⟨t, ht, ht'_f.1⟩, ht'_f.2⟩

    have hC5 : ∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
      intro f' hf'3 hex'
      rcases hFaceClass f' hf'3 with ⟨_, _, _, hno⟩ | ⟨_, f, hf3, _, _, hmeq, hiff⟩ |
          ⟨_, f, hf3, _, _, _, hmeq, hiff⟩ | ⟨_, _, _, _, htwo⟩
      · exact False.elim (hno hex')
      · rw [hmeq]; exact hMult f hf3 (hiff.mp hex')
      · rw [hmeq]; exact hMult f hf3 (hiff.mp hex')
      · exact Or.inr (htwo hex')

    have hC7 : ∀ f' : Finset (Fin K'.n), K'.isBdryFace f' ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ ¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f ∧
          (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a))) := by
      intro f'
      constructor
      · rintro ⟨hf'3, hlen1⟩
        rcases hFaceClass f' hf'3 with ⟨_, _, hm0, _⟩ | ⟨_, f, hf3, hnab, hfeq, hmeq, _⟩ |
            ⟨_, f, hf3, ha_f, hb_f, hfeq, hmeq, _⟩ | ⟨_, _, _, hne1, _⟩
        · omega
        · rw [hmeq] at hlen1
          exact Or.inl ⟨f, ⟨hf3, hlen1⟩, hnab, hfeq⟩
        · rw [hmeq] at hlen1
          exact Or.inr ⟨f, ⟨hf3, hlen1⟩, ha_f, hb_f, hfeq⟩
        · exact False.elim (hne1 hlen1)
      · rintro (⟨f, ⟨hf3, hlen1⟩, hnab, rfl⟩ | ⟨f, ⟨hf3, hlen1⟩, ha_f, hb_f, hfeq⟩)
        · have hf'3 : (f.image Fin.castSucc).card = 3 := by
            rw [Finset.card_image_of_injective _ hInj_cast, hf3]
          refine ⟨hf'3, ?_⟩
          rcases hFaceClass (f.image Fin.castSucc) hf'3 with ⟨ha_in, hb_in, _, _⟩ |
              ⟨_, f₁, _, _, hfeq₁, hmeq, _⟩ | ⟨hm_in, _⟩ | ⟨hm_in, _⟩
          · exact False.elim (hnab ⟨(hCastMemCastImg f a).mp ha_in, (hCastMemCastImg f b).mp hb_in⟩)
          · have hEqF : f = f₁ := Finset.image_injective hInj_cast hfeq₁
            rw [hmeq, ← hEqF, hlen1]
          · exact False.elim (hLastNotCastImg f hm_in)
          · exact False.elim (hLastNotCastImg f hm_in)
        · rcases hfeq with rfl | rfl
          · have hf'3 : (f.image (fc1iRepVert b)).card = 3 := by
              rw [Finset.card_image_of_injective _ (hInj_rep b), hf3]
            refine ⟨hf'3, ?_⟩
            have ha_in : Fin.castSucc a ∈ f.image (fc1iRepVert b) :=
              (hCastMemRepImg f b a hb_f).mpr ⟨ha_f, hab⟩
            have hb_not : Fin.castSucc b ∉ f.image (fc1iRepVert b) := by
              rw [hCastMemRepImg f b b hb_f]; rintro ⟨_, hne⟩; exact hne rfl
            have hm_in : m ∈ f.image (fc1iRepVert b) := hLastMemRepImg f b hb_f
            rcases hFaceClass (f.image (fc1iRepVert b)) hf'3 with ⟨_, hb_in, _, _⟩ |
                ⟨hm_not, _⟩ | ⟨_, f₁, _, ha₁, _, hrep₁, hmeq, _⟩ | ⟨_, ha_not, _⟩
            · exact False.elim (hb_not hb_in)
            · exact False.elim (hm_not hm_in)
            · rcases hrep₁ with hEq1 | hEq1
              · have hEqF : f = f₁ := Finset.image_injective (hInj_rep b) hEq1
                rw [hmeq, ← hEqF, hlen1]
              · exfalso
                have ha_in1 := ha_in
                rw [hEq1, hCastMemRepImg f₁ a a ha₁] at ha_in1
                exact ha_in1.2 rfl
            · exact False.elim (ha_not ha_in)
          · have hf'3 : (f.image (fc1iRepVert a)).card = 3 := by
              rw [Finset.card_image_of_injective _ (hInj_rep a), hf3]
            refine ⟨hf'3, ?_⟩
            have hb_in : Fin.castSucc b ∈ f.image (fc1iRepVert a) :=
              (hCastMemRepImg f a b ha_f).mpr ⟨hb_f, hab.symm⟩
            have ha_not : Fin.castSucc a ∉ f.image (fc1iRepVert a) := by
              rw [hCastMemRepImg f a a ha_f]; rintro ⟨_, hne⟩; exact hne rfl
            have hm_in : m ∈ f.image (fc1iRepVert a) := hLastMemRepImg f a ha_f
            rcases hFaceClass (f.image (fc1iRepVert a)) hf'3 with ⟨ha_in, _, _, _⟩ |
                ⟨hm_not, _⟩ | ⟨_, f₁, _, _, hb₁, hrep₁, hmeq, _⟩ | ⟨_, _, hb_not, _⟩
            · exact False.elim (ha_not ha_in)
            · exact False.elim (hm_not hm_in)
            · rcases hrep₁ with hEq1 | hEq1
              · exfalso
                have hb_in1 := hb_in
                rw [hEq1, hCastMemRepImg f₁ b b hb₁] at hb_in1
                exact hb_in1.2 rfl
              · have hEqF : f = f₁ := Finset.image_injective (hInj_rep a) hEq1
                rw [hmeq, ← hEqF, hlen1]
            · exact False.elim (hb_not hb_in)

    have hEvenCycleSet : ∀ {k : ℕ} {x y z p q r : Fin k},
        zhEvenCycle3 x y z p q r = true → ({p, q, r} : Finset (Fin k)) = {x, y, z} := by
      intro k x y z p q r h
      simp only [zhEvenCycle3, decide_eq_true_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · ext u; simp; tauto
      · ext u; simp; tauto

    have hOriFaceSubAndCard : ∀ {k : ℕ} {τ : Fin k × Fin k × Fin k × Fin k} {p q r : Fin k},
        (zhTetFinset τ).card = 4 →
        zhTetHasOrientedFace τ p q r = true →
        ({p, q, r} : Finset (Fin k)) ⊆ zhTetFinset τ ∧ ({p, q, r} : Finset (Fin k)).card = 3 := by
      intro k τ p q r hcard4 hori
      have hCardLe3 : ({p, q, r} : Finset (Fin k)).card ≤ 3 := by
        calc ({p, q, r} : Finset (Fin k)).card
            ≤ ({q, r} : Finset (Fin k)).card + 1 := Finset.card_insert_le p {q, r}
          _ ≤ ({r} : Finset (Fin k)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le q {r}) 1
          _ = 3 := by simp
      have hExApex : ∃ w : Fin k, insert w ({p, q, r} : Finset (Fin k)) = zhTetFinset τ := by
        simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hori
        rcases hori with ((h1 | h2) | h3) | h4
        · exact ⟨τ.1, hEvenCycleSet h1 ▸ rfl⟩
        · refine ⟨τ.2.1, ?_⟩; rw [hEvenCycleSet h2]; ext u; simp [zhTetFinset]; tauto
        · refine ⟨τ.2.2.1, ?_⟩; rw [hEvenCycleSet h3]; ext u; simp [zhTetFinset]; tauto
        · refine ⟨τ.2.2.2, ?_⟩; rw [hEvenCycleSet h4]; ext u; simp [zhTetFinset]; tauto
      rcases hExApex with ⟨w, hw⟩
      refine ⟨fun u hu => hw ▸ Finset.mem_insert_of_mem hu, ?_⟩
      have hc4 : (insert w ({p, q, r} : Finset (Fin k))).card = 4 := by rw [hw, hcard4]
      have hle4 := Finset.card_insert_le w ({p, q, r} : Finset (Fin k))
      omega

    have hFin4Swap : ∀ ia ib i₁ i₂ i₃ : Fin 4,
        ia ≠ ib → i₁ ≠ ia → i₂ ≠ ia → i₃ ≠ ia →
        ¬ (zhTetHasOrientedFace ((0, 1, 2, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4) i₁ i₂ i₃ = true ∧
           zhTetHasOrientedFace ((0, 1, 2, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4)
             (if i₁ = ib then ia else i₁)
             (if i₂ = ib then ia else i₂)
             (if i₃ = ib then ia else i₃) = true) := by decide

    have hSingleTetOppOri : ∀ t ∈ K.tets, a ∈ zhTetFinset t → b ∈ zhTetFinset t →
        ∀ p q r : Fin (K.n + 1),
          ¬ (zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert b) t) p q r = true ∧
             zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert a) t) p q r = true) := by
      intro t ht ha_t hb_t p q r h12
      rcases h12 with ⟨h1, h2⟩
      have hc1 : (zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)).card = 4 := by
        rw [hMapTetFinset, Finset.card_image_of_injective _ (hInj_rep b), hCard4 t ht]
      have hc2 : (zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)).card = 4 := by
        rw [hMapTetFinset, Finset.card_image_of_injective _ (hInj_rep a), hCard4 t ht]
      have hsub1 := (hOriFaceSubAndCard hc1 h1).1
      have hsub2 := (hOriFaceSubAndCard hc2 h2).1
      rw [hMapTetFinset] at hsub1 hsub2
      have hp1 : p ∈ (zhTetFinset t).image (fc1iRepVert b) := hsub1 (by simp)
      have hq1 : q ∈ (zhTetFinset t).image (fc1iRepVert b) := hsub1 (by simp)
      have hr1 : r ∈ (zhTetFinset t).image (fc1iRepVert b) := hsub1 (by simp)
      rcases Finset.mem_image.mp hp1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hq1 with ⟨x₂, hx₂, rfl⟩
      rcases Finset.mem_image.mp hr1 with ⟨x₃, hx₃, rfl⟩
      have hNotA : ∀ x : Fin K.n, fc1iRepVert b x ∈ (zhTetFinset t).image (fc1iRepVert a) → x ≠ a := by
        intro x hmem hxa
        rw [hxa] at hmem
        have hca : fc1iRepVert b a = Fin.castSucc a := if_neg hab
        rw [hca, hCastMemRepImg _ a a ha_t] at hmem
        exact hmem.2 rfl
      have hx₁a : x₁ ≠ a := hNotA x₁ (hsub2 (by simp))
      have hx₂a : x₂ ≠ a := hNotA x₂ (hsub2 (by simp))
      have hx₃a : x₃ ≠ a := hNotA x₃ (hsub2 (by simp))
      have hSwapRep : ∀ x : Fin K.n, x ≠ a →
          fc1iRepVert b x = fc1iRepVert a (if x = b then a else x) := by
        intro x hxa
        by_cases hxb : x = b
        · subst hxb; simp [fc1iRepVert]
        · simp [fc1iRepVert, hxb, hxa]
      have hori_t1 : zhTetHasOrientedFace t x₁ x₂ x₃ = true := by
        rwa [← hOriMapInj (hInj_rep b) t x₁ x₂ x₃]
      have hori_t2 : zhTetHasOrientedFace t
          (if x₁ = b then a else x₁)
          (if x₂ = b then a else x₂)
          (if x₃ = b then a else x₃) = true := by
        rw [← hOriMapInj (hInj_rep a) t]
        rwa [← hSwapRep x₁ hx₁a, ← hSwapRep x₂ hx₂a, ← hSwapRep x₃ hx₃a]
      let vert : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hImg_eq : Finset.univ.image vert = zhTetFinset t := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp [vert]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hCard_img : (Finset.univ.image vert).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [hImg_eq, hCard4 t ht]; rfl
      have hInj_vert_on : Set.InjOn vert ↑(Finset.univ : Finset (Fin 4)) :=
        Finset.card_image_iff.mp hCard_img
      have hInj_vert : Function.Injective vert :=
        fun j₁ j₂ hEq => hInj_vert_on (Finset.mem_coe.mpr (Finset.mem_univ j₁))
          (Finset.mem_coe.mpr (Finset.mem_univ j₂)) hEq
      rcases Finset.mem_image.mp (hImg_eq.symm ▸ ha_t) with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp (hImg_eq.symm ▸ hb_t) with ⟨ib, _, rfl⟩
      rcases Finset.mem_image.mp (hImg_eq.symm ▸ hx₁) with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp (hImg_eq.symm ▸ hx₂) with ⟨i₂, _, rfl⟩
      rcases Finset.mem_image.mp (hImg_eq.symm ▸ hx₃) with ⟨i₃, _, rfl⟩
      have hiab : ia ≠ ib := fun h => hab (congrArg vert h)
      have hi₁a : i₁ ≠ ia := fun h => hx₁a (congrArg vert h)
      have hi₂a : i₂ ≠ ia := fun h => hx₂a (congrArg vert h)
      have hi₃a : i₃ ≠ ia := fun h => hx₃a (congrArg vert h)
      have ht_eq : t = fc1iMapTet4 vert ((0, 1, 2, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4) := rfl
      have hIfVert : ∀ j : Fin 4, (if vert j = vert ib then vert ia else vert j) =
          vert (if j = ib then ia else j) := by
        intro j; by_cases hj : j = ib <;> simp [hj, hInj_vert.eq_iff]
      rw [ht_eq, hOriMapInj hInj_vert] at hori_t1
      rw [hIfVert i₁, hIfVert i₂, hIfVert i₃, ht_eq, hOriMapInj hInj_vert] at hori_t2
      exact hFin4Swap ia ib i₁ i₂ i₃ hiab hi₁a hi₂a hi₃a ⟨hori_t1, hori_t2⟩

    have hC6 : ∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ p q r : Fin K'.n,
        ¬ (zhTetHasOrientedFace t₁' p q r = true ∧ zhTetHasOrientedFace t₂' p q r = true) := by
      intro t₁' ht₁' t₂' ht₂' hne' p q r ⟨h1, h2⟩
      obtain ⟨hsub1, hcardF'⟩ := hOriFaceSubAndCard (hC3 t₁' ht₁') h1
      obtain ⟨hsub2, _⟩ := hOriFaceSubAndCard (hC3 t₂' ht₂') h2
      let F' : Finset (Fin K'.n) := {p, q, r}
      rw [List.mem_flatMap] at ht₁' ht₂'
      rcases ht₁' with ⟨t₁, ht₁, ht₁'_em⟩
      rcases ht₂' with ⟨t₂, ht₂, ht₂'_em⟩
      by_cases hm_F : m ∈ F'
      · have hSplitOfM : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {t'},
            t' ∈ emit t → m ∈ zhTetFinset t' → a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t := by
          intro t t' ht_em hm_t'
          dsimp [emit] at ht_em
          split_ifs at ht_em with hsp
          · exact hsp
          · simp only [List.mem_singleton] at ht_em
            subst ht_em; rw [hMapTetFinset] at hm_t'
            exact False.elim (hLastNotCastImg _ hm_t')
        have hsp1 := hSplitOfM ht₁'_em (hsub1 hm_F)
        have hsp2 := hSplitOfM ht₂'_em (hsub2 hm_F)
        by_cases ha_F : Fin.castSucc a ∈ F'
        · have hForceB : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {t'},
              (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) → t' ∈ emit t →
              Fin.castSucc a ∈ zhTetFinset t' → t' = fc1iMapTet4 (fc1iRepVert b) t := by
            intro t t' hsp ht_em ha_t'
            dsimp [emit] at ht_em
            rw [if_pos hsp] at ht_em
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_em
            rcases ht_em with rfl | rfl
            · rfl
            · rw [hMapTetFinset, hCastMemRepImg _ a a hsp.1] at ha_t'
              exact False.elim (ha_t'.2 rfl)
          have heq1 := hForceB hsp1 ht₁'_em (hsub1 ha_F)
          have heq2 := hForceB hsp2 ht₂'_em (hsub2 ha_F)
          have ht_ne : t₁ ≠ t₂ := fun hEq => hne' (by rw [heq1, heq2, hEq])
          rw [heq1, hMapTetFinset] at hsub1
          have hp_in : p ∈ F' := by simp [F']
          have hq_in : q ∈ F' := by simp [F']
          have hr_in : r ∈ F' := by simp [F']
          rcases Finset.mem_image.mp (hsub1 hp_in) with ⟨x, _, hx_eq⟩
          rcases Finset.mem_image.mp (hsub1 hq_in) with ⟨y, _, hy_eq⟩
          rcases Finset.mem_image.mp (hsub1 hr_in) with ⟨z, _, hz_eq⟩
          rw [heq1, ← hx_eq, ← hy_eq, ← hz_eq, hOriMapInj (hInj_rep b)] at h1
          rw [heq2, ← hx_eq, ← hy_eq, ← hz_eq, hOriMapInj (hInj_rep b)] at h2
          exact hNoClash t₁ ht₁ t₂ ht₂ ht_ne x y z ⟨h1, h2⟩
        · by_cases hb_F : Fin.castSucc b ∈ F'
          · have hForceA : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {t'},
                (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) → t' ∈ emit t →
                Fin.castSucc b ∈ zhTetFinset t' → t' = fc1iMapTet4 (fc1iRepVert a) t := by
              intro t t' hsp ht_em hb_t'
              dsimp [emit] at ht_em
              rw [if_pos hsp] at ht_em
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_em
              rcases ht_em with rfl | rfl
              · rw [hMapTetFinset, hCastMemRepImg _ b b hsp.2] at hb_t'
                exact False.elim (hb_t'.2 rfl)
              · rfl
            have heq1 := hForceA hsp1 ht₁'_em (hsub1 hb_F)
            have heq2 := hForceA hsp2 ht₂'_em (hsub2 hb_F)
            have ht_ne : t₁ ≠ t₂ := fun hEq => hne' (by rw [heq1, heq2, hEq])
            rw [heq1, hMapTetFinset] at hsub1
            have hp_in : p ∈ F' := by simp [F']
            have hq_in : q ∈ F' := by simp [F']
            have hr_in : r ∈ F' := by simp [F']
            rcases Finset.mem_image.mp (hsub1 hp_in) with ⟨x, _, hx_eq⟩
            rcases Finset.mem_image.mp (hsub1 hq_in) with ⟨y, _, hy_eq⟩
            rcases Finset.mem_image.mp (hsub1 hr_in) with ⟨z, _, hz_eq⟩
            rw [heq1, ← hx_eq, ← hy_eq, ← hz_eq, hOriMapInj (hInj_rep a)] at h1
            rw [heq2, ← hx_eq, ← hy_eq, ← hz_eq, hOriMapInj (hInj_rep a)] at h2
            exact hNoClash t₁ ht₁ t₂ ht₂ ht_ne x y z ⟨h1, h2⟩
          · let f_old : Finset (Fin K.n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ F')
            have hF'_eq : F' = insert m (f_old.image Fin.castSucc) := by
              ext u
              refine Fin.lastCases ?_ ?_ u
              · simp [m, hm_F]
              · intro x; simp [m, Fin.castSucc_ne_last x, hCastMemCastImg, f_old]
            have hf_old_card : f_old.card = 2 := by
              have hc := congrArg Finset.card hF'_eq
              rw [hcardF', Finset.card_insert_of_notMem (hLastNotCastImg f_old),
                  Finset.card_image_of_injective _ hInj_cast] at hc
              omega
            have ha_not : a ∉ f_old := by simp [f_old, ha_F]
            have hb_not : b ∉ f_old := by simp [f_old, hb_F]
            let q_tet : Finset (Fin K.n) := insert a (insert b f_old)
            have hq_card : q_tet.card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
                  Finset.card_insert_of_notMem hb_not, hf_old_card]
            have hTetEqQ : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {t'},
                t ∈ K.tets → (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
                t' ∈ emit t → F' ⊆ zhTetFinset t' → zhTetFinset t = q_tet := by
              intro t t' ht hsp ht_em hsub
              have hq_sub : q_tet ⊆ zhTetFinset t := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hsp.1
                · rcases Finset.mem_insert.mp hx' with rfl | hx_old
                  · exact hsp.2
                  · have hxF : Fin.castSucc x ∈ F' := (Finset.mem_filter.mp hx_old).2
                    have hxt := hsub hxF
                    dsimp [emit] at ht_em; rw [if_pos hsp] at ht_em
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_em
                    rcases ht_em with rfl | rfl
                    · rw [hMapTetFinset, hCastMemRepImg _ b x hsp.2] at hxt; exact hxt.1
                    · rw [hMapTetFinset, hCastMemRepImg _ a x hsp.1] at hxt; exact hxt.1
              exact (Finset.eq_of_subset_of_card_le hq_sub (by rw [hCard4 t ht, hq_card])).symm
            have hEq12 : t₁ = t₂ :=
              hTetSetInj ht₁ ht₂ ((hTetEqQ ht₁ hsp1 ht₁'_em hsub1).trans (hTetEqQ ht₂ hsp2 ht₂'_em hsub2).symm)
            subst hEq12
            dsimp [emit] at ht₁'_em ht₂'_em
            rw [if_pos hsp1] at ht₁'_em ht₂'_em
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁'_em ht₂'_em
            rcases ht₁'_em with rfl | rfl <;> rcases ht₂'_em with rfl | rfl
            · exact hne' rfl
            · exact hSingleTetOppOri t₁ ht₁ hsp1.1 hsp1.2 p q r ⟨h1, h2⟩
            · exact hSingleTetOppOri t₁ ht₁ hsp1.1 hsp1.2 p q r ⟨h2, h1⟩
            · exact hne' rfl
      · have hex_cast : ∀ u : Fin (K.n + 1), u ≠ m → ∃ x : Fin K.n, Fin.castSucc x = u :=
          fun u => Fin.lastCases (motive := fun u => u ≠ m → ∃ x : Fin K.n, Fin.castSucc x = u)
            (fun h => False.elim (h rfl)) (fun x _ => ⟨x, rfl⟩) u
        obtain ⟨x, rfl⟩ := hex_cast p (fun h => hm_F (h ▸ by simp [F']))
        obtain ⟨y, rfl⟩ := hex_cast q (fun h => hm_F (h ▸ by simp [F']))
        obtain ⟨z, rfl⟩ := hex_cast r (fun h => hm_F (h ▸ by simp [F']))
        have hxyz_card : ({x, y, z} : Finset (Fin K.n)).card = 3 := by
          have hEqF : ({x, y, z} : Finset (Fin K.n)).image Fin.castSucc = F' := by simp [F']
          have hc := congrArg Finset.card hEqF
          rw [Finset.card_image_of_injective _ hInj_cast, hcardF'] at hc
          exact hc
        have hPullCast : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {t'},
            t' ∈ emit t →
            zhTetHasOrientedFace t' (Fin.castSucc x) (Fin.castSucc y) (Fin.castSucc z) = true →
            F' ⊆ zhTetFinset t' →
            ({x, y, z} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧
            zhTetHasOrientedFace t x y z = true := by
          intro t t' ht_em hori hsub
          dsimp [emit] at ht_em
          split_ifs at ht_em with hsp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_em
            rcases ht_em with rfl | rfl
            · have hx := (hCastMemRepImg _ b x hsp.2).mp (by rw [← hMapTetFinset]; exact hsub (by simp [F']))
              have hy := (hCastMemRepImg _ b y hsp.2).mp (by rw [← hMapTetFinset]; exact hsub (by simp [F']))
              have hz := (hCastMemRepImg _ b z hsp.2).mp (by rw [← hMapTetFinset]; exact hsub (by simp [F']))
              have hrx : fc1iRepVert b x = Fin.castSucc x := if_neg hx.2
              have hry : fc1iRepVert b y = Fin.castSucc y := if_neg hy.2
              have hrz : fc1iRepVert b z = Fin.castSucc z := if_neg hz.2
              rw [← hrx, ← hry, ← hrz, hOriMapInj (hInj_rep b)] at hori
              refine ⟨?_, hori⟩
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl; exact hx.1; exact hy.1; exact hz.1
            · have hx := (hCastMemRepImg _ a x hsp.1).mp (by rw [← hMapTetFinset]; exact hsub (by simp [F']))
              have hy := (hCastMemRepImg _ a y hsp.1).mp (by rw [← hMapTetFinset]; exact hsub (by simp [F']))
              have hz := (hCastMemRepImg _ a z hsp.1).mp (by rw [← hMapTetFinset]; exact hsub (by simp [F']))
              have hrx : fc1iRepVert a x = Fin.castSucc x := if_neg hx.2
              have hry : fc1iRepVert a y = Fin.castSucc y := if_neg hy.2
              have hrz : fc1iRepVert a z = Fin.castSucc z := if_neg hz.2
              rw [← hrx, ← hry, ← hrz, hOriMapInj (hInj_rep a)] at hori
              refine ⟨?_, hori⟩
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl; exact hx.1; exact hy.1; exact hz.1
          · simp only [List.mem_singleton] at ht_em
            subst ht_em
            rw [hOriMapInj hInj_cast] at hori
            have hsub_t : ({x, y, z} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
              rw [← Finset.image_subset_image_iff hInj_cast, ← hMapTetFinset]
              simpa [F'] using hsub
            exact ⟨hsub_t, hori⟩
        obtain ⟨hxyz_t1, hori1⟩ := hPullCast ht₁'_em h1 hsub1
        obtain ⟨_, hori2⟩ := hPullCast ht₂'_em h2 hsub2
        by_cases ht_ne : t₁ = t₂
        · subst ht_ne
          dsimp [emit] at ht₁'_em ht₂'_em
          split_ifs at ht₁'_em ht₂'_em with hsp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁'_em ht₂'_em
            have hSubBoth : F' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t₁) ∧
                F' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t₁) := by
              rcases ht₁'_em with rfl | rfl <;> rcases ht₂'_em with rfl | rfl
              · exact False.elim (hne' rfl)
              · exact ⟨hsub1, hsub2⟩
              · exact ⟨hsub2, hsub1⟩
              · exact False.elim (hne' rfl)
            have hb_not_xyz : b ∉ ({x, y, z} : Finset (Fin K.n)) := by
              intro hb_in
              have hb_F : Fin.castSucc b ∈ F' := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
                rcases hb_in with rfl | rfl | rfl <;> simp [F']
              have hmem := hSubBoth.1 hb_F
              rw [hMapTetFinset, hCastMemRepImg _ b b hsp.2] at hmem
              exact hmem.2 rfl
            have ha_not_xyz : a ∉ ({x, y, z} : Finset (Fin K.n)) := by
              intro ha_in
              have ha_F : Fin.castSucc a ∈ F' := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
                rcases ha_in with rfl | rfl | rfl <;> simp [F']
              have hmem := hSubBoth.2 ha_F
              rw [hMapTetFinset, hCastMemRepImg _ a a hsp.1] at hmem
              exact hmem.2 rfl
            have hSubErase : ({x, y, z} : Finset (Fin K.n)) ⊆ ((zhTetFinset t₁).erase a).erase b := by
              intro u hu
              rw [Finset.mem_erase, Finset.mem_erase]
              exact ⟨fun hub => hb_not_xyz (hub ▸ hu), fun hua => ha_not_xyz (hua ▸ hu), hxyz_t1 hu⟩
            have hc_le := Finset.card_le_card hSubErase
            have hb_er : b ∈ (zhTetFinset t₁).erase a := Finset.mem_erase.mpr ⟨hab.symm, hsp.2⟩
            rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem hsp.1,
                hCard4 t₁ ht₁, hxyz_card] at hc_le
            omega
          · simp only [List.mem_singleton] at ht₁'_em ht₂'_em
            exact hne' (ht₁'_em.trans ht₂'_em.symm)
        · exact hNoClash t₁ ht₁ t₂ ht₂ ht_ne x y z ⟨hori1, hori2⟩

    have hPiMidApply : ∀ (w : Fin K'.n → ℝ) (i : Fin K.n),
        π_mid w i = w (Fin.castSucc i) + (if i = a ∨ i = b then (1 / 2 : ℝ) * w m else 0) := by
      intro w i
      change ((∑ j : Fin K.n, w (Fin.castSucc j) • (Pi.single j (1 : ℝ) : Fin K.n → ℝ)) +
        w m • ((1 / 2 : ℝ) • (Pi.single a (1 : ℝ) : Fin K.n → ℝ) +
               (1 / 2 : ℝ) • (Pi.single b (1 : ℝ) : Fin K.n → ℝ))) i = _
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hia : i = a
      · subst hia; simp [hab]; ring
      · by_cases hib : i = b
        · subst hib; simp [hia]; ring
        · simp [hia, hib]

    have hPiMidSum : ∀ (w : Fin K'.n → ℝ),
        (∑ i : Fin K.n, π_mid w i) = ∑ u : Fin K'.n, w u := by
      intro w
      have hPairSum : ∑ i : Fin K.n, (if i = a ∨ i = b then (1 / 2 : ℝ) * w m else 0) = w m := by
        have hEqFilter : (Finset.univ.filter (fun i : Fin K.n => i = a ∨ i = b)) = ({a, b} : Finset (Fin K.n)) := by
          ext i; simp
        rw [← Finset.sum_filter, hEqFilter, Finset.sum_pair hab]
        ring
      calc ∑ i : Fin K.n, π_mid w i
          = ∑ i : Fin K.n, (w (Fin.castSucc i) + (if i = a ∨ i = b then (1 / 2 : ℝ) * w m else 0)) :=
            Finset.sum_congr rfl fun i _ => hPiMidApply w i
        _ = (∑ i : Fin K.n, w (Fin.castSucc i)) +
            ∑ i : Fin K.n, (if i = a ∨ i = b then (1 / 2 : ℝ) * w m else 0) :=
            Finset.sum_add_distrib
        _ = (∑ i : Fin K.n, w (Fin.castSucc i)) + w m := by rw [hPairSum]
        _ = ∑ u : Fin (K.n + 1), w u := (Fin.sum_univ_castSucc w).symm

    let μ : (Fin K.n → ℝ) → ℝ := fun z => min (z a) (z b)
    let ψ_mid : (Fin K.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
      Fin.lastCases (2 * μ z) (fun i => z i - if i = a ∨ i = b then μ z else 0)

    have hPsiLast : ∀ z : Fin K.n → ℝ, ψ_mid z m = 2 * μ z :=
      fun _ => Fin.lastCases_last
    have hPsiCast : ∀ (z : Fin K.n → ℝ) (i : Fin K.n),
        ψ_mid z (Fin.castSucc i) = z i - if i = a ∨ i = b then μ z else 0 :=
      fun _ i => Fin.lastCases_castSucc i

    have hRightInv : ∀ z : Fin K.n → ℝ, π_mid (ψ_mid z) = z := by
      intro z
      ext i
      rw [hPiMidApply, hPsiCast, hPsiLast]
      split_ifs <;> ring

    have hPsiSum : ∀ z : Fin K.n → ℝ, (∑ u : Fin K'.n, ψ_mid z u) = ∑ i : Fin K.n, z i := by
      intro z
      rw [← hPiMidSum (ψ_mid z), hRightInv z]

    have hLeftInv : ∀ w ∈ K'.carrier, ψ_mid (π_mid w) = w := by
      rintro w ⟨t', ht', hw0, _, hw_supp⟩
      rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht, ht'_em⟩
      have hnot_ab := hNoBothAB t ht t' ht'_em
      have hZeroOr : w (Fin.castSucc a) = 0 ∨ w (Fin.castSucc b) = 0 := by
        by_cases ha_in : Fin.castSucc a ∈ zhTetFinset t'
        · exact Or.inr (hw_supp _ (fun hb_in => hnot_ab ⟨ha_in, hb_in⟩))
        · exact Or.inl (hw_supp _ ha_in)
      have hμ_eq : μ (π_mid w) = (1 / 2 : ℝ) * w m := by
        dsimp [μ]
        rw [hPiMidApply w a, hPiMidApply w b, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
        rcases hZeroOr with hza | hzb
        · rw [hza, zero_add]
          exact min_eq_left (by linarith [hw0 (Fin.castSucc b)])
        · rw [hzb, zero_add]
          exact min_eq_right (by linarith [hw0 (Fin.castSucc a)])
      ext u
      refine Fin.lastCases ?_ ?_ u
      · change ψ_mid (π_mid w) m = w m
        rw [hPsiLast, hμ_eq]; ring
      · intro i
        rw [hPsiCast, hPiMidApply, hμ_eq]
        split_ifs <;> ring

    have hInjOn : Set.InjOn π_mid K'.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [← hLeftInv w₁ hw₁, ← hLeftInv w₂ hw₂, hEq]

    have hFwdCast : ∀ (s : Finset (Fin K.n)) {w : Fin K'.n → ℝ},
        w ∈ zhSimplexCarrier K'.n (s.image Fin.castSucc) →
        π_mid w ∈ zhSimplexCarrier K.n s := by
      rintro s w ⟨hw0, hw1, hws⟩
      have hwm : w m = 0 := hws m (hLastNotCastImg s)
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hPiMidApply, hwm]; simp [hw0 (Fin.castSucc i)]
      · rw [hPiMidSum, hw1]
      · intro i hi
        rw [hPiMidApply, hwm, mul_zero, ite_self, add_zero]
        exact hws (Fin.castSucc i) (fun hm => hi ((hCastMemCastImg s i).mp hm))

    have hFwdRep : ∀ (s : Finset (Fin K.n)) (target : Fin K.n),
        a ∈ s → b ∈ s → target ∈ s →
        ∀ {w : Fin K'.n → ℝ}, w ∈ zhSimplexCarrier K'.n (s.image (fc1iRepVert target)) →
        π_mid w ∈ zhSimplexCarrier K.n s := by
      rintro s target ha_s hb_s htar_s w ⟨hw0, hw1, hws⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hPiMidApply]
        split_ifs
        · linarith [hw0 (Fin.castSucc i), hw0 m]
        · linarith [hw0 (Fin.castSucc i)]
      · rw [hPiMidSum, hw1]
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ ha_s)
        have hib : i ≠ b := fun h => hi (h ▸ hb_s)
        have hcast_not : Fin.castSucc i ∉ s.image (fc1iRepVert target) := by
          rw [hCastMemRepImg s target i htar_s]
          exact fun h => hi h.1
        rw [hPiMidApply, if_neg (by tauto), add_zero]
        exact hws (Fin.castSucc i) hcast_not

    have hPsiNonneg : ∀ {s : Finset (Fin K.n)} {z : Fin K.n → ℝ},
        z ∈ zhSimplexCarrier K.n s → ∀ u : Fin K'.n, 0 ≤ ψ_mid z u := by
      rintro s z ⟨hz0, _, _⟩ u
      refine Fin.lastCases ?_ ?_ u
      · change 0 ≤ ψ_mid z m
        rw [hPsiLast]
        have hμ0 : 0 ≤ μ z := le_min (hz0 a) (hz0 b)
        linarith
      · intro i
        rw [hPsiCast]
        split_ifs with hab_i
        · rcases hab_i with rfl | rfl
          · dsimp [μ]; linarith [min_le_left (z i) (z b)]
          · dsimp [μ]; linarith [min_le_right (z a) (z i)]
        · linarith [hz0 i]

    have hBwdCast : ∀ (s : Finset (Fin K.n)), ¬ (a ∈ s ∧ b ∈ s) →
        ∀ {z : Fin K.n → ℝ}, z ∈ zhSimplexCarrier K.n s →
        ψ_mid z ∈ zhSimplexCarrier K'.n (s.image Fin.castSucc) := by
      rintro s hnab z hz
      rcases hz with ⟨hz0, hz1, hzs⟩
      have hμ0 : μ z = 0 := by
        dsimp [μ]
        by_cases ha_s : a ∈ s
        · have hb_s : b ∉ s := fun hb_s => hnab ⟨ha_s, hb_s⟩
          rw [hzs b hb_s]
          exact min_eq_right (hz0 a)
        · rw [hzs a ha_s]
          exact min_eq_left (hz0 b)
      refine ⟨hPsiNonneg ⟨hz0, hz1, hzs⟩, by rw [hPsiSum, hz1], ?_⟩
      intro u
      refine Fin.lastCases ?_ ?_ u
      · intro _
        change ψ_mid z m = 0
        rw [hPsiLast, hμ0, mul_zero]
      · intro i hi
        rw [hCastMemCastImg] at hi
        rw [hPsiCast, hμ0, ite_self, sub_zero]
        exact hzs i hi

    have hBwdRepB : ∀ (s : Finset (Fin K.n)), a ∈ s → b ∈ s →
        ∀ {z : Fin K.n → ℝ}, z ∈ zhSimplexCarrier K.n s → z b ≤ z a →
        ψ_mid z ∈ zhSimplexCarrier K'.n (s.image (fc1iRepVert b)) := by
      rintro s ha_s hb_s z hz hba
      rcases hz with ⟨hz0, hz1, hzs⟩
      have hμb : μ z = z b := min_eq_right hba
      refine ⟨hPsiNonneg ⟨hz0, hz1, hzs⟩, by rw [hPsiSum, hz1], ?_⟩
      intro u
      refine Fin.lastCases ?_ ?_ u
      · intro hm_not
        exact False.elim (hm_not (hLastMemRepImg s b hb_s))
      · intro i hi_not
        rw [hCastMemRepImg s b i hb_s] at hi_not
        rw [hPsiCast, hμb]
        by_cases hib : i = b
        · subst hib; simp
        · have hi_s : i ∉ s := fun his => hi_not ⟨his, hib⟩
          have hia : i ≠ a := fun h => hi_s (h ▸ ha_s)
          rw [if_neg (by tauto), sub_zero]
          exact hzs i hi_s

    have hBwdRepA : ∀ (s : Finset (Fin K.n)), a ∈ s → b ∈ s →
        ∀ {z : Fin K.n → ℝ}, z ∈ zhSimplexCarrier K.n s → z a ≤ z b →
        ψ_mid z ∈ zhSimplexCarrier K'.n (s.image (fc1iRepVert a)) := by
      rintro s ha_s hb_s z hz hab_z
      rcases hz with ⟨hz0, hz1, hzs⟩
      have hμa : μ z = z a := min_eq_left hab_z
      refine ⟨hPsiNonneg ⟨hz0, hz1, hzs⟩, by rw [hPsiSum, hz1], ?_⟩
      intro u
      refine Fin.lastCases ?_ ?_ u
      · intro hm_not
        exact False.elim (hm_not (hLastMemRepImg s a ha_s))
      · intro i hi_not
        rw [hCastMemRepImg s a i ha_s] at hi_not
        rw [hPsiCast, hμa]
        by_cases hia : i = a
        · subst hia; simp
        · have hi_s : i ∉ s := fun his => hi_not ⟨his, hia⟩
          have hib : i ≠ b := fun h => hi_s (h ▸ hb_s)
          rw [if_neg (by tauto), sub_zero]
          exact hzs i hi_s

    have hCarrEq : π_mid '' K'.carrier = K.carrier := by
      ext z
      constructor
      · rintro ⟨w, ⟨t', ht', hw⟩, rfl⟩
        rw [List.mem_flatMap] at ht'
        rcases ht' with ⟨t, ht, ht'_em⟩
        refine ⟨t, ht, ?_⟩
        dsimp [emit] at ht'_em
        split_ifs at ht'_em with hsp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          rcases ht'_em with rfl | rfl
          · rw [hMapTetFinset] at hw; exact hFwdRep _ b hsp.1 hsp.2 hsp.2 hw
          · rw [hMapTetFinset] at hw; exact hFwdRep _ a hsp.1 hsp.2 hsp.1 hw
        · simp only [List.mem_singleton] at ht'_em
          subst ht'_em; rw [hMapTetFinset] at hw; exact hFwdCast _ hw
      · rintro ⟨t, ht, hz⟩
        refine ⟨ψ_mid z, ?_, hRightInv z⟩
        by_cases hsp : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · rcases le_total (z b) (z a) with hba | hab_z
          · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_⟩
            · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsp]; simp⟩
            · rw [hMapTetFinset]; exact hBwdRepB _ hsp.1 hsp.2 hz hba
          · refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_⟩
            · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsp]; simp⟩
            · rw [hMapTetFinset]; exact hBwdRepA _ hsp.1 hsp.2 hz hab_z
        · refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
          · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_neg hsp]; simp⟩
          · rw [hMapTetFinset]; exact hBwdCast _ hsp hz

    have hBdryEq : π_mid '' K'.bdryCarrier = K.bdryCarrier := by
      ext z
      constructor
      · rintro ⟨w, ⟨f', hf', hw⟩, rfl⟩
        rw [hC7] at hf'
        rcases hf' with ⟨f, hf, _, rfl⟩ | ⟨f, hf, ha_f, hb_f, rfl | rfl⟩
        · exact ⟨f, hf, hFwdCast f hw⟩
        · exact ⟨f, hf, hFwdRep f b ha_f hb_f hb_f hw⟩
        · exact ⟨f, hf, hFwdRep f a ha_f hb_f ha_f hw⟩
      · rintro ⟨f, hf, hz⟩
        refine ⟨ψ_mid z, ?_, hRightInv z⟩
        by_cases hsp : a ∈ f ∧ b ∈ f
        · rcases le_total (z b) (z a) with hba | hab_z
          · exact ⟨f.image (fc1iRepVert b),
              (hC7 _).mpr (Or.inr ⟨f, hf, hsp.1, hsp.2, Or.inl rfl⟩),
              hBwdRepB f hsp.1 hsp.2 hz hba⟩
          · exact ⟨f.image (fc1iRepVert a),
              (hC7 _).mpr (Or.inr ⟨f, hf, hsp.1, hsp.2, Or.inr rfl⟩),
              hBwdRepA f hsp.1 hsp.2 hz hab_z⟩
        · exact ⟨f.image Fin.castSucc,
            (hC7 _).mpr (Or.inl ⟨f, hf, hsp, rfl⟩),
            hBwdCast f hsp hz⟩

    have hStarOld : ∀ v₀ : Fin K.n,
        π_mid '' K'.closedStar (Fin.castSucc v₀) ⊆ K.closedStar v₀ ∧
        {z ∈ K.closedStar v₀ | (1 / 2 : ℝ) ≤ z v₀} ⊆ π_mid '' K'.closedStar (Fin.castSucc v₀) := by
      intro v₀
      constructor
      · rintro _ ⟨w, ⟨t', ht', hv₀_t', hw⟩, rfl⟩
        rw [List.mem_flatMap] at ht'
        rcases ht' with ⟨t, ht, ht'_em⟩
        dsimp [emit] at ht'_em
        split_ifs at ht'_em with hsp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          rcases ht'_em with rfl | rfl
          · rw [hMapTetFinset] at hv₀_t' hw
            exact ⟨t, ht, ((hCastMemRepImg _ b v₀ hsp.2).mp hv₀_t').1,
              hFwdRep _ b hsp.1 hsp.2 hsp.2 hw⟩
          · rw [hMapTetFinset] at hv₀_t' hw
            exact ⟨t, ht, ((hCastMemRepImg _ a v₀ hsp.1).mp hv₀_t').1,
              hFwdRep _ a hsp.1 hsp.2 hsp.1 hw⟩
        · simp only [List.mem_singleton] at ht'_em
          subst ht'_em
          rw [hMapTetFinset] at hv₀_t' hw
          exact ⟨t, ht, (hCastMemCastImg _ v₀).mp hv₀_t', hFwdCast _ hw⟩
      · rintro z ⟨⟨t, ht, hv₀_t, hz⟩, hz_half⟩
        refine ⟨ψ_mid z, ?_, hRightInv z⟩
        have hPairLeOne : z a + z b ≤ 1 := by
          have hsub : ({a, b} : Finset (Fin K.n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hz.1 i)
          rw [Finset.sum_pair hab, hz.2.1] at hle
          exact hle
        by_cases hsp : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · by_cases hv₀a : v₀ = a
          · subst hv₀a
            have hba : z b ≤ z v₀ := by linarith
            refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_, ?_⟩
            · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsp]; simp⟩
            · rw [hMapTetFinset, hCastMemRepImg _ b v₀ hsp.2]; exact ⟨hv₀_t, hab⟩
            · rw [hMapTetFinset]; exact hBwdRepB _ hsp.1 hsp.2 hz hba
          · by_cases hv₀b : v₀ = b
            · subst hv₀b
              have hab_z : z a ≤ z v₀ := by linarith
              refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_, ?_⟩
              · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsp]; simp⟩
              · rw [hMapTetFinset, hCastMemRepImg _ a v₀ hsp.1]; exact ⟨hv₀_t, hab.symm⟩
              · rw [hMapTetFinset]; exact hBwdRepA _ hsp.1 hsp.2 hz hab_z
            · rcases le_total (z b) (z a) with hba | hab_z
              · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_, ?_⟩
                · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsp]; simp⟩
                · rw [hMapTetFinset, hCastMemRepImg _ b v₀ hsp.2]; exact ⟨hv₀_t, hv₀b⟩
                · rw [hMapTetFinset]; exact hBwdRepB _ hsp.1 hsp.2 hz hba
              · refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_, ?_⟩
                · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos hsp]; simp⟩
                · rw [hMapTetFinset, hCastMemRepImg _ a v₀ hsp.1]; exact ⟨hv₀_t, hv₀a⟩
                · rw [hMapTetFinset]; exact hBwdRepA _ hsp.1 hsp.2 hz hab_z
        · refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_, ?_⟩
          · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_neg hsp]; simp⟩
          · rw [hMapTetFinset, hCastMemCastImg]; exact hv₀_t
          · rw [hMapTetFinset]; exact hBwdCast _ hsp hz

    have hStarMid : π_mid '' K'.closedStar (Fin.last K.n) =
        {z : Fin K.n → ℝ | ∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
          z ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
      ext z
      constructor
      · rintro ⟨w, ⟨t', ht', hm_t', hw⟩, rfl⟩
        rw [List.mem_flatMap] at ht'
        rcases ht' with ⟨t, ht, ht'_em⟩
        dsimp [emit] at ht'_em
        split_ifs at ht'_em with hsp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
          rcases ht'_em with rfl | rfl
          · rw [hMapTetFinset] at hw
            exact ⟨t, ht, hsp.1, hsp.2, hFwdRep _ b hsp.1 hsp.2 hsp.2 hw⟩
          · rw [hMapTetFinset] at hw
            exact ⟨t, ht, hsp.1, hsp.2, hFwdRep _ a hsp.1 hsp.2 hsp.1 hw⟩
        · simp only [List.mem_singleton] at ht'_em
          subst ht'_em
          rw [hMapTetFinset] at hm_t'
          exact False.elim (hLastNotCastImg _ hm_t')
      · rintro ⟨t, ht, ha_t, hb_t, hz⟩
        refine ⟨ψ_mid z, ?_, hRightInv z⟩
        rcases le_total (z b) (z a) with hba | hab_z
        · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_, ?_⟩
          · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos ⟨ha_t, hb_t⟩]; simp⟩
          · rw [hMapTetFinset]; exact hLastMemRepImg _ b hb_t
          · rw [hMapTetFinset]; exact hBwdRepB _ ha_t hb_t hz hba
        · refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_, ?_⟩
          · rw [List.mem_flatMap]; exact ⟨t, ht, by dsimp [emit]; rw [if_pos ⟨ha_t, hb_t⟩]; simp⟩
          · rw [hMapTetFinset]; exact hLastMemRepImg _ a ha_t
          · rw [hMapTetFinset]; exact hBwdRepA _ ha_t hb_t hz hab_z

    exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hInjOn, hCarrEq, hBdryEq, hStarOld, hStarMid⟩

  
  have hSingleSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {v : Fin k},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier k s := by
    intro k s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = v <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hEdgeSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {u₁ u₂ : Fin k} {α : ℝ},
      u₁ ∈ s → u₂ ∈ s → 0 ≤ α → α ≤ 1 →
      (1 - α) • (Pi.single u₁ (1 : ℝ) : Fin k → ℝ) +
        α • (Pi.single u₂ (1 : ℝ) : Fin k → ℝ) ∈ zhSimplexCarrier k s := by
    intro k s u₁ u₂ α hu₁ hu₂ hα0 hα1
    have h1 := hSingleSimp hu₁
    have h2 := hSingleSimp hu₂
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [h1.1 i, h2.1 i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1.2.1, h2.2.1]; ring
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1.2.2 i hi, h2.2.2 i hi, mul_zero, add_zero]

  have hStarSubCarr : ∀ (K : ZHCombMan3) (v : Fin K.n), K.closedStar v ⊆ K.carrier :=
    fun _ _ _ ⟨t, ht, _, hw⟩ => ⟨t, ht, hw⟩

  have hBdrySubCarr : ∀ (K : ZHCombMan3), K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hne : (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
      intro hnil; rw [hnil] at hlen; exact Nat.zero_ne_one hlen
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (ht_mem.2 hif))⟩

  have hCompSimp : ∀ (k : ℕ) (s : Finset (Fin k)), IsCompact (zhSimplexCarrier k s) := by
    intro k s
    have hClosed : IsClosed (zhSimplexCarrier k s) := by
      have h1 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, 0 ≤ w i} := by
        have hEq : {w : Fin k → ℝ | ∀ i : Fin k, 0 ≤ w i} =
            ⋂ i : Fin k, {w : Fin k → ℝ | 0 ≤ w i} := by ext w; simp
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin k → ℝ | ∑ i : Fin k, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, i ∉ s → w i = 0} := by
        have hEq : {w : Fin k → ℝ | ∀ i : Fin k, i ∉ s → w i = 0} =
            ⋂ i : Fin k, {w : Fin k → ℝ | i ∉ s → w i = 0} := by ext w; simp
        rw [hEq]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ s
        · have hEq' : {w : Fin k → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq']; exact isClosed_univ
        · have hEq' : {w : Fin k → ℝ | i ∉ s → w i = 0} = {w : Fin k → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq']; exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

  have hCompStar : ∀ (K : ZHCombMan3) (v : Fin K.n), IsCompact (K.closedStar v) := by
    intro K v
    let T_v := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
    have hEq : K.closedStar v = ⋃ t ∈ T_v, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.closedStar, T_v, and_assoc]
    rw [hEq]
    exact T_v.finite_toSet.isCompact_biUnion fun t _ => hCompSimp K.n (zhTetFinset t)

  let mkStarLin : ∀ {k : ℕ}, (Fin k → R3) → ((Fin k → ℝ) →ₗ[ℝ] R3) := fun {k} pos => {
    toFun := fun w => ∑ i : Fin k, w i • pos i
    map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  }

  have hStarLinSingle : ∀ {k : ℕ} (pos : Fin k → R3) (u : Fin k),
      mkStarLin pos (Pi.single u 1) = pos u := by
    intro k pos u
    change ∑ i : Fin k, ((Pi.single u (1 : ℝ) : Fin k → ℝ) i) • pos i = pos u
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))

  have hVecExpand : ∀ {k : ℕ} (w : Fin k → ℝ),
      w = ∑ u : Fin k, w u • (Pi.single u (1 : ℝ) : Fin k → ℝ) := by
    intro k w
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

  have hStarLinPull : ∀ {k₁ k₂ : ℕ} (pos : Fin k₂ → R3) (L : (Fin k₁ → ℝ) →ₗ[ℝ] (Fin k₂ → ℝ))
      (w : Fin k₁ → ℝ),
      mkStarLin (fun u => mkStarLin pos (L (Pi.single u 1))) w = mkStarLin pos (L w) := by
    intro k₁ k₂ pos L w
    have hLw : L w = ∑ u : Fin k₁, w u • L (Pi.single u 1) := by
      conv_lhs => rw [hVecExpand w]
      rw [map_sum]
      exact Finset.sum_congr rfl fun u _ => L.map_smul (w u) (Pi.single u 1)
    rw [hLw, map_sum]
    change (∑ u : Fin k₁, w u • mkStarLin pos (L (Pi.single u 1))) = _
    exact Finset.sum_congr rfl fun u _ => ((mkStarLin pos).map_smul (w u) (L (Pi.single u 1))).symm

  
  
  
  have hSingleStep : ∀ (K : ZHCombMan3) (a b : Fin K.n),
      IsSSBCCombStarAffineMan3 K →
      a ≠ b →
      (∃ t₀ ∈ K.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) →
      let K' := fc1iMidBisect K a b
      let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      IsSSBCCombStarAffineMan3 K' ∧
      Set.InjOn π_mid K'.carrier ∧
      π_mid '' K'.carrier = K.carrier ∧
      π_mid '' K'.bdryCarrier = K.bdryCarrier := by
    intro K a b hK hab hab_tet
    let K' : ZHCombMan3 := ⟨K.n + 1, (fc1iMidBisect K a b).tets⟩
    let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
    change IsSSBCCombStarAffineMan3 K' ∧
      Set.InjOn π_mid K'.carrier ∧
      π_mid '' K'.carrier = K.carrier ∧
      π_mid '' K'.bdryCarrier = K.bdryCarrier
    have hAB_K :
        K'.tets ≠ [] ∧
        (K'.tets.map zhTetFinset).Nodup ∧
        (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
        (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
        (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
          (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
          (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
        (∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ p q r : Fin K'.n,
          ¬ (zhTetHasOrientedFace t₁' p q r = true ∧ zhTetHasOrientedFace t₂' p q r = true)) ∧
        (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' ↔
          (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ ¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
          (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f ∧
            (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)))) ∧
        Set.InjOn π_mid K'.carrier ∧
        π_mid '' K'.carrier = K.carrier ∧
        π_mid '' K'.bdryCarrier = K.bdryCarrier ∧
        (∀ v₀ : Fin K.n,
          π_mid '' K'.closedStar (Fin.castSucc v₀) ⊆ K.closedStar v₀ ∧
          {z ∈ K.closedStar v₀ | (1 / 2 : ℝ) ≤ z v₀} ⊆ π_mid '' K'.closedStar (Fin.castSucc v₀)) ∧
        π_mid '' K'.closedStar (Fin.last K.n) =
          {z : Fin K.n → ℝ | ∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
            z ∈ zhSimplexCarrier K.n (zhTetFinset t)} :=
      hAB K a b hK hab hab_tet
    obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hInjOn, hCarrEq, hBdryEq, hStarOld, hStarMid⟩ := hAB_K
    rcases hK with ⟨_, _, _, hVertK, _, _, hStarsK⟩

    have hPiMidOldSingle : ∀ x : Fin K.n,
        π_mid (Pi.single (Fin.castSucc x) 1) = Pi.single x 1 := by
      intro x
      change (∑ i : Fin K.n, ((Pi.single (Fin.castSucc x) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc i)) •
          (Pi.single i (1 : ℝ) : Fin K.n → ℝ)) +
        ((Pi.single (Fin.castSucc x) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n)) •
          ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) = Pi.single x 1
      have hlast0 : (Pi.single (Fin.castSucc x) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last x).symm _
      rw [hlast0, zero_smul, add_zero, Finset.sum_eq_single x]
      · simp
      · intro i _ hne
        have hne' : Fin.castSucc i ≠ Fin.castSucc x := fun h => hne (Fin.castSucc_inj.mp h)
        simp [Pi.single_eq_of_ne hne']
      · intro hx; exact False.elim (hx (Finset.mem_univ x))

    have hPiMidLastSingle :
        π_mid (Pi.single (Fin.last K.n) 1) =
          (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
      change (∑ i : Fin K.n, ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc i)) •
          (Pi.single i (1 : ℝ) : Fin K.n → ℝ)) +
        ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n)) •
          ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) = _
      have hsum0 : (∑ i : Fin K.n,
          ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc i)) •
          (Pi.single i (1 : ℝ) : Fin K.n → ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
      rw [hsum0, zero_add, Pi.single_eq_same, one_smul]

    have hBdryPull : ∀ w ∈ K'.carrier, w ∈ K'.bdryCarrier ↔ π_mid w ∈ K.bdryCarrier := by
      intro w hw
      constructor
      · intro hwb
        rw [← hBdryEq]; exact Set.mem_image_of_mem _ hwb
      · intro hzb
        rw [← hBdryEq] at hzb
        rcases hzb with ⟨w₂, hw₂b, hEq⟩
        exact hInjOn hw (hBdrySubCarr K' hw₂b) hEq.symm ▸ hw₂b

    have hRepCastMem : ∀ {S : Finset (Fin K.n)} {target x : Fin K.n}, target ∈ S →
        (Fin.castSucc x ∈ S.image (fc1iRepVert target) ↔ x ∈ S ∧ x ≠ target) := by
      intro S target x htar
      simp only [Finset.mem_image, fc1iRepVert]
      constructor
      · rintro ⟨u, huS, hEq⟩
        by_cases hut : u = target
        · rw [if_pos hut] at hEq
          exact False.elim (Fin.castSucc_ne_last x hEq.symm)
        · rw [if_neg hut] at hEq
          have hux : u = x := Fin.castSucc_inj.mp hEq
          exact ⟨hux ▸ huS, hux ▸ hut⟩
      · rintro ⟨hxS, hxt⟩
        exact ⟨x, hxS, if_neg hxt⟩

    have hOldBdryIff : ∀ v₀ : Fin K.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.castSucc v₀ ∈ f') ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v₀ ∈ f) := by
      intro v₀
      constructor
      · rintro ⟨f', hf', hv₀⟩
        rw [hC7] at hf'
        rcases hf' with ⟨f, hf, _, rfl⟩ | ⟨f, hf, ha_f, hb_f, rfl | rfl⟩
        · exact ⟨f, hf, (Fin.castSucc_injective K.n).mem_finset_image.mp hv₀⟩
        · exact ⟨f, hf, ((hRepCastMem hb_f).mp hv₀).1⟩
        · exact ⟨f, hf, ((hRepCastMem ha_f).mp hv₀).1⟩
      · rintro ⟨f, hf, hv₀⟩
        by_cases hsp : a ∈ f ∧ b ∈ f
        · by_cases hv₀b : v₀ = b
          · subst hv₀b
            refine ⟨f.image (fc1iRepVert a),
              (hC7 _).mpr (Or.inr ⟨f, hf, hsp.1, hsp.2, Or.inr rfl⟩), ?_⟩
            exact (hRepCastMem hsp.1).mpr ⟨hv₀, hab.symm⟩
          · refine ⟨f.image (fc1iRepVert b),
              (hC7 _).mpr (Or.inr ⟨f, hf, hsp.1, hsp.2, Or.inl rfl⟩), ?_⟩
            exact (hRepCastMem hsp.2).mpr ⟨hv₀, hv₀b⟩
        · exact ⟨f.image Fin.castSucc,
            (hC7 _).mpr (Or.inl ⟨f, hf, hsp, rfl⟩),
            Finset.mem_image_of_mem _ hv₀⟩

    have hMidBdryIff :
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f) := by
      constructor
      · rintro ⟨f', hf', hm_in⟩
        rw [hC7] at hf'
        rcases hf' with ⟨f, _, _, rfl⟩ | ⟨f, hf, ha_f, hb_f, _⟩
        · rcases Finset.mem_image.mp hm_in with ⟨x, _, hx⟩
          exact False.elim (Fin.castSucc_ne_last x hx)
        · exact ⟨f, hf, ha_f, hb_f⟩
      · rintro ⟨f, hf, ha_f, hb_f⟩
        refine ⟨f.image (fc1iRepVert b),
          (hC7 _).mpr (Or.inr ⟨f, hf, ha_f, hb_f, Or.inl rfl⟩), ?_⟩
        exact Finset.mem_image.mpr ⟨b, hb_f, if_pos rfl⟩

    
    have hNoChord :
        (∃ fa : Finset (Fin K.n), K.isBdryFace fa ∧ a ∈ fa) →
        (∃ fb : Finset (Fin K.n), K.isBdryFace fb ∧ b ∈ fb) →
        ∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ a ∈ f₀ ∧ b ∈ f₀ := by
      intro ha_bdry hb_bdry
      rcases hStarsK a with ⟨starPos_a, ha0, _, _, hBdry_a⟩
      obtain ⟨_, hZero_a, _⟩ := hBdry_a ha_bdry
      rcases hab_tet with ⟨t₀, ht₀, ha_t₀, hb_t₀⟩
      have hb_star : Pi.single b (1 : ℝ) ∈ K.closedStar a :=
        ⟨t₀, ht₀, ha_t₀, hSingleSimp hb_t₀⟩
      rcases hb_bdry with ⟨fb, hfb, hb_fb⟩
      have hb_bdry_mem : Pi.single b (1 : ℝ) ∈ K.bdryCarrier :=
        ⟨fb, hfb, hSingleSimp hb_fb⟩
      have hPosB_2 : (starPos_a b) 2 = 0 := by
        have h := (hZero_a (Pi.single b 1) hb_star).mpr hb_bdry_mem
        rwa [← hStarLinSingle starPos_a b]
      let z_mid : Fin K.n → ℝ :=
        (1 / 2 : ℝ) • Pi.single a (1 : ℝ) + (1 / 2 : ℝ) • Pi.single b (1 : ℝ)
      have hz_mid_star : z_mid ∈ K.closedStar a := by
        refine ⟨t₀, ht₀, ha_t₀, ?_⟩
        have h := hEdgeSimp ha_t₀ hb_t₀ (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        norm_num at h
        exact h
      have hz_mid_2 : (mkStarLin starPos_a z_mid) 2 = 0 := by
        have hmap : mkStarLin starPos_a z_mid =
            (1 / 2 : ℝ) • starPos_a a + (1 / 2 : ℝ) • starPos_a b := by
          dsimp [z_mid]
          rw [map_add, map_smul, map_smul, hStarLinSingle, hStarLinSingle]
        rw [hmap, ha0]
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hPosB_2]
      have hz_mid_bdry : z_mid ∈ K.bdryCarrier :=
        (hZero_a z_mid hz_mid_star).mp hz_mid_2
      rcases hz_mid_bdry with ⟨f₀, hf₀, _, _, hsupp⟩
      have ha_f₀ : a ∈ f₀ := by
        by_contra hna
        have h0 := hsupp a hna
        dsimp [z_mid] at h0
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hab] at h0
      have hb_f₀ : b ∈ f₀ := by
        by_contra hnb
        have h0 := hsupp b hnb
        dsimp [z_mid] at h0
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm] at h0
      exact ⟨f₀, hf₀, ha_f₀, hb_f₀⟩

    
    have hMidShiftChart : ∀ (v₀ v₁ : Fin K.n) (starPos : Fin K.n → R3) (ε₀ : ℝ),
        ((v₀ = a ∧ v₁ = b) ∨ (v₀ = b ∧ v₁ = a)) →
        starPos v₀ = 0 →
        Set.InjOn (mkStarLin starPos) (K.closedStar v₀) →
        0 < ε₀ →
        let P₁ : R3 := starPos v₁
        let starPos'_m : Fin K'.n → R3 := fun u =>
          mkStarLin starPos (π_mid (Pi.single u 1)) - (1 / 2 : ℝ) • P₁
        let starMap'_m : (Fin K'.n → ℝ) → R3 := fun w => ∑ u : Fin K'.n, w u • starPos'_m u
        starPos'_m (Fin.last K.n) = 0 ∧
        (∀ w ∈ K'.closedStar (Fin.last K.n),
          (∑ u : Fin K'.n, w u • starPos'_m u) = mkStarLin starPos (π_mid w) - (1 / 2 : ℝ) • P₁) ∧
        Set.InjOn starMap'_m (K'.closedStar (Fin.last K.n)) ∧
        ∃ (lam0 ε' : ℝ), 0 < lam0 ∧ lam0 ≤ 1 / 4 ∧ 0 < ε' ∧ ε' ≤ ε₀ / 2 ∧
          ‖lam0 • P₁‖ < ε₀ / 2 ∧
          ∀ x : R3, ‖x‖ < ε' →
            x + lam0 • P₁ ∈ (mkStarLin starPos) '' K.closedStar v₀ →
            x ∈ starMap'_m '' K'.closedStar (Fin.last K.n) := by
      intro v₀ v₁ starPos ε₀ hv01 hv₀_zero hInj_v₀ hε₀
      have hv01_ne : v₀ ≠ v₁ := by
        rcases hv01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      have hSplitEquiv : ∀ t, (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ↔
          (v₀ ∈ zhTetFinset t ∧ v₁ ∈ zhTetFinset t) := by
        intro t
        rcases hv01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Iff.rfl
        · exact and_comm
      let P₁ : R3 := starPos v₁
      let starPos'_m : Fin K'.n → R3 := fun u =>
        mkStarLin starPos (π_mid (Pi.single u 1)) - (1 / 2 : ℝ) • P₁
      let starMap'_m : (Fin K'.n → ℝ) → R3 := fun w => ∑ u : Fin K'.n, w u • starPos'_m u

      have hZeroAtLast : starPos'_m (Fin.last K.n) = 0 := by
        dsimp [starPos'_m, P₁]
        rw [hPiMidLastSingle]
        have hPairEq : (1 / 2 : ℝ) • (Pi.single a (1 : ℝ) : Fin K.n → ℝ) +
            (1 / 2 : ℝ) • Pi.single b 1 =
            (1 / 2 : ℝ) • Pi.single v₀ 1 + (1 / 2 : ℝ) • Pi.single v₁ 1 := by
          rcases hv01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact add_comm _ _
        rw [hPairEq, map_add, map_smul, map_smul, hStarLinSingle, hStarLinSingle, hv₀_zero,
            smul_zero, zero_add, sub_self]

      have hMapFormula : ∀ w ∈ K'.closedStar (Fin.last K.n),
          (∑ u : Fin K'.n, w u • starPos'_m u) = mkStarLin starPos (π_mid w) - (1 / 2 : ℝ) • P₁ := by
        intro w hw
        rcases hw with ⟨_, _, _, _, hw1, _⟩
        dsimp [starPos'_m]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        rw [← hStarLinPull starPos π_mid w]
        rfl

      have hMidSubV0 : π_mid '' K'.closedStar (Fin.last K.n) ⊆ K.closedStar v₀ := by
        rw [hStarMid]
        rintro z ⟨t, ht, ha_t, hb_t, hz⟩
        exact ⟨t, ht, ((hSplitEquiv t).mp ⟨ha_t, hb_t⟩).1, hz⟩

      have hInj_m : Set.InjOn starMap'_m (K'.closedStar (Fin.last K.n)) := by
        intro w₁ hw₁ w₂ hw₂ hEq
        dsimp only [starMap'_m] at hEq
        rw [hMapFormula w₁ hw₁, hMapFormula w₂ hw₂, sub_left_inj] at hEq
        have hz₁ : π_mid w₁ ∈ K.closedStar v₀ := hMidSubV0 (Set.mem_image_of_mem _ hw₁)
        have hz₂ : π_mid w₂ ∈ K.closedStar v₀ := hMidSubV0 (Set.mem_image_of_mem _ hw₂)
        exact hInjOn (hStarSubCarr K' _ hw₁) (hStarSubCarr K' _ hw₂) (hInj_v₀ hz₁ hz₂ hEq)

      let lam0 : ℝ := min (1 / 4 : ℝ) (ε₀ / (2 * (‖P₁‖ + 1)))
      have hDenPos : 0 < 2 * (‖P₁‖ + 1) := by linarith [norm_nonneg P₁]
      have hlam0_pos : 0 < lam0 := lt_min (by norm_num) (div_pos hε₀ hDenPos)
      have hlam0_le : lam0 ≤ 1 / 4 := min_le_left _ _
      have hlam0_le2 : lam0 ≤ ε₀ / (2 * (‖P₁‖ + 1)) := min_le_right _ _
      have hNormLam : ‖lam0 • P₁‖ < ε₀ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0_pos]
        have hlt1 : lam0 * ‖P₁‖ < lam0 * (‖P₁‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hlam0_pos
        have hle2 : lam0 * (‖P₁‖ + 1) ≤ (ε₀ / (2 * (‖P₁‖ + 1))) * (‖P₁‖ + 1) :=
          mul_le_mul_of_nonneg_right hlam0_le2 (by linarith [norm_nonneg P₁])
        have heq3 : (ε₀ / (2 * (‖P₁‖ + 1))) * (‖P₁‖ + 1) = ε₀ / 2 := by
          field_simp [ne_of_gt (show (0 : ℝ) < ‖P₁‖ + 1 by linarith [norm_nonneg P₁])]
        linarith

      rcases hab_tet with ⟨t₀, ht₀, ha_t₀, hb_t₀⟩
      obtain ⟨hv₀_t₀, hv₁_t₀⟩ := (hSplitEquiv t₀).mp ⟨ha_t₀, hb_t₀⟩
      let z₀ : Fin K.n → ℝ :=
        (1 - lam0) • Pi.single v₀ (1 : ℝ) + lam0 • Pi.single v₁ (1 : ℝ)
      have hz₀_star : z₀ ∈ K.closedStar v₀ :=
        ⟨t₀, ht₀, hv₀_t₀, hEdgeSimp hv₀_t₀ hv₁_t₀ (le_of_lt hlam0_pos) (by linarith)⟩
      have hz₀_map : mkStarLin starPos z₀ = lam0 • P₁ := by
        dsimp [z₀, P₁]
        rw [map_add, map_smul, map_smul, hStarLinSingle, hStarLinSingle, hv₀_zero,
            smul_zero, zero_add]

      let F_bad : Set (Fin K.n → ℝ) :=
        K.closedStar v₀ ∩ ({z | z v₀ ≤ 1 / 2} ∪ {z | z v₁ ≤ lam0 / 2})
      have hClosedCond : IsClosed ({z : Fin K.n → ℝ | z v₀ ≤ 1 / 2} ∪ {z | z v₁ ≤ lam0 / 2}) :=
        (isClosed_le (continuous_apply v₀) continuous_const).union
          (isClosed_le (continuous_apply v₁) continuous_const)
      have hCompBad : IsCompact F_bad := (hCompStar K v₀).inter_right hClosedCond
      have hContL : Continuous (mkStarLin starPos) :=
        LinearMap.continuous_of_finiteDimensional (mkStarLin starPos)
      have hOpenCompl : IsOpen ((mkStarLin starPos '' F_bad)ᶜ) :=
        isOpen_compl_iff.mpr (hCompBad.image hContL).isClosed
      have hNotInBad : lam0 • P₁ ∉ mkStarLin starPos '' F_bad := by
        rintro ⟨z, ⟨hz_st, hz_cond⟩, hz_eq⟩
        have hzz₀ : z = z₀ := hInj_v₀ hz_st hz₀_star (hz_eq.trans hz₀_map.symm)
        subst hzz₀
        rcases hz_cond with hle0 | hle1
        · change z₀ v₀ ≤ 1 / 2 at hle0
          have hv : z₀ v₀ = 1 - lam0 := by
            dsimp [z₀]; simp [Pi.single_eq_same, Pi.single_eq_of_ne hv01_ne]
          linarith
        · change z₀ v₁ ≤ lam0 / 2 at hle1
          have hv : z₀ v₁ = lam0 := by
            dsimp [z₀]; simp [Pi.single_eq_same, Pi.single_eq_of_ne hv01_ne.symm]
          linarith
      obtain ⟨ε₁, hε₁_pos, hBall₁⟩ := Metric.isOpen_iff.mp hOpenCompl (lam0 • P₁) hNotInBad
      let ε' : ℝ := min (ε₀ / 2) ε₁
      have hε'_pos : 0 < ε' := lt_min (by linarith) hε₁_pos
      refine ⟨hZeroAtLast, hMapFormula, hInj_m, lam0, ε', hlam0_pos, hlam0_le, hε'_pos,
        min_le_left _ _, hNormLam, ?_⟩
      intro x hx_norm hx_img
      rcases hx_img with ⟨z, hz_st, hz_eq⟩
      have hy_ball₁ : x + lam0 • P₁ ∈ Metric.ball (lam0 • P₁) ε₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact lt_of_lt_of_le hx_norm (min_le_right _ _)
      have hy_not_bad : x + lam0 • P₁ ∉ mkStarLin starPos '' F_bad := hBall₁ hy_ball₁
      have hz_not_bad : ¬ (z v₀ ≤ 1 / 2 ∨ z v₁ ≤ lam0 / 2) :=
        fun hcond => hy_not_bad ⟨z, ⟨hz_st, hcond⟩, hz_eq⟩
      push_neg at hz_not_bad
      rcases hz_st with ⟨t, ht, hv₀_t, hz0, hz1, hzs⟩
      have hv₁_t : v₁ ∈ zhTetFinset t := by
        by_contra hnv₁
        have h0 := hzs v₁ hnv₁
        linarith [hz_not_bad.2]
      obtain ⟨ha_t, hb_t⟩ := (hSplitEquiv t).mpr ⟨hv₀_t, hv₁_t⟩
      let z' : Fin K.n → ℝ :=
        z + (1 / 2 - lam0) • (Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ))
      have hz'_simp : z' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp [z']
          by_cases hiv₀ : i = v₀
          · subst hiv₀
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hv01_ne, smul_eq_mul]
            linarith [hz_not_bad.1]
          · by_cases hiv₁ : i = v₁
            · subst hiv₁
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne hv01_ne.symm, smul_eq_mul]
              linarith [hz_not_bad.2]
            · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                Pi.single_eq_of_ne hiv₁, Pi.single_eq_of_ne hiv₀, sub_self, smul_eq_mul,
                mul_zero, add_zero]
              exact hz0 i
        · dsimp [z']
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          rw [(hSingleSimp hv₁_t).2.1, (hSingleSimp hv₀_t).2.1]
          linarith
        · intro i hi
          have hiv₀ : i ≠ v₀ := fun h => hi (h ▸ hv₀_t)
          have hiv₁ : i ≠ v₁ := fun h => hi (h ▸ hv₁_t)
          dsimp [z']
          simp [Pi.single_eq_of_ne hiv₀, Pi.single_eq_of_ne hiv₁, hzs i hi]
      have hz'_mid_img : z' ∈ π_mid '' K'.closedStar (Fin.last K.n) := by
        rw [hStarMid]; exact ⟨t, ht, ha_t, hb_t, hz'_simp⟩
      rcases hz'_mid_img with ⟨w', hw'_st, hw'_eq⟩
      refine ⟨w', hw'_st, ?_⟩
      dsimp only
      rw [hMapFormula w' hw'_st, hw'_eq]
      have hMapZ' : mkStarLin starPos z' = x + (1 / 2 : ℝ) • P₁ := by
        dsimp [z', P₁]
        rw [map_add, map_smul, map_sub, hStarLinSingle, hStarLinSingle, hv₀_zero,
            sub_zero, hz_eq, add_assoc, ← add_smul]
        congr 1
        have hsc : lam0 + (1 / 2 - lam0) = (1 / 2 : ℝ) := by ring
        rw [hsc]
      rw [hMapZ', add_sub_cancel_right]

    
    have hStarsK' : ∀ v' : Fin K'.n, ∃ starPos' : Fin K'.n → R3,
        let starMap' : (Fin K'.n → ℝ) → R3 := fun w => ∑ i : Fin K'.n, w i • starPos' i
        starPos' v' = 0 ∧
        Set.InjOn starMap' (K'.closedStar v') ∧
        ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f') →
          ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap' '' K'.closedStar v') ∧
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') →
          (∀ w ∈ K'.closedStar v', 0 ≤ (starMap' w) 2) ∧
          (∀ w ∈ K'.closedStar v', (starMap' w) 2 = 0 ↔ w ∈ K'.bdryCarrier) ∧
          ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap' '' K'.closedStar v') := by
      intro v'
      refine Fin.lastCases ?_ ?_ v'
      · 
        by_cases hm_bdry : ∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f'
        · 
          obtain ⟨f₀, hf₀, ha_f₀, hb_f₀⟩ := hMidBdryIff.mp hm_bdry
          rcases hStarsK a with ⟨starPos_a, ha0, hInj_a, _, hBdry_a⟩
          obtain ⟨hPos_a, hZero_a, ε₀, hε₀, hHalfBall_a⟩ := hBdry_a ⟨f₀, hf₀, ha_f₀⟩
          rcases hab_tet with ⟨t₀, ht₀, ha_t₀, hb_t₀⟩
          have hb_star_a : Pi.single b (1 : ℝ) ∈ K.closedStar a :=
            ⟨t₀, ht₀, ha_t₀, hSingleSimp hb_t₀⟩
          have hb_bdry_mem : Pi.single b (1 : ℝ) ∈ K.bdryCarrier :=
            ⟨f₀, hf₀, hSingleSimp hb_f₀⟩
          have hP1_2 : (starPos_a b) 2 = 0 := by
            rw [← hStarLinSingle starPos_a b]
            exact (hZero_a (Pi.single b 1) hb_star_a).mpr hb_bdry_mem
          obtain ⟨hZeroLast, hMapForm, hInj_m, lam0, ε', _, _, hε'_pos, hε'_le, hNormLam, hCover⟩ :=
            hMidShiftChart a b starPos_a ε₀ (Or.inl ⟨rfl, rfl⟩) ha0 hInj_a hε₀
          let starPos'_m : Fin K'.n → R3 := fun u =>
            mkStarLin starPos_a (π_mid (Pi.single u 1)) - (1 / 2 : ℝ) • starPos_a b
          refine ⟨starPos'_m, hZeroLast, hInj_m, ?_, ?_⟩
          · intro hInt_m
            rcases hm_bdry with ⟨f', hf', hm_f'⟩
            exact False.elim (hInt_m f' hf' hm_f')
          · intro _
            have hMidSubA : π_mid '' K'.closedStar (Fin.last K.n) ⊆ K.closedStar a := by
              rw [hStarMid]
              rintro z ⟨t, ht, ha_t, _, hz⟩
              exact ⟨t, ht, ha_t, hz⟩
            have hCoord2Eq : ∀ w ∈ K'.closedStar (Fin.last K.n),
                ((∑ u : Fin K'.n, w u • starPos'_m u) : R3) 2 =
                  (mkStarLin starPos_a (π_mid w)) 2 := by
              intro w hw
              rw [hMapForm w hw]
              simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hP1_2]
            refine ⟨?_, ?_, ε', hε'_pos, ?_⟩
            · intro w hw
              dsimp only
              rw [hCoord2Eq w hw]
              exact hPos_a (π_mid w) (hMidSubA (Set.mem_image_of_mem _ hw))
            · intro w hw
              dsimp only
              rw [hCoord2Eq w hw]
              exact (hZero_a (π_mid w) (hMidSubA (Set.mem_image_of_mem _ hw))).trans
                (hBdryPull w (hStarSubCarr K' _ hw)).symm
            · rintro x ⟨hx_norm, hx2⟩
              refine hCover x hx_norm (hHalfBall_a ⟨?_, ?_⟩)
              · calc ‖x + lam0 • starPos_a b‖
                    ≤ ‖x‖ + ‖lam0 • starPos_a b‖ := norm_add_le _ _
                  _ < ε₀ / 2 + ε₀ / 2 := add_lt_add (lt_of_lt_of_le hx_norm hε'_le) hNormLam
                  _ = ε₀ := by ring
              · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hP1_2, hx2]
        · 
          have hNotBothBdry : ¬ ((∃ fa, K.isBdryFace fa ∧ a ∈ fa) ∧
              (∃ fb, K.isBdryFace fb ∧ b ∈ fb)) :=
            fun ⟨ha_b, hb_b⟩ => hm_bdry (hMidBdryIff.mpr (hNoChord ha_b hb_b))
          have hExIntEnd : ∃ v₀ v₁ : Fin K.n,
              ((v₀ = a ∧ v₁ = b) ∨ (v₀ = b ∧ v₁ = a)) ∧
              (∀ f : Finset (Fin K.n), K.isBdryFace f → v₀ ∉ f) := by
            by_cases ha_b : ∃ fa, K.isBdryFace fa ∧ a ∈ fa
            · have hb_nb : ¬ ∃ fb, K.isBdryFace fb ∧ b ∈ fb :=
                fun hb_b => hNotBothBdry ⟨ha_b, hb_b⟩
              exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, fun f hf hb_f => hb_nb ⟨f, hf, hb_f⟩⟩
            · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, fun f hf ha_f => ha_b ⟨f, hf, ha_f⟩⟩
          rcases hExIntEnd with ⟨v₀, v₁, hv01, hv₀_int⟩
          rcases hStarsK v₀ with ⟨starPos_0, hv₀_zero, hInj_0, hInt_0, _⟩
          obtain ⟨ε₀, hε₀, hBall_0⟩ := hInt_0 hv₀_int
          obtain ⟨hZeroLast, _, hInj_m, lam0, ε', _, _, hε'_pos, hε'_le, hNormLam, hCover⟩ :=
            hMidShiftChart v₀ v₁ starPos_0 ε₀ hv01 hv₀_zero hInj_0 hε₀
          let starPos'_m : Fin K'.n → R3 := fun u =>
            mkStarLin starPos_0 (π_mid (Pi.single u 1)) - (1 / 2 : ℝ) • starPos_0 v₁
          refine ⟨starPos'_m, hZeroLast, hInj_m, ?_, ?_⟩
          · intro _
            refine ⟨ε', hε'_pos, ?_⟩
            intro x hx_ball
            rw [Metric.mem_ball, dist_zero_right] at hx_ball
            refine hCover x hx_ball (hBall_0 ?_)
            rw [Metric.mem_ball, dist_zero_right]
            calc ‖x + lam0 • starPos_0 v₁‖
                ≤ ‖x‖ + ‖lam0 • starPos_0 v₁‖ := norm_add_le _ _
              _ < ε₀ / 2 + ε₀ / 2 := add_lt_add (lt_of_lt_of_le hx_ball hε'_le) hNormLam
              _ = ε₀ := by ring
          · exact fun h => False.elim (hm_bdry h)
      · 
        intro v₀
        rcases hStarsK v₀ with ⟨starPos, hv₀_zero, hInj_v₀, hInt_v₀, hBdry_v₀⟩
        let starPos' : Fin K'.n → R3 := fun u => mkStarLin starPos (π_mid (Pi.single u 1))
        have hZero' : starPos' (Fin.castSucc v₀) = 0 := by
          dsimp [starPos']
          rw [hPiMidOldSingle v₀, hStarLinSingle, hv₀_zero]
        have hMapEq : ∀ w : Fin K'.n → ℝ,
            (∑ u : Fin K'.n, w u • starPos' u) = mkStarLin starPos (π_mid w) :=
          fun w => hStarLinPull starPos π_mid w
        have hInj' : Set.InjOn (fun w => ∑ u : Fin K'.n, w u • starPos' u)
            (K'.closedStar (Fin.castSucc v₀)) := by
          intro w₁ hw₁ w₂ hw₂ hEq
          dsimp only at hEq
          rw [hMapEq w₁, hMapEq w₂] at hEq
          have hz₁ := (hStarOld v₀).1 (Set.mem_image_of_mem _ hw₁)
          have hz₂ := (hStarOld v₀).1 (Set.mem_image_of_mem _ hw₂)
          exact hInjOn (hStarSubCarr K' _ hw₁) (hStarSubCarr K' _ hw₂) (hInj_v₀ hz₁ hz₂ hEq)

        
        let F_far : Set (Fin K.n → ℝ) := K.closedStar v₀ ∩ {z | z v₀ ≤ 1 / 2}
        have hCompFar : IsCompact F_far :=
          (hCompStar K v₀).inter_right (isClosed_le (continuous_apply v₀) continuous_const)
        have hContL : Continuous (mkStarLin starPos) :=
          LinearMap.continuous_of_finiteDimensional (mkStarLin starPos)
        have hOpenFarCompl : IsOpen ((mkStarLin starPos '' F_far)ᶜ) :=
          isOpen_compl_iff.mpr (hCompFar.image hContL).isClosed
        have hZeroNotFar : (0 : R3) ∉ mkStarLin starPos '' F_far := by
          rintro ⟨z, ⟨hz_st, hz_le⟩, hz_eq⟩
          rcases hVertK v₀ with ⟨t_v, ht_v, hv₀_tv⟩
          have he_st : Pi.single v₀ (1 : ℝ) ∈ K.closedStar v₀ :=
            ⟨t_v, ht_v, hv₀_tv, hSingleSimp hv₀_tv⟩
          have he_zero : mkStarLin starPos (Pi.single v₀ 1) = 0 := by
            rw [hStarLinSingle, hv₀_zero]
          have hzeq : z = Pi.single v₀ 1 := hInj_v₀ hz_st he_st (hz_eq.trans he_zero.symm)
          rw [hzeq] at hz_le
          change (Pi.single v₀ (1 : ℝ) : Fin K.n → ℝ) v₀ ≤ 1 / 2 at hz_le
          rw [Pi.single_eq_same] at hz_le
          linarith
        obtain ⟨ε₁, hε₁_pos, hBallFar⟩ := Metric.isOpen_iff.mp hOpenFarCompl 0 hZeroNotFar

        refine ⟨starPos', hZero', hInj', ?_, ?_⟩
        · intro hInt'
          have hIntK : ∀ f : Finset (Fin K.n), K.isBdryFace f → v₀ ∉ f :=
            fun f hf hv₀ => by
              rcases (hOldBdryIff v₀).mpr ⟨f, hf, hv₀⟩ with ⟨f', hf', hv₀'⟩
              exact hInt' f' hf' hv₀'
          obtain ⟨ε₀, hε₀_pos, hBall₀⟩ := hInt_v₀ hIntK
          refine ⟨min ε₀ ε₁, lt_min hε₀_pos hε₁_pos, ?_⟩
          intro x hx
          rw [Metric.mem_ball, dist_zero_right] at hx
          have hx₀ : x ∈ Metric.ball (0 : R3) ε₀ := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hx (min_le_left _ _)
          have hx₁ : x ∈ Metric.ball (0 : R3) ε₁ := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hx (min_le_right _ _)
          rcases hBall₀ hx₀ with ⟨z, hz_st, rfl⟩
          have hz_not_far : ¬ (z v₀ ≤ 1 / 2) :=
            fun hle => hBallFar hx₁ ⟨z, ⟨hz_st, hle⟩, rfl⟩
          have hz_ge : (1 / 2 : ℝ) ≤ z v₀ := le_of_lt (lt_of_not_ge hz_not_far)
          rcases (hStarOld v₀).2 ⟨hz_st, hz_ge⟩ with ⟨w, hw_st, hw_eq⟩
          refine ⟨w, hw_st, ?_⟩
          dsimp only
          rw [hMapEq w, hw_eq]
          rfl
        · intro hBdry'
          obtain ⟨hPos, hZero, ε₀, hε₀_pos, hHalf₀⟩ := hBdry_v₀ ((hOldBdryIff v₀).mp hBdry')
          refine ⟨?_, ?_, min ε₀ ε₁, lt_min hε₀_pos hε₁_pos, ?_⟩
          · intro w hw
            dsimp only
            rw [hMapEq w]
            exact hPos (π_mid w) ((hStarOld v₀).1 (Set.mem_image_of_mem _ hw))
          · intro w hw
            dsimp only
            rw [hMapEq w]
            exact (hZero (π_mid w) ((hStarOld v₀).1 (Set.mem_image_of_mem _ hw))).trans
              (hBdryPull w (hStarSubCarr K' _ hw)).symm
          · rintro x ⟨hx_norm, hx2⟩
            have hx₀ : x ∈ {y : R3 | ‖y‖ < ε₀ ∧ 0 ≤ y 2} :=
              ⟨lt_of_lt_of_le hx_norm (min_le_left _ _), hx2⟩
            have hx₁ : x ∈ Metric.ball (0 : R3) ε₁ := by
              rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hx_norm (min_le_right _ _)
            rcases hHalf₀ hx₀ with ⟨z, hz_st, rfl⟩
            have hz_not_far : ¬ (z v₀ ≤ 1 / 2) :=
              fun hle => hBallFar hx₁ ⟨z, ⟨hz_st, hle⟩, rfl⟩
            have hz_ge : (1 / 2 : ℝ) ≤ z v₀ := le_of_lt (lt_of_not_ge hz_not_far)
            rcases (hStarOld v₀).2 ⟨hz_st, hz_ge⟩ with ⟨w, hw_st, hw_eq⟩
            refine ⟨w, hw_st, ?_⟩
            dsimp only
            rw [hMapEq w, hw_eq]
            rfl

    exact ⟨⟨hC1, hC2, hC3, hC4, hC5, hC6, hStarsK'⟩, hInjOn, hCarrEq, hBdryEq⟩

  
  
  
  have hEvalComp : ∀ {k l : ℕ} (v_val : Fin l → ℝ) (L : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ))
      (w : Fin k → ℝ),
      pecsLinEval (fun i => pecsLinEval v_val (L (Pi.single i 1))) w = pecsLinEval v_val (L w) := by
    intro k l v_val L w
    have hLw : L w = ∑ i : Fin k, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hVecExpand w]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => L.map_smul (w i) (Pi.single i 1)
    rw [hLw]
    dsimp [pecsLinEval]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

  have hEvalSingle : ∀ {k : ℕ} (v_val : Fin k → ℝ) (v : Fin k),
      pecsLinEval v_val (Pi.single v 1) = v_val v := by
    intro k v_val v
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  let edgePairs : ∀ (K : ZHCombMan3), Finset (Fin K.n × Fin K.n) := fun K =>
    Finset.univ.filter (fun p => p.1 < p.2 ∧ ∃ t ∈ K.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t)

  let highPairs : ∀ (K : ZHCombMan3), (Fin K.n → ℝ) → ℝ → Finset (Fin K.n × Fin K.n) :=
    fun K v_val B => (edgePairs K).filter (fun p => (3 / 4 : ℝ) * B < |v_val p.1 - v_val p.2|)

  
  have hNewEdges : ∀ (K : ZHCombMan3) (v_val : Fin K.n → ℝ) (a b : Fin K.n),
      (a, b) ∈ edgePairs K →
      (∀ e ∈ edgePairs K, |v_val e.1 - v_val e.2| ≤ |v_val a - v_val b|) →
      let K' := fc1iMidBisect K a b
      let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      let v_val' : Fin K'.n → ℝ := fun u => pecsLinEval v_val (π_mid (Pi.single u 1))
      ∀ p' ∈ edgePairs K',
        (∃ x y : Fin K.n, p' = (Fin.castSucc x, Fin.castSucc y) ∧
          (x, y) ∈ (edgePairs K).erase (a, b) ∧
          |v_val' p'.1 - v_val' p'.2| = |v_val x - v_val y|) ∨
        (∃ c : Fin K.n, p' = (Fin.castSucc c, Fin.last K.n) ∧
          |v_val' p'.1 - v_val' p'.2| ≤ |v_val a - v_val b| / 2) := by
    intro K v_val a b hab_edge hMax
    dsimp only [fc1iMidBisect]
    let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
    let v_val' : Fin (K.n + 1) → ℝ := fun u => pecsLinEval v_val (π_mid (Pi.single u 1))
    obtain ⟨hab_lt, hab_tet⟩ := (Finset.mem_filter.mp hab_edge).2
    have hab : a ≠ b := ne_of_lt hab_lt

    have hv'_cast : ∀ x : Fin K.n, v_val' (Fin.castSucc x) = v_val x := by
      intro x
      dsimp [v_val']
      have hSingleOld : π_mid (Pi.single (Fin.castSucc x) 1) = Pi.single x 1 := by
        change (∑ i : Fin K.n, ((Pi.single (Fin.castSucc x) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc i)) •
            (Pi.single i (1 : ℝ) : Fin K.n → ℝ)) +
          ((Pi.single (Fin.castSucc x) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n)) •
            ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) = Pi.single x 1
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last x).symm, zero_smul, add_zero,
            Finset.sum_eq_single x]
        · simp
        · intro i _ hne
          simp [Pi.single_eq_of_ne (fun h => hne (Fin.castSucc_inj.mp h))]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      rw [hSingleOld, hEvalSingle]

    have hv'_last : v_val' (Fin.last K.n) = (v_val a + v_val b) / 2 := by
      dsimp [v_val']
      have hSingleLast : π_mid (Pi.single (Fin.last K.n) 1) =
          (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
        change (∑ i : Fin K.n, ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc i)) •
            (Pi.single i (1 : ℝ) : Fin K.n → ℝ)) +
          ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n)) •
            ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) = _
        have hs0 : (∑ i : Fin K.n,
            ((Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc i)) •
            (Pi.single i (1 : ℝ) : Fin K.n → ℝ)) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
        rw [hs0, zero_add, Pi.single_eq_same, one_smul]
      rw [hSingleLast]
      have hLin : pecsLinEval v_val ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) =
          (1 / 2 : ℝ) * pecsLinEval v_val (Pi.single a 1) +
          (1 / 2 : ℝ) * pecsLinEval v_val (Pi.single b 1) := by
        dsimp [pecsLinEval]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
          (Finset.sum_congr rfl fun i _ => by ring)
      rw [hLin, hEvalSingle, hEvalSingle]; ring

    have hRepCastMem : ∀ {S : Finset (Fin K.n)} {target x : Fin K.n}, target ∈ S →
        (Fin.castSucc x ∈ S.image (fc1iRepVert target) ↔ x ∈ S ∧ x ≠ target) := by
      intro S target x htar
      simp only [Finset.mem_image, fc1iRepVert]
      constructor
      · rintro ⟨u, huS, hEq⟩
        by_cases hut : u = target
        · rw [if_pos hut] at hEq; exact False.elim (Fin.castSucc_ne_last x hEq.symm)
        · rw [if_neg hut] at hEq
          have hux : u = x := Fin.castSucc_inj.mp hEq
          exact ⟨hux ▸ huS, hux ▸ hut⟩
      · rintro ⟨hxS, hxt⟩; exact ⟨x, hxS, if_neg hxt⟩

    rintro ⟨p, q⟩
    refine Fin.lastCases ?_ ?_ q
    · 
      refine Fin.lastCases ?_ ?_ p
      · intro hp'
        obtain ⟨hpq_lt, _⟩ := (Finset.mem_filter.mp hp').2
        exact False.elim (lt_irrefl (Fin.last K.n) hpq_lt)
      · intro c hp'
        obtain ⟨_, t', ht', hp_t', hq_t'⟩ := (Finset.mem_filter.mp hp').2
        rw [List.mem_flatMap] at ht'
        rcases ht' with ⟨t, ht, ht'_em⟩
        right
        refine ⟨c, rfl, ?_⟩
        change |v_val' (Fin.castSucc c) - v_val' (Fin.last K.n)| ≤ |v_val a - v_val b| / 2
        rw [hv'_cast c, hv'_last]
        have hSplitAndC : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
          split_ifs at ht'_em with hsp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
            rcases ht'_em with rfl | rfl
            · have hmap : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) =
                  (zhTetFinset t).image (fc1iRepVert b) := by simp [zhTetFinset, fc1iMapTet4]
              dsimp only at hp_t'
              rw [hmap, hRepCastMem hsp.2] at hp_t'
              exact ⟨hsp.1, hsp.2, hp_t'.1⟩
            · have hmap : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) =
                  (zhTetFinset t).image (fc1iRepVert a) := by simp [zhTetFinset, fc1iMapTet4]
              dsimp only at hp_t'
              rw [hmap, hRepCastMem hsp.1] at hp_t'
              exact ⟨hsp.1, hsp.2, hp_t'.1⟩
          · simp only [List.mem_singleton] at ht'_em
            subst ht'_em
            have hmap : zhTetFinset (fc1iMapTet4 Fin.castSucc t) =
                (zhTetFinset t).image Fin.castSucc := by simp [zhTetFinset, fc1iMapTet4]
            dsimp only at hq_t'
            rw [hmap] at hq_t'
            rcases Finset.mem_image.mp hq_t' with ⟨z, _, hz⟩
            exact False.elim (Fin.castSucc_ne_last z hz)
        obtain ⟨ha_t, hb_t, hc_t⟩ := hSplitAndC
        have hTetOsc : ∀ u₁ ∈ zhTetFinset t, ∀ u₂ ∈ zhTetFinset t,
            |v_val u₁ - v_val u₂| ≤ |v_val a - v_val b| := by
          intro u₁ hu₁ u₂ hu₂
          rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
          · exact hMax (u₁, u₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, t, ht, hu₁, hu₂⟩)
          · simp [abs_nonneg]
          · rw [abs_sub_comm]
            exact hMax (u₂, u₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, t, ht, hu₂, hu₁⟩)
        have hca := hTetOsc c hc_t a ha_t
        have hcb := hTetOsc c hc_t b hb_t
        rcases le_total (v_val a) (v_val b) with hab_v | hba_v
        · have hab_abs : |v_val a - v_val b| = v_val b - v_val a := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          rw [hab_abs] at hca hcb ⊢
          have h1 := (abs_le.mp hca).2
          have h2 := (abs_le.mp hcb).1
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hab_abs : |v_val a - v_val b| = v_val a - v_val b :=
            abs_of_nonneg (by linarith)
          rw [hab_abs] at hca hcb ⊢
          have h1 := (abs_le.mp hca).1
          have h2 := (abs_le.mp hcb).2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    · 
      intro y
      refine Fin.lastCases ?_ ?_ p
      · intro hp'
        obtain ⟨hpq_lt, _⟩ := (Finset.mem_filter.mp hp').2
        exact False.elim (lt_asymm hpq_lt (Fin.castSucc_lt_last y))
      · intro x hp'
        obtain ⟨hpq_lt, t', ht', hp_t', hq_t'⟩ := (Finset.mem_filter.mp hp').2
        rw [List.mem_flatMap] at ht'
        rcases ht' with ⟨t, ht, ht'_em⟩
        left
        have hxy_lt : x < y := Fin.castSucc_lt_castSucc_iff.mp hpq_lt
        have hxy_t : x ∈ zhTetFinset t ∧ y ∈ zhTetFinset t ∧ ¬ (x = a ∧ y = b) := by
          dsimp only at hp_t' hq_t'
          split_ifs at ht'_em with hsp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'_em
            rcases ht'_em with rfl | rfl
            · have hmap : zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t) =
                  (zhTetFinset t).image (fc1iRepVert b) := by simp [zhTetFinset, fc1iMapTet4]
              rw [hmap, hRepCastMem hsp.2] at hp_t' hq_t'
              exact ⟨hp_t'.1, hq_t'.1, fun ⟨_, hyb⟩ => hq_t'.2 hyb⟩
            · have hmap : zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t) =
                  (zhTetFinset t).image (fc1iRepVert a) := by simp [zhTetFinset, fc1iMapTet4]
              rw [hmap, hRepCastMem hsp.1] at hp_t' hq_t'
              exact ⟨hp_t'.1, hq_t'.1, fun ⟨hxa, _⟩ => hp_t'.2 hxa⟩
          · simp only [List.mem_singleton] at ht'_em
            subst ht'_em
            have hmap : zhTetFinset (fc1iMapTet4 Fin.castSucc t) =
                (zhTetFinset t).image Fin.castSucc := by simp [zhTetFinset, fc1iMapTet4]
            rw [hmap, (Fin.castSucc_injective K.n).mem_finset_image] at hp_t' hq_t'
            exact ⟨hp_t', hq_t', fun ⟨rfl, rfl⟩ => hsp ⟨hp_t', hq_t'⟩⟩
        refine ⟨x, y, rfl, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
        · intro hEq; exact hxy_t.2.2 ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_lt, t, ht, hxy_t.1, hxy_t.2.1⟩
        · change |v_val' (Fin.castSucc x) - v_val' (Fin.castSucc y)| = |v_val x - v_val y|
          rw [hv'_cast x, hv'_cast y]

  
  have hEpoch : ∀ (k : ℕ) (K : ZHCombMan3) (v_val : Fin K.n → ℝ) (B : ℝ),
      IsSSBCCombStarAffineMan3 K →
      0 < B →
      (∀ p ∈ edgePairs K, |v_val p.1 - v_val p.2| ≤ B) →
      (highPairs K v_val B).card ≤ k →
      ∃ (K₁ : ZHCombMan3) (π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
        IsSSBCCombStarAffineMan3 K₁ ∧
        Set.InjOn π₁ K₁.carrier ∧
        π₁ '' K₁.carrier = K.carrier ∧
        π₁ '' K₁.bdryCarrier = K.bdryCarrier ∧
        (∀ p ∈ edgePairs K₁,
          |pecsLinEval v_val (π₁ (Pi.single p.1 1)) -
           pecsLinEval v_val (π₁ (Pi.single p.2 1))| ≤ (3 / 4 : ℝ) * B) := by
    intro k
    induction k with
    | zero =>
      intro K v_val B hK _ _ hcard0
      have hEmpty : highPairs K v_val B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      refine ⟨K, LinearMap.id, hK, fun _ _ _ _ h => h, Set.image_id _, Set.image_id _, ?_⟩
      intro p hp
      have hnot : p ∉ highPairs K v_val B := by rw [hEmpty]; simp
      simp only [highPairs, Finset.mem_filter, hp, true_and, not_lt] at hnot
      simpa only [LinearMap.id_apply, hEvalSingle] using hnot
    | succ k ih =>
      intro K v_val B hK hB_pos hAllLe hcard_le
      by_cases hHighNe : (highPairs K v_val B).Nonempty
      · have hEdgeNe : (edgePairs K).Nonempty := by
          rcases hHighNe with ⟨p₀, hp₀⟩
          exact ⟨p₀, (Finset.mem_filter.mp hp₀).1⟩
        obtain ⟨ab, hab_edge, hab_max⟩ :=
          Finset.exists_max_image (edgePairs K) (fun p => |v_val p.1 - v_val p.2|) hEdgeNe
        have hab_high : ab ∈ highPairs K v_val B := by
          rcases hHighNe with ⟨p₀, hp₀⟩
          have hp₀_gt : (3 / 4 : ℝ) * B < |v_val p₀.1 - v_val p₀.2| := (Finset.mem_filter.mp hp₀).2
          have hle_max : |v_val p₀.1 - v_val p₀.2| ≤ |v_val ab.1 - v_val ab.2| :=
            hab_max p₀ (Finset.mem_filter.mp hp₀).1
          exact Finset.mem_filter.mpr ⟨hab_edge, lt_of_lt_of_le hp₀_gt hle_max⟩
        obtain ⟨hab_lt, hab_tet⟩ := (Finset.mem_filter.mp hab_edge).2
        obtain ⟨hK', hInj_mid, hCarr_mid, hBdry_mid⟩ :=
          hSingleStep K ab.1 ab.2 hK (ne_of_lt hab_lt) hab_tet
        let K' := fc1iMidBisect K ab.1 ab.2
        let π_mid : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) :=
          fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) ab.1 ab.2
        have hCarr_mid' : π_mid '' K'.carrier = K.carrier := hCarr_mid
        have hBdry_mid' : π_mid '' K'.bdryCarrier = K.bdryCarrier := hBdry_mid
        let v_val' : Fin K'.n → ℝ := fun u => pecsLinEval v_val (π_mid (Pi.single u 1))
        have hOsc_ab_le : |v_val ab.1 - v_val ab.2| ≤ B := hAllLe ab hab_edge
        have hStepEdges : ∀ p' ∈ edgePairs K',
            (∃ x y : Fin K.n, p' = (Fin.castSucc x, Fin.castSucc y) ∧
              (x, y) ∈ (edgePairs K).erase ab ∧
              |v_val' p'.1 - v_val' p'.2| = |v_val x - v_val y|) ∨
            (∃ c : Fin K.n, p' = (Fin.castSucc c, Fin.last K.n) ∧
              |v_val' p'.1 - v_val' p'.2| ≤ |v_val ab.1 - v_val ab.2| / 2) :=
          hNewEdges K v_val ab.1 ab.2 hab_edge hab_max
        have hAllLe' : ∀ p' ∈ edgePairs K', |v_val' p'.1 - v_val' p'.2| ≤ B := by
          intro p' hp'
          rcases hStepEdges p' hp' with ⟨x, y, _, hxy_er, hEq⟩ | ⟨c, _, hHalf⟩
          · rw [hEq]; exact hAllLe (x, y) (Finset.mem_of_mem_erase hxy_er)
          · linarith
        let liftPair : Fin K.n × Fin K.n → Fin K'.n × Fin K'.n :=
          fun p => (Fin.castSucc p.1, Fin.castSucc p.2)
        have hInj_lift : Function.Injective liftPair := by
          rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
          exact Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst hEq))
            (Fin.castSucc_inj.mp (congrArg Prod.snd hEq))
        have hHighSub : highPairs K' v_val' B ⊆ ((highPairs K v_val B).erase ab).image liftPair := by
          intro p' hp'
          obtain ⟨hp'_edge, hp'_gt⟩ := Finset.mem_filter.mp hp'
          rcases hStepEdges p' hp'_edge with ⟨x, y, rfl, hxy_er, hEq⟩ | ⟨c, _, hHalf⟩
          · refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
            obtain ⟨hxy_ne, hxy_edge⟩ := Finset.mem_erase.mp hxy_er
            rw [hEq] at hp'_gt
            exact Finset.mem_erase.mpr ⟨hxy_ne, Finset.mem_filter.mpr ⟨hxy_edge, hp'_gt⟩⟩
          · exfalso
            linarith
        have hCard_k : (highPairs K' v_val' B).card ≤ k := by
          have hc1 := Finset.card_le_card hHighSub
          rw [Finset.card_image_of_injective _ hInj_lift, Finset.card_erase_of_mem hab_high] at hc1
          have hpos_card : 1 ≤ (highPairs K v_val B).card := Finset.card_pos.mpr ⟨ab, hab_high⟩
          omega
        obtain ⟨K₁, π₁', hK₁, hInj₁', hCarr₁', hBdry₁', hBound₁'⟩ :=
          ih K' v_val' B hK' hB_pos hAllLe' hCard_k
        let π₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := π_mid.comp π₁'
        refine ⟨K₁, π₁, hK₁, ?_, ?_, ?_, ?_⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hz₁ : π₁' w₁ ∈ K'.carrier := hCarr₁' ▸ Set.mem_image_of_mem _ hw₁
          have hz₂ : π₁' w₂ ∈ K'.carrier := hCarr₁' ▸ Set.mem_image_of_mem _ hw₂
          exact hInj₁' hw₁ hw₂ (hInj_mid hz₁ hz₂ hEq)
        · change (π_mid ∘ π₁') '' K₁.carrier = K.carrier
          rw [Set.image_comp, hCarr₁', hCarr_mid']
        · change (π_mid ∘ π₁') '' K₁.bdryCarrier = K.bdryCarrier
          rw [Set.image_comp, hBdry₁', hBdry_mid']
        · intro p hp
          have hComp1 : pecsLinEval v_val (π₁ (Pi.single p.1 1)) =
              pecsLinEval v_val' (π₁' (Pi.single p.1 1)) :=
            (hEvalComp v_val π_mid (π₁' (Pi.single p.1 1))).symm
          have hComp2 : pecsLinEval v_val (π₁ (Pi.single p.2 1)) =
              pecsLinEval v_val' (π₁' (Pi.single p.2 1)) :=
            (hEvalComp v_val π_mid (π₁' (Pi.single p.2 1))).symm
          rw [hComp1, hComp2]
          exact hBound₁' p hp
      · rw [Finset.not_nonempty_iff_eq_empty] at hHighNe
        refine ⟨K, LinearMap.id, hK, fun _ _ _ _ h => h, Set.image_id _, Set.image_id _, ?_⟩
        intro p hp
        have hnot : p ∉ highPairs K v_val B := by rw [hHighNe]; simp
        simp only [highPairs, Finset.mem_filter, hp, true_and, not_lt] at hnot
        simpa only [LinearMap.id_apply, hEvalSingle] using hnot

  
  let B_init : ℝ := 1 + 2 * ∑ v : Fin M.n, |u v|
  have hSumAbsNonneg : 0 ≤ ∑ v : Fin M.n, |u v| :=
    Finset.sum_nonneg fun v _ => abs_nonneg (u v)
  have hB_pos : 0 < B_init := by dsimp [B_init]; linarith
  have hInitBound : ∀ p ∈ edgePairs M, |u p.1 - u p.2| ≤ B_init := by
    intro p _
    have h1 : |u p.1| ≤ ∑ v : Fin M.n, |u v| :=
      Finset.single_le_sum (fun v _ => abs_nonneg (u v)) (Finset.mem_univ p.1)
    have h2 : |u p.2| ≤ ∑ v : Fin M.n, |u v| :=
      Finset.single_le_sum (fun v _ => abs_nonneg (u v)) (Finset.mem_univ p.2)
    have htri : |u p.1 - u p.2| ≤ |u p.1| + |u p.2| := by
      calc |u p.1 - u p.2| = |u p.1 + (-u p.2)| := by ring_nf
        _ ≤ |u p.1| + |-u p.2| := abs_add_le _ _
        _ = |u p.1| + |u p.2| := by rw [abs_neg]
    dsimp [B_init]
    linarith

  have hIterEpochs : ∀ L : ℕ,
      ∃ (M_L : ZHCombMan3) (π_L : (Fin M_L.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
        IsSSBCCombStarAffineMan3 M_L ∧
        Set.InjOn π_L M_L.carrier ∧
        π_L '' M_L.carrier = M.carrier ∧
        π_L '' M_L.bdryCarrier = M.bdryCarrier ∧
        (∀ p ∈ edgePairs M_L,
          |pecsLinEval u (π_L (Pi.single p.1 1)) -
           pecsLinEval u (π_L (Pi.single p.2 1))| ≤ (3 / 4 : ℝ) ^ L * B_init) := by
    intro L
    induction L with
    | zero =>
      refine ⟨M, LinearMap.id, hM, fun _ _ _ _ h => h, Set.image_id _, Set.image_id _, ?_⟩
      intro p hp
      simpa only [pow_zero, one_mul, LinearMap.id_apply, hEvalSingle] using hInitBound p hp
    | succ L ih =>
      obtain ⟨M_L, π_L, hM_L, hInj_L, hCarr_L, hBdry_L, hBound_L⟩ := ih
      let u_L : Fin M_L.n → ℝ := fun v => pecsLinEval u (π_L (Pi.single v 1))
      let B_L : ℝ := (3 / 4 : ℝ) ^ L * B_init
      have hBL_pos : 0 < B_L := mul_pos (pow_pos (by norm_num) L) hB_pos
      obtain ⟨M_next, π_ep, hM_next, hInj_ep, hCarr_ep, hBdry_ep, hBound_ep⟩ :=
        hEpoch (highPairs M_L u_L B_L).card M_L u_L B_L hM_L hBL_pos hBound_L le_rfl
      let π_next : (Fin M_next.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) := π_L.comp π_ep
      refine ⟨M_next, π_next, hM_next, ?_, ?_, ?_, ?_⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hz₁ : π_ep w₁ ∈ M_L.carrier := hCarr_ep ▸ Set.mem_image_of_mem _ hw₁
        have hz₂ : π_ep w₂ ∈ M_L.carrier := hCarr_ep ▸ Set.mem_image_of_mem _ hw₂
        exact hInj_ep hw₁ hw₂ (hInj_L hz₁ hz₂ hEq)
      · change (π_L ∘ π_ep) '' M_next.carrier = M.carrier
        rw [Set.image_comp, hCarr_ep, hCarr_L]
      · change (π_L ∘ π_ep) '' M_next.bdryCarrier = M.bdryCarrier
        rw [Set.image_comp, hBdry_ep, hBdry_L]
      · intro p hp
        have hComp1 : pecsLinEval u (π_next (Pi.single p.1 1)) =
            pecsLinEval u_L (π_ep (Pi.single p.1 1)) :=
          (hEvalComp u π_L (π_ep (Pi.single p.1 1))).symm
        have hComp2 : pecsLinEval u (π_next (Pi.single p.2 1)) =
            pecsLinEval u_L (π_ep (Pi.single p.2 1)) :=
          (hEvalComp u π_L (π_ep (Pi.single p.2 1))).symm
        rw [hComp1, hComp2]
        have hle := hBound_ep p hp
        have hpow : (3 / 4 : ℝ) * B_L = (3 / 4 : ℝ) ^ (L + 1) * B_init := by
          dsimp [B_L]; ring
        rwa [hpow] at hle

  
  obtain ⟨L, hL_pow⟩ :=
    exists_pow_lt_of_lt_one (div_pos hδ hB_pos) (by norm_num : (3 / 4 : ℝ) < 1)
  have hL_lt : (3 / 4 : ℝ) ^ L * B_init < δ := (lt_div_iff₀ hB_pos).mp hL_pow
  obtain ⟨M_fine, π_fine, hM_fine, hInj_fine, hCarr_fine, hBdry_fine, hBound_fine⟩ :=
    hIterEpochs L
  refine ⟨M_fine, π_fine, hM_fine, hInj_fine, hCarr_fine, hBdry_fine, ?_⟩

  let u_fine : Fin M_fine.n → ℝ := fun v => pecsLinEval u (π_fine (Pi.single v 1))
  intro t ht w₁ hw₁ w₂ hw₂
  let s : Finset (Fin M_fine.n) := zhTetFinset t
  have hs_card : s.card = 4 := hM_fine.2.2.1 t ht
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v_min, hv_min_s, hv_min_le⟩ := Finset.exists_min_image s u_fine hs_ne
  obtain ⟨v_max, hv_max_s, hv_max_ge⟩ := Finset.exists_max_image s u_fine hs_ne

  have hSimpSandwich : ∀ w ∈ zhSimplexCarrier M_fine.n s,
      u_fine v_min ≤ pecsLinEval u_fine w ∧ pecsLinEval u_fine w ≤ u_fine v_max := by
    rintro w ⟨hw0, hw1, hws⟩
    have hSumS : ∑ x ∈ s, w x = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => hws x hx)
    have hEvalS : pecsLinEval u_fine w = ∑ x ∈ s, u_fine x * w x := by
      dsimp [pecsLinEval]
      exact (Finset.sum_subset (Finset.subset_univ s)
        (fun x _ hx => by rw [hws x hx, mul_zero])).symm
    rw [hEvalS]
    constructor
    · calc u_fine v_min = u_fine v_min * (∑ x ∈ s, w x) := by rw [hSumS, mul_one]
        _ = ∑ x ∈ s, u_fine v_min * w x := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ s, u_fine x * w x :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hv_min_le x hx) (hw0 x)
    · calc ∑ x ∈ s, u_fine x * w x
          ≤ ∑ x ∈ s, u_fine v_max * w x :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hv_max_ge x hx) (hw0 x)
        _ = u_fine v_max * (∑ x ∈ s, w x) := (Finset.mul_sum _ _ _).symm
        _ = u_fine v_max := by rw [hSumS, mul_one]

  have hVertOsc : |u_fine v_max - u_fine v_min| < δ := by
    rcases lt_trichotomy v_max v_min with hlt | heq | hgt
    · have hp : (v_max, v_min) ∈ edgePairs M_fine :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, t, ht, hv_max_s, hv_min_s⟩
      exact lt_of_le_of_lt (hBound_fine _ hp) hL_lt
    · rw [heq, sub_self, abs_zero]; exact hδ
    · rw [abs_sub_comm]
      have hp : (v_min, v_max) ∈ edgePairs M_fine :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, t, ht, hv_min_s, hv_max_s⟩
      exact lt_of_le_of_lt (hBound_fine _ hp) hL_lt

  obtain ⟨hlo₁, hhi₁⟩ := hSimpSandwich w₁ hw₁
  obtain ⟨hlo₂, hhi₂⟩ := hSimpSandwich w₂ hw₂
  rw [← hEvalComp u π_fine w₁, ← hEvalComp u π_fine w₂]
  change |pecsLinEval u_fine w₁ - pecsLinEval u_fine w₂| < δ
  have hDiffBound : |pecsLinEval u_fine w₁ - pecsLinEval u_fine w₂| ≤ u_fine v_max - u_fine v_min :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hMaxGeMin : u_fine v_min ≤ u_fine v_max := hv_max_ge v_min hv_min_s
  have hAbsMaxMin : u_fine v_max - u_fine v_min = |u_fine v_max - u_fine v_min| :=
    (abs_of_nonneg (by linarith)).symm
  linarith

