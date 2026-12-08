import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part038

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_arr_face_mult_bdry_and_orient : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ →
      let N' := ssbcRefMan3 N Λ
      let π' := ssbcRefProj N Λ
      (N'.tets.map zhTetFinset).Nodup →
      (∀ f : Finset (Fin N'.n), f.card = 3 → (∃ t' ∈ N'.tets, f ⊆ zhTetFinset t') →
        (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) ∧
      π' '' N'.bdryCarrier = N.bdryCarrier ∧
      (∀ t₁ ∈ N'.tets, ∀ t₂ ∈ N'.tets, t₁ ≠ t₂ → ∀ a b c : Fin N'.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) :=
by
  intro hArrPoset N Λ hManN hGlue N' π' hNodup
  have hCov : SSBCRefRank2CoverSpec N Λ :=
    ssbc_arr_rank2_chamber_cover_dichotomy hArrPoset N Λ hManN hGlue
  obtain ⟨hFaceMult, hBridge⟩ :=
    ssbc_arr_face_mult_and_bdry_char hArrPoset N Λ hManN hGlue hCov hNodup
  have hBdry : π' '' N'.bdryCarrier = N.bdryCarrier :=
    ssbc_arr_bdry_carrier_eq hArrPoset N Λ hManN hGlue hBridge
  have hOri :=
    ssbc_arr_coherent_face_orient hArrPoset N Λ hManN hGlue hNodup
  exact ⟨hFaceMult, hBdry, hOri⟩


theorem ssbc_arr_homothety_star_charts : ∀ (N N' : ZHCombMan3) (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      (∀ u : Fin N'.n, ∃ t' ∈ N'.tets, u ∈ zhTetFinset t') →
      (∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
        π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ zhSimplexCarrier N.n (zhTetFinset t)) →
      Set.InjOn π' N'.carrier →
      π' '' N'.carrier = N.carrier →
      π' '' N'.bdryCarrier = N.bdryCarrier →
      ∀ u : Fin N'.n, ∃ starPos : Fin N'.n → R3,
        let starMap : (Fin N'.n → ℝ) → R3 := fun w => ∑ i : Fin N'.n, w i • starPos i
        starPos u = 0 ∧
        Set.InjOn starMap (N'.closedStar u) ∧
        ((∀ f : Finset (Fin N'.n), N'.isBdryFace f → u ∉ f) →
          ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap '' N'.closedStar u) ∧
        ((∃ f : Finset (Fin N'.n), N'.isBdryFace f ∧ u ∈ f) →
          (∀ w ∈ N'.closedStar u, 0 ≤ (starMap w) 2) ∧
          (∀ w ∈ N'.closedStar u, (starMap w) 2 = 0 ↔ w ∈ N'.bdryCarrier) ∧
          ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap '' N'.closedStar u) :=
by
  intro N N' π' hStarN hCover' hRef hInj hCarr hBdry u

  have hSimpMono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hSub w ⟨hw_nn, hw_sum, hw_supp⟩
    exact ⟨hw_nn, hw_sum, fun i hi => hw_supp i (fun hs₁ => hi (hSub hs₁))⟩

  have hBdrySubCarr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hwf⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      simp [hL] at hlen
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        simp [hL]
      rw [List.mem_filter, decide_eq_true_eq] at ht_mem
      exact ⟨t, ht_mem.1, hSimpMono ht_mem.2 hwf⟩

  have hStarSubCarr : ∀ (K : ZHCombMan3) (v : Fin K.n), K.closedStar v ⊆ K.carrier := by
    rintro K v w ⟨t, ht, _, hw⟩
    exact ⟨t, ht, hw⟩

  have hSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · exact Fintype.sum_pi_single' v (1 : ℝ)
    · intro i hi
      have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hPosMem : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ} {v : Fin n},
      w ∈ zhSimplexCarrier n s → 0 < w v → v ∈ s := by
    intro n s w v hw hpos
    by_contra hv
    have h0 : w v = 0 := hw.2.2 v hv
    linarith

  have hExistsPos : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s → ∃ v : Fin n, 0 < w v := by
    intro n s w hw
    by_contra h
    have hle : ∀ i : Fin n, w i ≤ 0 := fun i => not_lt.mp (fun hpos => h ⟨i, hpos⟩)
    have h0 : ∀ i : Fin n, w i = 0 := fun i => le_antisymm (hle i) (hw.1 i)
    have h1 := hw.2.1
    simp [h0] at h1

  have hConvSimp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]

  have hCompSimp : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          ({w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
           ⋂ i : Fin n₀, {w : Fin n₀ → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp [zhSimplexCarrier]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
         (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n₀ => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ k : Fin n₀, w k :=
      Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hBasisDecomp : ∀ {n : ℕ} (w : Fin n → ℝ),
      w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
    intro n w
    ext k
    rw [Finset.sum_apply]
    simp [Pi.single_apply]

  let e_u : Fin N'.n → ℝ := Pi.single u (1 : ℝ)
  let z_u : Fin N.n → ℝ := π' e_u
  obtain ⟨t'_u, ht'_u, hu_t'u⟩ := hCover' u
  have he_u_simp : e_u ∈ zhSimplexCarrier N'.n (zhTetFinset t'_u) := hSingleMem hu_t'u
  have he_u_carr : e_u ∈ N'.carrier := ⟨t'_u, ht'_u, he_u_simp⟩
  obtain ⟨t_u, ht_u, hSub_tu⟩ := hRef t'_u ht'_u
  have hz_u_tu : z_u ∈ zhSimplexCarrier N.n (zhTetFinset t_u) := hSub_tu ⟨e_u, he_u_simp, rfl⟩
  obtain ⟨v₀, hc₀⟩ := hExistsPos hz_u_tu
  let c₀ : ℝ := z_u v₀
  have hv₀_tu : v₀ ∈ zhTetFinset t_u := hPosMem hz_u_tu hc₀
  let S₀ : Set (Fin N.n → ℝ) := N.closedStar v₀
  have hz_u_S₀ : z_u ∈ S₀ := ⟨t_u, ht_u, hv₀_tu, hz_u_tu⟩

  have hMapsStar : ∀ w' ∈ N'.closedStar u, π' w' ∈ S₀ := by
    rintro w' ⟨t', ht', hu_t', hw'_t'⟩
    obtain ⟨t, ht, hSub_t⟩ := hRef t' ht'
    have hz_u_t : z_u ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
      hSub_t ⟨e_u, hSingleMem hu_t', rfl⟩
    have hv₀_t : v₀ ∈ zhTetFinset t := hPosMem hz_u_t hc₀
    exact ⟨t, ht, hv₀_t, hSub_t ⟨w', hw'_t', rfl⟩⟩

  have hBdryIff : ∀ w' ∈ N'.carrier, π' w' ∈ N.bdryCarrier ↔ w' ∈ N'.bdryCarrier := by
    intro w' hw'_carr
    constructor
    · intro hπ_bdry
      rw [← hBdry] at hπ_bdry
      rcases hπ_bdry with ⟨w'', hw''_bdry, hEq⟩
      have hw''_carr : w'' ∈ N'.carrier := hBdrySubCarr N' hw''_bdry
      have hw_eq : w'' = w' := hInj hw''_carr hw'_carr hEq
      rwa [← hw_eq]
    · intro hw'_bdry
      rw [← hBdry]
      exact Set.mem_image_of_mem π' hw'_bdry

  have hBdryVertIff :
      (∃ f : Finset (Fin N'.n), N'.isBdryFace f ∧ u ∈ f) ↔ z_u ∈ N.bdryCarrier := by
    constructor
    · rintro ⟨f, hf, hu_f⟩
      have he_bdry : e_u ∈ N'.bdryCarrier := ⟨f, hf, hSingleMem hu_f⟩
      exact (hBdryIff e_u he_u_carr).mpr he_bdry
    · intro hz_bdry
      have he_bdry : e_u ∈ N'.bdryCarrier := (hBdryIff e_u he_u_carr).mp hz_bdry
      rcases he_bdry with ⟨f, hf, he_f⟩
      have he_pos : 0 < e_u u := by simp [e_u]
      exact ⟨f, hf, hPosMem he_f he_pos⟩

  have hComp_carr' : IsCompact N'.carrier := by
    have hEq : N'.carrier = ⋃ t' ∈ N'.tets.toFinset, zhSimplexCarrier N'.n (zhTetFinset t') := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact N'.tets.toFinset.isCompact_biUnion fun t' _ => hCompSimp N'.n (zhTetFinset t')

  have hComp_S₀ : IsCompact S₀ := by
    let starTets := (N.tets.filter (fun t => decide (v₀ ∈ zhTetFinset t))).toFinset
    have hEq : S₀ = ⋃ t ∈ starTets, zhSimplexCarrier N.n (zhTetFinset t) := by
      ext w
      simp [S₀, starTets, ZHCombMan3.closedStar, and_assoc]
    rw [hEq]
    exact starTets.isCompact_biUnion fun t _ => hCompSimp N.n (zhTetFinset t)

  obtain ⟨starPos₀, hPos₀_v₀, hInj₀, hInt₀, hBdry₀⟩ := hStarN.2 v₀
  let L₀ : (Fin N.n → ℝ) →ₗ[ℝ] R3 :=
    { toFun := fun z => ∑ j : Fin N.n, z j • starPos₀ j
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

  have hL₀_v₀ : L₀ (Pi.single v₀ (1 : ℝ)) = 0 := by
    change ∑ j : Fin N.n, (Pi.single v₀ (1 : ℝ) : Fin N.n → ℝ) j • starPos₀ j = 0
    rw [Fintype.sum_eq_single v₀]
    · simp [hPos₀_v₀]
    · intro j hj
      simp [Pi.single_eq_of_ne hj]

  let p_u : R3 := L₀ z_u
  let starPos : Fin N'.n → R3 := fun i => L₀ (π' (Pi.single i (1 : ℝ))) - p_u
  let starMap : (Fin N'.n → ℝ) → R3 := fun w => ∑ i : Fin N'.n, w i • starPos i

  have hStarPos_u : starPos u = 0 := by
    dsimp only [starPos, p_u, z_u, e_u]
    exact sub_self _

  have hStarMap_eq : ∀ w' : Fin N'.n → ℝ, (∑ i : Fin N'.n, w' i = 1) →
      starMap w' = L₀ (π' w') - p_u := by
    intro w' hw'_sum
    have hL₀_π' : L₀ (π' w') = ∑ i : Fin N'.n, w' i • L₀ (π' (Pi.single i (1 : ℝ))) := by
      conv_lhs => rw [hBasisDecomp w']
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
    dsimp only [starMap, starPos]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw'_sum, one_smul, hL₀_π']

  have hStarSum1 : ∀ w' ∈ N'.closedStar u, ∑ i : Fin N'.n, w' i = 1 := by
    rintro w' ⟨_, _, _, hw'⟩
    exact hw'.2.1

  have hInj_star : Set.InjOn starMap (N'.closedStar u) := by
    intro w'₁ hw'₁ w'₂ hw'₂ hEq
    rw [hStarMap_eq w'₁ (hStarSum1 w'₁ hw'₁), hStarMap_eq w'₂ (hStarSum1 w'₂ hw'₂),
      sub_left_inj] at hEq
    have hπ_eq : π' w'₁ = π' w'₂ := hInj₀ (hMapsStar w'₁ hw'₁) (hMapsStar w'₂ hw'₂) hEq
    exact hInj (hStarSubCarr N' u hw'₁) (hStarSubCarr N' u hw'₂) hπ_eq

  let Z_opp : Set (Fin N'.n → ℝ) := N'.carrier ∩ {w' | w' u = 0}
  let K_opp : Set (Fin N.n → ℝ) := π' '' Z_opp
  have hComp_Zopp : IsCompact Z_opp :=
    hComp_carr'.inter_right (isClosed_eq (continuous_apply u) continuous_const)
  have hCont_π' : Continuous π' := π'.continuous_of_finiteDimensional
  have hClosed_Kopp : IsClosed K_opp := (hComp_Zopp.image hCont_π').isClosed
  have hz_u_compl : z_u ∈ K_oppᶜ := by
    rintro ⟨w', ⟨hw'_carr, hw'0⟩, hEq⟩
    have hw'_eq : w' = e_u := hInj hw'_carr he_u_carr hEq
    have h1 : w' u = 1 := by rw [hw'_eq]; simp [e_u]
    linarith [show w' u = 0 from hw'0]
  obtain ⟨r₁, hr₁_pos, hBall_r₁⟩ := Metric.isOpen_iff.mp hClosed_Kopp.isOpen_compl z_u hz_u_compl

  have hLiftNear : ∀ w ∈ N.carrier, dist w z_u < r₁ → ∃ w' ∈ N'.closedStar u, π' w' = w := by
    intro w hw_carr hdist
    rw [← hCarr] at hw_carr
    rcases hw_carr with ⟨w', hw'_carr, rfl⟩
    have hnot_Kopp : π' w' ∉ K_opp := hBall_r₁ hdist
    have hw'u_ne : w' u ≠ 0 := fun h0 => hnot_Kopp ⟨w', ⟨hw'_carr, h0⟩, rfl⟩
    rcases hw'_carr with ⟨t', ht', hw'_t'⟩
    have hw'u_pos : 0 < w' u := lt_of_le_of_ne (hw'_t'.1 u) (Ne.symm hw'u_ne)
    exact ⟨w', ⟨t', ht', hPosMem hw'_t' hw'u_pos, hw'_t'⟩, rfl⟩

  let Y₀ : Set R3 := ⇑L₀ '' S₀
  have : CompactSpace ↥S₀ := isCompact_iff_compactSpace.mp hComp_S₀
  let g₀ : ↥S₀ → ↥Y₀ := fun z => ⟨L₀ z.1, ⟨z.1, z.2, rfl⟩⟩
  have hBij_g₀ : Function.Bijective g₀ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hInj₀ x.2 y.2 (Subtype.ext_iff.mp hxy))
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hCont_L₀ : Continuous L₀ := L₀.continuous_of_finiteDimensional
  have hCont_g₀ : Continuous g₀ := (hCont_L₀.comp continuous_subtype_val).subtype_mk _
  let e₀ : ↥S₀ ≃ ↥Y₀ := Equiv.ofBijective g₀ hBij_g₀
  have hCont_esymm : Continuous e₀.symm :=
    (show Continuous ⇑e₀ from hCont_g₀).continuous_symm_of_equiv_compact_to_t2

  have hHomothety : ∀ (ε₀ : ℝ), 0 < ε₀ →
      ∃ (α δ_x : ℝ), 0 < α ∧ 0 < δ_x ∧
        ∀ x : R3, ‖x‖ < δ_x →
          ‖α • (p_u + x)‖ < ε₀ ∧ (α • (p_u + x) ∈ Y₀ → x ∈ starMap '' N'.closedStar u) := by
    intro ε₀ hε₀
    have hDenom_pos : 0 < ‖p_u‖ + 1 := by linarith [norm_nonneg p_u]
    let α : ℝ := min 1 ((ε₀ / 4) / (‖p_u‖ + 1))
    have hα_pos : 0 < α := lt_min zero_lt_one (div_pos (by linarith) hDenom_pos)
    have hα_le1 : α ≤ 1 := min_le_left _ _
    have hα_mul : α * (‖p_u‖ + 1) ≤ ε₀ / 4 := (le_div_iff₀ hDenom_pos).mp (min_le_right _ _)
    have hα_pu : ‖α • p_u‖ < ε₀ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
      nlinarith [norm_nonneg p_u]
    let e_v₀ : Fin N.n → ℝ := Pi.single v₀ (1 : ℝ)
    let z_α : Fin N.n → ℝ := (1 - α) • e_v₀ + α • z_u
    have hz_α_tu : z_α ∈ zhSimplexCarrier N.n (zhTetFinset t_u) :=
      hConvSimp N.n (zhTetFinset t_u) (hSingleMem hv₀_tu) hz_u_tu
        (by linarith) (le_of_lt hα_pos) (by ring)
    have hz_α_S₀ : z_α ∈ S₀ := ⟨t_u, ht_u, hv₀_tu, hz_α_tu⟩
    have hL₀_zα : L₀ z_α = α • p_u := by
      dsimp only [z_α, p_u]
      rw [map_add, map_smul, map_smul, hL₀_v₀, smul_zero, zero_add]
    let y_base : ↥Y₀ := ⟨α • p_u, ⟨z_α, hz_α_S₀, hL₀_zα⟩⟩
    have he_base : e₀ ⟨z_α, hz_α_S₀⟩ = y_base := Subtype.ext hL₀_zα
    have he_symm_base : (e₀.symm y_base).1 = z_α := by
      rw [← he_base, e₀.symm_apply_apply]
    have hz_α_v₀ : z_α v₀ = 1 - α + α * c₀ := by
      dsimp only [z_α, e_v₀, c₀]
      simp
    let η : ℝ := min (α * c₀ / 2) (α * r₁)
    have hη_pos : 0 < η :=
      lt_min (div_pos (mul_pos hα_pos hc₀) two_pos) (mul_pos hα_pos hr₁_pos)
    obtain ⟨δ_symm, hδ_symm_pos, hCont_δ⟩ :=
      Metric.continuous_iff.mp hCont_esymm y_base η hη_pos
    let δ_x : ℝ := min (ε₀ / (2 * α)) (δ_symm / α)
    have h2α_pos : 0 < 2 * α := by linarith
    have hδx_pos : 0 < δ_x := lt_min (div_pos hε₀ h2α_pos) (div_pos hδ_symm_pos hα_pos)
    refine ⟨α, δ_x, hα_pos, hδx_pos, fun x hx_lt => ?_⟩
    have hx_ε : ‖x‖ < ε₀ / (2 * α) := lt_of_lt_of_le hx_lt (min_le_left _ _)
    have hx_δ : ‖x‖ < δ_symm / α := lt_of_lt_of_le hx_lt (min_le_right _ _)
    have hαx_ε : α * ‖x‖ < ε₀ / 2 := by
      have h1 : ‖x‖ * (2 * α) < ε₀ := (lt_div_iff₀ h2α_pos).mp hx_ε
      linarith
    have hαx_δ : α * ‖x‖ < δ_symm := by
      have h1 : ‖x‖ * α < δ_symm := (lt_div_iff₀ hα_pos).mp hx_δ
      linarith
    have hNorm_bound : ‖α • (p_u + x)‖ < ε₀ := by
      calc ‖α • (p_u + x)‖
          = ‖α • p_u + α • x‖ := by rw [smul_add]
        _ ≤ ‖α • p_u‖ + ‖α • x‖ := norm_add_le _ _
        _ = ‖α • p_u‖ + α * ‖x‖ := by
            rw [norm_smul α x, Real.norm_of_nonneg (le_of_lt hα_pos)]
        _ < ε₀ := by linarith
    refine ⟨hNorm_bound, fun hy_mem => ?_⟩
    let y_sub : ↥Y₀ := ⟨α • (p_u + x), hy_mem⟩
    let z : Fin N.n → ℝ := (e₀.symm y_sub).1
    have hz_S₀ : z ∈ S₀ := (e₀.symm y_sub).2
    have hL₀_z : L₀ z = α • (p_u + x) := congrArg Subtype.val (e₀.apply_symm_apply y_sub)
    have hdist_y : dist y_sub y_base < δ_symm := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖α • (p_u + x) - α • p_u‖ < δ_symm
      rw [smul_add, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
      exact hαx_δ
    have hz_close : ‖z - z_α‖ < η := by
      have h1 := hCont_δ y_sub hdist_y
      rwa [Subtype.dist_eq, he_symm_base, dist_eq_norm] at h1
    rcases hz_S₀ with ⟨t_z, ht_z, hv₀_tz, hz_tz⟩
    let w : Fin N.n → ℝ := α⁻¹ • (z - (1 - α) • e_v₀)
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hαinv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
    have hw_tz : w ∈ zhSimplexCarrier N.n (zhTetFinset t_z) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        dsimp only [w, e_v₀]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hj : j = v₀
        · rw [hj]
          have hv₀_diff : |z v₀ - z_α v₀| ≤ ‖z - z_α‖ := by
            simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z - z_α) v₀
          have hη_c : η ≤ α * c₀ / 2 := min_le_left _ _
          have h_abs : |z v₀ - z_α v₀| < α * c₀ / 2 := by linarith
          have h_lo : -(α * c₀ / 2) < z v₀ - z_α v₀ := (abs_lt.mp h_abs).1
          have h_pos_num : 0 < z v₀ - (1 - α) * 1 := by
            linarith [hz_α_v₀, mul_pos hα_pos hc₀]
          simp only [Pi.single_eq_same]
          exact le_of_lt (mul_pos hαinv_pos h_pos_num)
        · simp only [Pi.single_eq_of_ne hj, mul_zero, sub_zero]
          exact mul_nonneg (le_of_lt hαinv_pos) (hz_tz.1 j)
      · dsimp only [w, e_v₀]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hz_tz.2.1, Fintype.sum_pi_single', mul_one]
        have hsub : 1 - (1 - α) = α := by ring
        rw [hsub, inv_mul_cancel₀ hα_ne]
      · intro j hj
        have hj_ne : j ≠ v₀ := fun hEq => hj (hEq ▸ hv₀_tz)
        dsimp only [w, e_v₀]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hz_tz.2.2 j hj,
          Pi.single_eq_of_ne hj_ne, mul_zero, sub_zero]
    have hw_sub_eq : w - z_u = α⁻¹ • (z - z_α) := by
      ext j
      dsimp only [w, z_α]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hα_ne]
      ring
    have hw_dist : dist w z_u < r₁ := by
      rw [dist_eq_norm, hw_sub_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hαinv_pos)]
      have hη_r : ‖z - z_α‖ < α * r₁ := lt_of_lt_of_le hz_close (min_le_right _ _)
      calc α⁻¹ * ‖z - z_α‖
          < α⁻¹ * (α * r₁) := mul_lt_mul_of_pos_left hη_r hαinv_pos
        _ = r₁ := inv_mul_cancel_left₀ hα_ne r₁
    obtain ⟨w', hw'_star, hπw'⟩ := hLiftNear w ⟨t_z, ht_z, hw_tz⟩ hw_dist
    refine ⟨w', hw'_star, ?_⟩
    rw [hStarMap_eq w' (hStarSum1 w' hw'_star), hπw']
    dsimp only [w, e_v₀]
    rw [map_smul, map_sub, map_smul, hL₀_z, hL₀_v₀, smul_zero, sub_zero,
      inv_smul_smul₀ hα_ne, add_sub_cancel_left]

  refine ⟨starPos, hStarPos_u, hInj_star, ?_, ?_⟩
  · intro hNotBdry_u
    have hz_u_not_bdry : z_u ∉ N.bdryCarrier := by
      intro hz
      rcases hBdryVertIff.mpr hz with ⟨f, hf, hu_f⟩
      exact hNotBdry_u f hf hu_f
    by_cases hb₀ : ∃ g : Finset (Fin N.n), N.isBdryFace g ∧ v₀ ∈ g
    · obtain ⟨hGe₀, hZero₀, ε₀, hε₀, hHalf₀⟩ := hBdry₀ hb₀
      have hp_u2_ge : 0 ≤ p_u 2 := hGe₀ z_u hz_u_S₀
      have hp_u2_ne : p_u 2 ≠ 0 := fun h0 => hz_u_not_bdry ((hZero₀ z_u hz_u_S₀).mp h0)
      have hp_u2_pos : 0 < p_u 2 := lt_of_le_of_ne hp_u2_ge (Ne.symm hp_u2_ne)
      obtain ⟨α, δ_x, hα_pos, hδx_pos, hHom⟩ := hHomothety ε₀ hε₀
      refine ⟨min δ_x (p_u 2), lt_min hδx_pos hp_u2_pos, fun x hx => ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hx_δ : ‖x‖ < δ_x := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_pu : ‖x‖ < p_u 2 := lt_of_lt_of_le hx (min_le_right _ _)
      have hx2_abs : |x 2| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
      have hx2_lo : -(p_u 2) < x 2 := (abs_lt.mp (lt_of_le_of_lt hx2_abs hx_pu)).1
      have hy2_nonneg : 0 ≤ (α • (p_u + x)) 2 := by
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        exact mul_nonneg (le_of_lt hα_pos) (by linarith)
      exact (hHom x hx_δ).2 (hHalf₀ ⟨(hHom x hx_δ).1, hy2_nonneg⟩)
    · obtain ⟨ε₀, hε₀, hBall₀⟩ := hInt₀ (fun g hg hv => hb₀ ⟨g, hg, hv⟩)
      obtain ⟨α, δ_x, _, hδx_pos, hHom⟩ := hHomothety ε₀ hε₀
      refine ⟨δ_x, hδx_pos, fun x hx => ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hy_ball : α • (p_u + x) ∈ Metric.ball (0 : R3) ε₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hHom x hx).1
      exact (hHom x hx).2 (hBall₀ hy_ball)
  · intro hBdry_u
    have hz_u_bdry : z_u ∈ N.bdryCarrier := hBdryVertIff.mp hBdry_u
    rcases hz_u_bdry with ⟨g, hg, hz_u_g⟩
    have hb₀ : ∃ g' : Finset (Fin N.n), N.isBdryFace g' ∧ v₀ ∈ g' :=
      ⟨g, hg, hPosMem hz_u_g hc₀⟩
    obtain ⟨hGe₀, hZero₀, ε₀, hε₀, hHalf₀⟩ := hBdry₀ hb₀
    have hp_u2_zero : p_u 2 = 0 := (hZero₀ z_u hz_u_S₀).mpr ⟨g, hg, hz_u_g⟩
    have hStar2 : ∀ w' ∈ N'.closedStar u, (starMap w') 2 = (L₀ (π' w')) 2 := by
      intro w' hw'
      rw [hStarMap_eq w' (hStarSum1 w' hw'), PiLp.sub_apply, hp_u2_zero, sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro w' hw'
      rw [hStar2 w' hw']
      exact hGe₀ (π' w') (hMapsStar w' hw')
    · intro w' hw'
      rw [hStar2 w' hw']
      exact (hZero₀ (π' w') (hMapsStar w' hw')).trans (hBdryIff w' (hStarSubCarr N' u hw'))
    · obtain ⟨α, δ_x, hα_pos, hδx_pos, hHom⟩ := hHomothety ε₀ hε₀
      refine ⟨δ_x, hδx_pos, ?_⟩
      rintro x ⟨hx_norm, hx2⟩
      have hy2_nonneg : 0 ≤ (α • (p_u + x)) 2 := by
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hp_u2_zero, zero_add]
        exact mul_nonneg (le_of_lt hα_pos) hx2
      exact (hHom x hx_norm).2 (hHalf₀ ⟨(hHom x hx_norm).1, hy2_nonneg⟩)


theorem ssbc_global_func_arrangement_man3_subdiv : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    SSBCStarAffineUpgradeProp →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      ∃ (N' : ZHCombMan3) (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ)),
        IsSSBCLambdaRefinement N Λ N' π' :=
by
  intro hArrPoset hUpgrade N Λ hStarN
  let N' : ZHCombMan3 := ssbcRefMan3 N Λ
  let π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) := ssbcRefProj N Λ
  have hGlue : SSBCRefLocalGlueSpec N Λ :=
    ssbc_arr_local_chambers_and_bary_glue hArrPoset N Λ hStarN.1
  obtain ⟨hNe, hNodup, hCard4, hCover, hInj, hCarr, hLam5, hLam6⟩ :=
    ssbc_arr_carrier_bij_and_lambda_cells hArrPoset N Λ hStarN.1 hGlue
  obtain ⟨hFaceMult, hBdry, hOri⟩ :=
    ssbc_arr_face_mult_bdry_and_orient hArrPoset N Λ hStarN.1 hGlue hNodup
  have hRef : ∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
      π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ zhSimplexCarrier N.n (zhTetFinset t) := by
    intro t' ht'
    obtain ⟨t, ht, C, hC_sub, _, _, hSubC, _⟩ := hLam5 t' ht'
    exact ⟨t, ht, hSubC.trans hC_sub⟩
  have hStarCharts :=
    ssbc_arr_homothety_star_charts N N' π' hStarN hCover hRef hInj hCarr hBdry
  have hStarN' : IsPECSStarAffineMan3 N' :=
    hUpgrade N' ⟨hNe, hNodup, hCard4, hCover, hFaceMult, hOri, hStarCharts⟩
  exact ⟨N', π', hStarN', hInj, hCarr, hBdry, hLam5, hLam6⟩


theorem ssbc_slice_carrier_density_and_two_sided_tets : ∀ (M : ZHCombMan3) (Sigma_set P_set : Set (Fin M.n → ℝ))
      (T_raw : Finset (Finset (Fin M.n))),
      IsZHOrientablePLMan3 M →
      IsSSBCLocalTwoSidedSlice M Sigma_set P_set →
      (∀ s : Finset (Fin M.n),
        s ∈ T_raw ↔
          (s.card = 3 ∧ (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧
            zhSimplexCarrier M.n s ⊆ Sigma_set)) →
      Sigma_set = (⋃ s ∈ T_raw, zhSimplexCarrier M.n s) ∧
      (∀ s ∈ T_raw,
        (∃! t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t ∈ M.tets ∧ s ⊆ zhTetFinset t ∧
            ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∉ P_set) ∧
        (∃! t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t ∈ M.tets ∧ s ⊆ zhTetFinset t ∧
            ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∈ P_set \ Sigma_set)) :=
by
  intro M Sigma_set P_set T_raw hMan hSlice hT_raw
  have hNodup_map : (M.tets.map zhTetFinset).Nodup := hMan.2.1
  have hCard4 : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hMan.2.2.1
  have hFace12 :
      ∀ f : Finset (Fin M.n), f.card = 3 → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) →
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
    hMan.2.2.2.2.1
  have hSubCarr : Sigma_set ⊆ M.carrier \ M.bdryCarrier := hSlice.2.1
  have hDisjOpen4 :
      ∀ t ∈ M.tets,
        Disjoint {w ∈ zhSimplexCarrier M.n (zhTetFinset t) | ∀ v ∈ zhTetFinset t, 0 < w v}
          Sigma_set :=
    hSlice.2.2.1
  have hRelIntSub :
      ∀ t ∈ M.tets, ∀ s ⊆ zhTetFinset t, s.Nonempty →
        ({w ∈ zhSimplexCarrier M.n s | ∀ v ∈ s, 0 < w v} ∩ Sigma_set).Nonempty →
        zhSimplexCarrier M.n s ⊆ Sigma_set :=
    hSlice.2.2.2.1
  have hChart :
      ∀ v : Fin M.n, Pi.single v (1 : ℝ) ∈ Sigma_set →
        ∃ slicePos : Fin M.n → R3,
          let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
          slicePos v = 0 ∧
          Set.InjOn sliceMap (M.closedStar v) ∧
          (∀ w ∈ M.closedStar v, (sliceMap w) 2 = 0 ↔ w ∈ Sigma_set) ∧
          (∀ w ∈ M.closedStar v, 0 ≤ (sliceMap w) 2 ↔ w ∈ P_set) ∧
          (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' M.closedStar v) :=
    hSlice.2.2.2.2
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    simp [BraidClosure.mkR3]
  have hR3_norm_sq : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    intro x
    have hsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hsq
    simpa only [Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hNorm_lt_of_sq : ∀ (x : R3) (r : ℝ), 0 < r → ‖x‖ ^ 2 < r ^ 2 → ‖x‖ < r := by
    intro x r hr hsq
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hSliceMap_coord :
      ∀ (slicePos : Fin M.n → R3) (w : Fin M.n → ℝ) (k : Fin 3),
        (∑ i : Fin M.n, w i • slicePos i) k = ∑ i : Fin M.n, w i * (slicePos i k) := by
    intro slicePos w k
    have hlp := congrFun
      (WithLp.ofLp_sum 2 (Fin 3 → ℝ) Finset.univ (fun i : Fin M.n => w i • slicePos i)) k
    rw [Finset.sum_apply] at hlp
    exact hlp
  have hSliceMap_single :
      ∀ (slicePos : Fin M.n → R3) (u : Fin M.n),
        (∑ i : Fin M.n, ((Pi.single u (1 : ℝ) : Fin M.n → ℝ) i) • slicePos i) = slicePos u := by
    intro slicePos u
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hiu
      simp [Pi.single_eq_of_ne hiu]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hSliceMap_comb :
      ∀ (slicePos : Fin M.n → R3) (a b : ℝ) (w₁ w₂ : Fin M.n → ℝ),
        (∑ i : Fin M.n, ((a • w₁ + b • w₂) i) • slicePos i) =
          a • (∑ i : Fin M.n, w₁ i • slicePos i) + b • (∑ i : Fin M.n, w₂ i • slicePos i) := by
    intro slicePos a b w₁ w₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  have hSimpMono :
      ∀ {s₁ s₂ : Finset (Fin M.n)}, s₁ ⊆ s₂ →
        zhSimplexCarrier M.n s₁ ⊆ zhSimplexCarrier M.n s₂ := by
    intro s₁ s₂ hs₁₂ w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h => hi (hs₁₂ h))⟩
  have hSingleMem :
      ∀ (s : Finset (Fin M.n)) (v : Fin M.n), v ∈ s →
        Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n s := by
    intro s v hv
    refine ⟨?_, Fintype.sum_pi_single' v (1 : ℝ), ?_⟩
    · intro i
      by_cases hiv : i = v
      · subst hiv; simp
      · simp [Pi.single_eq_of_ne hiv]
    · intro i hi
      have hiv : i ≠ v := fun h => hi (h ▸ hv)
      simp [hiv]
  have hConvSimp :
      ∀ (s : Finset (Fin M.n)) {a b : ℝ} {w₁ w₂ : Fin M.n → ℝ},
        0 ≤ a → 0 ≤ b → a + b = 1 →
        w₁ ∈ zhSimplexCarrier M.n s → w₂ ∈ zhSimplexCarrier M.n s →
        a • w₁ + b • w₂ ∈ zhSimplexCarrier M.n s := by
    intro s a b w₁ w₂ ha hb hab hw₁ hw₂
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp [hw₁.2.2 i hi, hw₂.2.2 i hi]
  let baryOf : Finset (Fin M.n) → (Fin M.n → ℝ) :=
    fun s i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hBaryMem :
      ∀ (s : Finset (Fin M.n)), s.Nonempty →
        baryOf s ∈ zhSimplexCarrier M.n s ∧ ∀ u ∈ s, 0 < baryOf s u := by
    intro s hs_ne
    have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
    have hcard_rpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hinv_pos : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.mpr hcard_rpos
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [baryOf]
      split_ifs
      · exact le_of_lt hinv_pos
      · exact le_rfl
    · dsimp only [baryOf]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hcard_rpos)]
    · intro i hi
      dsimp only [baryOf]
      simp [hi]
    · intro u hu
      dsimp only [baryOf]
      simp [hu, hinv_pos]
  have hCompSimp : ∀ A : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n A) := by
    intro A
    have hEq : zhSimplexCarrier M.n A =
        (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin M.n → ℝ | (∑ i : Fin M.n, w i) = 1} ∩
          ⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ A → w i = 0}) := by
      ext w
      simp [zhSimplexCarrier]
    have hClosed : IsClosed (zhSimplexCarrier M.n A) := by
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const).inter (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ A
      · have hUniv : {w : Fin M.n → ℝ | i ∉ A → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin M.n → ℝ | i ∉ A → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    have hCubeComp : IsCompact (Set.univ.pi fun _ : Fin M.n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine IsCompact.of_isClosed_subset hCubeComp hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ k : Fin M.n, w k :=
        Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hCompStar : ∀ v : Fin M.n, IsCompact (M.closedStar v) := by
    intro v
    let S_v := M.tets.toFinset.filter (fun t => v ∈ zhTetFinset t)
    have hEq : M.closedStar v =
        ⋃ t ∈ (S_v : Set (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
          zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.closedStar, S_v, and_assoc]
    rw [hEq]
    exact S_v.finite_toSet.isCompact_biUnion (fun t _ => hCompSimp (zhTetFinset t))
  have hPosSupp :
      ∀ t ∈ M.tets, ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t), w ∈ Sigma_set →
        ∃ q : Finset (Fin M.n),
          q ⊆ zhTetFinset t ∧
          (∀ u : Fin M.n, u ∈ q ↔ (u ∈ zhTetFinset t ∧ 0 < w u)) ∧
          w ∈ zhSimplexCarrier M.n q ∧
          zhSimplexCarrier M.n q ⊆ Sigma_set ∧
          1 ≤ q.card ∧ q.card ≤ 3 := by
    intro t ht w hw hw_sig
    let q : Finset (Fin M.n) :=
      @Finset.filter (Fin M.n) (fun i => 0 < w i) (Classical.decPred _) (zhTetFinset t)
    have hq_sub : q ⊆ zhTetFinset t :=
      @Finset.filter_subset (Fin M.n) (fun i => 0 < w i) (Classical.decPred _) (zhTetFinset t)
    have hq_iff : ∀ u : Fin M.n, u ∈ q ↔ (u ∈ zhTetFinset t ∧ 0 < w u) := by
      intro u
      exact @Finset.mem_filter (Fin M.n) (fun i => 0 < w i) (Classical.decPred _) (zhTetFinset t) u
    have hw_q : w ∈ zhSimplexCarrier M.n q := by
      refine ⟨hw.1, hw.2.1, ?_⟩
      intro i hi
      by_cases hit : i ∈ zhTetFinset t
      · have hnot_pos : ¬ (0 < w i) := fun hp => hi ((hq_iff i).mpr ⟨hit, hp⟩)
        linarith [hw.1 i]
      · exact hw.2.2 i hit
    have hq_ne : q.Nonempty := by
      by_contra hq_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hq_emp
      have hzero : ∀ i : Fin M.n, w i = 0 := by
        intro i
        have hi : i ∉ q := by simp [hq_emp]
        exact hw_q.2.2 i hi
      have hsum0 : (∑ i : Fin M.n, w i) = 0 :=
        Finset.sum_eq_zero (fun i _ => hzero i)
      linarith [hw.2.1]
    have hq_pos : ∀ u ∈ q, 0 < w u := fun u hu => ((hq_iff u).mp hu).2
    have hq_sig : zhSimplexCarrier M.n q ⊆ Sigma_set :=
      hRelIntSub t ht q hq_sub hq_ne ⟨w, ⟨hw_q, hq_pos⟩, hw_sig⟩
    have hq_pos_card : 1 ≤ q.card := Finset.card_pos.mpr hq_ne
    have hq_le4 : q.card ≤ 4 := by
      calc q.card ≤ (zhTetFinset t).card := Finset.card_le_card hq_sub
        _ = 4 := hCard4 t ht
    have hq_ne4 : q.card ≠ 4 := by
      intro hq4
      have hq_eq : q = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le hq_sub (by rw [hCard4 t ht, hq4])
      have hw_open : w ∈ {z ∈ zhSimplexCarrier M.n (zhTetFinset t) | ∀ u ∈ zhTetFinset t, 0 < z u} := by
        refine ⟨hw, fun u hu => ?_⟩
        rw [← hq_eq] at hu
        exact hq_pos u hu
      exact Set.disjoint_left.mp (hDisjOpen4 t ht) hw_open hw_sig
    exact ⟨q, hq_sub, hq_iff, hw_q, hq_sig, hq_pos_card, by omega⟩
  have hSupportBallLift :
      ∀ (t₀ : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t₀ ∈ M.tets →
      ∀ (s : Finset (Fin M.n)), s ⊆ zhTetFinset t₀ →
      zhSimplexCarrier M.n s ⊆ Sigma_set →
      ∀ (v : Fin M.n), v ∈ s →
      ∀ (slicePos : Fin M.n → R3) (ε : ℝ),
        let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
        slicePos v = 0 →
        Set.InjOn sliceMap (M.closedStar v) →
        (∀ w ∈ M.closedStar v, (sliceMap w) 2 = 0 ↔ w ∈ Sigma_set) →
        0 < ε →
        Metric.ball (0 : R3) ε ⊆ sliceMap '' M.closedStar v →
        ∃ (α δ : ℝ),
          0 < α ∧ α ≤ 1 ∧ 0 < δ ∧ δ ≤ ε / 2 ∧
          let p_s : R3 := α • sliceMap (baryOf s)
          p_s 2 = 0 ∧
          ∀ x : R3, ‖x - p_s‖ < δ →
            ∃ t ∈ M.tets, v ∈ zhTetFinset t ∧ s ⊆ zhTetFinset t ∧
              ∃ z ∈ zhSimplexCarrier M.n (zhTetFinset t),
                z ∈ M.closedStar v ∧ sliceMap z = x ∧ ∀ u ∈ s, 0 < z u := by
    intro t₀ ht₀ s hs_sub hs_sig v hv slicePos ε sliceMap hPos_v hInj_star hIff_sig hε_pos hBall_sub
    have hs_ne : s.Nonempty := ⟨v, hv⟩
    obtain ⟨hb_mem, hb_pos⟩ := hBaryMem s hs_ne
    have hs_star : zhSimplexCarrier M.n s ⊆ M.closedStar v :=
      fun w hw => ⟨t₀, ht₀, hs_sub hv, hSimpMono hs_sub hw⟩
    let q_b : R3 := sliceMap (baryOf s)
    have hqb_z : q_b 2 = 0 := (hIff_sig (baryOf s) (hs_star hb_mem)).mpr (hs_sig hb_mem)
    have hden_pos : 0 < 2 * (‖q_b‖ + 1) := by linarith [norm_nonneg q_b]
    let α : ℝ := min 1 (ε / (2 * (‖q_b‖ + 1)))
    have hα_pos : 0 < α := lt_min zero_lt_one (div_pos hε_pos hden_pos)
    have hα_le1 : α ≤ 1 := min_le_left _ _
    have h1α_nn : 0 ≤ 1 - α := by linarith
    let w_s : Fin M.n → ℝ := (1 - α) • Pi.single v (1 : ℝ) + α • baryOf s
    have hev_mem : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n s := hSingleMem s v hv
    have hws_mem : w_s ∈ zhSimplexCarrier M.n s :=
      hConvSimp s h1α_nn (le_of_lt hα_pos) (by ring) hev_mem hb_mem
    have hws_star : w_s ∈ M.closedStar v := hs_star hws_mem
    have hws_pos : ∀ u ∈ s, 0 < w_s u := by
      intro u hu
      have hev_nn : 0 ≤ (1 - α) * (Pi.single v (1 : ℝ) : Fin M.n → ℝ) u :=
        mul_nonneg h1α_nn (hev_mem.1 u)
      have hb_pos_u : 0 < α * baryOf s u := mul_pos hα_pos (hb_pos u hu)
      dsimp only [w_s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    let p_s : R3 := α • q_b
    have hws_map : sliceMap w_s = p_s := by
      dsimp only [sliceMap, w_s, p_s, q_b]
      rw [hSliceMap_comb, hSliceMap_single, hPos_v, smul_zero, zero_add]
    have hps_z : p_s 2 = 0 := by
      dsimp only [p_s]
      simp [PiLp.smul_apply, hqb_z]
    have hps_norm : ‖p_s‖ < ε / 2 := by
      have hα_bound : α ≤ ε / (2 * (‖q_b‖ + 1)) := min_le_right _ _
      have hmul : α * (2 * (‖q_b‖ + 1)) ≤ ε := by
        calc α * (2 * (‖q_b‖ + 1))
            ≤ (ε / (2 * (‖q_b‖ + 1))) * (2 * (‖q_b‖ + 1)) :=
              mul_le_mul_of_nonneg_right hα_bound (le_of_lt hden_pos)
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
      have hnorm_eq : ‖p_s‖ = α * ‖q_b‖ := by
        dsimp only [p_s]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      linarith
    let Z_s : Set (Fin M.n → ℝ) := ⋃ u ∈ (s : Set (Fin M.n)), {z : Fin M.n → ℝ | z u = 0}
    let F_bad : Set (Fin M.n → ℝ) := M.closedStar v ∩ Z_s
    let K_bad : Set R3 := sliceMap '' F_bad
    have hClosedZ : IsClosed Z_s :=
      s.finite_toSet.isClosed_biUnion (fun u _ => isClosed_eq (continuous_apply u) continuous_const)
    have hCompF : IsCompact F_bad := (hCompStar v).inter_right hClosedZ
    have hContMap : Continuous sliceMap :=
      continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
    have hClosedK : IsClosed K_bad := (hCompF.image hContMap).isClosed
    have hps_not_K : p_s ∈ K_badᶜ := by
      intro hps_in
      rcases hps_in with ⟨z, ⟨hz_star, hz_Z⟩, hz_eq⟩
      have hzw : z = w_s := hInj_star hz_star hws_star (hz_eq.trans hws_map.symm)
      simp only [Z_s, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq] at hz_Z
      rcases hz_Z with ⟨u, hu_s, hzu0⟩
      rw [hzw] at hzu0
      linarith [hws_pos u hu_s]
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hClosedK.isOpen_compl p_s hps_not_K
    let δ : ℝ := min δ₀ (ε / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
    have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    refine ⟨α, δ, hα_pos, hα_le1, hδ_pos, hδ_le_eps, hps_z, ?_⟩
    intro x hx_dist
    have hx_norm : ‖x‖ < ε := by
      have htri : ‖x‖ ≤ ‖x - p_s‖ + ‖p_s‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - p_s) p_s
      linarith
    have hx_ball0 : x ∈ Metric.ball (0 : R3) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hx_norm
    obtain ⟨z, hz_star, hz_map⟩ := hBall_sub hx_ball0
    obtain ⟨t, ht_mem, hv_t, hz_tet⟩ := hz_star
    have hx_not_K : x ∉ K_bad := by
      have hx_ball_ps : x ∈ Metric.ball p_s δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith
      exact hδ₀_sub hx_ball_ps
    have hz_pos : ∀ u ∈ s, 0 < z u := by
      intro u hu
      have hzu_ne : z u ≠ 0 := by
        intro hzu0
        have hz_Z : z ∈ Z_s := by
          simp only [Z_s, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
          exact ⟨u, hu, hzu0⟩
        exact hx_not_K ⟨z, ⟨⟨t, ht_mem, hv_t, hz_tet⟩, hz_Z⟩, hz_map⟩
      exact lt_of_le_of_ne (hz_tet.1 u) (Ne.symm hzu_ne)
    have hs_sub_t : s ⊆ zhTetFinset t := by
      intro u hu
      by_contra hut
      have hzu0 : z u = 0 := hz_tet.2.2 u hut
      linarith [hz_pos u hu]
    exact ⟨t, ht_mem, hv_t, hs_sub_t, z, hz_tet, ⟨t, ht_mem, hv_t, hz_tet⟩, hz_map, hz_pos⟩
  have hStep2 :
      ∀ t₀ ∈ M.tets, ∀ s ⊆ zhTetFinset t₀,
        s.card = 2 → zhSimplexCarrier M.n s ⊆ Sigma_set →
        ∃ q₂ ∈ T_raw, s ⊆ q₂ := by
    intro t₀ ht₀ s hs_sub hs2 hs_sig
    obtain ⟨v, b, hvb, rfl⟩ := Finset.card_eq_two.mp hs2
    have hv_s : v ∈ ({v, b} : Finset (Fin M.n)) := by simp
    have hb_s : b ∈ ({v, b} : Finset (Fin M.n)) := by simp
    have hev_mem : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n {v, b} := hSingleMem _ v hv_s
    have heb_mem : Pi.single b (1 : ℝ) ∈ zhSimplexCarrier M.n {v, b} := hSingleMem _ b hb_s
    obtain ⟨slicePos, hPos_v, hInj_star, hIff_sig, _, ε, hε_pos, hBall_sub⟩ :=
      hChart v (hs_sig hev_mem)
    let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
    obtain ⟨α, δ, hα_pos, _, hδ_pos, _, hps_z, hLift⟩ :=
      hSupportBallLift t₀ ht₀ {v, b} hs_sub hs_sig v hv_s
        slicePos ε hPos_v hInj_star hIff_sig hε_pos hBall_sub
    let p_s : R3 := α • sliceMap (baryOf {v, b})
    have hps_z' : p_s 2 = 0 := hps_z
    let p_b : R3 := slicePos b
    have hev_star : Pi.single v (1 : ℝ) ∈ M.closedStar v :=
      ⟨t₀, ht₀, hs_sub hv_s, hSimpMono hs_sub hev_mem⟩
    have heb_star : Pi.single b (1 : ℝ) ∈ M.closedStar v :=
      ⟨t₀, ht₀, hs_sub hv_s, hSimpMono hs_sub heb_mem⟩
    have hpb_map : sliceMap (Pi.single b (1 : ℝ)) = p_b := hSliceMap_single slicePos b
    have hpv_map : sliceMap (Pi.single v (1 : ℝ)) = 0 :=
      (hSliceMap_single slicePos v).trans hPos_v
    have hpb_z : p_b 2 = 0 := by
      have h1 : (sliceMap (Pi.single b (1 : ℝ))) 2 = 0 :=
        (hIff_sig _ heb_star).mpr (hs_sig heb_mem)
      rwa [hpb_map] at h1
    have hpb_ne0 : p_b ≠ 0 := by
      intro hpb0
      have heq_map : sliceMap (Pi.single b (1 : ℝ)) = sliceMap (Pi.single v (1 : ℝ)) := by
        rw [hpb_map, hpv_map, hpb0]
      have heq_pt : (Pi.single b (1 : ℝ) : Fin M.n → ℝ) = Pi.single v (1 : ℝ) :=
        hInj_star heb_star hev_star heq_map
      have hval := congrFun heq_pt v
      simp [hvb] at hval
    have hpb_xy_pos : 0 < (p_b 0) ^ 2 + (p_b 1) ^ 2 := by
      have hpb_npos : 0 < ‖p_b‖ := norm_pos_iff.mpr hpb_ne0
      have hpb_sq_pos : 0 < ‖p_b‖ ^ 2 := sq_pos_of_pos hpb_npos
      have hpb_sq := hR3_norm_sq p_b
      rw [hpb_z] at hpb_sq
      linarith
    have hbary_eq :
        baryOf {v, b} = (1 / 2 : ℝ) • Pi.single v (1 : ℝ) + (1 / 2 : ℝ) • Pi.single b (1 : ℝ) := by
      ext i
      dsimp only [baryOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hs2]
      by_cases hiv : i = v
      · subst hiv
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hvb]
      · by_cases hib : i = b
        · subst hib
          simp [Pi.single_eq_of_ne (Ne.symm hvb), Pi.single_eq_same]
        · simp [hiv, hib]
    have hps_eq : p_s = (α / 2) • p_b := by
      dsimp only [p_s, sliceMap]
      rw [hbary_eq, hSliceMap_comb, hSliceMap_single, hSliceMap_single, hPos_v, smul_zero,
        zero_add, smul_smul]
      congr 1
      ring
    let n_e : R3 := BraidClosure.mkR3 (-p_b 1) (p_b 0) 0
    have hne_0 : n_e 0 = -p_b 1 := (hMkR3 (-p_b 1) (p_b 0) 0).1
    have hne_1 : n_e 1 = p_b 0 := (hMkR3 (-p_b 1) (p_b 0) 0).2.1
    have hne_2 : n_e 2 = 0 := (hMkR3 (-p_b 1) (p_b 0) 0).2.2
    have hne_sq : ‖n_e‖ ^ 2 = (p_b 0) ^ 2 + (p_b 1) ^ 2 := by
      rw [hR3_norm_sq n_e, hne_0, hne_1, hne_2]
      ring
    have hne_pos : 0 < ‖n_e‖ := by
      have hne_ne0 : n_e ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hne_sq
        linarith
      exact norm_pos_iff.mpr hne_ne0
    let c_step : ℝ := δ / (2 * ‖n_e‖)
    have hc_pos : 0 < c_step := div_pos hδ_pos (by linarith)
    let x₂ : R3 := p_s + c_step • n_e
    have hx₂_dist : ‖x₂ - p_s‖ < δ := by
      have hsub : x₂ - p_s = c_step • n_e := add_sub_cancel_left _ _
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hmul : c_step * ‖n_e‖ = δ / 2 := by
        dsimp only [c_step]
        have hne_nz : ‖n_e‖ ≠ 0 := ne_of_gt hne_pos
        field_simp
      linarith
    have hx₂_z : x₂ 2 = 0 := by
      dsimp only [x₂]
      simp [PiLp.add_apply, PiLp.smul_apply, hps_z', hne_2]
    obtain ⟨t₂, ht₂, _, hs_t₂, z₂, hz₂_tet, hz₂_star, hz₂_map, hz₂_pos⟩ := hLift x₂ hx₂_dist
    have hz₂_map' : sliceMap z₂ = x₂ := hz₂_map
    have hz₂_sig : z₂ ∈ Sigma_set := by
      refine (hIff_sig z₂ hz₂_star).mp ?_
      change (sliceMap z₂) 2 = 0
      rw [hz₂_map', hx₂_z]
    obtain ⟨q₂, hq₂_sub, hq₂_iff, hz₂_q₂, hq₂_sig, _, hq₂_le3⟩ :=
      hPosSupp t₂ ht₂ z₂ hz₂_tet hz₂_sig
    have hs_sub_q₂ : ({v, b} : Finset (Fin M.n)) ⊆ q₂ :=
      fun u hu => (hq₂_iff u).mpr ⟨hs_t₂ hu, hz₂_pos u hu⟩
    have h2_le_q₂ : 2 ≤ q₂.card := by
      calc 2 = ({v, b} : Finset (Fin M.n)).card := hs2.symm
        _ ≤ q₂.card := Finset.card_le_card hs_sub_q₂
    have hq₂_ne2 : q₂.card ≠ 2 := by
      intro hq₂2
      have hq₂_eq : ({v, b} : Finset (Fin M.n)) = q₂ :=
        Finset.eq_of_subset_of_card_le hs_sub_q₂ (by omega)
      rw [← hq₂_eq] at hz₂_q₂
      have hz₂_map_pb : sliceMap z₂ = z₂ b • p_b := by
        dsimp only [sliceMap, p_b]
        rw [Finset.sum_eq_single b]
        · intro i _ hib
          by_cases hiv : i = v
          · subst hiv
            rw [hPos_v, smul_zero]
          · have hi_not : i ∉ ({v, b} : Finset (Fin M.n)) := by simp [hiv, hib]
            rw [hz₂_q₂.2.2 i hi_not, zero_smul]
        · intro hb_u
          exact absurd (Finset.mem_univ b) hb_u
      have hx₂_eq_pb : x₂ = z₂ b • p_b := hz₂_map'.symm.trans hz₂_map_pb
      have hdet_zero : p_b 0 * (x₂ 1) - p_b 1 * (x₂ 0) = 0 := by
        rw [hx₂_eq_pb]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      have hdet_pos_eq :
          p_b 0 * (x₂ 1) - p_b 1 * (x₂ 0) = c_step * ((p_b 0) ^ 2 + (p_b 1) ^ 2) := by
        dsimp only [x₂]
        rw [hps_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hne_0, hne_1]
        ring
      have hdet_pos : 0 < c_step * ((p_b 0) ^ 2 + (p_b 1) ^ 2) := mul_pos hc_pos hpb_xy_pos
      linarith
    have hq₂_card3 : q₂.card = 3 := by omega
    exact ⟨q₂, (hT_raw q₂).mpr ⟨hq₂_card3, ⟨t₂, ht₂, hq₂_sub⟩, hq₂_sig⟩, hs_sub_q₂⟩
  have hStep1 :
      ∀ t₀ ∈ M.tets, ∀ s ⊆ zhTetFinset t₀,
        s.card = 1 → zhSimplexCarrier M.n s ⊆ Sigma_set →
        ∃ q₃ ∈ T_raw, s ⊆ q₃ := by
    intro t₀ ht₀ s hs_sub hs1 hs_sig
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs1
    have hv_s : v ∈ ({v} : Finset (Fin M.n)) := Finset.mem_singleton_self v
    obtain ⟨slicePos, hPos_v, hInj_star, hIff_sig, _, ε, hε_pos, hBall_sub⟩ :=
      hChart v (hs_sig (hSingleMem _ v hv_s))
    let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
    obtain ⟨α, δ, _, _, hδ_pos, _, _, hLift⟩ :=
      hSupportBallLift t₀ ht₀ {v} hs_sub hs_sig v hv_s
        slicePos ε hPos_v hInj_star hIff_sig hε_pos hBall_sub
    let p_s : R3 := α • sliceMap (baryOf {v})
    have hbary_v : baryOf {v} = Pi.single v (1 : ℝ) := by
      ext i
      dsimp only [baryOf]
      by_cases hiv : i = v
      · subst hiv; simp
      · simp [hiv]
    have hps_zero : p_s = 0 := by
      dsimp only [p_s, sliceMap]
      rw [hbary_v, hSliceMap_single, hPos_v, smul_zero]
    let x₁ : R3 := BraidClosure.mkR3 (δ / 2) 0 0
    have hx₁_0 : x₁ 0 = δ / 2 := (hMkR3 (δ / 2) 0 0).1
    have hx₁_1 : x₁ 1 = 0 := (hMkR3 (δ / 2) 0 0).2.1
    have hx₁_2 : x₁ 2 = 0 := (hMkR3 (δ / 2) 0 0).2.2
    have hx₁_dist : ‖x₁ - p_s‖ < δ := by
      rw [hps_zero, sub_zero]
      refine hNorm_lt_of_sq x₁ δ hδ_pos ?_
      rw [hR3_norm_sq x₁, hx₁_0, hx₁_1, hx₁_2]
      nlinarith
    obtain ⟨t₁, ht₁, hv_t₁, _, z₁, hz₁_tet, hz₁_star, hz₁_map, hz₁_pos⟩ := hLift x₁ hx₁_dist
    have hz₁_map' : sliceMap z₁ = x₁ := hz₁_map
    have hz₁_sig : z₁ ∈ Sigma_set := by
      refine (hIff_sig z₁ hz₁_star).mp ?_
      change (sliceMap z₁) 2 = 0
      rw [hz₁_map', hx₁_2]
    obtain ⟨q₁, hq₁_sub, hq₁_iff, hz₁_q₁, hq₁_sig, hq₁_ge1, hq₁_le3⟩ :=
      hPosSupp t₁ ht₁ z₁ hz₁_tet hz₁_sig
    have hv_sub_q₁ : ({v} : Finset (Fin M.n)) ⊆ q₁ := by
      rw [Finset.singleton_subset_iff]
      exact (hq₁_iff v).mpr ⟨hv_t₁, hz₁_pos v hv_s⟩
    have hq₁_ne1 : q₁.card ≠ 1 := by
      intro hq₁1
      have hq₁_eq : ({v} : Finset (Fin M.n)) = q₁ :=
        Finset.eq_of_subset_of_card_le hv_sub_q₁ (by omega)
      rw [← hq₁_eq] at hz₁_q₁
      have hz₁_map0 : sliceMap z₁ = 0 := by
        dsimp only [sliceMap]
        rw [Finset.sum_eq_single v]
        · rw [hPos_v, smul_zero]
        · intro i _ hiv
          have hi_not : i ∉ ({v} : Finset (Fin M.n)) := by simp [hiv]
          rw [hz₁_q₁.2.2 i hi_not, zero_smul]
        · intro hv_u
          exact absurd (Finset.mem_univ v) hv_u
      have hx₁_eq0 : x₁ = 0 := hz₁_map'.symm.trans hz₁_map0
      have hx₁_0_zero : x₁ 0 = 0 := by rw [hx₁_eq0]; simp
      linarith
    have hq₁_23 : q₁.card = 2 ∨ q₁.card = 3 := by omega
    rcases hq₁_23 with hq₁2 | hq₁3
    · obtain ⟨q₃, hq₃_mem, hq₁_q₃⟩ := hStep2 t₁ ht₁ q₁ hq₁_sub hq₁2 hq₁_sig
      exact ⟨q₃, hq₃_mem, hv_sub_q₁.trans hq₁_q₃⟩
    · exact ⟨q₁, (hT_raw q₁).mpr ⟨hq₁3, ⟨t₁, ht₁, hq₁_sub⟩, hq₁_sig⟩, hv_sub_q₁⟩
  have hCarrEq : Sigma_set = (⋃ s ∈ T_raw, zhSimplexCarrier M.n s) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro w hw_sig
      obtain ⟨t₀, ht₀, hw_t₀⟩ := (hSubCarr hw_sig).1
      obtain ⟨s₀, hs₀_sub, _, hw_s₀, hs₀_sig, hs₀_ge1, hs₀_le3⟩ :=
        hPosSupp t₀ ht₀ w hw_t₀ hw_sig
      have hs₀_cases : s₀.card = 1 ∨ s₀.card = 2 ∨ s₀.card = 3 := by omega
      rcases hs₀_cases with hc1 | hc2 | hc3
      · obtain ⟨q, hq_mem, hs₀_q⟩ := hStep1 t₀ ht₀ s₀ hs₀_sub hc1 hs₀_sig
        exact Set.mem_iUnion₂.mpr ⟨q, hq_mem, hSimpMono hs₀_q hw_s₀⟩
      · obtain ⟨q, hq_mem, hs₀_q⟩ := hStep2 t₀ ht₀ s₀ hs₀_sub hc2 hs₀_sig
        exact Set.mem_iUnion₂.mpr ⟨q, hq_mem, hSimpMono hs₀_q hw_s₀⟩
      · have hs₀_mem : s₀ ∈ T_raw := (hT_raw s₀).mpr ⟨hc3, ⟨t₀, ht₀, hs₀_sub⟩, hs₀_sig⟩
        exact Set.mem_iUnion₂.mpr ⟨s₀, hs₀_mem, hw_s₀⟩
    · intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs_mem, hw_s⟩
      exact ((hT_raw s).mp hs_mem).2.2 hw_s
  have hTwoSided :
      ∀ s ∈ T_raw,
        (∃! t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t ∈ M.tets ∧ s ⊆ zhTetFinset t ∧
            ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∉ P_set) ∧
        (∃! t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t ∈ M.tets ∧ s ⊆ zhTetFinset t ∧
            ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∈ P_set \ Sigma_set) := by
    intro s hs_raw
    obtain ⟨hs_card, ⟨t₀, ht₀, hs_sub_t₀⟩, hs_sig⟩ := (hT_raw s).mp hs_raw
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hev_mem : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n s := hSingleMem s v hv
    have hnot_bdry : ¬ M.isBdryFace s := by
      intro hBdry
      exact (hSubCarr (hs_sig hev_mem)).2 ⟨s, hBdry, hev_mem⟩
    let L_s := M.tets.filter (fun t => decide (s ⊆ zhTetFinset t))
    have hLen12 : L_s.length = 1 ∨ L_s.length = 2 :=
      hFace12 s hs_card ⟨t₀, ht₀, hs_sub_t₀⟩
    have hLen2 : L_s.length = 2 := by
      rcases hLen12 with h1 | h2
      · exfalso
        exact hnot_bdry ⟨hs_card, h1⟩
      · exact h2
    have hNodup_Ls : L_s.Nodup := (List.Nodup.of_map zhTetFinset hNodup_map).filter _
    have hListTwo : ∃ t₁ t₂ : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
        t₁ ≠ t₂ ∧ L_s = [t₁, t₂] := by
      rcases hLs_eq : L_s with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, tl⟩⟩⟩
      · rw [hLs_eq] at hLen2; simp at hLen2
      · rw [hLs_eq] at hLen2; simp at hLen2
      · rw [hLs_eq] at hNodup_Ls
        simp at hNodup_Ls
        exact ⟨t₁, t₂, hNodup_Ls, rfl⟩
      · rw [hLs_eq] at hLen2; simp at hLen2
    obtain ⟨t₁, t₂, ht₁₂_ne, hLs_eq⟩ := hListTwo
    have hInc_iff :
        ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          (t ∈ M.tets ∧ s ⊆ zhTetFinset t) ↔ (t = t₁ ∨ t = t₂) := by
      intro t
      have hmem : (t ∈ M.tets ∧ s ⊆ zhTetFinset t) ↔ t ∈ L_s := by
        simp [L_s]
      rw [hmem, hLs_eq]
      simp
    obtain ⟨slicePos, hPos_v, hInj_star, hIff_sig, hIff_P, ε, hε_pos, hBall_sub⟩ :=
      hChart v (hs_sig hev_mem)
    let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
    have hPos_s_zero : ∀ u ∈ s, (slicePos u) 2 = 0 := by
      intro u hu
      have heu_mem : Pi.single u (1 : ℝ) ∈ zhSimplexCarrier M.n s := hSingleMem s u hu
      have heu_star : Pi.single u (1 : ℝ) ∈ M.closedStar v :=
        ⟨t₀, ht₀, hs_sub_t₀ hv, hSimpMono hs_sub_t₀ heu_mem⟩
      have hmap_u : sliceMap (Pi.single u (1 : ℝ)) = slicePos u := hSliceMap_single slicePos u
      have h1 : (sliceMap (Pi.single u (1 : ℝ))) 2 = 0 :=
        (hIff_sig _ heu_star).mpr (hs_sig heu_mem)
      rwa [hmap_u] at h1
    have hFourthVert :
        ∀ t ∈ M.tets, s ⊆ zhTetFinset t →
          ∃ d : Fin M.n,
            zhTetFinset t \ s = {d} ∧
            (slicePos d) 2 ≠ 0 ∧
            ((slicePos d) 2 < 0 → ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∉ P_set) ∧
            (0 < (slicePos d) 2 →
              ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∈ P_set \ Sigma_set) ∧
            (∀ z ∈ zhSimplexCarrier M.n (zhTetFinset t),
              (sliceMap z) 2 = z d * (slicePos d 2)) := by
      intro t ht hs_t
      have hcard_add := Finset.card_sdiff_add_card_eq_card hs_t
      have hcard_diff : (zhTetFinset t \ s).card = 1 := by
        have hc4 := hCard4 t ht
        omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard_diff
      have hd_sdiff : d ∈ zhTetFinset t \ s := by
        rw [hd_eq]
        exact Finset.mem_singleton_self d
      obtain ⟨hd_t, hd_not_s⟩ := Finset.mem_sdiff.mp hd_sdiff
      have htet_ins : zhTetFinset t = insert d s := by
        ext x
        constructor
        · intro hx
          by_cases hxs : x ∈ s
          · exact Finset.mem_insert_of_mem hxs
          · have hx_d : x ∈ ({d} : Finset (Fin M.n)) := by
              rw [← hd_eq]
              exact Finset.mem_sdiff.mpr ⟨hx, hxs⟩
            rw [Finset.mem_singleton.mp hx_d]
            exact Finset.mem_insert_self d s
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hd_t
          · exact hs_t hxs
      have hed_star : Pi.single d (1 : ℝ) ∈ M.closedStar v :=
        ⟨t, ht, hs_t hv, hSingleMem (zhTetFinset t) d hd_t⟩
      have hmap_d : sliceMap (Pi.single d (1 : ℝ)) = slicePos d := hSliceMap_single slicePos d
      have hd_z_ne0 : (slicePos d) 2 ≠ 0 := by
        intro hd_z0
        obtain ⟨hbt_mem, hbt_pos⟩ := hBaryMem (zhTetFinset t) ⟨d, hd_t⟩
        have hbt_star : baryOf (zhTetFinset t) ∈ M.closedStar v :=
          ⟨t, ht, hs_t hv, hbt_mem⟩
        have hbt_map_z : (sliceMap (baryOf (zhTetFinset t))) 2 = 0 := by
          dsimp only [sliceMap]
          rw [hSliceMap_coord]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hit : i ∈ zhTetFinset t
          · rw [htet_ins] at hit
            rcases Finset.mem_insert.mp hit with rfl | his
            · rw [hd_z0, mul_zero]
            · rw [hPos_s_zero i his, mul_zero]
          · rw [hbt_mem.2.2 i hit, zero_mul]
        have hbt_sig : baryOf (zhTetFinset t) ∈ Sigma_set :=
          (hIff_sig _ hbt_star).mp hbt_map_z
        exact Set.disjoint_left.mp (hDisjOpen4 t ht) ⟨hbt_mem, hbt_pos⟩ hbt_sig
      have hed_not_sig : Pi.single d (1 : ℝ) ∉ Sigma_set := by
        intro hed_sig
        have hz0 : (sliceMap (Pi.single d (1 : ℝ))) 2 = 0 := (hIff_sig _ hed_star).mpr hed_sig
        rw [hmap_d] at hz0
        exact hd_z_ne0 hz0
      refine ⟨d, hd_eq, hd_z_ne0, ?_, ?_, ?_⟩
      · intro hlt u hu
        have hud : u = d := Finset.mem_singleton.mp (hd_eq ▸ hu)
        rw [hud]
        intro hed_P
        have hge0 : 0 ≤ (sliceMap (Pi.single d (1 : ℝ))) 2 := (hIff_P _ hed_star).mpr hed_P
        rw [hmap_d] at hge0
        linarith
      · intro hgt u hu
        have hud : u = d := Finset.mem_singleton.mp (hd_eq ▸ hu)
        rw [hud]
        refine ⟨(hIff_P _ hed_star).mp ?_, hed_not_sig⟩
        change 0 ≤ (sliceMap (Pi.single d (1 : ℝ))) 2
        rw [hmap_d]
        exact le_of_lt hgt
      · intro z hz_tet
        dsimp only [sliceMap]
        rw [hSliceMap_coord, Finset.sum_eq_single d]
        · intro i _ hid
          by_cases his : i ∈ s
          · rw [hPos_s_zero i his, mul_zero]
          · have hit : i ∉ zhTetFinset t := by
              rw [htet_ins]
              simp [hid, his]
            rw [hz_tet.2.2 i hit, zero_mul]
        · intro hd_u
          exact absurd (Finset.mem_univ d) hd_u
    obtain ⟨α, δ, _, _, hδ_pos, _, hps_z, hLift⟩ :=
      hSupportBallLift t₀ ht₀ s hs_sub_t₀ hs_sig v hv
        slicePos ε hPos_v hInj_star hIff_sig hε_pos hBall_sub
    let p_s : R3 := α • sliceMap (baryOf s)
    have hps_z' : p_s 2 = 0 := hps_z
    let x_neg : R3 := p_s + BraidClosure.mkR3 0 0 (-δ / 2)
    have hx_neg_dist : ‖x_neg - p_s‖ < δ := by
      have hsub : x_neg - p_s = BraidClosure.mkR3 0 0 (-δ / 2) := add_sub_cancel_left _ _
      rw [hsub]
      refine hNorm_lt_of_sq _ δ hδ_pos ?_
      obtain ⟨hm0, hm1, hm2⟩ := hMkR3 0 0 (-δ / 2)
      rw [hR3_norm_sq, hm0, hm1, hm2]
      nlinarith
    have hx_neg_z : x_neg 2 = -δ / 2 := by
      dsimp only [x_neg]
      simp [PiLp.add_apply, hps_z', (hMkR3 0 0 (-δ / 2)).2.2]
    obtain ⟨t_neg, ht_neg, _, hs_tneg, z_neg, hz_neg_tet, _, hz_neg_map, _⟩ :=
      hLift x_neg hx_neg_dist
    have hz_neg_map' : sliceMap z_neg = x_neg := hz_neg_map
    obtain ⟨d_neg, _, _, hneg_imp, _, hneg_formula⟩ := hFourthVert t_neg ht_neg hs_tneg
    have hd_neg_lt : (slicePos d_neg) 2 < 0 := by
      have heq_z : -δ / 2 = z_neg d_neg * (slicePos d_neg 2) := by
        calc -δ / 2 = x_neg 2 := hx_neg_z.symm
          _ = (sliceMap z_neg) 2 := by rw [hz_neg_map']
          _ = z_neg d_neg * (slicePos d_neg 2) := hneg_formula z_neg hz_neg_tet
      have hznn : 0 ≤ z_neg d_neg := hz_neg_tet.1 d_neg
      by_contra hge
      have hge' : 0 ≤ (slicePos d_neg) 2 := le_of_not_gt hge
      have hprod_nn : 0 ≤ z_neg d_neg * (slicePos d_neg 2) := mul_nonneg hznn hge'
      linarith
    have hneg_cond : ∀ u ∈ zhTetFinset t_neg \ s, Pi.single u (1 : ℝ) ∉ P_set :=
      hneg_imp hd_neg_lt
    let x_pos : R3 := p_s + BraidClosure.mkR3 0 0 (δ / 2)
    have hx_pos_dist : ‖x_pos - p_s‖ < δ := by
      have hsub : x_pos - p_s = BraidClosure.mkR3 0 0 (δ / 2) := add_sub_cancel_left _ _
      rw [hsub]
      refine hNorm_lt_of_sq _ δ hδ_pos ?_
      obtain ⟨hm0, hm1, hm2⟩ := hMkR3 0 0 (δ / 2)
      rw [hR3_norm_sq, hm0, hm1, hm2]
      nlinarith
    have hx_pos_z : x_pos 2 = δ / 2 := by
      dsimp only [x_pos]
      simp [PiLp.add_apply, hps_z', (hMkR3 0 0 (δ / 2)).2.2]
    obtain ⟨t_pos, ht_pos, _, hs_tpos, z_pos, hz_pos_tet, _, hz_pos_map, _⟩ :=
      hLift x_pos hx_pos_dist
    have hz_pos_map' : sliceMap z_pos = x_pos := hz_pos_map
    obtain ⟨d_pos, _, _, _, hpos_imp, hpos_formula⟩ := hFourthVert t_pos ht_pos hs_tpos
    have hd_pos_gt : 0 < (slicePos d_pos) 2 := by
      have heq_z : δ / 2 = z_pos d_pos * (slicePos d_pos 2) := by
        calc δ / 2 = x_pos 2 := hx_pos_z.symm
          _ = (sliceMap z_pos) 2 := by rw [hz_pos_map']
          _ = z_pos d_pos * (slicePos d_pos 2) := hpos_formula z_pos hz_pos_tet
      have hznn : 0 ≤ z_pos d_pos := hz_pos_tet.1 d_pos
      by_contra hle
      have hle' : (slicePos d_pos) 2 ≤ 0 := le_of_not_gt hle
      have hprod_np : z_pos d_pos * (slicePos d_pos 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hznn hle'
      linarith
    have hpos_cond : ∀ u ∈ zhTetFinset t_pos \ s, Pi.single u (1 : ℝ) ∈ P_set \ Sigma_set :=
      hpos_imp hd_pos_gt
    have hNoBoth :
        ∀ t ∈ M.tets, s ⊆ zhTetFinset t →
          ¬ ((∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∉ P_set) ∧
             (∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∈ P_set \ Sigma_set)) := by
      intro t ht hs_t ⟨hc_neg, hc_pos⟩
      obtain ⟨d, hd_eq, _, _, _, _⟩ := hFourthVert t ht hs_t
      have hd_mem : d ∈ zhTetFinset t \ s := by
        rw [hd_eq]
        exact Finset.mem_singleton_self d
      exact hc_neg d hd_mem (hc_pos d hd_mem).1
    have ht_neg_ne_pos : t_neg ≠ t_pos := by
      intro heq
      rw [heq] at hneg_cond
      exact hNoBoth t_pos ht_pos hs_tpos ⟨hneg_cond, hpos_cond⟩
    have ht_neg_12 : t_neg = t₁ ∨ t_neg = t₂ := (hInc_iff t_neg).mp ⟨ht_neg, hs_tneg⟩
    have ht_pos_12 : t_pos = t₁ ∨ t_pos = t₂ := (hInc_iff t_pos).mp ⟨ht_pos, hs_tpos⟩
    have hExhaust :
        ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t ∈ M.tets → s ⊆ zhTetFinset t → (t = t_neg ∨ t = t_pos) := by
      intro t ht hs_t
      have ht_12 : t = t₁ ∨ t = t₂ := (hInc_iff t).mp ⟨ht, hs_t⟩
      rcases ht_neg_12 with rfl | rfl <;> rcases ht_pos_12 with rfl | rfl
      · exact absurd rfl ht_neg_ne_pos
      · exact ht_12
      · exact ht_12.symm
      · exact absurd rfl ht_neg_ne_pos
    refine ⟨⟨t_neg, ⟨ht_neg, hs_tneg, hneg_cond⟩, ?_⟩,
      ⟨t_pos, ⟨ht_pos, hs_tpos, hpos_cond⟩, ?_⟩⟩
    · rintro t' ⟨ht'_mem, hs_t', ht'_neg⟩
      rcases hExhaust t' ht'_mem hs_t' with ht'_eq | ht'_eq
      · exact ht'_eq
      · exfalso
        rw [ht'_eq] at ht'_neg
        exact hNoBoth t_pos ht_pos hs_tpos ⟨ht'_neg, hpos_cond⟩
    · rintro t' ⟨ht'_mem, hs_t', ht'_pos⟩
      rcases hExhaust t' ht'_mem hs_t' with ht'_eq | ht'_eq
      · exfalso
        rw [ht'_eq] at ht'_pos
        exact hNoBoth t_neg ht_neg hs_tneg ⟨hneg_cond, ht'_pos⟩
      · exact ht'_eq
  exact ⟨hCarrEq, hTwoSided⟩


theorem ssbc_slice_edge_deg_two_and_coherent_orient : ∀ (M : ZHCombMan3) (Sigma_set P_set : Set (Fin M.n → ℝ))
      (T_raw : Finset (Finset (Fin M.n))),
      IsZHOrientablePLMan3 M →
      IsSSBCLocalTwoSidedSlice M Sigma_set P_set →
      (∀ s : Finset (Fin M.n),
        s ∈ T_raw ↔
          (s.card = 3 ∧ (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧
            zhSimplexCarrier M.n s ⊆ Sigma_set)) →
      Sigma_set = (⋃ s ∈ T_raw, zhSimplexCarrier M.n s) →
      (∀ s ∈ T_raw,
        ∃! t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t ∈ M.tets ∧ s ⊆ zhTetFinset t ∧
            ∀ u ∈ zhTetFinset t \ s, Pi.single u (1 : ℝ) ∉ P_set) →
      (∀ e : Finset (Fin M.n), e.card = 2 → (∃ s ∈ T_raw, e ⊆ s) →
        (T_raw.filter (fun s => e ⊆ s)).card = 2) ∧
      ∃ orientTri : Finset (Fin M.n) → Fin M.n × Fin M.n × Fin M.n,
        (∀ s ∈ T_raw, pbtcTriFinset (orientTri s) = s) ∧
        (∀ s₁ ∈ T_raw, ∀ s₂ ∈ T_raw, s₁ ≠ s₂ → ∀ a b : Fin M.n,
          ¬ (pbtcTriHasDirEdge (orientTri s₁) a b = true ∧
             pbtcTriHasDirEdge (orientTri s₂) a b = true)) :=
by
  intro M Sigma_set P_set T_raw hMan hSlice hT_raw hCarr hTneg
  classical

  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin M.n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier M.n s₁ ⊆ zhSimplexCarrier M.n s₂ := by
    intro s₁ s₂ hSub w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun i hi => hws i (fun h => hi (hSub h))⟩

  have hSingle_mem : ∀ {s : Finset (Fin M.n)} (u : Fin M.n), u ∈ s →
      Pi.single u (1 : ℝ) ∈ zhSimplexCarrier M.n s := by
    intro s u hu
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = u
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [Fintype.sum_eq_single u (fun i hi => Pi.single_eq_of_ne hi 1), Pi.single_eq_same]
    · have hne : i ≠ u := fun h => hi (h ▸ hu)
      exact Pi.single_eq_of_ne hne 1

  have hComb3 : ∀ {s : Finset (Fin M.n)} {u v z : Fin M.n} {α β γ : ℝ},
      u ∈ s → v ∈ s → z ∈ s → 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • Pi.single u (1 : ℝ) + β • Pi.single v (1 : ℝ) + γ • Pi.single z (1 : ℝ) ∈
        zhSimplexCarrier M.n s := by
    intro s u v z α β γ hu hv hz hα hβ hγ hsum
    have h1u := hSingle_mem u hu
    have h1v := hSingle_mem v hv
    have h1z := hSingle_mem z hz
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hα (h1u.1 i)) (mul_nonneg hβ (h1v.1 i)))
        (mul_nonneg hγ (h1z.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1u.2.1, h1v.2.1, h1z.2.1]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h1u.2.2 i hi, h1v.2.2 i hi, h1z.2.2 i hi, mul_zero, add_zero]

  have hComb2 : ∀ {s : Finset (Fin M.n)} {u v : Fin M.n} {α β : ℝ},
      u ∈ s → v ∈ s → 0 ≤ α → 0 ≤ β → α + β = 1 →
      α • Pi.single u (1 : ℝ) + β • Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n s := by
    intro s u v α β hu hv hα hβ hsum
    simpa using hComb3 hu hv hu hα hβ le_rfl (by linarith)

  have hSimp_expand : ∀ {s : Finset (Fin M.n)} {w : Fin M.n → ℝ},
      w ∈ zhSimplexCarrier M.n s → w = ∑ u ∈ s, w u • Pi.single u (1 : ℝ) := by
    intro s w hw
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i
        (fun u _ hui => by rw [Pi.single_eq_of_ne (Ne.symm hui), mul_zero])
        (fun hni => absurd hi hni)]
      simp
    · rw [hw.2.2 i hi, eq_comm]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : i ≠ u := fun h => hi (h ▸ hu)
      rw [Pi.single_eq_of_ne hne, mul_zero]

  have hSimp_sub_star : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} {v : Fin M.n}
      {s : Finset (Fin M.n)},
      t ∈ M.tets → v ∈ zhTetFinset t → s ⊆ zhTetFinset t →
      zhSimplexCarrier M.n s ⊆ M.closedStar v := by
    intro t v s ht hv hSub w hw
    exact ⟨t, ht, hv, hSimp_mono hSub hw⟩

  have hCompSimp : ∀ A : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n A) := by
    intro A
    have hClosed : IsClosed (zhSimplexCarrier M.n A) := by
      have h1 : IsClosed {w : Fin M.n → ℝ | ∀ i : Fin M.n, 0 ≤ w i} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {w : Fin M.n → ℝ | ∀ i : Fin M.n, i ∉ A → w i = 0} := by
        rw [Set.ofPred_forall]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ A
        · have hEq : {w : Fin M.n → ℝ | i ∉ A → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq]; exact isClosed_univ
        · have hEq : {w : Fin M.n → ℝ | i ∉ A → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq]; exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin M.n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

  have hCompStar : ∀ v : Fin M.n, IsCompact (M.closedStar v) := by
    intro v
    have hEq : M.closedStar v =
        ⋃ t ∈ M.tets.toFinset.filter (fun t => v ∈ zhTetFinset t),
          zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.closedStar, and_assoc]
    rw [hEq]
    exact (M.tets.toFinset.filter (fun t => v ∈ zhTetFinset t)).finite_toSet.isCompact_biUnion
      fun t _ => hCompSimp (zhTetFinset t)

  have hDeg2 : ∀ e : Finset (Fin M.n), e.card = 2 → (∃ s ∈ T_raw, e ⊆ s) →
      (T_raw.filter (fun s => e ⊆ s)).card = 2 := by
    rintro e he_card ⟨s₀, hs₀_mem, he_sub_s₀⟩
    rcases Finset.card_eq_two.mp he_card with ⟨a, b, hab, rfl⟩
    have ha_in_e : a ∈ ({a, b} : Finset (Fin M.n)) := by simp
    have hb_in_e : b ∈ ({a, b} : Finset (Fin M.n)) := by simp
    have hs₀_spec := (hT_raw s₀).mp hs₀_mem
    have ha_sig : Pi.single a (1 : ℝ) ∈ Sigma_set :=
      hs₀_spec.2.2 (hSingle_mem a (he_sub_s₀ ha_in_e))

    obtain ⟨slicePos, ha_pos0, hInj_sl, hZero_sl, _, ε, hε_pos, hBall_sl⟩ :=
      hSlice.2.2.2.2 a ha_sig

    let sliceLin : (Fin M.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := fun w => ∑ i : Fin M.n, w i • slicePos i
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    have hSl_single : ∀ u : Fin M.n, sliceLin (Pi.single u (1 : ℝ)) = slicePos u := by
      intro u
      change ∑ i : Fin M.n, ((Pi.single u (1 : ℝ) : Fin M.n → ℝ) i) • slicePos i = slicePos u
      rw [Fintype.sum_eq_single u (fun i hi => by simp [Pi.single_eq_of_ne hi])]
      simp

    have hTri_star_z0 : ∀ s ∈ T_raw, a ∈ s →
        zhSimplexCarrier M.n s ⊆ M.closedStar a ∧
        ∀ u ∈ s, (slicePos u) 2 = 0 := by
      intro s hs ha_s
      rcases (hT_raw s).mp hs with ⟨_, ⟨t, ht, hs_tet⟩, hs_sig⟩
      have hSub_st : zhSimplexCarrier M.n s ⊆ M.closedStar a :=
        hSimp_sub_star ht (hs_tet ha_s) hs_tet
      refine ⟨hSub_st, fun u hu => ?_⟩
      have hu_mem := hSingle_mem u hu
      have hz : (sliceLin (Pi.single u (1 : ℝ))) 2 = 0 :=
        (hZero_sl (Pi.single u (1 : ℝ)) (hSub_st hu_mem)).mpr (hs_sig hu_mem)
      rwa [hSl_single u] at hz

    have hs₀_st := hTri_star_z0 s₀ hs₀_mem (he_sub_s₀ ha_in_e)
    let p_b : R3 := slicePos b
    have hpb_2 : p_b 2 = 0 := hs₀_st.2 b (he_sub_s₀ hb_in_e)
    have hpb_ne : p_b ≠ 0 := by
      intro h0
      have hEq_sl : sliceLin (Pi.single b 1) = sliceLin (Pi.single a 1) := by
        rw [hSl_single, hSl_single, ha_pos0]; exact h0
      have hEq_vec : (Pi.single b (1 : ℝ) : Fin M.n → ℝ) = Pi.single a (1 : ℝ) :=
        hInj_sl (hs₀_st.1 (hSingle_mem b (he_sub_s₀ hb_in_e)))
                (hs₀_st.1 (hSingle_mem a (he_sub_s₀ ha_in_e))) hEq_sl
      have hval := congrFun hEq_vec a
      simp [Pi.single_eq_of_ne hab] at hval

    let D_b : ℝ := (p_b 0) ^ 2 + (p_b 1) ^ 2
    have hDb_pos : 0 < D_b := by
      by_contra hle
      have h0 : p_b 0 = 0 := by dsimp [D_b] at hle; nlinarith [ sq_nonneg (p_b 0), sq_nonneg (p_b 1) ]
      have h1 : p_b 1 = 0 := by dsimp [D_b] at hle; nlinarith [ sq_nonneg (p_b 0), sq_nonneg (p_b 1) ]
      apply hpb_ne
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact hpb_2
    have hDb_ne : D_b ≠ 0 := ne_of_gt hDb_pos

    let ℓ_e : R3 → ℝ := fun x => p_b 0 * x 1 - p_b 1 * x 0
    have hℓ_zero : ℓ_e 0 = 0 := by simp [ℓ_e]
    have hℓ_pb : ℓ_e p_b = 0 := by dsimp [ℓ_e]; ring
    have hℓ_add : ∀ x y : R3, ℓ_e (x + y) = ℓ_e x + ℓ_e y := by
      intro x y; dsimp [ℓ_e]; ring
    have hℓ_smul : ∀ (r : ℝ) (x : R3), ℓ_e (r • x) = r * ℓ_e x := by
      intro r x; dsimp [ℓ_e]; ring

    have hKer2D : ∀ q : R3, q 2 = 0 → ℓ_e q = 0 →
        q = ((p_b 0 * q 0 + p_b 1 * q 1) / D_b) • p_b := by
      intro q hq2 hℓq
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · change q 0 = ((p_b 0 * q 0 + p_b 1 * q 1) / D_b) * p_b 0
        have halg : D_b * q 0 - (p_b 0 * q 0 + p_b 1 * q 1) * p_b 0 = -(p_b 1) * ℓ_e q := by
          dsimp [D_b, ℓ_e]; ring
        rw [hℓq, mul_zero] at halg
        field_simp [hDb_ne]
        linarith
      · change q 1 = ((p_b 0 * q 0 + p_b 1 * q 1) / D_b) * p_b 1
        have halg : D_b * q 1 - (p_b 0 * q 0 + p_b 1 * q 1) * p_b 1 = p_b 0 * ℓ_e q := by
          dsimp [D_b, ℓ_e]; ring
        rw [hℓq, mul_zero] at halg
        field_simp [hDb_ne]
        linarith
      · change q 2 = ((p_b 0 * q 0 + p_b 1 * q 1) / D_b) * p_b 2
        rw [hq2, hpb_2, mul_zero]

    have hDecomp_inc : ∀ s ∈ T_raw, ({a, b} : Finset (Fin M.n)) ⊆ s →
        ∃ c : Fin M.n, c ∉ ({a, b} : Finset (Fin M.n)) ∧ s \ {a, b} = {c} ∧
          s = insert c {a, b} := by
      intro s hs hSub
      have hs_card : s.card = 3 := ((hT_raw s).mp hs).1
      have hcard_ab : ({a, b} : Finset (Fin M.n)).card = 2 := Finset.card_pair hab
      have hcard_sd : (s \ {a, b}).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hSub
        omega
      rcases Finset.card_eq_one.mp hcard_sd with ⟨c, hc_eq⟩
      have hc_mem : c ∈ s \ {a, b} := by rw [hc_eq]; simp
      refine ⟨c, (Finset.mem_sdiff.mp hc_mem).2, hc_eq, ?_⟩
      rw [← Finset.sdiff_union_of_subset hSub, hc_eq, Finset.singleton_union]

    have hNonCollin : ∀ s ∈ T_raw, ∀ c : Fin M.n, c ∉ ({a, b} : Finset (Fin M.n)) →
        s = insert c {a, b} → ℓ_e (slicePos c) ≠ 0 := by
      intro s hs c hc_not hs_eq hℓ0
      have ha_s : a ∈ s := by rw [hs_eq]; simp
      have hb_s : b ∈ s := by rw [hs_eq]; simp
      have hc_s : c ∈ s := by rw [hs_eq]; simp
      have hca : c ≠ a := fun h => hc_not (by simp [h])
      have hcb : c ≠ b := fun h => hc_not (by simp [h])
      have hs_st := hTri_star_z0 s hs ha_s
      have hpc_eq := hKer2D (slicePos c) (hs_st.2 c hc_s) hℓ0
      set μ : ℝ := (p_b 0 * (slicePos c) 0 + p_b 1 * (slicePos c) 1) / D_b
      by_cases hμ0 : μ ≤ 0
      · have hden : 0 < 1 - μ := by linarith
        have hden_ne : 1 - μ ≠ 0 := ne_of_gt hden
        let α : ℝ := (-μ) / (1 - μ)
        let β : ℝ := 1 / (1 - μ)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden)
        have hβ0 : 0 ≤ β := div_nonneg zero_le_one (le_of_lt hden)
        have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hden_ne]; ring
        let z₁ : Fin M.n → ℝ := α • Pi.single b (1 : ℝ) + β • Pi.single c (1 : ℝ)
        let z₂ : Fin M.n → ℝ := Pi.single a (1 : ℝ)
        have hz₁ : z₁ ∈ M.closedStar a := hs_st.1 (hComb2 hb_s hc_s hα0 hβ0 hαβ)
        have hz₂ : z₂ ∈ M.closedStar a := hs_st.1 (hSingle_mem a ha_s)
        have hSl_eq : sliceLin z₁ = sliceLin z₂ := by
          dsimp [z₁, z₂]
          rw [map_add, map_smul, map_smul, hSl_single, hSl_single, hSl_single, ha_pos0, hpc_eq,
            smul_smul, ← add_smul]
          have hcoef : α + β * μ = 0 := by dsimp [α, β]; field_simp [hden_ne]; ring
          rw [hcoef, zero_smul]
        have hz_eq := congrFun (hInj_sl hz₁ hz₂ hSl_eq) a
        simp [z₁, z₂, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm] at hz_eq
      · have hμ0' : 0 < μ := lt_of_not_ge hμ0
        by_cases hμ1 : μ ≤ 1
        · let z₁ : Fin M.n → ℝ := Pi.single c (1 : ℝ)
          let z₂ : Fin M.n → ℝ := (1 - μ) • Pi.single a (1 : ℝ) + μ • Pi.single b (1 : ℝ)
          have hz₁ : z₁ ∈ M.closedStar a := hs_st.1 (hSingle_mem c hc_s)
          have hz₂ : z₂ ∈ M.closedStar a :=
            hs_st.1 (hComb2 ha_s hb_s (by linarith) (le_of_lt hμ0') (by ring))
          have hSl_eq : sliceLin z₁ = sliceLin z₂ := by
            dsimp [z₁, z₂]
            rw [map_add, map_smul, map_smul, hSl_single, hSl_single, hSl_single, ha_pos0,
              smul_zero, zero_add]
            exact hpc_eq
          have hz_eq := congrFun (hInj_sl hz₁ hz₂ hSl_eq) c
          simp [z₁, z₂, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hcb] at hz_eq
        · have hμ1' : 1 < μ := lt_of_not_ge hμ1
          have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ0'
          have hinv_lt1 : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1'
          let z₁ : Fin M.n → ℝ := (1 - μ⁻¹) • Pi.single a (1 : ℝ) + μ⁻¹ • Pi.single c (1 : ℝ)
          let z₂ : Fin M.n → ℝ := Pi.single b (1 : ℝ)
          have hz₁ : z₁ ∈ M.closedStar a :=
            hs_st.1 (hComb2 ha_s hc_s (by linarith) (le_of_lt hinv_pos) (by ring))
          have hz₂ : z₂ ∈ M.closedStar a := hs_st.1 (hSingle_mem b hb_s)
          have hSl_eq : sliceLin z₁ = sliceLin z₂ := by
            dsimp [z₁, z₂]
            rw [map_add, map_smul, map_smul, hSl_single, hSl_single, hSl_single, ha_pos0,
              smul_zero, zero_add, hpc_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ0'), one_smul]
          have hz_eq := congrFun (hInj_sl hz₁ hz₂ hSl_eq) c
          have hinv_ne : μ⁻¹ ≠ 0 := ne_of_gt hinv_pos
          simp [z₁, z₂, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hcb, hinv_ne] at hz_eq

    have hAtMostOne : ∀ s₁ ∈ T_raw, ∀ s₂ ∈ T_raw,
        ∀ c₁ c₂ : Fin M.n,
        c₁ ∉ ({a, b} : Finset (Fin M.n)) → c₂ ∉ ({a, b} : Finset (Fin M.n)) →
        s₁ = insert c₁ {a, b} → s₂ = insert c₂ {a, b} →
        0 < ℓ_e (slicePos c₁) * ℓ_e (slicePos c₂) → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ c₁ c₂ hc₁_not hc₂_not hs₁_eq hs₂_eq hProd
      suffices hc_eq : c₁ = c₂ by rw [hs₁_eq, hs₂_eq, hc_eq]
      by_contra hc_ne
      have ha_s₁ : a ∈ s₁ := by rw [hs₁_eq]; simp
      have hb_s₁ : b ∈ s₁ := by rw [hs₁_eq]; simp
      have hc₁_s₁ : c₁ ∈ s₁ := by rw [hs₁_eq]; simp
      have ha_s₂ : a ∈ s₂ := by rw [hs₂_eq]; simp
      have hb_s₂ : b ∈ s₂ := by rw [hs₂_eq]; simp
      have hc₂_s₂ : c₂ ∈ s₂ := by rw [hs₂_eq]; simp
      have hs₁_st := hTri_star_z0 s₁ hs₁ ha_s₁
      have hs₂_st := hTri_star_z0 s₂ hs₂ ha_s₂
      have hℓ₂_ne : ℓ_e (slicePos c₂) ≠ 0 := hNonCollin s₂ hs₂ c₂ hc₂_not hs₂_eq
      let r : ℝ := ℓ_e (slicePos c₁) / ℓ_e (slicePos c₂)
      have hr_pos : 0 < r := by
        dsimp [r]
        rcases mul_pos_iff.mp hProd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos h1 h2
        · exact div_pos_of_neg_of_neg h1 h2
      let q : R3 := slicePos c₁ - r • slicePos c₂
      have hq2 : q 2 = 0 := by
        simp [q, PiLp.sub_apply, PiLp.smul_apply, hs₁_st.2 c₁ hc₁_s₁, hs₂_st.2 c₂ hc₂_s₂]
      have hℓq : ℓ_e q = 0 := by
        have hsub : q = slicePos c₁ + (-r) • slicePos c₂ := by ext i; simp [q]; ring
        rw [hsub, hℓ_add, hℓ_smul]
        dsimp [r]; field_simp [hℓ₂_ne]; ring
      have hq_ker := hKer2D q hq2 hℓq
      set γ : ℝ := (p_b 0 * q 0 + p_b 1 * q 1) / D_b
      have hpc₁_decomp : slicePos c₁ = r • slicePos c₂ + γ • p_b := by
        ext i
        have hi := congrArg (fun x : R3 => x i) hq_ker
        simp only [q, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      let B : ℝ := max 1 (max r |γ|)
      have hB1 : 1 ≤ B := le_max_left _ _
      have hBr : r ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      have hBγ : |γ| ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
      let θ : ℝ := 1 / (8 * B)
      have hθ_pos : 0 < θ := div_pos zero_lt_one (by linarith)
      have hBθ : B * θ = 1 / 8 := by dsimp [θ]; field_simp [ne_of_gt hB_pos]
      have hθ_le : θ ≤ 1 / 8 := by nlinarith
      have hrθ_pos : 0 ≤ r * θ := mul_nonneg (le_of_lt hr_pos) (le_of_lt hθ_pos)
      have hrθ_le : r * θ ≤ 1 / 8 := by
        calc r * θ ≤ B * θ := mul_le_mul_of_nonneg_right hBr (le_of_lt hθ_pos)
          _ = 1 / 8 := hBθ
      have hγ_abs := abs_le.mp hBγ
      have hγθ_lo : -(1 / 8 : ℝ) ≤ γ * θ := by
        have h := mul_le_mul_of_nonneg_right hγ_abs.1 (le_of_lt hθ_pos)
        linarith
      have hγθ_hi : γ * θ ≤ 1 / 8 := by
        calc γ * θ ≤ B * θ := mul_le_mul_of_nonneg_right hγ_abs.2 (le_of_lt hθ_pos)
          _ = 1 / 8 := hBθ
      let z₁ := (1 / 2 - θ) • Pi.single a (1 : ℝ) + (1 / 2 : ℝ) • Pi.single b (1 : ℝ) +
        θ • Pi.single c₁ (1 : ℝ)
      let z₂ := (1 / 2 - γ * θ - r * θ) • Pi.single a (1 : ℝ) +
        (1 / 2 + γ * θ) • Pi.single b (1 : ℝ) + (r * θ) • Pi.single c₂ (1 : ℝ)
      have hz₁ : z₁ ∈ M.closedStar a :=
        hs₁_st.1 (hComb3 ha_s₁ hb_s₁ hc₁_s₁ (by linarith) (by norm_num) (le_of_lt hθ_pos) (by ring))
      have hz₂ : z₂ ∈ M.closedStar a :=
        hs₂_st.1 (hComb3 ha_s₂ hb_s₂ hc₂_s₂ (by linarith) (by linarith) hrθ_pos (by ring))
      have hSl_eq : sliceLin z₁ = sliceLin z₂ := by
        dsimp [z₁, z₂]
        simp only [map_add, map_smul, hSl_single, ha_pos0, smul_zero, zero_add, hpc₁_decomp]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hz_eq := congrFun (hInj_sl hz₁ hz₂ hSl_eq) c₁
      have hc₁a : c₁ ≠ a := fun h => hc₁_not (by simp [h])
      have hc₁b : c₁ ≠ b := fun h => hc₁_not (by simp [h])
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
      simp [z₁, z₂, Pi.single_eq_of_ne hc₁a, Pi.single_eq_of_ne hc₁b,
        Pi.single_eq_of_ne hc_ne, hθ_ne] at hz_eq

    let T_ne := T_raw.filter (fun s => ¬ (({a, b} : Finset (Fin M.n)) ⊆ s))
    let K_ne : Set R3 :=
      ⋃ s ∈ T_ne, sliceLin '' (zhSimplexCarrier M.n s ∩ M.closedStar a)
    have hComp_Kne : IsCompact K_ne := by
      refine T_ne.finite_toSet.isCompact_biUnion fun s _ => ?_
      exact ((hCompSimp s).inter_right (hCompStar a).isClosed).image
        sliceLin.continuous_of_finiteDimensional

    let β : ℝ := min 1 (ε / (‖p_b‖ + 1))
    have hden_pb : 0 < ‖p_b‖ + 1 := by linarith [norm_nonneg p_b]
    have hβ_pos : 0 < β := lt_min zero_lt_one (div_pos hε_pos hden_pb)
    have hβ_le1 : β ≤ 1 := min_le_left _ _
    have hβ_le_eps : β ≤ ε / (‖p_b‖ + 1) := min_le_right _ _

    let w_e : Fin M.n → ℝ :=
      (1 - β / 2) • Pi.single a (1 : ℝ) + (β / 2) • Pi.single b (1 : ℝ)
    have hwe_star : w_e ∈ M.closedStar a :=
      hs₀_st.1 (hComb2 (he_sub_s₀ ha_in_e) (he_sub_s₀ hb_in_e)
        (by linarith) (by linarith) (by ring))
    let q_e : R3 := sliceLin w_e
    have hqe_eq : q_e = (β / 2) • p_b := by
      dsimp [q_e, w_e]
      rw [map_add, map_smul, map_smul, hSl_single, hSl_single, ha_pos0, smul_zero, zero_add]
    have hqe_norm : ‖q_e‖ < ε / 2 := by
      rw [hqe_eq, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ β / 2)]
      have hmul1 : (β / 2) * ‖p_b‖ < (β / 2) * (‖p_b‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have hmul2 : β * (‖p_b‖ + 1) ≤ ε := (le_div_iff₀ hden_pb).mp hβ_le_eps
      linarith
    have hqe_2 : q_e 2 = 0 := by rw [hqe_eq]; simp [PiLp.smul_apply, hpb_2]
    have hqe_ℓ : ℓ_e q_e = 0 := by rw [hqe_eq, hℓ_smul, hℓ_pb, mul_zero]

    have hqe_not_Kne : q_e ∉ K_ne := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨s, hs_Tne, z, ⟨hz_simp, hz_star⟩, hzeq⟩
      have hz_we : z = w_e := hInj_sl hz_star hwe_star hzeq
      have ha_s : a ∈ s := by
        by_contra hna
        have hza := hz_simp.2.2 a hna
        rw [hz_we] at hza
        simp [w_e, Pi.single_eq_of_ne hab] at hza
        linarith
      have hb_s : b ∈ s := by
        by_contra hnb
        have hzb := hz_simp.2.2 b hnb
        rw [hz_we] at hzb
        simp [w_e, Pi.single_eq_of_ne hab.symm] at hzb
        linarith
      have hSub_ab : ({a, b} : Finset (Fin M.n)) ⊆ s := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ha_s
        · rw [Finset.mem_singleton.mp hu']; exact hb_s
      exact (Finset.mem_filter.mp hs_Tne).2 hSub_ab

    obtain ⟨δ₀, hδ₀_pos, hBall_Kne⟩ :=
      Metric.isOpen_iff.mp hComp_Kne.isClosed.isOpen_compl q_e hqe_not_Kne
    let δ : ℝ := min δ₀ (ε / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
    have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _

    let n_e : R3 := BraidClosure.mkR3 (-(p_b 1)) (p_b 0) 0
    have hne_0 : n_e 0 = -(p_b 1) := by simp [n_e, BraidClosure.mkR3]
    have hne_1 : n_e 1 = p_b 0 := by simp [n_e, BraidClosure.mkR3]
    have hne_2 : n_e 2 = 0 := by simp [n_e, BraidClosure.mkR3]
    have hne_norm_sq : ‖n_e‖ ^ 2 = D_b := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      change ‖n_e 0‖ ^ 2 + ‖n_e 1‖ ^ 2 + ‖n_e 2‖ ^ 2 = D_b
      rw [hne_0, hne_1, hne_2]
      simp [Real.norm_eq_abs, sq_abs, D_b]
      ring
    have hne_norm_pos : 0 < ‖n_e‖ := by
      rcases lt_or_eq_of_le (norm_nonneg n_e) with hpos | hzero
      · exact hpos
      · exfalso; rw [← hzero] at hne_norm_sq; norm_num at hne_norm_sq; linarith
    have hℓ_ne : ℓ_e n_e = D_b := by
      dsimp [ℓ_e, D_b]; rw [hne_0, hne_1]; ring

    have hPerturb : ∀ sgn : ℝ, |sgn| = 1 →
        ∃ (s : Finset (Fin M.n)) (c : Fin M.n),
          s ∈ T_raw ∧ ({a, b} : Finset (Fin M.n)) ⊆ s ∧
          c ∉ ({a, b} : Finset (Fin M.n)) ∧ s = insert c {a, b} ∧
          0 < sgn * ℓ_e (slicePos c) := by
      intro sgn hsgn
      let α_p : ℝ := sgn * (δ / (2 * ‖n_e‖))
      let x : R3 := q_e + α_p • n_e
      have hdist_qe : ‖x - q_e‖ = δ / 2 := by
        have hsub : x - q_e = α_p • n_e := add_sub_cancel_left q_e (α_p • n_e)
        rw [hsub, norm_smul, Real.norm_eq_abs]
        dsimp [α_p]
        rw [abs_mul, hsgn, one_mul, abs_of_pos (div_pos hδ_pos (by linarith))]
        field_simp [ne_of_gt hne_norm_pos]
      have hx_not_Kne : x ∉ K_ne := by
        refine hBall_Kne ?_
        rw [Metric.mem_ball, dist_eq_norm, hdist_qe]
        linarith
      have hx_ball : x ∈ Metric.ball (0 : R3) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖x‖ ≤ ‖q_e‖ + ‖x - q_e‖ := by
          simpa [add_comm] using norm_add_le q_e (x - q_e)
        linarith
      rcases hBall_sl hx_ball with ⟨w, hw_star, hSl_w_raw⟩
      have hSl_w : sliceLin w = x := hSl_w_raw
      have hx2 : x 2 = 0 := by simp [x, PiLp.add_apply, PiLp.smul_apply, hqe_2, hne_2]
      have hw_sig : w ∈ Sigma_set :=
        (hZero_sl w hw_star).mp (by change (sliceLin w) 2 = 0; rw [hSl_w, hx2])
      rw [hCarr] at hw_sig
      rcases Set.mem_iUnion₂.mp hw_sig with ⟨s, hs_Traw, hw_simp⟩
      have hSub_ab : ({a, b} : Finset (Fin M.n)) ⊆ s := by
        by_contra hnot
        apply hx_not_Kne
        exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨hs_Traw, hnot⟩,
          ⟨w, ⟨hw_simp, hw_star⟩, hSl_w⟩⟩
      rcases hDecomp_inc s hs_Traw hSub_ab with ⟨c, hc_not, _, hs_eq⟩
      have hw_exp : w = w c • Pi.single c (1 : ℝ) + w a • Pi.single a (1 : ℝ) +
          w b • Pi.single b (1 : ℝ) := by
        conv_lhs => rw [hSimp_expand hw_simp, hs_eq]
        rw [Finset.sum_insert hc_not, Finset.sum_pair hab, add_assoc]
      have hℓ_x1 : ℓ_e x = w c * ℓ_e (slicePos c) := by
        rw [← hSl_w]
        conv_lhs => rw [hw_exp]
        simp only [map_add, map_smul, hSl_single, ha_pos0, smul_zero, add_zero]
        rw [hℓ_add, hℓ_smul, hℓ_smul, hℓ_pb, mul_zero, add_zero]
      have hℓ_x2 : ℓ_e x = sgn * (δ * D_b / (2 * ‖n_e‖)) := by
        dsimp [x, α_p]
        rw [hℓ_add, hqe_ℓ, zero_add, hℓ_smul, hℓ_ne]
        ring
      have hwc_nonneg : 0 ≤ w c := hw_simp.1 c
      have hpos_rhs : 0 < δ * D_b / (2 * ‖n_e‖) :=
        div_pos (mul_pos hδ_pos hDb_pos) (by linarith)
      have hsgn_sq : sgn * sgn = 1 := by
        have hsq : |sgn| ^ 2 = 1 := by rw [hsgn]; norm_num
        rwa [sq_abs, sq] at hsq
      have hmul_pos : 0 < w c * (sgn * ℓ_e (slicePos c)) := by
        have hEq : w c * (sgn * ℓ_e (slicePos c)) = sgn * (w c * ℓ_e (slicePos c)) := by ring
        rw [hEq, ← hℓ_x1, hℓ_x2, ← mul_assoc, hsgn_sq, one_mul]
        exact hpos_rhs
      have hwc_pos : 0 < w c := by
        rcases eq_or_lt_of_le hwc_nonneg with h0 | hpos
        · rw [← h0, zero_mul] at hmul_pos; exact absurd hmul_pos (lt_irrefl 0)
        · exact hpos
      exact ⟨s, c, hs_Traw, hSub_ab, hc_not, hs_eq, (mul_pos_iff_of_pos_left hwc_pos).mp hmul_pos⟩

    obtain ⟨s_pos, c_pos, hs_pos, hSub_pos, hc_pos_not, hs_pos_eq, hℓ_pos'⟩ :=
      hPerturb 1 (by norm_num)
    obtain ⟨s_neg, c_neg, hs_neg, hSub_neg, hc_neg_not, hs_neg_eq, hℓ_neg'⟩ :=
      hPerturb (-1) (by norm_num)
    have hℓ_pos : 0 < ℓ_e (slicePos c_pos) := by linarith
    have hℓ_neg : ℓ_e (slicePos c_neg) < 0 := by linarith

    have hs_pm_ne : s_pos ≠ s_neg := by
      intro hEq
      have hc_in : c_pos ∈ insert c_neg ({a, b} : Finset (Fin M.n)) := by
        rw [← hs_neg_eq, ← hEq, hs_pos_eq]; simp
      rcases Finset.mem_insert.mp hc_in with rfl | hab_mem
      · linarith
      · exact hc_pos_not hab_mem

    have hFilt_eq : T_raw.filter (fun s => ({a, b} : Finset (Fin M.n)) ⊆ s) = {s_pos, s_neg} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs_Traw, hSub⟩
        rcases hDecomp_inc s hs_Traw hSub with ⟨c, hc_not, _, hs_eq⟩
        have hne0 := hNonCollin s hs_Traw c hc_not hs_eq
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · right
          exact hAtMostOne s hs_Traw s_neg hs_neg c c_neg hc_not hc_neg_not hs_eq hs_neg_eq
            (mul_pos_of_neg_of_neg hneg hℓ_neg)
        · left
          exact hAtMostOne s hs_Traw s_pos hs_pos c c_pos hc_not hc_pos_not hs_eq hs_pos_eq
            (mul_pos hpos hℓ_pos)
      · rintro (rfl | rfl)
        · exact ⟨hs_pos, hSub_pos⟩
        · exact ⟨hs_neg, hSub_neg⟩

    rw [hFilt_eq]
    exact Finset.card_pair hs_pm_ne

  let t_std : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
  have hStd_dist : ∀ i j k : Fin 4,
      zhTetHasOrientedFace t_std i j k = true → (i ≠ j ∧ i ≠ k ∧ j ≠ k) := by decide
  have hStd_dich : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (zhTetHasOrientedFace t_std i j k = !zhTetHasOrientedFace t_std j i k) := by decide
  have hStd_cyc : ∀ i j k : Fin 4,
      zhTetHasOrientedFace t_std i j k = true → zhTetHasOrientedFace t_std j k i = true := by decide
  have hStd_row : ∀ i j : Fin 4,
      (∑ k : Fin 4,
        if zhTetHasOrientedFace t_std i j k then (1 : ℤ)
        else if zhTetHasOrientedFace t_std j i k then (-1 : ℤ)
        else (0 : ℤ)) = 0 := by decide

  have hCyc_sub : ∀ {x y z a b c : Fin M.n}, zhEvenCycle3 x y z a b c = true →
      ({a, b, c} : Finset (Fin M.n)) ⊆ {x, y, z} := by
    intro x y z a b c h
    simp only [zhEvenCycle3, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)

  have hFace_sub_raw : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (a b c : Fin M.n),
      zhTetHasOrientedFace t a b c = true → ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
    intro t a b c h
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at h
    rcases h with ((h1 | h2) | h3) | h4
    · exact (hCyc_sub h1).trans (by intro u hu; simp [zhTetFinset] at hu ⊢; tauto)
    · exact (hCyc_sub h2).trans (by intro u hu; simp [zhTetFinset] at hu ⊢; tauto)
    · exact (hCyc_sub h3).trans (by intro u hu; simp [zhTetFinset] at hu ⊢; tauto)
    · exact (hCyc_sub h4).trans (by intro u hu; simp [zhTetFinset] at hu ⊢; tauto)

  have hTetAlgebra : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 →
      (∀ a b c : Fin M.n, zhTetHasOrientedFace t a b c = true →
        ({a, b, c} : Finset (Fin M.n)).card = 3 ∧ ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) ∧
      (∀ a b c : Fin M.n, ({a, b, c} : Finset (Fin M.n)).card = 3 →
        ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t →
        zhTetHasOrientedFace t a b c = !zhTetHasOrientedFace t b a c) ∧
      (∀ a b : Fin M.n,
        (∑ c : Fin M.n,
          if zhTetHasOrientedFace t a b c then (1 : ℤ)
          else if zhTetHasOrientedFace t b a c then (-1 : ℤ)
          else (0 : ℤ)) = 0) ∧
      (∀ s : Finset (Fin M.n), s.card = 3 → s ⊆ zhTetFinset t →
        ∃ q : Fin M.n × Fin M.n × Fin M.n,
          pbtcTriFinset q = s ∧
          ∀ a b : Fin M.n, pbtcTriHasDirEdge q a b = true →
            a ≠ b ∧ ({a, b} : Finset (Fin M.n)) ⊆ s ∧
            ∀ c ∈ s \ ({a, b} : Finset (Fin M.n)), zhTetHasOrientedFace t a b c = true) := by
    intro t hCard4
    let f : Fin 4 → Fin M.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hf_img : Finset.univ.image f = zhTetFinset t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [f]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hf_inj : Function.Injective f := by
      have hcard_img : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [hf_img, hCard4]; rfl
      have hinjOn := Finset.injOn_of_card_image_eq hcard_img
      exact fun i j hij => hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hf_even : ∀ x y z i j k : Fin 4,
        zhEvenCycle3 (f x) (f y) (f z) (f i) (f j) (f k) = zhEvenCycle3 x y z i j k := by
      intro x y z i j k
      simp only [zhEvenCycle3, hf_inj.eq_iff]
    have hf_face : ∀ i j k : Fin 4,
        zhTetHasOrientedFace t (f i) (f j) (f k) = zhTetHasOrientedFace t_std i j k := by
      intro i j k
      change (zhEvenCycle3 (f 1) (f 2) (f 3) (f i) (f j) (f k) ||
        zhEvenCycle3 (f 0) (f 3) (f 2) (f i) (f j) (f k) ||
        zhEvenCycle3 (f 0) (f 1) (f 3) (f i) (f j) (f k) ||
        zhEvenCycle3 (f 0) (f 2) (f 1) (f i) (f j) (f k)) = _
      rw [hf_even, hf_even, hf_even, hf_even]
      rfl
    have hLift : ∀ u ∈ zhTetFinset t, ∃ i : Fin 4, f i = u := by
      intro u hu
      rw [← hf_img] at hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩

    have hC1 : ∀ a b c : Fin M.n, zhTetHasOrientedFace t a b c = true →
        ({a, b, c} : Finset (Fin M.n)).card = 3 ∧ ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
      intro a b c hFace
      have hSub := hFace_sub_raw t a b c hFace
      rcases hLift a (hSub (by simp)) with ⟨i, rfl⟩
      rcases hLift b (hSub (by simp)) with ⟨j, rfl⟩
      rcases hLift c (hSub (by simp)) with ⟨k, rfl⟩
      rw [hf_face] at hFace
      rcases hStd_dist i j k hFace with ⟨hij, hik, hjk⟩
      exact ⟨Finset.card_eq_three.mpr ⟨f i, f j, f k, hf_inj.ne hij, hf_inj.ne hik, hf_inj.ne hjk, rfl⟩,
        hSub⟩

    have hC2 : ∀ a b c : Fin M.n, ({a, b, c} : Finset (Fin M.n)).card = 3 →
        ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t →
        zhTetHasOrientedFace t a b c = !zhTetHasOrientedFace t b a c := by
      intro a b c hCard3 hSub
      rcases hLift a (hSub (by simp)) with ⟨i, rfl⟩
      rcases hLift b (hSub (by simp)) with ⟨j, rfl⟩
      rcases hLift c (hSub (by simp)) with ⟨k, rfl⟩
      have hij : i ≠ j := by
        intro hEq; subst hEq
        have hle : ({f i, f i, f k} : Finset (Fin M.n)).card ≤ 2 := by
          rw [Finset.insert_idem]; exact Finset.card_le_two
        omega
      have hik : i ≠ k := by
        intro hEq; subst hEq
        have hEqSet : ({f i, f j, f i} : Finset (Fin M.n)) = {f i, f j} := by ext x; simp; tauto
        have hle : ({f i, f j, f i} : Finset (Fin M.n)).card ≤ 2 := by
          rw [hEqSet]; exact Finset.card_le_two
        omega
      have hjk : j ≠ k := by
        intro hEq; subst hEq
        have hEqSet : ({f i, f j, f j} : Finset (Fin M.n)) = {f i, f j} := by ext x; simp
        have hle : ({f i, f j, f j} : Finset (Fin M.n)).card ≤ 2 := by
          rw [hEqSet]; exact Finset.card_le_two
        omega
      rw [hf_face, hf_face]
      exact hStd_dich i j k hij hik hjk

    have hCyc : ∀ a b c : Fin M.n,
        zhTetHasOrientedFace t a b c = true → zhTetHasOrientedFace t b c a = true := by
      intro a b c hFace
      have hSub := hFace_sub_raw t a b c hFace
      rcases hLift a (hSub (by simp)) with ⟨i, rfl⟩
      rcases hLift b (hSub (by simp)) with ⟨j, rfl⟩
      rcases hLift c (hSub (by simp)) with ⟨k, rfl⟩
      rw [hf_face] at hFace ⊢
      exact hStd_cyc i j k hFace

    have hC3 : ∀ a b : Fin M.n,
        (∑ c : Fin M.n,
          if zhTetHasOrientedFace t a b c then (1 : ℤ)
          else if zhTetHasOrientedFace t b a c then (-1 : ℤ)
          else (0 : ℤ)) = 0 := by
      intro a b
      let g : Fin M.n → ℤ := fun c =>
        if zhTetHasOrientedFace t a b c then 1
        else if zhTetHasOrientedFace t b a c then -1
        else 0
      change ∑ c : Fin M.n, g c = 0
      by_cases hab_in : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · rcases hLift a hab_in.1 with ⟨i, rfl⟩
        rcases hLift b hab_in.2 with ⟨j, rfl⟩
        have hSub_sum : ∑ c : Fin M.n, g c = ∑ c ∈ Finset.univ.image f, g c := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc_not => ?_).symm
          rw [hf_img] at hc_not
          have h1 : zhTetHasOrientedFace t (f i) (f j) c = false := by
            by_contra htr
            rw [Bool.not_eq_false] at htr
            exact hc_not ((hFace_sub_raw t (f i) (f j) c htr) (by simp))
          have h2 : zhTetHasOrientedFace t (f j) (f i) c = false := by
            by_contra htr
            rw [Bool.not_eq_false] at htr
            exact hc_not ((hFace_sub_raw t (f j) (f i) c htr) (by simp))
          simp [g, h1, h2]
        rw [hSub_sum, Finset.sum_image (fun x _ y _ hxy => hf_inj hxy)]
        have hEq_sum : (∑ k : Fin 4, g (f k)) =
            ∑ k : Fin 4,
              if zhTetHasOrientedFace t_std i j k then (1 : ℤ)
              else if zhTetHasOrientedFace t_std j i k then (-1 : ℤ)
              else (0 : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [g]
          rw [hf_face, hf_face]
        rw [hEq_sum]
        exact hStd_row i j
      · refine Finset.sum_eq_zero fun c _ => ?_
        have h1 : zhTetHasOrientedFace t a b c = false := by
          by_contra htr
          rw [Bool.not_eq_false] at htr
          have hSub := hFace_sub_raw t a b c htr
          exact hab_in ⟨hSub (by simp), hSub (by simp)⟩
        have h2 : zhTetHasOrientedFace t b a c = false := by
          by_contra htr
          rw [Bool.not_eq_false] at htr
          have hSub := hFace_sub_raw t b a c htr
          exact hab_in ⟨hSub (by simp), hSub (by simp)⟩
        simp [g, h1, h2]

    have hC4 : ∀ s : Finset (Fin M.n), s.card = 3 → s ⊆ zhTetFinset t →
        ∃ q : Fin M.n × Fin M.n × Fin M.n,
          pbtcTriFinset q = s ∧
          ∀ a b : Fin M.n, pbtcTriHasDirEdge q a b = true →
            a ≠ b ∧ ({a, b} : Finset (Fin M.n)) ⊆ s ∧
            ∀ c ∈ s \ ({a, b} : Finset (Fin M.n)), zhTetHasOrientedFace t a b c = true := by
      intro s hs_card hs_sub
      rcases Finset.card_eq_three.mp hs_card with ⟨u₀, u₁, u₂, hu01, hu02, hu12, rfl⟩
      let q : Fin M.n × Fin M.n × Fin M.n :=
        if zhTetHasOrientedFace t u₀ u₁ u₂ then (u₀, u₁, u₂) else (u₁, u₀, u₂)
      have hq_spec : pbtcTriFinset q = {u₀, u₁, u₂} ∧
          q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
          zhTetHasOrientedFace t q.1 q.2.1 q.2.2 = true := by
        dsimp [q]
        by_cases hpos : zhTetHasOrientedFace t u₀ u₁ u₂ = true
        · simp [hpos, pbtcTriFinset, hu01, hu02, hu12]
        · rw [Bool.not_eq_true] at hpos
          have hset_swap : ({u₁, u₀, u₂} : Finset (Fin M.n)) = {u₀, u₁, u₂} := by
            ext x; simp; tauto
          have hflip := hC2 u₀ u₁ u₂ hs_card hs_sub
          rw [hpos] at hflip
          have hneg : zhTetHasOrientedFace t u₁ u₀ u₂ = true := by
            revert hflip; cases zhTetHasOrientedFace t u₁ u₀ u₂ <;> simp
          simp [hpos, pbtcTriFinset, hset_swap, hu01.symm, hu12, hu02, hneg]
      rcases hq_spec with ⟨hq_set, hq01, hq02, hq12, hq_ori0⟩
      have hq_ori1 : zhTetHasOrientedFace t q.2.1 q.2.2 q.1 = true := hCyc _ _ _ hq_ori0
      have hq_ori2 : zhTetHasOrientedFace t q.2.2 q.1 q.2.1 = true := hCyc _ _ _ hq_ori1
      refine ⟨q, hq_set, fun a b hDir => ?_⟩
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hDir
      rcases hDir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hq01, ?_, fun c hc => ?_⟩
        · rw [← hq_set]; intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto
        · rw [← hq_set] at hc
          rcases Finset.mem_sdiff.mp hc with ⟨hc_in, hc_not⟩
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hc_in hc_not
          have hc_eq : c = q.2.2 := by tauto
          rwa [hc_eq]
      · refine ⟨hq12, ?_, fun c hc => ?_⟩
        · rw [← hq_set]; intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto
        · rw [← hq_set] at hc
          rcases Finset.mem_sdiff.mp hc with ⟨hc_in, hc_not⟩
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hc_in hc_not
          have hc_eq : c = q.1 := by tauto
          rwa [hc_eq]
      · refine ⟨hq02.symm, ?_, fun c hc => ?_⟩
        · rw [← hq_set]; intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto
        · rw [← hq_set] at hc
          rcases Finset.mem_sdiff.mp hc with ⟨hc_in, hc_not⟩
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hc_in hc_not
          have hc_eq : c = q.2.1 := by tauto
          rwa [hc_eq]

    exact ⟨hC1, hC2, hC3, hC4⟩

  have hFull_sig : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (s : Finset (Fin M.n))
      (v : Fin M.n),
      t ∈ M.tets → s ⊆ zhTetFinset t → v ∈ s →
      (∀ u ∈ s, Pi.single u (1 : ℝ) ∈ Sigma_set) →
      zhSimplexCarrier M.n s ⊆ Sigma_set := by
    intro t s v ht hs_sub hv_s hVerts w hw
    obtain ⟨slicePos, _, _, hZero_sl, _, _⟩ := hSlice.2.2.2.2 v (hVerts v hv_s)
    have hSub_st := hSimp_sub_star ht (hs_sub hv_s) hs_sub
    refine (hZero_sl w (hSub_st hw)).mp ?_
    dsimp only
    have hz_u : ∀ u ∈ s, (slicePos u) 2 = 0 := by
      intro u hu
      have hu_mem := hSingle_mem u hu
      have hz := (hZero_sl (Pi.single u 1) (hSub_st hu_mem)).mpr (hVerts u hu)
      dsimp only at hz
      have hEq : (∑ i : Fin M.n, ((Pi.single u (1 : ℝ) : Fin M.n → ℝ) i) • slicePos i) = slicePos u := by
        rw [Fintype.sum_eq_single u (fun i hi => by simp [Pi.single_eq_of_ne hi])]
        simp
      rwa [hEq] at hz
    let proj2 : R3 →ₗ[ℝ] ℝ := {
      toFun := fun x => x 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hsum_z : (∑ i : Fin M.n, w i • slicePos i) 2 =
        ∑ i : Fin M.n, w i * (slicePos i) 2 := by
      change proj2 (∑ i : Fin M.n, w i • slicePos i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => proj2.map_smul (w i) (slicePos i)
    rw [hsum_z]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [hz_u i hi, mul_zero]
    · rw [hw.2.2 i hi, zero_mul]

  have hNoFullTet : ∀ t ∈ M.tets, ¬ (∀ u ∈ zhTetFinset t, Pi.single u (1 : ℝ) ∈ Sigma_set) := by
    intro t ht hAll
    have hCard4 : (zhTetFinset t).card = 4 := hMan.2.2.1 t ht
    have hv_in : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
    have hCarr_sub := hFull_sig t (zhTetFinset t) t.1 ht Finset.Subset.rfl hv_in hAll
    let b_t : Fin M.n → ℝ := fun i => if i ∈ zhTetFinset t then (1 / 4 : ℝ) else 0
    have hbt_simp : b_t ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
      refine ⟨fun i => ?_, ?_, fun i hi => by simp [b_t, hi]⟩
      · dsimp [b_t]; split_ifs <;> norm_num
      · dsimp [b_t]
        rw [← Finset.sum_filter]
        have hFilt : Finset.univ.filter (fun i => i ∈ zhTetFinset t) = zhTetFinset t := by
          ext i; simp
        rw [hFilt, Finset.sum_const, nsmul_eq_mul, hCard4]
        norm_num
    have hbt_pos : ∀ v ∈ zhTetFinset t, 0 < b_t v := by
      intro v hv; simp [b_t, hv]
    exact Set.disjoint_left.mp (hSlice.2.2.1 t ht) ⟨hbt_simp, hbt_pos⟩ (hCarr_sub hbt_simp)

  have hNoMixedTet : ∀ t ∈ M.tets, ∀ v₀ ∈ zhTetFinset t, ∀ u_neg ∈ zhTetFinset t,
      Pi.single v₀ (1 : ℝ) ∈ Sigma_set →
      Pi.single u_neg (1 : ℝ) ∉ P_set →
      ∀ u ∈ zhTetFinset t, Pi.single u (1 : ℝ) ∈ Sigma_set ∨ Pi.single u (1 : ℝ) ∉ P_set := by
    intro t ht v₀ hv₀ u_neg hu_neg hv₀_sig huneg_notP u hu
    by_contra hcontra
    have hu_notSig : Pi.single u (1 : ℝ) ∉ Sigma_set := fun h => hcontra (Or.inl h)
    have hu_P : Pi.single u (1 : ℝ) ∈ P_set := by
      by_contra hnnP; exact hcontra (Or.inr hnnP)
    obtain ⟨slicePos, _, _, hZero_sl, hPos_sl, _⟩ := hSlice.2.2.2.2 v₀ hv₀_sig
    have hSingle_star : ∀ x ∈ zhTetFinset t, Pi.single x (1 : ℝ) ∈ M.closedStar v₀ :=
      fun x hx => ⟨t, ht, hv₀, hSingle_mem x hx⟩
    have hSl_single2 : ∀ x : Fin M.n,
        (∑ i : Fin M.n, ((Pi.single x (1 : ℝ) : Fin M.n → ℝ) i) • slicePos i) = slicePos x := by
      intro x
      rw [Fintype.sum_eq_single x (fun i hi => by simp [Pi.single_eq_of_ne hi])]
      simp
    let z_pos : ℝ := (slicePos u) 2
    let z_neg : ℝ := (slicePos u_neg) 2
    have hz_pos_ge : 0 ≤ z_pos := by
      have h := (hPos_sl (Pi.single u 1) (hSingle_star u hu)).mpr hu_P
      dsimp only at h
      rwa [hSl_single2 u] at h
    have hz_pos_ne : z_pos ≠ 0 := by
      intro h0
      apply hu_notSig
      refine (hZero_sl (Pi.single u 1) (hSingle_star u hu)).mp ?_
      dsimp only
      rw [hSl_single2 u]; exact h0
    have hz_pos : 0 < z_pos := lt_of_le_of_ne hz_pos_ge hz_pos_ne.symm
    have hz_neg : z_neg < 0 := by
      refine lt_of_not_ge fun hge => huneg_notP ?_
      refine (hPos_sl (Pi.single u_neg 1) (hSingle_star u_neg hu_neg)).mp ?_
      dsimp only
      rw [hSl_single2 u_neg]; exact hge
    have hu_ne : u ≠ u_neg := by
      intro hEq; subst hEq; dsimp [z_pos, z_neg] at hz_pos hz_neg; linarith
    have hden_pos : 0 < z_pos - z_neg := by linarith
    have hden_ne : z_pos - z_neg ≠ 0 := ne_of_gt hden_pos
    let lam₁ : ℝ := (-z_neg) / (z_pos - z_neg)
    let lam₂ : ℝ := z_pos / (z_pos - z_neg)
    have hlam₁ : 0 < lam₁ := div_pos (by linarith) hden_pos
    have hlam₂ : 0 < lam₂ := div_pos hz_pos hden_pos
    have hlam_sum : lam₁ + lam₂ = 1 := by dsimp [lam₁, lam₂]; field_simp [hden_ne]; ring
    let s_pair : Finset (Fin M.n) := {u, u_neg}
    have hs_sub : s_pair ⊆ zhTetFinset t := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rw [Finset.mem_singleton.mp hx']; exact hu_neg
    let w_star : Fin M.n → ℝ := lam₁ • Pi.single u (1 : ℝ) + lam₂ • Pi.single u_neg (1 : ℝ)
    have hw_simp : w_star ∈ zhSimplexCarrier M.n s_pair :=
      hComb2 (by simp [s_pair]) (by simp [s_pair]) (le_of_lt hlam₁) (le_of_lt hlam₂) hlam_sum
    have hw_pos : ∀ x ∈ s_pair, 0 < w_star x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [w_star, Pi.single_eq_of_ne hu_ne, hlam₁]
      · rw [Finset.mem_singleton.mp hx']
        simp [w_star, Pi.single_eq_of_ne hu_ne.symm, hlam₂]
    have hw_star_mem : w_star ∈ M.closedStar v₀ := hSimp_sub_star ht hv₀ hs_sub hw_simp
    have hw_sig : w_star ∈ Sigma_set := by
      refine (hZero_sl w_star hw_star_mem).mp ?_
      dsimp only
      have hEq : (∑ i : Fin M.n, w_star i • slicePos i) = lam₁ • slicePos u + lam₂ • slicePos u_neg := by
        dsimp [w_star]
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        rw [hSl_single2 u, hSl_single2 u_neg]
      rw [hEq]
      change lam₁ * z_pos + lam₂ * z_neg = 0
      dsimp [lam₁, lam₂]; field_simp [hden_ne]; ring
    have hPair_sig := hSlice.2.2.2.1 t ht s_pair hs_sub ⟨u, by simp [s_pair]⟩
      ⟨w_star, ⟨hw_simp, hw_pos⟩, hw_sig⟩
    exact hu_notSig (hPair_sig (hSingle_mem u (by simp [s_pair])))

  let v_def : Fin M.n := (M.tets.head hMan.1).1
  let t_neg_fn : (s : Finset (Fin M.n)) → s ∈ T_raw → Fin M.n × Fin M.n × Fin M.n × Fin M.n :=
    fun s hs => Classical.choose (hTneg s hs)

  have hEx_ori : ∀ (s : Finset (Fin M.n)) (hs : s ∈ T_raw),
      ∃ q : Fin M.n × Fin M.n × Fin M.n,
        pbtcTriFinset q = s ∧
        ∀ a b : Fin M.n, pbtcTriHasDirEdge q a b = true →
          a ≠ b ∧ ({a, b} : Finset (Fin M.n)) ⊆ s ∧
          ∀ c ∈ s \ ({a, b} : Finset (Fin M.n)),
            zhTetHasOrientedFace (t_neg_fn s hs) a b c = true := by
    intro s hs
    have ht_spec := (Classical.choose_spec (hTneg s hs)).1
    have hCard4 := hMan.2.2.1 (t_neg_fn s hs) ht_spec.1
    exact (hTetAlgebra (t_neg_fn s hs) hCard4).2.2.2 s ((hT_raw s).mp hs).1 ht_spec.2.1

  let orientTri : Finset (Fin M.n) → Fin M.n × Fin M.n × Fin M.n :=
    fun s => if hs : s ∈ T_raw then Classical.choose (hEx_ori s hs) else (v_def, v_def, v_def)

  refine ⟨hDeg2, orientTri, ?_, ?_⟩
  · intro s hs
    simp only [orientTri, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hEx_ori s hs)).1
  · intro s₁ hs₁ s₂ hs₂ hs12_ne a b ⟨hDir1, hDir2⟩
    simp only [orientTri, hs₁, ↓reduceDIte] at hDir1
    simp only [orientTri, hs₂, ↓reduceDIte] at hDir2
    rcases (Classical.choose_spec (hEx_ori s₁ hs₁)).2 a b hDir1 with ⟨hab, hab_s1, hFace_s1⟩
    rcases (Classical.choose_spec (hEx_ori s₂ hs₂)).2 a b hDir2 with ⟨_, hab_s2, hFace_s2⟩

    have hcard_ab : ({a, b} : Finset (Fin M.n)).card = 2 := Finset.card_pair hab
    have hExtract3 : ∀ s ∈ T_raw, ({a, b} : Finset (Fin M.n)) ⊆ s →
        ∃ c : Fin M.n, c ∉ ({a, b} : Finset (Fin M.n)) ∧ s \ {a, b} = {c} ∧
          s = {a, b, c} := by
      intro s hs hSub
      have hs_card : s.card = 3 := ((hT_raw s).mp hs).1
      have hcard_sd : (s \ {a, b}).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hSub
        omega
      rcases Finset.card_eq_one.mp hcard_sd with ⟨c, hc_eq⟩
      have hc_mem : c ∈ s \ {a, b} := by rw [hc_eq]; simp
      refine ⟨c, (Finset.mem_sdiff.mp hc_mem).2, hc_eq, ?_⟩
      have hs_ins : s = insert c {a, b} := by
        rw [← Finset.sdiff_union_of_subset hSub, hc_eq, Finset.singleton_union]
      rw [hs_ins]; ext x; simp; tauto

    rcases hExtract3 s₁ hs₁ hab_s1 with ⟨c₁, hc₁_not, hc₁_sd, hs₁_eq⟩
    rcases hExtract3 s₂ hs₂ hab_s2 with ⟨c₂, hc₂_not, hc₂_sd, hs₂_eq⟩
    have hc12_ne : c₁ ≠ c₂ := fun hEq => hs12_ne (by rw [hs₁_eq, hs₂_eq, hEq])

    have hOri_tn1 : zhTetHasOrientedFace (t_neg_fn s₁ hs₁) a b c₁ = true :=
      hFace_s1 c₁ (by rw [hc₁_sd]; simp)
    have hOri_tn2 : zhTetHasOrientedFace (t_neg_fn s₂ hs₂) a b c₂ = true :=
      hFace_s2 c₂ (by rw [hc₂_sd]; simp)

    have hFilt_ab : T_raw.filter (fun s => ({a, b} : Finset (Fin M.n)) ⊆ s) = {s₁, s₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro s hs_pair
        rcases Finset.mem_insert.mp hs_pair with rfl | hs'
        · exact Finset.mem_filter.mpr ⟨hs₁, hab_s1⟩
        · rw [Finset.mem_singleton.mp hs']
          exact Finset.mem_filter.mpr ⟨hs₂, hab_s2⟩
      · rw [hDeg2 {a, b} hcard_ab ⟨s₁, hs₁, hab_s1⟩, Finset.card_pair hs12_ne]

    have ha_sig : Pi.single a (1 : ℝ) ∈ Sigma_set :=
      ((hT_raw s₁).mp hs₁).2.2 (hSingle_mem a (hab_s1 (by simp)))
    have hb_sig : Pi.single b (1 : ℝ) ∈ Sigma_set :=
      ((hT_raw s₁).mp hs₁).2.2 (hSingle_mem b (hab_s1 (by simp)))

    let isNegTet : Fin M.n × Fin M.n × Fin M.n × Fin M.n → Prop := fun t =>
      ({a, b} : Finset (Fin M.n)) ⊆ zhTetFinset t ∧
      ∀ u ∈ zhTetFinset t, Pi.single u (1 : ℝ) ∈ Sigma_set ∨ Pi.single u (1 : ℝ) ∉ P_set
    let T_neg_e : Finset (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
      M.tets.toFinset.filter isNegTet
    let σ : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin M.n → ℤ := fun t c =>
      if zhTetHasOrientedFace t a b c then 1
      else if zhTetHasOrientedFace t b a c then -1
      else 0

    have hRowSum0 : (∑ t ∈ T_neg_e, ∑ c : Fin M.n, σ t c) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_mem : t ∈ M.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
      exact (hTetAlgebra t (hMan.2.2.1 t ht_mem)).2.2.1 a b

    have hColEval : ∀ c : Fin M.n,
        (∑ t ∈ T_neg_e, σ t c) =
          (if c = c₁ then (1 : ℤ) else 0) + (if c = c₂ then (1 : ℤ) else 0) := by
      intro c
      have hb_ac_eq : ({b, a, c} : Finset (Fin M.n)) = {a, b, c} := by ext x; simp; tauto
      by_cases hc_ab : c ∈ ({a, b} : Finset (Fin M.n))
      · have hc_ne1 : c ≠ c₁ := fun h => hc₁_not (h ▸ hc_ab)
        have hc_ne2 : c ≠ c₂ := fun h => hc₂_not (h ▸ hc_ab)
        simp only [hc_ne1, hc_ne2, ↓reduceIte, add_zero]
        have habc_eq : ({a, b, c} : Finset (Fin M.n)) = {a, b} := by
          rcases Finset.mem_insert.mp hc_ab with rfl | hc_b
          · ext x; simp; tauto
          · rw [Finset.mem_singleton.mp hc_b]; ext x; simp
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht_mem : t ∈ M.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
        have hC1 := (hTetAlgebra t (hMan.2.2.1 t ht_mem)).1
        have h1 : zhTetHasOrientedFace t a b c = false := by
          by_contra htr; rw [Bool.not_eq_false] at htr
          have hcard3 := (hC1 a b c htr).1
          rw [habc_eq, hcard_ab] at hcard3; omega
        have h2 : zhTetHasOrientedFace t b a c = false := by
          by_contra htr; rw [Bool.not_eq_false] at htr
          have hcard3 := (hC1 b a c htr).1
          rw [hb_ac_eq, habc_eq, hcard_ab] at hcard3; omega
        simp [σ, h1, h2]
      · have hca : c ≠ a := fun h => hc_ab (by simp [h])
        have hcb : c ≠ b := fun h => hc_ab (by simp [h])
        have habc_card : ({a, b, c} : Finset (Fin M.n)).card = 3 :=
          Finset.card_eq_three.mpr ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩
        let S_c := T_neg_e.filter (fun t => ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t)
        have hRed_Sc : (∑ t ∈ T_neg_e, σ t c) = ∑ t ∈ S_c, σ t c := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun t ht ht_not => ?_).symm
          have ht_mem : t ∈ M.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
          have hnot_sub : ¬ (({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) :=
            fun h => ht_not (Finset.mem_filter.mpr ⟨ht, h⟩)
          have hC1 := (hTetAlgebra t (hMan.2.2.1 t ht_mem)).1
          have h1 : zhTetHasOrientedFace t a b c = false := by
            by_contra htr; rw [Bool.not_eq_false] at htr
            exact hnot_sub (hC1 a b c htr).2
          have h2 : zhTetHasOrientedFace t b a c = false := by
            by_contra htr; rw [Bool.not_eq_false] at htr
            have hsub' := (hC1 b a c htr).2
            rw [hb_ac_eq] at hsub'
            exact hnot_sub hsub'
          simp [σ, h1, h2]
        rw [hRed_Sc]

        by_cases habc_in : ({a, b, c} : Finset (Fin M.n)) ∈ T_raw
        · have hSc_eq_tneg : S_c = {t_neg_fn {a, b, c} habc_in} := by
            have htneg_spec := Classical.choose_spec (hTneg {a, b, c} habc_in)
            ext t
            simp only [S_c, T_neg_e, isNegTet, Finset.mem_filter, List.mem_toFinset,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨ht_mem, _, ht_verts⟩, hsub_abc⟩
              refine htneg_spec.2 t ⟨ht_mem, hsub_abc, fun u hu => ?_⟩
              rcases Finset.mem_sdiff.mp hu with ⟨hu_tet, hu_not_abc⟩
              rcases ht_verts u hu_tet with hu_sig | hu_notP
              · exfalso
                apply hNoFullTet t ht_mem
                intro v hv
                by_cases hv_abc : v ∈ ({a, b, c} : Finset (Fin M.n))
                · exact ((hT_raw {a, b, c}).mp habc_in).2.2 (hSingle_mem v hv_abc)
                · have hcard4 := hMan.2.2.1 t ht_mem
                  have hcard_sd : (zhTetFinset t \ {a, b, c}).card = 1 := by
                    have h := Finset.card_sdiff_add_card_eq_card hsub_abc
                    omega
                  rcases Finset.card_eq_one.mp hcard_sd with ⟨w, hw_eq⟩
                  have hu_w : u = w := Finset.mem_singleton.mp (hw_eq ▸ hu)
                  have hv_w : v = w :=
                    Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hv, hv_abc⟩)
                  rwa [hv_w, ← hu_w]
              · exact hu_notP
            · rintro rfl
              refine ⟨⟨htneg_spec.1.1, ?_, fun u hu => ?_⟩, htneg_spec.1.2.1⟩
              · exact (show ({a, b} : Finset (Fin M.n)) ⊆ {a, b, c} by
                  intro x hx; simp at hx ⊢; tauto).trans htneg_spec.1.2.1
              · by_cases hu_abc : u ∈ ({a, b, c} : Finset (Fin M.n))
                · exact Or.inl (((hT_raw {a, b, c}).mp habc_in).2.2 (hSingle_mem u hu_abc))
                · exact Or.inr (htneg_spec.1.2.2 u (Finset.mem_sdiff.mpr ⟨hu, hu_abc⟩))

          have habc_filt : ({a, b, c} : Finset (Fin M.n)) ∈
              T_raw.filter (fun s => ({a, b} : Finset (Fin M.n)) ⊆ s) :=
            Finset.mem_filter.mpr ⟨habc_in, fun x hx => by simp at hx ⊢; tauto⟩
          rw [hFilt_ab] at habc_filt
          rcases Finset.mem_insert.mp habc_filt with habc_s1 | habc_s2'
          · have hc_eq1 : c = c₁ := by
              have hsd : ({a, b, c} : Finset (Fin M.n)) \ {a, b} = s₁ \ {a, b} := by rw [habc_s1]
              have hc_mem : c ∈ ({a, b, c} : Finset (Fin M.n)) \ {a, b} :=
                Finset.mem_sdiff.mpr ⟨by simp, hc_ab⟩
              rw [hsd, hc₁_sd] at hc_mem
              exact Finset.mem_singleton.mp hc_mem
            subst hc_eq1
            have htn_eq : t_neg_fn {a, b, c} habc_in = t_neg_fn s₁ hs₁ := by
              subst hs₁_eq; rfl
            rw [hSc_eq_tneg, Finset.sum_singleton, htn_eq]
            simp [σ, hOri_tn1, hc12_ne]
          · have habc_s2 : ({a, b, c} : Finset (Fin M.n)) = s₂ := Finset.mem_singleton.mp habc_s2'
            have hc_eq2 : c = c₂ := by
              have hsd : ({a, b, c} : Finset (Fin M.n)) \ {a, b} = s₂ \ {a, b} := by rw [habc_s2]
              have hc_mem : c ∈ ({a, b, c} : Finset (Fin M.n)) \ {a, b} :=
                Finset.mem_sdiff.mpr ⟨by simp, hc_ab⟩
              rw [hsd, hc₂_sd] at hc_mem
              exact Finset.mem_singleton.mp hc_mem
            subst hc_eq2
            have htn_eq : t_neg_fn {a, b, c} habc_in = t_neg_fn s₂ hs₂ := by
              subst hs₂_eq; rfl
            rw [hSc_eq_tneg, Finset.sum_singleton, htn_eq]
            simp [σ, hOri_tn2, hc12_ne.symm]

        · have hc_ne1 : c ≠ c₁ := fun h => habc_in (by rw [h, ← hs₁_eq]; exact hs₁)
          have hc_ne2 : c ≠ c₂ := fun h => habc_in (by rw [h, ← hs₂_eq]; exact hs₂)
          simp only [hc_ne1, hc_ne2, ↓reduceIte, add_zero]
          by_cases hSc_ne : S_c.Nonempty
          · rcases hSc_ne with ⟨t₀, ht₀_Sc⟩
            rcases Finset.mem_filter.mp ht₀_Sc with ⟨ht₀_neg, ht₀_abc⟩
            rcases Finset.mem_filter.mp ht₀_neg with ⟨ht₀_toF, _, ht₀_verts⟩
            have ht₀_mem : t₀ ∈ M.tets := List.mem_toFinset.mp ht₀_toF
            have hc_notSig : Pi.single c (1 : ℝ) ∉ Sigma_set := by
              intro hc_sig
              apply habc_in
              refine (hT_raw {a, b, c}).mpr ⟨habc_card, ⟨t₀, ht₀_mem, ht₀_abc⟩, ?_⟩
              refine hFull_sig t₀ {a, b, c} a ht₀_mem ht₀_abc (by simp) fun u hu => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact ha_sig
              · exact hb_sig
              · exact hc_sig
            have hc_notP : Pi.single c (1 : ℝ) ∉ P_set := by
              rcases ht₀_verts c (ht₀_abc (by simp)) with hc_sig | hc_nP
              · exact absurd hc_sig hc_notSig
              · exact hc_nP
            have hNotBdry : ¬ M.isBdryFace {a, b, c} := by
              intro hBdry
              have ha_bdry : Pi.single a (1 : ℝ) ∈ M.bdryCarrier :=
                ⟨{a, b, c}, hBdry, hSingle_mem a (by simp)⟩
              exact (hSlice.2.1 ha_sig).2 ha_bdry
            let L := M.tets.filter (fun t => decide (({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t))
            have hL_len : L.length = 2 := by
              rcases hMan.2.2.2.2.1 {a, b, c} habc_card ⟨t₀, ht₀_mem, ht₀_abc⟩ with h1 | h2
              · exfalso; exact hNotBdry ⟨habc_card, h1⟩
              · exact h2
            rcases List.length_eq_two.mp hL_len with ⟨t₁, t₂, hL_eq⟩
            have hNodup_tets : M.tets.Nodup := List.Nodup.of_map zhTetFinset hMan.2.1
            have hNodup_L : L.Nodup := hNodup_tets.filter _
            rw [hL_eq] at hNodup_L
            have ht12_ne : t₁ ≠ t₂ := by
              intro hEq; subst hEq; simp at hNodup_L
            have ht_iff_L : ∀ t, (t ∈ M.tets ∧ ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) ↔
                (t = t₁ ∨ t = t₂) := by
              intro t
              have hmemL : t ∈ L ↔ t ∈ M.tets ∧ ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t := by
                simp [L]
              rw [← hmemL, hL_eq]
              simp
            have ht₁_spec := (ht_iff_L t₁).mpr (Or.inl rfl)
            have ht₂_spec := (ht_iff_L t₂).mpr (Or.inr rfl)
            have hSc_pair : S_c = {t₁, t₂} := by
              ext t
              simp only [S_c, T_neg_e, isNegTet, Finset.mem_filter, List.mem_toFinset,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨ht_mem, _⟩, hsub⟩
                exact (ht_iff_L t).mp ⟨ht_mem, hsub⟩
              · intro h_or
                rcases (ht_iff_L t).mpr h_or with ⟨ht_mem, hsub⟩
                refine ⟨⟨ht_mem, (show ({a, b} : Finset (Fin M.n)) ⊆ {a, b, c} by
                    intro x hx; simp at hx ⊢; tauto).trans hsub, ?_⟩, hsub⟩
                exact hNoMixedTet t ht_mem a (hsub (by simp)) c (hsub (by simp)) ha_sig hc_notP

            rw [hSc_pair, Finset.sum_pair ht12_ne]
            have hDich1 := (hTetAlgebra t₁ (hMan.2.2.1 t₁ ht₁_spec.1)).2.1 a b c habc_card ht₁_spec.2
            have hDich2 := (hTetAlgebra t₂ (hMan.2.2.1 t₂ ht₂_spec.1)).2.1 a b c habc_card ht₂_spec.2
            have hNoClash_abc := hMan.2.2.2.2.2.1 t₁ ht₁_spec.1 t₂ ht₂_spec.1 ht12_ne a b c
            have hNoClash_bac := hMan.2.2.2.2.2.1 t₁ ht₁_spec.1 t₂ ht₂_spec.1 ht12_ne b a c
            have hBoolCancel : ∀ x₁ y₁ x₂ y₂ : Bool,
                x₁ = !y₁ → x₂ = !y₂ → ¬ (x₁ = true ∧ x₂ = true) → ¬ (y₁ = true ∧ y₂ = true) →
                (if x₁ then (1 : ℤ) else if y₁ then -1 else 0) +
                (if x₂ then (1 : ℤ) else if y₂ then -1 else 0) = 0 := by decide
            exact hBoolCancel _ _ _ _ hDich1 hDich2 hNoClash_abc hNoClash_bac
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSc_ne, Finset.sum_empty]

    have hColSum2 : (∑ c : Fin M.n, ∑ t ∈ T_neg_e, σ t c) = 2 := by
      have hEq : (∑ c : Fin M.n, ∑ t ∈ T_neg_e, σ t c) =
          ∑ c : Fin M.n, ((if c = c₁ then (1 : ℤ) else 0) + (if c = c₂ then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl fun c _ => hColEval c
      rw [hEq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp

    have h02 : (0 : ℤ) = 2 := by
      rw [← hRowSum0, Finset.sum_comm, hColSum2]
    omega


theorem ssbc_slice_punctured_disk_vertex_link_preconn : ∀ (M : ZHCombMan3) (Sigma_set P_set : Set (Fin M.n → ℝ))
      (T_raw : Finset (Finset (Fin M.n))),
      IsSSBCLocalTwoSidedSlice M Sigma_set P_set →
      (∀ s : Finset (Fin M.n),
        s ∈ T_raw ↔
          (s.card = 3 ∧ (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧
            zhSimplexCarrier M.n s ⊆ Sigma_set)) →
      Sigma_set = (⋃ s ∈ T_raw, zhSimplexCarrier M.n s) →
      ∀ v₀ : Fin M.n, (∃ s ∈ T_raw, v₀ ∈ s) →
        IsPreconnected {w : Fin M.n → ℝ |
          ∃ s ∈ T_raw, v₀ ∈ s ∧ w ∈ zhSimplexCarrier M.n (s \ {v₀})} :=
by
  intro M Sigma_set P_set T_raw hSlice hT_raw hCarr v₀ ⟨s₀, hs₀_raw, hv₀_s₀⟩
  classical
  let e_v₀ : Fin M.n → ℝ := Pi.single v₀ (1 : ℝ)
  let Link_set : Set (Fin M.n → ℝ) :=
    {w : Fin M.n → ℝ | ∃ s ∈ T_raw, v₀ ∈ s ∧ w ∈ zhSimplexCarrier M.n (s \ {v₀})}
  change IsPreconnected Link_set
  have hSimpMono : ∀ {A B : Finset (Fin M.n)}, A ⊆ B →
      zhSimplexCarrier M.n A ⊆ zhSimplexCarrier M.n B := by
    intro A B hAB w hw
    exact ⟨hw.1, hw.2.1, fun i hiB => hw.2.2 i (fun hiA => hiB (hAB hiA))⟩
  have he_mem_simp : ∀ {A : Finset (Fin M.n)}, v₀ ∈ A → e_v₀ ∈ zhSimplexCarrier M.n A := by
    intro A hvA
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [e_v₀]
      by_cases hi : i = v₀
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · dsimp only [e_v₀]
      simp
    · intro i hiA
      dsimp only [e_v₀]
      have hne : i ≠ v₀ := fun hEq => hiA (hEq ▸ hvA)
      simp [Pi.single_eq_of_ne hne]
  obtain ⟨_, ⟨t₀, ht₀_mem, hs₀_sub_t₀⟩, hs₀_sig⟩ := (hT_raw s₀).mp hs₀_raw
  have he_sig : e_v₀ ∈ Sigma_set := hs₀_sig (he_mem_simp hv₀_s₀)
  have hv₀_t₀ : v₀ ∈ zhTetFinset t₀ := hs₀_sub_t₀ hv₀_s₀
  have he_star : e_v₀ ∈ M.closedStar v₀ := ⟨t₀, ht₀_mem, hv₀_t₀, he_mem_simp hv₀_t₀⟩
  have hCompSimp : ∀ A : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n A) := by
    intro A
    let Box : Set (Fin M.n → ℝ) := Set.univ.pi (fun _ : Fin M.n => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEqSimp : zhSimplexCarrier M.n A =
        (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
          ⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ A → w i = 0}) := by
      ext w
      simp [zhSimplexCarrier]
    have hClosedSimp : IsClosed (zhSimplexCarrier M.n A) := by
      rw [hEqSimp]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      refine (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const).inter ?_
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ A
      · have hUniv : {w : Fin M.n → ℝ | i ∉ A → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin M.n → ℝ | i ∉ A → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosedSimp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
  have hCompStar : IsCompact (M.closedStar v₀) := by
    let S_tets := M.tets.toFinset.filter (fun t => v₀ ∈ zhTetFinset t)
    have hEqStar : M.closedStar v₀ =
        ⋃ t ∈ S_tets, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      constructor
      · rintro ⟨t, ht, hv, hw⟩
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hv⟩) hw
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨t, ht_mem, hw_t⟩
        rcases Finset.mem_filter.mp ht_mem with ⟨ht_fin, hv⟩
        exact ⟨t, List.mem_toFinset.mp ht_fin, hv, hw_t⟩
    rw [hEqStar]
    exact S_tets.finite_toSet.isCompact_biUnion (fun t _ => hCompSimp (zhTetFinset t))
  obtain ⟨slicePos, hPos_v₀, hInj_slice, hSig_iff, _hP_iff, ε, hε_pos, hBall_ε⟩ :=
    hSlice.2.2.2.2 v₀ he_sig
  let sliceMap : (Fin M.n → ℝ) → R3 := fun w => ∑ i : Fin M.n, w i • slicePos i
  have hCont_slice : Continuous sliceMap :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
  have hMap_ev₀ : sliceMap e_v₀ = 0 := by
    dsimp only [sliceMap, e_v₀]
    rw [Finset.sum_eq_single v₀]
    · simp [hPos_v₀]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro habs
      exact absurd (Finset.mem_univ v₀) habs
  have hSlice_lin : ∀ (a b : ℝ) (u v : Fin M.n → ℝ),
      sliceMap (a • u + b • v) = a • sliceMap u + b • sliceMap v := by
    intro a b u v
    dsimp only [sliceMap]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  let F₀ : Set (Fin M.n → ℝ) := M.closedStar v₀ ∩ {w : Fin M.n → ℝ | w v₀ = 0}
  let K₀ : Set R3 := sliceMap '' F₀
  have hComp_F₀ : IsCompact F₀ :=
    hCompStar.inter_right (isClosed_eq (continuous_apply v₀) continuous_const)
  have hClosed_K₀ : IsClosed K₀ := (hComp_F₀.image hCont_slice).isClosed
  have h0_not_K₀ : (0 : R3) ∉ K₀ := by
    rintro ⟨w, ⟨hw_star, hw_zero⟩, hw_map⟩
    have hw_eq : w = e_v₀ := hInj_slice hw_star he_star (hw_map.trans hMap_ev₀.symm)
    have h1 : e_v₀ v₀ = (1 : ℝ) := by simp [e_v₀]
    have h0 : w v₀ = 0 := hw_zero
    rw [hw_eq] at h0
    linarith
  obtain ⟨r₀, hr₀_pos, hBall_r₀⟩ :=
    Metric.isOpen_iff.mp hClosed_K₀.isOpen_compl 0 h0_not_K₀
  let δ : ℝ := min (ε / 2) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hBall_δ_sub : Metric.ball (0 : R3) δ ⊆ sliceMap '' M.closedStar v₀ :=
    (Metric.ball_subset_ball (le_of_lt hδ_lt_ε)).trans hBall_ε
  have hBall_δ_avoid : ∀ x ∈ Metric.ball (0 : R3) δ, x ∉ K₀ := by
    intro x hx
    exact hBall_r₀ (Metric.ball_subset_ball (le_of_lt hδ_lt_r₀) hx)
  let D_star : Set R3 :=
    {x : R3 | x ∈ Metric.ball (0 : R3) δ ∧ x 2 = 0 ∧ (x 0 ≠ 0 ∨ x 1 ≠ 0)}
  have hPre_Dstar : IsPreconnected D_star := by
    let H_0p : Set R3 := {x : R3 | x ∈ Metric.ball (0 : R3) δ ∧ x 2 = 0 ∧ 0 < x 0}
    let H_1p : Set R3 := {x : R3 | x ∈ Metric.ball (0 : R3) δ ∧ x 2 = 0 ∧ 0 < x 1}
    let H_0n : Set R3 := {x : R3 | x ∈ Metric.ball (0 : R3) δ ∧ x 2 = 0 ∧ x 0 < 0}
    let H_1n : Set R3 := {x : R3 | x ∈ Metric.ball (0 : R3) δ ∧ x 2 = 0 ∧ x 1 < 0}
    have hCombApply : ∀ (a b : ℝ) (x y : R3) (i : Fin 3),
        (a • x + b • y) i = a * x i + b * y i := by
      intro a b x y i
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hPosComb : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < c → 0 < d →
        0 < a * c + b * d := by
      intro a b c d ha hb hab hc hd
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have hac : 0 < a * c := mul_pos ha_pos hc
        have hbd : 0 ≤ b * d := mul_nonneg hb (le_of_lt hd)
        linarith
    have hNegComb : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → c < 0 → d < 0 →
        a * c + b * d < 0 := by
      intro a b c d ha hb hab hc hd
      have hpos := hPosComb ha hb hab (neg_pos.mpr hc) (neg_pos.mpr hd)
      linarith
    have hP0p : IsPreconnected H_0p := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      refine ⟨(convex_ball (0 : R3) δ) hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · rw [hCombApply, hx.2.1, hy.2.1]; ring
      · rw [hCombApply]; exact hPosComb ha hb hab hx.2.2 hy.2.2
    have hP1p : IsPreconnected H_1p := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      refine ⟨(convex_ball (0 : R3) δ) hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · rw [hCombApply, hx.2.1, hy.2.1]; ring
      · rw [hCombApply]; exact hPosComb ha hb hab hx.2.2 hy.2.2
    have hP0n : IsPreconnected H_0n := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      refine ⟨(convex_ball (0 : R3) δ) hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · rw [hCombApply, hx.2.1, hy.2.1]; ring
      · rw [hCombApply]; exact hNegComb ha hb hab hx.2.2 hy.2.2
    have hP1n : IsPreconnected H_1n := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      refine ⟨(convex_ball (0 : R3) δ) hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · rw [hCombApply, hx.2.1, hy.2.1]; ring
      · rw [hCombApply]; exact hNegComb ha hb hab hx.2.2 hy.2.2
    have hQuadInBall : ∀ s₀ s₁ : ℝ, s₀ ^ 2 = 1 → s₁ ^ 2 = 1 →
        BraidClosure.mkR3 (s₀ * (δ / 4)) (s₁ * (δ / 4)) 0 ∈ Metric.ball (0 : R3) δ := by
      intro s₀ s₁ hs₀ hs₁
      let u := BraidClosure.mkR3 (s₀ * (δ / 4)) (s₁ * (δ / 4)) 0
      change u ∈ Metric.ball (0 : R3) δ
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0 : ‖u.ofLp 0‖ ^ 2 = (s₀ * (δ / 4)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        simp [u, BraidClosure.mkR3]
      have h1 : ‖u.ofLp 1‖ ^ 2 = (s₁ * (δ / 4)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        simp [u, BraidClosure.mkR3]
      have h2 : ‖u.ofLp 2‖ ^ 2 = 0 := by
        simp [u, BraidClosure.mkR3]
      have hsq_val : ‖u‖ ^ 2 = δ ^ 2 / 8 := by
        rw [h0, h1, h2] at hnorm_sq
        calc ‖u‖ ^ 2 = s₀ ^ 2 * (δ ^ 2 / 16) + s₁ ^ 2 * (δ ^ 2 / 16) := by linarith
          _ = 1 * (δ ^ 2 / 16) + 1 * (δ ^ 2 / 16) := by rw [hs₀, hs₁]
          _ = δ ^ 2 / 8 := by ring
      have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith [sq_pos_of_pos hδ_pos]
    let q₁ : R3 := BraidClosure.mkR3 (1 * (δ / 4)) (1 * (δ / 4)) 0
    let q₂ : R3 := BraidClosure.mkR3 ((-1) * (δ / 4)) (1 * (δ / 4)) 0
    let q₃ : R3 := BraidClosure.mkR3 ((-1) * (δ / 4)) ((-1) * (δ / 4)) 0
    have hU1 : IsPreconnected (H_0p ∪ H_1p) := by
      refine hP0p.union q₁ ?_ ?_ hP1p
      · exact ⟨hQuadInBall 1 1 (by norm_num) (by norm_num),
          by simp [q₁, BraidClosure.mkR3], by simp [q₁, BraidClosure.mkR3]; linarith⟩
      · exact ⟨hQuadInBall 1 1 (by norm_num) (by norm_num),
          by simp [q₁, BraidClosure.mkR3], by simp [q₁, BraidClosure.mkR3]; linarith⟩
    have hU2 : IsPreconnected ((H_0p ∪ H_1p) ∪ H_0n) := by
      refine hU1.union q₂ ?_ ?_ hP0n
      · right
        exact ⟨hQuadInBall (-1) 1 (by norm_num) (by norm_num),
          by simp [q₂, BraidClosure.mkR3], by simp [q₂, BraidClosure.mkR3]; linarith⟩
      · exact ⟨hQuadInBall (-1) 1 (by norm_num) (by norm_num),
          by simp [q₂, BraidClosure.mkR3], by simp [q₂, BraidClosure.mkR3]; linarith⟩
    have hU3 : IsPreconnected (((H_0p ∪ H_1p) ∪ H_0n) ∪ H_1n) := by
      refine hU2.union q₃ ?_ ?_ hP1n
      · right
        exact ⟨hQuadInBall (-1) (-1) (by norm_num) (by norm_num),
          by simp [q₃, BraidClosure.mkR3], by simp [q₃, BraidClosure.mkR3]; linarith⟩
      · exact ⟨hQuadInBall (-1) (-1) (by norm_num) (by norm_num),
          by simp [q₃, BraidClosure.mkR3], by simp [q₃, BraidClosure.mkR3]; linarith⟩
    have hEqD : D_star = (((H_0p ∪ H_1p) ∪ H_0n) ∪ H_1n) := by
      ext x
      constructor
      · rintro ⟨hx_b, hx_2, hx_ne⟩
        rcases hx_ne with hx0 | hx1
        · rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · exact Or.inl (Or.inr ⟨hx_b, hx_2, hlt⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hx_b, hx_2, hgt⟩))
        · rcases lt_or_gt_of_ne hx1 with hlt | hgt
          · exact Or.inr ⟨hx_b, hx_2, hlt⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hx_b, hx_2, hgt⟩))
      · rintro (((h0p | h1p) | h0n) | h1n)
        · exact ⟨h0p.1, h0p.2.1, Or.inl (ne_of_gt h0p.2.2)⟩
        · exact ⟨h1p.1, h1p.2.1, Or.inr (ne_of_gt h1p.2.2)⟩
        · exact ⟨h0n.1, h0n.2.1, Or.inl (ne_of_lt h0n.2.2)⟩
        · exact ⟨h1n.1, h1n.2.1, Or.inr (ne_of_lt h1n.2.2)⟩
    rw [hEqD]
    exact hU3
  have : CompactSpace ↥(M.closedStar v₀) := isCompact_iff_compactSpace.mp hCompStar
  let g_star : ↥(M.closedStar v₀) → ↥(sliceMap '' M.closedStar v₀) :=
    fun w => ⟨sliceMap w.1, ⟨w.1, w.2, rfl⟩⟩
  have hCont_gstar : Continuous g_star :=
    (hCont_slice.comp continuous_subtype_val).subtype_mk _
  have hBij_gstar : Function.Bijective g_star := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ hEq
      exact Subtype.ext (hInj_slice w₁.2 w₂.2 (Subtype.ext_iff.mp hEq))
    · rintro ⟨_, ⟨w, hw, rfl⟩⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e_star : ↥(M.closedStar v₀) ≃ ↥(sliceMap '' M.closedStar v₀) :=
    Equiv.ofBijective g_star hBij_gstar
  have hCont_estar : Continuous e_star := by
    change Continuous g_star
    exact hCont_gstar
  have hCont_esymm : Continuous e_star.symm :=
    hCont_estar.continuous_symm_of_equiv_compact_to_t2
  have hInImg : ∀ x : ↥D_star, x.1 ∈ sliceMap '' M.closedStar v₀ :=
    fun x => hBall_δ_sub x.2.1
  let z_sub : ↥D_star → (Fin M.n → ℝ) :=
    fun x => (e_star.symm ⟨x.1, hInImg x⟩).1
  have hCont_zsub : Continuous z_sub :=
    continuous_subtype_val.comp (hCont_esymm.comp (continuous_subtype_val.subtype_mk hInImg))
  have hz_star : ∀ x : ↥D_star, z_sub x ∈ M.closedStar v₀ :=
    fun x => (e_star.symm ⟨x.1, hInImg x⟩).2
  have hz_map : ∀ x : ↥D_star, sliceMap (z_sub x) = x.1 := by
    intro x
    have h := e_star.apply_symm_apply ⟨x.1, hInImg x⟩
    exact Subtype.ext_iff.mp h
  have hz_nn : ∀ (x : ↥D_star) (i : Fin M.n), 0 ≤ z_sub x i := by
    intro x i
    rcases hz_star x with ⟨t, _, _, hw_simp⟩
    exact hw_simp.1 i
  have hz_sum : ∀ x : ↥D_star, ∑ i : Fin M.n, z_sub x i = 1 := by
    intro x
    rcases hz_star x with ⟨t, _, _, hw_simp⟩
    exact hw_simp.2.1
  have hz_pos : ∀ x : ↥D_star, 0 < z_sub x v₀ := by
    intro x
    refine lt_of_le_of_ne (hz_nn x v₀) ?_
    intro hZero
    have hx_K₀ : x.1 ∈ K₀ := ⟨z_sub x, ⟨hz_star x, hZero.symm⟩, hz_map x⟩
    exact hBall_δ_avoid x.1 x.2.1 hx_K₀
  have hz_lt1 : ∀ x : ↥D_star, 0 < 1 - z_sub x v₀ := by
    intro x
    have hle1 : z_sub x v₀ ≤ 1 := by
      rw [← hz_sum x]
      exact Finset.single_le_sum (fun i _ => hz_nn x i) (Finset.mem_univ v₀)
    refine lt_of_le_of_ne (by linarith) ?_
    intro hDiff0
    have hv₀_eq1 : z_sub x v₀ = 1 := by linarith
    have hEraseSum : ∑ i ∈ Finset.univ.erase v₀, z_sub x i = 0 := by
      have hAdd := Finset.add_sum_erase Finset.univ (z_sub x) (Finset.mem_univ v₀)
      rw [hz_sum x, hv₀_eq1] at hAdd
      linarith
    have hZero_other : ∀ i : Fin M.n, i ≠ v₀ → z_sub x i = 0 := by
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hz_nn x k)).mp hEraseSum i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hz_eq_e : z_sub x = e_v₀ := by
      ext i
      by_cases hi : i = v₀
      · subst hi; simp [e_v₀, hv₀_eq1]
      · simp [e_v₀, Pi.single_eq_of_ne hi, hZero_other i hi]
    have hx_eq0 : x.1 = 0 := by
      rw [← hz_map x, hz_eq_e, hMap_ev₀]
    rcases x.2.2.2 with hx0 | hx1
    · exact hx0 (by simp [hx_eq0])
    · exact hx1 (by simp [hx_eq0])
  let ret_sub : ↥D_star → (Fin M.n → ℝ) :=
    fun x => (1 - z_sub x v₀)⁻¹ • (z_sub x - (z_sub x v₀) • e_v₀)
  let ret : R3 → (Fin M.n → ℝ) :=
    fun x => if hx : x ∈ D_star then ret_sub ⟨x, hx⟩ else 0
  have hCont_retsub : Continuous ret_sub := by
    have hCont_zv₀ : Continuous (fun x : ↥D_star => z_sub x v₀) :=
      (continuous_apply v₀).comp hCont_zsub
    exact ((continuous_const.sub hCont_zv₀).inv₀ (fun x => ne_of_gt (hz_lt1 x))).smul
      (hCont_zsub.sub (hCont_zv₀.smul continuous_const))
  have hContOn_ret : ContinuousOn ret D_star := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : D_star.domRestrict ret = ret_sub := by
      funext x
      simp only [Set.domRestrict, ret, x.2, ↓reduceDIte]
    rw [hEqDom]
    exact hCont_retsub
  have hFwd : ret '' D_star ⊆ Link_set := by
    rintro _ ⟨x, hx, rfl⟩
    let x' : ↥D_star := ⟨x, hx⟩
    have hret_eq : ret x = ret_sub x' := by simp [ret, hx, x']
    rw [hret_eq]
    have hz_2 : (sliceMap (z_sub x')) 2 = 0 := by rw [hz_map x']; exact hx.2.1
    have hz_in_sig : z_sub x' ∈ Sigma_set := (hSig_iff (z_sub x') (hz_star x')).mp hz_2
    rw [hCarr] at hz_in_sig
    rcases Set.mem_iUnion₂.mp hz_in_sig with ⟨s, hs_raw, hz_s⟩
    have hv₀_in_s : v₀ ∈ s := by
      by_contra hv₀_not
      have h0 := hz_s.2.2 v₀ hv₀_not
      linarith [hz_pos x']
    refine ⟨s, hs_raw, hv₀_in_s, ?_, ?_, ?_⟩
    · intro i
      dsimp only [ret_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hc_pos : 0 < (1 - z_sub x' v₀)⁻¹ := inv_pos.mpr (hz_lt1 x')
      by_cases hi : i = v₀
      · subst hi
        simp [e_v₀]
      · simp [e_v₀, Pi.single_eq_of_ne hi]
        exact mul_nonneg (le_of_lt hc_pos) (hz_s.1 i)
    · dsimp only [ret_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have he_sum : ∑ i : Fin M.n, z_sub x' v₀ * e_v₀ i = z_sub x' v₀ := by
        rw [← Finset.mul_sum]
        simp [e_v₀]
      rw [hz_s.2.1, he_sum]
      exact inv_mul_cancel₀ (ne_of_gt (hz_lt1 x'))
    · intro i hi_not
      dsimp only [ret_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hi : i = v₀
      · subst hi; simp [e_v₀]
      · have hi_not_s : i ∉ s := fun his => hi_not (Finset.mem_sdiff.mpr ⟨his, by simp [hi]⟩)
        rw [hz_s.2.2 i hi_not_s]
        simp [e_v₀, Pi.single_eq_of_ne hi]
  have hBwd : Link_set ⊆ ret '' D_star := by
    rintro w ⟨s, hs_raw, hv₀_s, hw_lk⟩
    obtain ⟨_, ⟨t, ht_mem, hs_sub_t⟩, hs_sig⟩ := (hT_raw s).mp hs_raw
    have hw_v₀ : w v₀ = 0 := hw_lk.2.2 v₀ (by simp)
    have hw_ne_e : w ≠ e_v₀ := by
      intro hEq
      have h1 : e_v₀ v₀ = 1 := by simp [e_v₀]
      rw [hEq] at hw_v₀
      linarith
    have hw_s : w ∈ zhSimplexCarrier M.n s := hSimpMono Finset.sdiff_subset hw_lk
    have hw_sig : w ∈ Sigma_set := hs_sig hw_s
    have hv₀_t : v₀ ∈ zhTetFinset t := hs_sub_t hv₀_s
    have hw_t : w ∈ zhSimplexCarrier M.n (zhTetFinset t) := hSimpMono hs_sub_t hw_s
    have hw_star : w ∈ M.closedStar v₀ := ⟨t, ht_mem, hv₀_t, hw_t⟩
    have hsw_ne0 : sliceMap w ≠ 0 := by
      intro h0
      exact hw_ne_e (hInj_slice hw_star he_star (h0.trans hMap_ev₀.symm))
    have hsw_norm_pos : 0 < ‖sliceMap w‖ := norm_pos_iff.mpr hsw_ne0
    have hsw_2 : (sliceMap w) 2 = 0 := (hSig_iff w hw_star).mpr hw_sig
    have hsw_01 : (sliceMap w) 0 ≠ 0 ∨ (sliceMap w) 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      apply hsw_ne0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
      · exact hsw_2
    let γ : ℝ := min (1 / 2) (δ / (2 * ‖sliceMap w‖))
    have hγ_pos : 0 < γ :=
      lt_min (by norm_num) (div_pos hδ_pos (by linarith))
    have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
    have hγ_le_div : γ ≤ δ / (2 * ‖sliceMap w‖) := min_le_right _ _
    have h1γ_nn : 0 ≤ 1 - γ := by linarith
    let z_γ : Fin M.n → ℝ := (1 - γ) • e_v₀ + γ • w
    have he_t : e_v₀ ∈ zhSimplexCarrier M.n (zhTetFinset t) := he_mem_simp hv₀_t
    have hzγ_t : z_γ ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [z_γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg h1γ_nn (he_t.1 i)) (mul_nonneg (le_of_lt hγ_pos) (hw_t.1 i))
      · dsimp only [z_γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he_t.2.1, hw_t.2.1]
        ring
      · intro i hi_not
        dsimp only [z_γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [he_t.2.2 i hi_not, hw_t.2.2 i hi_not]
        ring
    have hzγ_star : z_γ ∈ M.closedStar v₀ := ⟨t, ht_mem, hv₀_t, hzγ_t⟩
    let x_γ : R3 := sliceMap z_γ
    have hxγ_eq : x_γ = γ • sliceMap w := by
      dsimp only [x_γ, z_γ]
      rw [hSlice_lin, hMap_ev₀, smul_zero, zero_add]
    have hxγ_mem : x_γ ∈ D_star := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hxγ_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos)]
        have hmul : γ * ‖sliceMap w‖ ≤ δ / 2 := by
          have h1 := mul_le_mul_of_nonneg_right hγ_le_div (le_of_lt hsw_norm_pos)
          have hne : ‖sliceMap w‖ ≠ 0 := ne_of_gt hsw_norm_pos
          have h2 : (δ / (2 * ‖sliceMap w‖)) * ‖sliceMap w‖ = δ / 2 := by
            field_simp [hne]
          linarith
        linarith
      · rw [hxγ_eq]
        simp [PiLp.smul_apply, hsw_2]
      · rw [hxγ_eq]
        rcases hsw_01 with h0 | h1
        · left
          simpa [PiLp.smul_apply] using mul_ne_zero (ne_of_gt hγ_pos) h0
        · right
          simpa [PiLp.smul_apply] using mul_ne_zero (ne_of_gt hγ_pos) h1
    have hzsub_eq : z_sub ⟨x_γ, hxγ_mem⟩ = z_γ :=
      hInj_slice (hz_star ⟨x_γ, hxγ_mem⟩) hzγ_star (hz_map ⟨x_γ, hxγ_mem⟩)
    refine ⟨x_γ, hxγ_mem, ?_⟩
    have hret_xγ : ret x_γ = ret_sub ⟨x_γ, hxγ_mem⟩ := by simp [ret, hxγ_mem]
    rw [hret_xγ]
    dsimp only [ret_sub]
    rw [hzsub_eq]
    have hzγ_v₀ : z_γ v₀ = 1 - γ := by
      dsimp only [z_γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [e_v₀, hw_v₀]
    have h1_sub : 1 - z_γ v₀ = γ := by rw [hzγ_v₀]; ring
    have hvec_sub : z_γ - (z_γ v₀) • e_v₀ = γ • w := by
      rw [hzγ_v₀]
      dsimp only [z_γ]
      abel
    rw [h1_sub, hvec_sub]
    exact inv_smul_smul₀ (ne_of_gt hγ_pos) w
  have hImg_eq : ret '' D_star = Link_set := Set.Subset.antisymm hFwd hBwd
  rw [← hImg_eq]
  exact hPre_Dstar.image ret hContOn_ret


theorem ssbc_raw_tris_component_split_and_extract : ∀ (M : ZHCombMan3) (Sigma_set : Set (Fin M.n → ℝ))
      (T_raw : Finset (Finset (Fin M.n)))
      (orientTri : Finset (Fin M.n) → Fin M.n × Fin M.n × Fin M.n),
      (∀ s : Finset (Fin M.n),
        s ∈ T_raw ↔
          (s.card = 3 ∧ (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧
            zhSimplexCarrier M.n s ⊆ Sigma_set)) →
      Sigma_set = (⋃ s ∈ T_raw, zhSimplexCarrier M.n s) →
      (∀ e : Finset (Fin M.n), e.card = 2 → (∃ s ∈ T_raw, e ⊆ s) →
        (T_raw.filter (fun s => e ⊆ s)).card = 2) →
      (∀ s ∈ T_raw, pbtcTriFinset (orientTri s) = s) →
      (∀ s₁ ∈ T_raw, ∀ s₂ ∈ T_raw, s₁ ≠ s₂ → ∀ a b : Fin M.n,
        ¬ (pbtcTriHasDirEdge (orientTri s₁) a b = true ∧
           pbtcTriHasDirEdge (orientTri s₂) a b = true)) →
      (∀ v₀ : Fin M.n, (∃ s ∈ T_raw, v₀ ∈ s) →
        IsPreconnected {w : Fin M.n → ℝ |
          ∃ s ∈ T_raw, v₀ ∈ s ∧ w ∈ zhSimplexCarrier M.n (s \ {v₀})}) →
      ∃ (k : ℕ)
        (S_comp : Fin k → PBTCCombSurf2)
        (ι_comp : (i : Fin k) → Fin (S_comp i).n → Fin M.n),
        IsSSBCExtractedSurfFam M Sigma_set k S_comp ι_comp :=
by
  intro M Sigma_set T_raw orientTri hT_raw hCarr hDeg2 hOri_set hOri_noclash hLk
  classical

  
  have hSingleMem : ∀ (n₀ : ℕ) (B : Finset (Fin n₀)) (j : Fin n₀),
      j ∈ B → (Pi.single j (1 : ℝ) : Fin n₀ → ℝ) ∈ zhSimplexCarrier n₀ B := by
    intro n₀ B j hj
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases h : x = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · intro x hx
      have hne : x ≠ j := fun h => hx (h ▸ hj)
      simp [Pi.single_eq_of_ne hne]

  have hSimpPreconn : ∀ (n₀ : ℕ) (B : Finset (Fin n₀)),
      IsPreconnected (zhSimplexCarrier n₀ B) := by
    intro n₀ B
    have hConv : Convex ℝ (zhSimplexCarrier n₀ B) := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · intro x
        exact add_nonneg (mul_nonneg ha (hw₁.1 x)) (mul_nonneg hb (hw₂.1 x))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
        linarith
      · intro x hx
        simp [hw₁.2.2 x hx, hw₂.2.2 x hx]
    exact hConv.isPreconnected

  have hPushApply : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (u : Fin m₀ → ℝ) (x : Fin n₀),
      pbtcPushLinear ι u x = ∑ k : Fin m₀, u k * (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ) x := by
    intro m₀ n₀ ι u x
    change (∑ k : Fin m₀, u k • (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ)) x = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]

  have hPullPush : ∀ {m₀ n₀ : ℕ} {ι : Fin m₀ → Fin n₀}, Function.Injective ι →
      ∀ (u : Fin m₀ → ℝ) (j : Fin m₀), pbtcPushLinear ι u (ι j) = u j := by
    intro m₀ n₀ ι hInj u j
    rw [hPushApply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : ι j ≠ ι k := fun h => hkj (hInj h).symm
      simp [Pi.single_eq_of_ne hne]
    · intro hj_not
      exact False.elim (hj_not (Finset.mem_univ j))

  have hPushSum : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (u : Fin m₀ → ℝ),
      (∑ x : Fin n₀, pbtcPushLinear ι u x) = ∑ k : Fin m₀, u k := by
    intro m₀ n₀ ι u
    simp_rw [hPushApply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    simp

  have hPushSimpEq : ∀ {m₀ n₀ : ℕ} {ι : Fin m₀ → Fin n₀}, Function.Injective ι →
      ∀ A : Finset (Fin m₀),
        pbtcPushLinear ι '' zhSimplexCarrier m₀ A = zhSimplexCarrier n₀ (A.image ι) := by
    intro m₀ n₀ ι hInj A
    apply Set.Subset.antisymm
    · rintro _ ⟨u, ⟨hu0, hu1, huA⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x
        rw [hPushApply]
        refine Finset.sum_nonneg fun k _ => mul_nonneg (hu0 k) ?_
        by_cases h : x = ι k
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · rw [hPushSum, hu1]
      · intro x hx_not
        rw [hPushApply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ A
        · have hne : x ≠ ι k := fun h => hx_not (h ▸ Finset.mem_image_of_mem ι hk)
          simp [Pi.single_eq_of_ne hne]
        · simp [huA k hk]
    · intro w ⟨hw0, hw1, hwA⟩
      let u : Fin m₀ → ℝ := fun j => w (ι j)
      have hPushPull : pbtcPushLinear ι u = w := by
        ext x
        by_cases hex : ∃ j₀ : Fin m₀, ι j₀ = x
        · rcases hex with ⟨j₀, rfl⟩
          exact hPullPush hInj u j₀
        · have hL : pbtcPushLinear ι u x = 0 := by
            rw [hPushApply]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : x ≠ ι k := fun h => hex ⟨k, h.symm⟩
            simp [Pi.single_eq_of_ne hne]
          have hx_not : x ∉ A.image ι := by
            intro hx_in
            rcases Finset.mem_image.mp hx_in with ⟨j₀, _, hj₀_eq⟩
            exact hex ⟨j₀, hj₀_eq⟩
          rw [hL, hwA x hx_not]
      have hu_mem : u ∈ zhSimplexCarrier m₀ A := by
        refine ⟨fun j => hw0 (ι j), ?_, ?_⟩
        · rw [← hPushSum ι u, hPushPull, hw1]
        · intro j hj_not
          have h_img_not : ι j ∉ A.image ι := by
            intro h_in
            rcases Finset.mem_image.mp h_in with ⟨j', hj', heq⟩
            exact hj_not (hInj heq ▸ hj')
          exact hwA (ι j) h_img_not
      exact ⟨u, hu_mem, hPushPull⟩

  have hPullSimpEq : ∀ {m₀ n₀ : ℕ} {ι : Fin m₀ → Fin n₀}, Function.Injective ι →
      ∀ A : Finset (Fin m₀),
        (fun w : Fin n₀ → ℝ => fun j : Fin m₀ => w (ι j)) '' zhSimplexCarrier n₀ (A.image ι) =
          zhSimplexCarrier m₀ A := by
    intro m₀ n₀ ι hInj A
    rw [← hPushSimpEq hInj A, ← Set.image_comp]
    have hCompId : ((fun w : Fin n₀ → ℝ => fun j : Fin m₀ => w (ι j)) ∘ pbtcPushLinear ι) = id := by
      funext u
      ext j
      exact hPullPush hInj u j
    rw [hCompId, Set.image_id]

  
  let V_raw : Finset (Fin M.n) := T_raw.biUnion id
  let Adj : Fin M.n → Fin M.n → Prop := fun u v => ∃ s ∈ T_raw, u ∈ s ∧ v ∈ s
  have hAdj_symm : ∀ {u v : Fin M.n}, Adj u v → Adj v u :=
    fun ⟨s, hs, hu, hv⟩ => ⟨s, hs, hv, hu⟩
  let Rel : Fin M.n → Fin M.n → Prop := Relation.ReflTransGen Adj
  have hRel_symm : ∀ {u v : Fin M.n}, Rel u v → Rel v u := by
    intro u v h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h' _ ih => exact ih.tail (hAdj_symm h')
  let compOf : Fin M.n → Finset (Fin M.n) := fun v => V_raw.filter (fun u => Rel v u)
  let Comps : Finset (Finset (Fin M.n)) := V_raw.image compOf

  have hComp_nonempty : ∀ C ∈ Comps, C.Nonempty := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, .refl⟩⟩

  have hComp_sub : ∀ C ∈ Comps, C ⊆ V_raw := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
    exact Finset.filter_subset _ _

  have hComp_eq_of_inter : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ ⟨x, hx⟩
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    have hr₁ : Rel v₁ x := (Finset.mem_filter.mp hx₁).2
    have hr₂ : Rel v₂ x := (Finset.mem_filter.mp hx₂).2
    have h12 : Rel v₁ v₂ := hr₁.trans (hRel_symm hr₂)
    have h21 : Rel v₂ v₁ := hRel_symm h12
    ext y
    simp only [compOf, Finset.mem_filter]
    exact ⟨fun ⟨hy, h⟩ => ⟨hy, h21.trans h⟩, fun ⟨hy, h⟩ => ⟨hy, h12.trans h⟩⟩

  have hComp_disj : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne (hComp_eq_of_inter C₁ hC₁ C₂ hC₂ ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩)

  have hTri_closed : ∀ s ∈ T_raw, ∀ C ∈ Comps, (s ∩ C).Nonempty → s ⊆ C := by
    intro s hs C hC ⟨x, hx⟩
    rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
    rcases Finset.mem_inter.mp hx with ⟨hx_s, hx_C⟩
    have hx_rel : Rel v₀ x := (Finset.mem_filter.mp hx_C).2
    intro y hy_s
    have hy_V : y ∈ V_raw := Finset.mem_biUnion.mpr ⟨s, hs, hy_s⟩
    exact Finset.mem_filter.mpr ⟨hy_V, hx_rel.tail ⟨s, hs, hx_s, hy_s⟩⟩

  have hTri_ex_comp : ∀ s ∈ T_raw, ∃ C ∈ Comps, s ⊆ C := by
    intro s hs
    have hcard : s.card = 3 := ((hT_raw s).mp hs).1
    obtain ⟨x, hx_s⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hx_V : x ∈ V_raw := Finset.mem_biUnion.mpr ⟨s, hs, hx_s⟩
    have hC_mem : compOf x ∈ Comps := Finset.mem_image_of_mem _ hx_V
    have hx_C : x ∈ compOf x := Finset.mem_filter.mpr ⟨hx_V, .refl⟩
    exact ⟨compOf x, hC_mem, hTri_closed s hs (compOf x) hC_mem ⟨x, Finset.mem_inter.mpr ⟨hx_s, hx_C⟩⟩⟩

  
  let k : ℕ := Comps.card
  let e_comp : Fin k ≃ ↥Comps := Comps.equivFin.symm
  let C_of : Fin k → Finset (Fin M.n) := fun i => (e_comp i).1
  have hC_mem : ∀ i : Fin k, C_of i ∈ Comps := fun i => (e_comp i).2
  let n_of : Fin k → ℕ := fun i => (C_of i).card
  have hPos_n : ∀ i : Fin k, 0 < n_of i :=
    fun i => Finset.card_pos.mpr (hComp_nonempty (C_of i) (hC_mem i))
  let e_vert : (i : Fin k) → Fin (n_of i) ≃ ↥(C_of i) := fun i => (C_of i).equivFin.symm
  let ι_comp_raw : (i : Fin k) → Fin (n_of i) → Fin M.n := fun i j => (e_vert i j).1
  let inv_vert : (i : Fin k) → Fin M.n → Fin (n_of i) :=
    fun i u => if hu : u ∈ C_of i then (e_vert i).symm ⟨u, hu⟩ else ⟨0, hPos_n i⟩
  let T_of : Fin k → Finset (Finset (Fin M.n)) := fun i => T_raw.filter (fun s => s ⊆ C_of i)
  let L_of : Fin k → List (Finset (Fin M.n)) := fun i => (T_of i).toList
  let liftTri : (i : Fin k) → Finset (Fin M.n) → Fin (n_of i) × Fin (n_of i) × Fin (n_of i) :=
    fun i s =>
      let q := orientTri s
      (inv_vert i q.1, inv_vert i q.2.1, inv_vert i q.2.2)
  let S_comp : Fin k → PBTCCombSurf2 :=
    fun i => { n := n_of i, tris := (L_of i).map (liftTri i) }
  let ι_comp : (i : Fin k) → Fin (S_comp i).n → Fin M.n := ι_comp_raw

  have hInj_ι : ∀ i : Fin k, Function.Injective (ι_comp i) := by
    intro i j₁ j₂ h
    exact (e_vert i).injective (Subtype.ext h)

  have hMem_ι : ∀ (i : Fin k) (j : Fin (n_of i)), ι_comp i j ∈ C_of i :=
    fun i j => (e_vert i j).2

  have hInv_left : ∀ (i : Fin k) (j : Fin (n_of i)), inv_vert i (ι_comp i j) = j := by
    intro i j
    dsimp only [inv_vert]
    simp only [hMem_ι i j, ↓reduceDIte]
    exact (e_vert i).symm_apply_apply j

  have hInv_right : ∀ (i : Fin k) {u : Fin M.n}, u ∈ C_of i → ι_comp i (inv_vert i u) = u := by
    intro i u hu
    dsimp only [inv_vert]
    simp only [hu, ↓reduceDIte]
    exact congrArg Subtype.val ((e_vert i).apply_symm_apply ⟨u, hu⟩)

  have hLift_verts : ∀ (i : Fin k) {s : Finset (Fin M.n)}, s ∈ T_of i →
      ι_comp i (liftTri i s).1 = (orientTri s).1 ∧
      ι_comp i (liftTri i s).2.1 = (orientTri s).2.1 ∧
      ι_comp i (liftTri i s).2.2 = (orientTri s).2.2 := by
    intro i s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_raw, hs_sub⟩
    let q := orientTri s
    have hset : pbtcTriFinset q = s := hOri_set s hs_raw
    have h1 : q.1 ∈ C_of i := hs_sub (by rw [← hset]; simp [pbtcTriFinset])
    have h2 : q.2.1 ∈ C_of i := hs_sub (by rw [← hset]; simp [pbtcTriFinset])
    have h3 : q.2.2 ∈ C_of i := hs_sub (by rw [← hset]; simp [pbtcTriFinset])
    exact ⟨hInv_right i h1, hInv_right i h2, hInv_right i h3⟩

  have hLift_finset : ∀ (i : Fin k) {s : Finset (Fin M.n)}, s ∈ T_of i →
      (pbtcTriFinset (liftTri i s)).image (ι_comp i) = s := by
    intro i s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_raw, _⟩
    rcases hLift_verts i hs with ⟨hv1, hv2, hv3⟩
    calc (pbtcTriFinset (liftTri i s)).image (ι_comp i)
        = {ι_comp i (liftTri i s).1, ι_comp i (liftTri i s).2.1, ι_comp i (liftTri i s).2.2} := by
          simp [pbtcTriFinset]
      _ = pbtcTriFinset (orientTri s) := by
          rw [hv1, hv2, hv3]; rfl
      _ = s := hOri_set s hs_raw

  have hLift_sub_iff : ∀ (i : Fin k) {s : Finset (Fin M.n)}, s ∈ T_of i →
      ∀ A : Finset (Fin (n_of i)), A ⊆ pbtcTriFinset (liftTri i s) ↔ A.image (ι_comp i) ⊆ s := by
    intro i s hs A
    constructor
    · intro hA
      exact (Finset.image_subset_image hA).trans (le_of_eq (hLift_finset i hs))
    · intro hImg j hj
      have hmem : ι_comp i j ∈ (pbtcTriFinset (liftTri i s)).image (ι_comp i) := by
        rw [hLift_finset i hs]
        exact hImg (Finset.mem_image_of_mem _ hj)
      rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
      exact hInj_ι i heq ▸ hj'

  have hLift_dirEdge : ∀ (i : Fin k) {s : Finset (Fin M.n)}, s ∈ T_of i →
      ∀ a b : Fin (n_of i),
        pbtcTriHasDirEdge (liftTri i s) a b =
          pbtcTriHasDirEdge (orientTri s) (ι_comp i a) (ι_comp i b) := by
    intro i s hs a b
    rcases hLift_verts i hs with ⟨hv1, hv2, hv3⟩
    unfold pbtcTriHasDirEdge
    refine decide_eq_decide.mpr ?_
    rw [← hv1, ← hv2, ← hv3]
    simp only [(hInj_ι i).eq_iff]

  
  have hCompCarrEq : ∀ i : Fin k,
      pbtcPushLinear (ι_comp i) '' (S_comp i).carrier =
        ⋃ s ∈ T_of i, zhSimplexCarrier M.n s := by
    intro i
    apply Set.Subset.antisymm
    · rintro _ ⟨u, ⟨f, hf, hu⟩, rfl⟩
      rcases List.mem_map.mp hf with ⟨s, hs_L, rfl⟩
      have hs : s ∈ T_of i := Finset.mem_toList.mp hs_L
      refine Set.mem_biUnion hs ?_
      rw [← hLift_finset i hs, ← hPushSimpEq (hInj_ι i)]
      exact ⟨u, hu, rfl⟩
    · intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hw_s⟩
      have hf : liftTri i s ∈ (S_comp i).tris :=
        List.mem_map_of_mem (Finset.mem_toList.mpr hs)
      rw [← hLift_finset i hs, ← hPushSimpEq (hInj_ι i)] at hw_s
      rcases hw_s with ⟨u, hu, rfl⟩
      exact ⟨u, ⟨liftTri i s, hf, hu⟩, rfl⟩

  
  refine ⟨k, S_comp, ι_comp, ?_, ?_, ?_, ?_⟩

  
  · intro i
    refine ⟨?_, ?_, hInj_ι i, ?_⟩
    · 
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · 
        obtain ⟨u, hu_C⟩ := hComp_nonempty (C_of i) (hC_mem i)
        have hu_V : u ∈ V_raw := hComp_sub (C_of i) (hC_mem i) hu_C
        rcases Finset.mem_biUnion.mp hu_V with ⟨s₀, hs₀_raw, hu_s₀⟩
        have hs₀_sub : s₀ ⊆ C_of i :=
          hTri_closed s₀ hs₀_raw (C_of i) (hC_mem i) ⟨u, Finset.mem_inter.mpr ⟨hu_s₀, hu_C⟩⟩
        have hs₀_of : s₀ ∈ T_of i := Finset.mem_filter.mpr ⟨hs₀_raw, hs₀_sub⟩
        exact List.ne_nil_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hs₀_of))
      · 
        have hMapEq :
            (((S_comp i).tris.map pbtcTriFinset).map (fun A => A.image (ι_comp i))) = L_of i := by
          dsimp only [S_comp]
          rw [List.map_map, List.map_map]
          calc List.map ((fun A => Finset.image (ι_comp i) A) ∘ pbtcTriFinset ∘ liftTri i) (L_of i)
              = List.map id (L_of i) := by
                refine List.map_congr_left fun s hs_L => ?_
                exact hLift_finset i (Finset.mem_toList.mp hs_L)
            _ = L_of i := List.map_id _
        have hNodupImg :
            (((S_comp i).tris.map pbtcTriFinset).map (fun A => A.image (ι_comp i))).Nodup := by
          rw [hMapEq]
          exact Finset.nodup_toList _
        exact List.Nodup.of_map _ hNodupImg
      · 
        intro f hf
        rcases List.mem_map.mp hf with ⟨s, hs_L, rfl⟩
        have hs : s ∈ T_of i := Finset.mem_toList.mp hs_L
        have hs_raw : s ∈ T_raw := (Finset.mem_filter.mp hs).1
        calc (pbtcTriFinset (liftTri i s)).card
            = ((pbtcTriFinset (liftTri i s)).image (ι_comp i)).card :=
              (Finset.card_image_of_injective _ (hInj_ι i)).symm
          _ = s.card := by rw [hLift_finset i hs]
          _ = 3 := ((hT_raw s).mp hs_raw).1
      · 
        intro v
        have hu_C : ι_comp i v ∈ C_of i := hMem_ι i v
        have hu_V : ι_comp i v ∈ V_raw := hComp_sub (C_of i) (hC_mem i) hu_C
        rcases Finset.mem_biUnion.mp hu_V with ⟨s, hs_raw, hv_s⟩
        have hs_sub : s ⊆ C_of i :=
          hTri_closed s hs_raw (C_of i) (hC_mem i) ⟨ι_comp i v, Finset.mem_inter.mpr ⟨hv_s, hu_C⟩⟩
        have hs_of : s ∈ T_of i := Finset.mem_filter.mpr ⟨hs_raw, hs_sub⟩
        refine ⟨liftTri i s, List.mem_map_of_mem (Finset.mem_toList.mpr hs_of), ?_⟩
        have hmem_img : ι_comp i v ∈ (pbtcTriFinset (liftTri i s)).image (ι_comp i) := by
          rw [hLift_finset i hs_of]
          exact hv_s
        rcases Finset.mem_image.mp hmem_img with ⟨v', hv', heq⟩
        exact hInj_ι i heq ▸ hv'
      · 
        intro e he
        rcases Finset.mem_filter.mp he with ⟨he_pow, he_pos⟩
        have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
        rcases List.length_pos_iff_exists_mem.mp he_pos with ⟨f₀, hf₀_filt⟩
        rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hf₀_sub_b⟩
        have hf₀_sub : e ⊆ pbtcTriFinset f₀ := of_decide_eq_true hf₀_sub_b
        rcases List.mem_map.mp hf₀_mem with ⟨s₀, hs₀_L, rfl⟩
        have hs₀_of : s₀ ∈ T_of i := Finset.mem_toList.mp hs₀_L
        have hs₀_raw : s₀ ∈ T_raw := (Finset.mem_filter.mp hs₀_of).1
        let e_M : Finset (Fin M.n) := e.image (ι_comp i)
        have heM_card : e_M.card = 2 := by
          rw [Finset.card_image_of_injective _ (hInj_ι i), he_card]
        have heM_sub : e_M ⊆ s₀ := (hLift_sub_iff i hs₀_of e).mp hf₀_sub
        obtain ⟨j₀, hj₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have hu₀_eM : ι_comp i j₀ ∈ e_M := Finset.mem_image_of_mem _ hj₀_e
        have hu₀_C : ι_comp i j₀ ∈ C_of i := hMem_ι i j₀
        have hLenEq :
            ((S_comp i).tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length =
              ((L_of i).filter (fun s => decide (e_M ⊆ s))).length := by
          dsimp only [S_comp]
          rw [List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun s hs_L => ?_
          exact decide_eq_decide.mpr (hLift_sub_iff i (Finset.mem_toList.mp hs_L) e)
        have hNodupFilt : ((L_of i).filter (fun s => decide (e_M ⊆ s))).Nodup :=
          List.Nodup.filter _ (Finset.nodup_toList _)
        have hFinEq :
            ((L_of i).filter (fun s => decide (e_M ⊆ s))).toFinset =
              T_raw.filter (fun s => e_M ⊆ s) := by
          ext s
          simp only [List.mem_toFinset, List.mem_filter, L_of, Finset.mem_toList, T_of,
            Finset.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hs_raw, _⟩, hsub⟩
            exact ⟨hs_raw, hsub⟩
          · rintro ⟨hs_raw, hsub⟩
            have hs_C : s ⊆ C_of i :=
              hTri_closed s hs_raw (C_of i) (hC_mem i)
                ⟨ι_comp i j₀, Finset.mem_inter.mpr ⟨hsub hu₀_eM, hu₀_C⟩⟩
            exact ⟨⟨hs_raw, hs_C⟩, hsub⟩
        rw [hLenEq, ← List.toFinset_card_of_nodup hNodupFilt, hFinEq]
        exact hDeg2 e_M heM_card ⟨s₀, hs₀_raw, heM_sub⟩
      · 
        intro f₁ hf₁ f₂ hf₂ hf_ne a b
        rcases List.mem_map.mp hf₁ with ⟨s₁, hs₁_L, rfl⟩
        rcases List.mem_map.mp hf₂ with ⟨s₂, hs₂_L, rfl⟩
        have hs₁_of : s₁ ∈ T_of i := Finset.mem_toList.mp hs₁_L
        have hs₂_of : s₂ ∈ T_of i := Finset.mem_toList.mp hs₂_L
        have hs_ne : s₁ ≠ s₂ := fun h => hf_ne (congrArg (liftTri i) h)
        rw [hLift_dirEdge i hs₁_of a b, hLift_dirEdge i hs₂_of a b]
        exact hOri_noclash s₁ (Finset.mem_filter.mp hs₁_of).1
          s₂ (Finset.mem_filter.mp hs₂_of).1 hs_ne (ι_comp i a) (ι_comp i b)
      · 
        intro v
        let v₀ : Fin M.n := ι_comp i v
        have hv₀_C : v₀ ∈ C_of i := hMem_ι i v
        have hv₀_V : v₀ ∈ V_raw := hComp_sub (C_of i) (hC_mem i) hv₀_C
        have hv₀_ex : ∃ s ∈ T_raw, v₀ ∈ s := by
          rcases Finset.mem_biUnion.mp hv₀_V with ⟨s, hs, hv₀_s⟩
          exact ⟨s, hs, hv₀_s⟩
        let pull_i : (Fin M.n → ℝ) → (Fin (n_of i) → ℝ) := fun w j => w (ι_comp i j)
        have hCont_pull : Continuous pull_i :=
          continuous_pi fun j => continuous_apply (ι_comp i j)
        let Lk_raw : Set (Fin M.n → ℝ) :=
          {w : Fin M.n → ℝ | ∃ s ∈ T_raw, v₀ ∈ s ∧ w ∈ zhSimplexCarrier M.n (s \ {v₀})}
        have hLkEq :
            {u : Fin (S_comp i).n → ℝ |
              ∃ f ∈ (S_comp i).tris, v ∈ pbtcTriFinset f ∧
                u ∈ zhSimplexCarrier (S_comp i).n (pbtcTriFinset f \ {v})} =
              pull_i '' Lk_raw := by
          ext u
          constructor
          · rintro ⟨f, hf, hv_f, hu_lk⟩
            rcases List.mem_map.mp hf with ⟨s, hs_L, rfl⟩
            have hs_of : s ∈ T_of i := Finset.mem_toList.mp hs_L
            have hs_raw : s ∈ T_raw := (Finset.mem_filter.mp hs_of).1
            have hv₀_s : v₀ ∈ s := by
              rw [← hLift_finset i hs_of]
              exact Finset.mem_image_of_mem _ hv_f
            have hSdiffImg :
                (pbtcTriFinset (liftTri i s) \ {v}).image (ι_comp i) = s \ {v₀} := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
                Finset.image_erase (hInj_ι i), hLift_finset i hs_of]
            have hu_img : u ∈ pull_i '' zhSimplexCarrier M.n (s \ {v₀}) := by
              rw [← hSdiffImg, hPullSimpEq (hInj_ι i)]
              exact hu_lk
            rcases hu_img with ⟨w, hw, rfl⟩
            exact ⟨w, ⟨s, hs_raw, hv₀_s, hw⟩, rfl⟩
          · rintro ⟨w, ⟨s, hs_raw, hv₀_s, hw⟩, rfl⟩
            have hs_sub : s ⊆ C_of i :=
              hTri_closed s hs_raw (C_of i) (hC_mem i) ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_s, hv₀_C⟩⟩
            have hs_of : s ∈ T_of i := Finset.mem_filter.mpr ⟨hs_raw, hs_sub⟩
            have hv_f : v ∈ pbtcTriFinset (liftTri i s) := by
              have hmem_img : ι_comp i v ∈ (pbtcTriFinset (liftTri i s)).image (ι_comp i) := by
                rw [hLift_finset i hs_of]
                exact hv₀_s
              rcases Finset.mem_image.mp hmem_img with ⟨v', hv', heq⟩
              exact hInj_ι i heq ▸ hv'
            have hSdiffImg :
                (pbtcTriFinset (liftTri i s) \ {v}).image (ι_comp i) = s \ {v₀} := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
                Finset.image_erase (hInj_ι i), hLift_finset i hs_of]
            refine ⟨liftTri i s, List.mem_map_of_mem (Finset.mem_toList.mpr hs_of), hv_f, ?_⟩
            change pull_i w ∈ zhSimplexCarrier (n_of i) (pbtcTriFinset (liftTri i s) \ {v})
            rw [← hPullSimpEq (hInj_ι i), hSdiffImg]
            exact ⟨w, hw, rfl⟩
        rw [hLkEq]
        exact (hLk v₀ hv₀_ex).image pull_i hCont_pull.continuousOn

    · 
      let Star_i : Fin (n_of i) → Set (Fin (n_of i) → ℝ) := fun j =>
        {u : Fin (n_of i) → ℝ |
          ∃ f ∈ (S_comp i).tris, j ∈ pbtcTriFinset f ∧
            u ∈ zhSimplexCarrier (n_of i) (pbtcTriFinset f)}
      have hStar_pre : ∀ j : Fin (n_of i), IsPreconnected (Star_i j) := by
        intro j
        have hEqSUnion :
            Star_i j =
              ⋃₀ {X : Set (Fin (n_of i) → ℝ) |
                ∃ f ∈ (S_comp i).tris, j ∈ pbtcTriFinset f ∧
                  X = zhSimplexCarrier (n_of i) (pbtcTriFinset f)} := by
          ext u
          simp only [Star_i, Set.mem_ofPred_eq, Set.mem_sUnion]
          constructor
          · rintro ⟨f, hf, hj, hu⟩
            exact ⟨_, ⟨f, hf, hj, rfl⟩, hu⟩
          · rintro ⟨_, ⟨f, hf, hj, rfl⟩, hu⟩
            exact ⟨f, hf, hj, hu⟩
        rw [hEqSUnion]
        refine isPreconnected_sUnion (Pi.single j (1 : ℝ) : Fin (n_of i) → ℝ) _ ?_ ?_
        · rintro _ ⟨f, _, hj, rfl⟩
          exact hSingleMem (n_of i) (pbtcTriFinset f) j hj
        · rintro _ ⟨f, _, _, rfl⟩
          exact hSimpPreconn (n_of i) (pbtcTriFinset f)
      have hStar_union : (⋃ j : Fin (n_of i), Star_i j) = (S_comp i).carrier := by
        ext u
        simp only [Set.mem_iUnion, Star_i, PBTCCombSurf2.carrier, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, f, hf, _, hu⟩
          exact ⟨f, hf, hu⟩
        · rintro ⟨f, hf, hu⟩
          exact ⟨f.1, f, hf, by simp [pbtcTriFinset], hu⟩
      have hWalkLift : ∀ {x y : Fin M.n}, Rel x y → x ∈ C_of i →
          Relation.ReflTransGen (fun a b => (Star_i a ∩ Star_i b).Nonempty)
            (inv_vert i x) (inv_vert i y) := by
        intro x y hRel
        induction hRel using Relation.ReflTransGen.head_induction_on with
        | refl => intro _; exact .refl
        | @head x z hAdj _ ih =>
          intro hx_C
          rcases hAdj with ⟨s, hs_raw, hx_s, hz_s⟩
          have hs_sub : s ⊆ C_of i :=
            hTri_closed s hs_raw (C_of i) (hC_mem i) ⟨x, Finset.mem_inter.mpr ⟨hx_s, hx_C⟩⟩
          have hz_C : z ∈ C_of i := hs_sub hz_s
          have hs_of : s ∈ T_of i := Finset.mem_filter.mpr ⟨hs_raw, hs_sub⟩
          let f := liftTri i s
          have hf_mem : f ∈ (S_comp i).tris := List.mem_map_of_mem (Finset.mem_toList.mpr hs_of)
          have hix_f : inv_vert i x ∈ pbtcTriFinset f := by
            have hmem_img : ι_comp i (inv_vert i x) ∈ (pbtcTriFinset f).image (ι_comp i) := by
              rw [hInv_right i hx_C, hLift_finset i hs_of]
              exact hx_s
            rcases Finset.mem_image.mp hmem_img with ⟨j', hj', heq⟩
            exact hInj_ι i heq ▸ hj'
          have hiz_f : inv_vert i z ∈ pbtcTriFinset f := by
            have hmem_img : ι_comp i (inv_vert i z) ∈ (pbtcTriFinset f).image (ι_comp i) := by
              rw [hInv_right i hz_C, hLift_finset i hs_of]
              exact hz_s
            rcases Finset.mem_image.mp hmem_img with ⟨j', hj', heq⟩
            exact hInj_ι i heq ▸ hj'
          have hw_f : (Pi.single f.1 (1 : ℝ) : Fin (n_of i) → ℝ) ∈
              zhSimplexCarrier (n_of i) (pbtcTriFinset f) :=
            hSingleMem (n_of i) (pbtcTriFinset f) f.1 (by simp [pbtcTriFinset])
          have hStep : (Star_i (inv_vert i x) ∩ Star_i (inv_vert i z)).Nonempty :=
            ⟨Pi.single f.1 (1 : ℝ), ⟨f, hf_mem, hix_f, hw_f⟩, ⟨f, hf_mem, hiz_f, hw_f⟩⟩
          exact (Relation.ReflTransGen.single hStep).trans (ih hz_C)
      rw [← hStar_union]
      refine IsPreconnected.iUnion_of_reflTransGen hStar_pre ?_
      intro j₁ j₂
      rcases Finset.mem_image.mp (hC_mem i) with ⟨v₀, _, hv₀_eq⟩
      have hj₁_comp : ι_comp i j₁ ∈ compOf v₀ := hv₀_eq ▸ hMem_ι i j₁
      have hj₂_comp : ι_comp i j₂ ∈ compOf v₀ := hv₀_eq ▸ hMem_ι i j₂
      have hRel12 : Rel (ι_comp i j₁) (ι_comp i j₂) :=
        (hRel_symm (Finset.mem_filter.mp hj₁_comp).2).trans (Finset.mem_filter.mp hj₂_comp).2
      have hChain := hWalkLift hRel12 (hMem_ι i j₁)
      rwa [hInv_left i j₁, hInv_left i j₂] at hChain

    · 
      intro f hf
      rcases List.mem_map.mp hf with ⟨s, hs_L, rfl⟩
      have hs_of : s ∈ T_of i := Finset.mem_toList.mp hs_L
      have hs_raw : s ∈ T_raw := (Finset.mem_filter.mp hs_of).1
      rw [hLift_finset i hs_of]
      exact ((hT_raw s).mp hs_raw).2.1

  
  · intro i₁ i₂ hne
    have hC_ne : C_of i₁ ≠ C_of i₂ := fun h => hne (e_comp.injective (Subtype.ext h))
    have hDisjC : Disjoint (C_of i₁) (C_of i₂) :=
      hComp_disj (C_of i₁) (hC_mem i₁) (C_of i₂) (hC_mem i₂) hC_ne
    rw [hCompCarrEq i₁, hCompCarrEq i₂, Set.disjoint_left]
    intro w hw₁ hw₂
    rcases Set.mem_iUnion₂.mp hw₁ with ⟨s₁, hs₁_of, hw_s₁⟩
    rcases Set.mem_iUnion₂.mp hw₂ with ⟨s₂, hs₂_of, hw_s₂⟩
    have hs₁_sub : s₁ ⊆ C_of i₁ := (Finset.mem_filter.mp hs₁_of).2
    have hs₂_sub : s₂ ⊆ C_of i₂ := (Finset.mem_filter.mp hs₂_of).2
    have hw_zero : ∀ x : Fin M.n, w x = 0 := by
      intro x
      by_cases hx₁ : x ∈ C_of i₁
      · have hx₂_not : x ∉ C_of i₂ := Finset.disjoint_left.mp hDisjC hx₁
        have hx_s₂ : x ∉ s₂ := fun h => hx₂_not (hs₂_sub h)
        exact hw_s₂.2.2 x hx_s₂
      · have hx_s₁ : x ∉ s₁ := fun h => hx₁ (hs₁_sub h)
        exact hw_s₁.2.2 x hx_s₁
    have hsum0 : ∑ x : Fin M.n, w x = 0 := Finset.sum_eq_zero fun x _ => hw_zero x
    linarith [hw_s₁.2.1]

  
  · rw [hCarr]
    apply Set.Subset.antisymm
    · intro w hw
      rcases Set.mem_iUnion.mp hw with ⟨i, hw_i⟩
      rw [hCompCarrEq i] at hw_i
      rcases Set.mem_iUnion₂.mp hw_i with ⟨s, hs_of, hw_s⟩
      exact Set.mem_biUnion (Finset.mem_filter.mp hs_of).1 hw_s
    · intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs_raw, hw_s⟩
      obtain ⟨C, hC_mem', hs_C⟩ := hTri_ex_comp s hs_raw
      let i : Fin k := e_comp.symm ⟨C, hC_mem'⟩
      have hCi : C_of i = C := congrArg Subtype.val (e_comp.apply_symm_apply ⟨C, hC_mem'⟩)
      have hs_of : s ∈ T_of i := Finset.mem_filter.mpr ⟨hs_raw, hCi.symm ▸ hs_C⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [hCompCarrEq i]
      exact Set.mem_biUnion hs_of hw_s

  
  · intro s
    have hMapTris : ∀ i : Fin k,
        (S_comp i).tris.map (fun f => (pbtcTriFinset f).image (ι_comp i)) = L_of i := by
      intro i
      dsimp only [S_comp]
      rw [List.map_map]
      calc List.map ((fun f => (pbtcTriFinset f).image (ι_comp i)) ∘ liftTri i) (L_of i)
          = List.map id (L_of i) := by
            refine List.map_congr_left fun s' hs'_L => ?_
            exact hLift_finset i (Finset.mem_toList.mp hs'_L)
        _ = L_of i := List.map_id _
    rw [← hT_raw s]
    simp only [List.mem_flatMap, List.mem_finRange, true_and, hMapTris, L_of, Finset.mem_toList,
      T_of, Finset.mem_filter]
    constructor
    · rintro ⟨_, hs_raw, _⟩
      exact hs_raw
    · intro hs_raw
      obtain ⟨C, hC_mem', hs_C⟩ := hTri_ex_comp s hs_raw
      let i : Fin k := e_comp.symm ⟨C, hC_mem'⟩
      have hCi : C_of i = C := congrArg Subtype.val (e_comp.apply_symm_apply ⟨C, hC_mem'⟩)
      exact ⟨i, hs_raw, hCi.symm ▸ hs_C⟩


theorem ssbc_local_slice_comb_surf2_extraction : ∀ (M : ZHCombMan3) (Sigma_set P_set : Set (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      IsSSBCLocalTwoSidedSlice M Sigma_set P_set →
      ∃ (k : ℕ)
        (S_comp : Fin k → PBTCCombSurf2)
        (ι_comp : (i : Fin k) → Fin (S_comp i).n → Fin M.n),
        IsSSBCExtractedSurfFam M Sigma_set k S_comp ι_comp :=
by
  intro M Sigma_set P_set hMan hSlice
  classical
  let T_raw : Finset (Finset (Fin M.n)) :=
    ((Finset.univ : Finset (Fin M.n)).powersetCard 3).filter
      (fun s => (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧ zhSimplexCarrier M.n s ⊆ Sigma_set)
  have hT_raw : ∀ s : Finset (Fin M.n),
      s ∈ T_raw ↔
        (s.card = 3 ∧ (∃ t ∈ M.tets, s ⊆ zhTetFinset t) ∧
          zhSimplexCarrier M.n s ⊆ Sigma_set) := by
    intro s
    simp only [T_raw, Finset.mem_filter, Finset.mem_powersetCard_univ]
  obtain ⟨hCarr, hTets⟩ :=
    ssbc_slice_carrier_density_and_two_sided_tets M Sigma_set P_set T_raw hMan hSlice hT_raw
  obtain ⟨hDeg2, orientTri, hOri_set, hOri_noclash⟩ :=
    ssbc_slice_edge_deg_two_and_coherent_orient M Sigma_set P_set T_raw hMan hSlice hT_raw
      hCarr (fun s hs => (hTets s hs).1)
  have hLk :=
    ssbc_slice_punctured_disk_vertex_link_preconn M Sigma_set P_set T_raw hSlice hT_raw hCarr
  exact ssbc_raw_tris_component_split_and_extract M Sigma_set T_raw orientTri
    hT_raw hCarr hDeg2 hOri_set hOri_noclash hLk


theorem ssbc_collar_slice_stars_and_bicollar_lift : ∀ (N N' : ZHCombMan3)
      (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N E_hat : R3 → (Fin N.n → ℝ))
      (X_0 S_all U_pos_new U_neg_new : Set (Fin N.n → ℝ))
      (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
      (π_surf : (Fin N.n → ℝ) → (Fin N.n → ℝ))
      (τ_B : (Fin N.n → ℝ) → ℝ)
      (Λ : List (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      ((U_pos = U_out ∧ U_neg = U_in) ∨ (U_pos = U_in ∧ U_neg = U_out)) →
      IsSSBCRescaledSurgeredCollarSys N B_in B_out m S_fam ι_fam bic_fam U_pos U_neg
        u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ →
      IsSSBCLambdaRefinement N Λ N' π' →
      IsSSBCLocalTwoSidedSlice N' (π' ⁻¹' S_all ∩ N'.carrier)
        (π' ⁻¹' (B_all '' (S_all ×ˢ Set.Icc (0 : ℝ) 1)) ∩ N'.carrier) ∧
      IsSSBCLocalTwoSidedSlice N'
        (π' ⁻¹' (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ N'.carrier)
        (π' ⁻¹' (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (0 : ℝ) 1)) ∩ N'.carrier) ∧
      (∀ (m' : ℕ)
        (S_fam' : Fin m' → PBTCCombSurf2)
        (ι_fam' : (j : Fin m') → Fin (S_fam' j).n → Fin N'.n),
        IsSSBCExtractedSurfFam N' (π' ⁻¹' S_all ∩ N'.carrier) m' S_fam' ι_fam' →
        ∃ (bic_fam' : (j : Fin m') → (Fin (S_fam' j).n → ℝ) × ℝ → (Fin N'.n → ℝ))
          (U_in' U_out' : Set (Fin N'.n → ℝ)),
          IsPECSSepBicollaredSurf N' (π' ⁻¹' B_in ∩ N'.carrier) (π' ⁻¹' B_out ∩ N'.carrier)
            m' S_fam' ι_fam' bic_fam' U_in' U_out' ∧
          (∀ j : Fin m', ∀ q ∈ (S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
            pecsLinEval u_N (π' (bic_fam' j q)) ∈ Set.Ioo c_in c_out)) :=
by
  classical
  intro N N' π' B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
    u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ
    _hStarN hSep hU_pair hColSys hRef

  have hAffDecomp : ∀ {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
      (A : E →ᵃ[ℝ] F) (x : E), A x = A.linear x + A 0 := by
    intro E F _ _ _ _ A x
    have hx : x = x +ᵥ (0 : E) := by simp
    conv_lhs => rw [hx]
    rw [AffineMap.map_vadd]
    simp

  have hCompSimp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hClosed : IsClosed (zhSimplexCarrier n s) := by
      have h1 : IsClosed {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} := by
        have hEq : {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} = ⋂ i : Fin n, {w | 0 ≤ w i} := by
          ext w; simp
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} := by
        have hEq : {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} =
            ⋂ i : Fin n, {w | i ∉ s → w i = 0} := by
          ext w; simp
        rw [hEq]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ s
        · have hU : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hU]; exact isClosed_univ
        · have hZ : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZ]; exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

  have hConvSimp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1, mul_one, mul_one, hab]
    · intro i hi
      simp [hx.2.2 i hi, hy.2.2 i hi]

  have hCompMan : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ => hCompSimp K.n (zhTetFinset t)

  have hCompStar : ∀ (K : ZHCombMan3) (v : Fin K.n), IsCompact (K.closedStar v) := by
    intro K v
    have hEq : K.closedStar v =
        ⋃ t ∈ K.tets.toFinset.filter (fun t => v ∈ zhTetFinset t),
          zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.closedStar, and_assoc]
    rw [hEq]
    exact (K.tets.toFinset.filter _).finite_toSet.isCompact_biUnion
      fun t _ => hCompSimp K.n (zhTetFinset t)

  have hCompSurf : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
    intro S
    have hEq : S.carrier = ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
      ext w; simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact S.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hCompSimp S.n (pbtcTriFinset f)

  
  have h_s1 : ∀ (M_coarse M_fine : ZHCombMan3)
      (π_f : (Fin M_fine.n → ℝ) →ₗ[ℝ] (Fin M_coarse.n → ℝ))
      (π_f_inv : (Fin M_coarse.n → ℝ) → (Fin M_fine.n → ℝ))
      (X : Set R3) (ψ_c : R3 → (Fin M_coarse.n → ℝ)),
      (∀ t' ∈ M_fine.tets, (zhTetFinset t').card = 4) →
      Set.InjOn π_f M_fine.carrier →
      π_f '' M_fine.carrier = M_coarse.carrier →
      ContinuousOn π_f_inv M_coarse.carrier →
      (∀ w ∈ M_fine.carrier, π_f_inv (π_f w) = w) →
      Set.MapsTo ψ_c X M_coarse.carrier →
      IsZHChartPAOn X ψ_c →
      IsZHChartPAOn X (π_f_inv ∘ ψ_c) := by
    intro N N' π' π'_inv X ψ_N hCard4 hInj_π' hCarr_π' hCont_inv hLeftInv hMaps_ψ hPA_ψ
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]

    have hSplitSingle : ∀ (p : R3 × ℝ) (H : PolyCell3),
        (interior (polyCellSet H)).Nonempty →
        let sub := ocSplitPolyCellByPlane p H
        (∀ K ∈ sub, (interior (polyCellSet K)).Nonempty) ∧
        List.Pairwise (fun K₁ K₂ => Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂))) sub ∧
        polyCellSet H = {x : R3 | ∃ K ∈ sub, x ∈ polyCellSet K} ∧
        (∀ K ∈ sub, polyCellSet K ⊆ polyCellSet H) ∧
        (∀ K ∈ sub, (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
      intro p H hIntH
      dsimp only
      by_cases hp0 : p.1 = 0
      · have hd : @decide (p.1 = 0) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hp0
        have hsub : ocSplitPolyCellByPlane p H = [H] := by
          unfold ocSplitPolyCellByPlane; rw [hd]; rfl
        rw [hsub]
        refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hIntH
        · ext x; simp
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact Set.Subset.rfl
        · intro K hK; rcases List.mem_singleton.mp hK with rfl
          rcases le_total (0 : ℝ) p.2 with hle | hge
          · left; intro x _; simp [hp0, hle]
          · right; intro x _; simp [hp0, hge]
      · have hd : @decide (p.1 = 0) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hp0
        let H_pos : PolyCell3 := H ++ [p]
        let H_neg : PolyCell3 := H ++ [(-p.1, -p.2)]
        let pred : PolyCell3 → Bool := fun H' =>
          @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)
        have hsub : ocSplitPolyCellByPlane p H = ([H_pos, H_neg]).filter pred := by
          unfold ocSplitPolyCellByPlane; rw [hd]; rfl
        rw [hsub]
        have hSub_pos : polyCellSet H_pos ⊆ polyCellSet H :=
          fun x hx q hq => hx q (List.mem_append_left _ hq)
        have hSub_neg : polyCellSet H_neg ⊆ polyCellSet H :=
          fun x hx q hq => hx q (List.mem_append_left _ hq)
        have hDisj_pn : Disjoint (interior (polyCellSet H_pos)) (interior (polyCellSet H_neg)) := by
          rw [Set.disjoint_left]
          intro x hx_pos hx_neg
          obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_pos
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let c : ℝ := r / (2 * ‖p.1‖)
          have hc_pos : 0 < c := div_pos hr_pos (by linarith)
          let z : R3 := x + c • p.1
          have hz_ball : z ∈ Metric.ball x r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hc_pos)]
            have : c * ‖p.1‖ = r / 2 := by dsimp [c]; field_simp
            linarith
          have hz_le : inner ℝ p.1 z ≤ p.2 :=
            interior_subset (hBall hz_ball) p (List.mem_append_right _ (List.mem_singleton_self p))
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz_le
          have hsq_pos : 0 < c * ‖p.1‖ ^ 2 := mul_pos hc_pos (sq_pos_of_pos hnorm_pos)
          have hx_lt : inner ℝ p.1 x < p.2 := by linarith
          have hx_ge_raw : inner ℝ (-p.1) x ≤ -p.2 :=
            (interior_subset hx_neg) (-p.1, -p.2)
              (List.mem_append_right _ (List.mem_singleton_self _))
          rw [inner_neg_left] at hx_ge_raw
          linarith
        have hEmptyHalf : ∀ q : R3 × ℝ, ¬ (interior (polyCellSet (H ++ [q]))).Nonempty →
            polyCellSet H ⊆ polyCellSet (H ++ [(-q.1, -q.2)]) := by
          intro q hNotNe x hx r hr
          rcases List.mem_append.mp hr with hrH | hrQ
          · exact hx r hrH
          · rcases List.mem_singleton.mp hrQ with rfl
            change inner ℝ (-q.1) x ≤ -q.2
            rw [inner_neg_left]
            by_contra hlt_neg
            have hlt : inner ℝ q.1 x < q.2 := by linarith
            obtain ⟨x₀, hx₀⟩ := hIntH
            let δ : ℝ := q.2 - inner ℝ q.1 x
            have hδ : 0 < δ := by dsimp [δ]; linarith
            let M : ℝ := |inner ℝ q.1 x₀ - inner ℝ q.1 x| + 1
            have hM : 0 < M := by dsimp [M]; positivity
            let θ : ℝ := min (1 / 2) (δ / (2 * M))
            have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ (by linarith))
            have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
            have hθ_le_div : θ ≤ δ / (2 * M) := min_le_right _ _
            let y : R3 := θ • x₀ + (1 - θ) • x
            have hy_int : y ∈ interior (polyCellSet H) :=
              (hConvCell H).combo_interior_self_mem_interior hx₀ hx hθ_pos (by linarith) (by ring)
            have hy_lt : inner ℝ q.1 y < q.2 := by
              dsimp [y]
              rw [inner_add_right, inner_smul_right, inner_smul_right]
              have hdiff_le : inner ℝ q.1 x₀ - inner ℝ q.1 x ≤ M := by
                dsimp [M]; linarith [le_abs_self (inner ℝ q.1 x₀ - inner ℝ q.1 x)]
              have hmul_le : θ * (inner ℝ q.1 x₀ - inner ℝ q.1 x) ≤ δ / 2 := by
                calc θ * (inner ℝ q.1 x₀ - inner ℝ q.1 x)
                    ≤ θ * M := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hθ_pos)
                  _ ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right hθ_le_div (le_of_lt hM)
                  _ = δ / 2 := by field_simp
              dsimp [δ] at hmul_le
              linarith
            let U : Set R3 := interior (polyCellSet H) ∩ {z : R3 | inner ℝ q.1 z < q.2}
            have hU_open : IsOpen U :=
              isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
            have hU_sub : U ⊆ polyCellSet (H ++ [q]) := by
              intro z hz s hs
              rcases List.mem_append.mp hs with hsH | hsQ
              · exact interior_subset hz.1 s hsH
              · rcases List.mem_singleton.mp hsQ with rfl
                exact le_of_lt hz.2
            exact hNotNe ⟨y, interior_maximal hU_sub hU_open ⟨hy_int, hy_lt⟩⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro K hK
          rcases List.mem_filter.mp hK with ⟨_, hpred⟩
          exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hpred
        · apply List.Pairwise.filter
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_singleton _ _⟩
          intro K hK
          rcases List.mem_singleton.mp hK with rfl
          exact hDisj_pn
        · ext x
          simp only [Set.mem_ofPred_eq, List.mem_filter]
          constructor
          · intro hx
            by_cases hne_pos : (interior (polyCellSet H_pos)).Nonempty
            · by_cases hne_neg : (interior (polyCellSet H_neg)).Nonempty
              · rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
                · refine ⟨H_pos, ⟨by simp, (@decide_eq_true_iff _ _).mpr hne_pos⟩, ?_⟩
                  intro q hq
                  rcases List.mem_append.mp hq with hqH | hqP
                  · exact hx q hqH
                  · rcases List.mem_singleton.mp hqP with rfl; exact hle
                · refine ⟨H_neg, ⟨by simp, (@decide_eq_true_iff _ _).mpr hne_neg⟩, ?_⟩
                  intro q hq
                  rcases List.mem_append.mp hq with hqH | hqP
                  · exact hx q hqH
                  · rcases List.mem_singleton.mp hqP with rfl
                    change inner ℝ (-p.1) x ≤ -p.2; rw [inner_neg_left]; linarith
              · have hSub := hEmptyHalf (-p.1, -p.2) hne_neg
                have hSub' : polyCellSet H ⊆ polyCellSet H_pos := by
                  intro z hz q hq
                  exact hSub hz q (by simpa [H_pos] using hq)
                exact ⟨H_pos, ⟨by simp, (@decide_eq_true_iff _ _).mpr hne_pos⟩, hSub' hx⟩
            · have hSub' : polyCellSet H ⊆ polyCellSet H_neg := hEmptyHalf p hne_pos
              have hne_neg : (interior (polyCellSet H_neg)).Nonempty :=
                hIntH.mono (interior_mono hSub')
              exact ⟨H_neg, ⟨by simp, (@decide_eq_true_iff _ _).mpr hne_neg⟩, hSub' hx⟩
          · rintro ⟨K, ⟨hK_in, _⟩, hxK⟩
            rcases List.mem_cons.mp hK_in with rfl | hK_neg
            · exact hSub_pos hxK
            · rcases List.mem_singleton.mp hK_neg with rfl
              exact hSub_neg hxK
        · intro K hK
          rcases List.mem_filter.mp hK with ⟨hK_in, _⟩
          rcases List.mem_cons.mp hK_in with rfl | hK_neg
          · exact hSub_pos
          · rcases List.mem_singleton.mp hK_neg with rfl; exact hSub_neg
        · intro K hK
          rcases List.mem_filter.mp hK with ⟨hK_in, _⟩
          rcases List.mem_cons.mp hK_in with rfl | hK_neg
          · left; intro x hx
            exact hx p (List.mem_append_right _ (List.mem_singleton_self p))
          · rcases List.mem_singleton.mp hK_neg with rfl
            right; intro x hx
            have h1 : inner ℝ (-p.1) x ≤ -p.2 :=
              hx (-p.1, -p.2) (List.mem_append_right _ (List.mem_singleton_self _))
            rw [inner_neg_left] at h1; linarith

    have hSplitList : ∀ (p : R3 × ℝ) (L : List PolyCell3),
        (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
        List.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) L →
        let L' := ocSplitPolyCellsList p L
        (∀ K ∈ L', (interior (polyCellSet K)).Nonempty) ∧
        List.Pairwise (fun K₁ K₂ => Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂))) L' ∧
        {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ K ∈ L', x ∈ polyCellSet K} ∧
        (∀ K ∈ L', ∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
        (∀ K ∈ L', (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
      intro p L
      induction L with
      | nil =>
        intro _ _
        simp [ocSplitPolyCellsList]
      | cons H rest ih =>
        intro hInt hPW
        rw [List.pairwise_cons] at hPW
        rcases hPW with ⟨hHeadDisj, hPW_rest⟩
        have hIntH : (interior (polyCellSet H)).Nonempty := hInt H (by simp)
        have hIntRest : ∀ H' ∈ rest, (interior (polyCellSet H')).Nonempty :=
          fun H' hH' => hInt H' (List.mem_cons_of_mem _ hH')
        obtain ⟨hS1, hS2, hS3, hS4, hS5⟩ := hSplitSingle p H hIntH
        obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := ih hIntRest hPW_rest
        dsimp only [ocSplitPolyCellsList]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro K hK
          rcases List.mem_append.mp hK with hK1 | hK2
          · exact hS1 K hK1
          · exact hR1 K hK2
        · rw [List.pairwise_append]
          refine ⟨hS2, hR2, ?_⟩
          intro K₁ hK₁ K₂ hK₂
          obtain ⟨H₂, hH₂_mem, hSub₂⟩ := hR4 K₂ hK₂
          exact (hHeadDisj H₂ hH₂_mem).mono (interior_mono (hS4 K₁ hK₁)) (interior_mono hSub₂)
        · ext x
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append]
          constructor
          · rintro ⟨H', rfl | hH'rest, hxH'⟩
            · rw [hS3] at hxH'
              rcases hxH' with ⟨K, hK, hxK⟩
              exact ⟨K, Or.inl hK, hxK⟩
            · have hxR : x ∈ {z : R3 | ∃ H'' ∈ rest, z ∈ polyCellSet H''} := ⟨H', hH'rest, hxH'⟩
              rw [hR3] at hxR
              rcases hxR with ⟨K, hK, hxK⟩
              exact ⟨K, Or.inr hK, hxK⟩
          · rintro ⟨K, hK1 | hK2, hxK⟩
            · exact ⟨H, Or.inl rfl, hS4 K hK1 hxK⟩
            · obtain ⟨H₂, hH₂, hSub₂⟩ := hR4 K hK2
              exact ⟨H₂, Or.inr hH₂, hSub₂ hxK⟩
        · intro K hK
          rcases List.mem_append.mp hK with hK1 | hK2
          · exact ⟨H, by simp, hS4 K hK1⟩
          · obtain ⟨H₂, hH₂, hSub₂⟩ := hR4 K hK2
            exact ⟨H₂, List.mem_cons_of_mem _ hH₂, hSub₂⟩
        · intro K hK
          rcases List.mem_append.mp hK with hK1 | hK2
          · exact hS5 K hK1
          · exact hR5 K hK2

    have hSplitMany : ∀ (planes : List (R3 × ℝ)) (L : List PolyCell3),
        (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
        List.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) L →
        let L' := ocSplitPolyCellsMany planes L
        (∀ K ∈ L', (interior (polyCellSet K)).Nonempty) ∧
        List.Pairwise (fun K₁ K₂ => Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂))) L' ∧
        {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ K ∈ L', x ∈ polyCellSet K} ∧
        (∀ K ∈ L', ∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
        (∀ K ∈ L', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
      intro planes
      induction planes with
      | nil =>
        intro L hInt hPW
        refine ⟨hInt, hPW, rfl, ?_, ?_⟩
        · intro K hK; exact ⟨K, hK, Set.Subset.rfl⟩
        · intro _ _ p hp; cases hp
      | cons p ps ih =>
        intro L hInt hPW
        obtain ⟨hL1, hL2, hL3, hL4, hL5⟩ := hSplitList p L hInt hPW
        obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := ih (ocSplitPolyCellsList p L) hL1 hL2
        dsimp only [ocSplitPolyCellsMany]
        refine ⟨hM1, hM2, hL3.trans hM3, ?_, ?_⟩
        · intro K hK
          obtain ⟨K₀, hK₀, hSub₀⟩ := hM4 K hK
          obtain ⟨H, hH, hSubH⟩ := hL4 K₀ hK₀
          exact ⟨H, hH, hSub₀.trans hSubH⟩
        · intro K hK q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · obtain ⟨K₀, hK₀, hSub₀⟩ := hM4 K hK
            rcases hL5 K₀ hK₀ with hle | hge
            · exact Or.inl fun x hx => hle x (hSub₀ hx)
            · exact Or.inr fun x hx => hge x (hSub₀ hx)
          · exact hM5 K hK q hq_ps

    have hTetLeftInv : ∀ t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n, t' ∈ N'.tets →
        ∃ (B_t : (Fin N.n → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ))
          (F_t : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ)),
          (∀ z : Fin N.n → ℝ,
            z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t') ↔
              ∀ fc ∈ F_t, fc.1 z ≤ fc.2) ∧
          (∀ z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t'), π'_inv z = B_t z) := by
      intro t' ht'
      let v_t : Fin 4 → Fin N'.n := ![t'.1, t'.2.1, t'.2.2.1, t'.2.2.2]
      have hImg_vt : Finset.univ.image v_t = zhTetFinset t' := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩; fin_cases a <;> simp [v_t]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hInj_vt : Function.Injective v_t := by
        have hcard : (Finset.univ.image v_t).card = (Finset.univ : Finset (Fin 4)).card := by
          rw [hImg_vt, hCard4 t' ht']; rfl
        have hinjOn := Finset.injOn_of_card_image_eq hcard
        intro i j hij
        exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
      let ι_t : (Fin 4 → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ) := pbtcPushLinear v_t
      have hEval_ι : ∀ (lam : Fin 4 → ℝ) (j : Fin 4), ι_t lam (v_t j) = lam j := by
        intro lam j
        change (∑ i : Fin 4, lam i • Pi.single (v_t i) (1 : ℝ)) (v_t j) = lam j
        rw [Finset.sum_apply]
        have hterm : ∀ i : Fin 4, (lam i • Pi.single (v_t i) (1 : ℝ)) (v_t j) =
            if i = j then lam j else 0 := by
          intro i
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : v_t i ≠ v_t j := fun h => hij (hInj_vt h)
            rw [Pi.single_eq_of_ne hne.symm, mul_zero, ite_eq_right_iff.mpr fun h => False.elim (hij h)]
        simp [hterm]
      have hSum_ι : ∀ lam : Fin 4 → ℝ, ∑ u : Fin N'.n, ι_t lam u = ∑ j : Fin 4, lam j := by
        intro lam
        change ∑ u : Fin N'.n, (∑ j : Fin 4, lam j • Pi.single (v_t j) (1 : ℝ)) u = _
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        simp
      have hMem_ι : ∀ lam : Fin 4 → ℝ, (∀ j : Fin 4, 0 ≤ lam j) → ∑ j : Fin 4, lam j = 1 →
          ι_t lam ∈ zhSimplexCarrier N'.n (zhTetFinset t') := by
        intro lam hnonneg hsum
        refine ⟨?_, ?_, ?_⟩
        · intro u
          change 0 ≤ (∑ j : Fin 4, lam j • Pi.single (v_t j) (1 : ℝ)) u
          rw [Finset.sum_apply]
          refine Finset.sum_nonneg fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hu : u = v_t j
          · subst hu; simp [hnonneg j]
          · rw [Pi.single_eq_of_ne hu, mul_zero]
        · rw [hSum_ι lam, hsum]
        · intro u hu
          change (∑ j : Fin 4, lam j • Pi.single (v_t j) (1 : ℝ)) u = 0
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : u ≠ v_t j := by
            intro hEq; apply hu; rw [← hImg_vt]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩
          simp [Pi.single_eq_of_ne hne]
      let M_t : (Fin 4 → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) := π'.comp ι_t
      have hSum_M : ∀ lam : Fin 4 → ℝ, ∑ k : Fin N.n, M_t lam k = ∑ j : Fin 4, lam j := by
        intro lam
        have hdecomp : lam = ∑ j : Fin 4, lam j • Pi.single j (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        have hj_mem : ι_t (Pi.single j (1 : ℝ)) ∈ N'.carrier := by
          refine ⟨t', ht', hMem_ι _ (fun i => ?_) (by simp)⟩
          by_cases hij : i = j <;> simp [hij]
        have hπj_mem : M_t (Pi.single j (1 : ℝ)) ∈ N.carrier := by
          rw [← hCarr_π']
          exact ⟨ι_t (Pi.single j (1 : ℝ)), hj_mem, rfl⟩
        rcases hπj_mem with ⟨_, _, _, hsum1, _⟩
        rw [hsum1, mul_one]
      have hKer_M : LinearMap.ker M_t = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro lam₁ lam₂ hEqM
        let lam : Fin 4 → ℝ := lam₁ - lam₂
        have hM0 : M_t lam = 0 := by simp [lam, map_sub, sub_eq_zero.mpr hEqM]
        have hSum0 : ∑ j : Fin 4, lam j = 0 := by
          have := hSum_M lam
          rw [hM0] at this
          simpa using this.symm
        let μ₀ : Fin 4 → ℝ := fun _ => (1 / 4 : ℝ)
        let S : ℝ := 1 + ∑ j : Fin 4, |lam j|
        have hS_pos : 0 < S := by
          have : 0 ≤ ∑ j : Fin 4, |lam j| := Finset.sum_nonneg fun j _ => abs_nonneg _
          dsimp [S]; linarith
        let η : ℝ := 1 / (8 * S)
        have hη_pos : 0 < η := div_pos one_pos (by linarith)
        have hw₀ : ι_t μ₀ ∈ N'.carrier :=
          ⟨t', ht', hMem_ι μ₀ (fun _ => by norm_num) (by simp [μ₀])⟩
        have hw₁ : ι_t (μ₀ + η • lam) ∈ N'.carrier := by
          refine ⟨t', ht', hMem_ι (μ₀ + η • lam) ?_ ?_⟩
          · intro j
            have hj_le : |lam j| ≤ S := by
              have hle_sum : |lam j| ≤ ∑ i : Fin 4, |lam i| :=
                Finset.single_le_sum (f := fun i : Fin 4 => |lam i|)
                  (fun i _ => abs_nonneg (lam i)) (Finset.mem_univ j)
              dsimp [S]; linarith
            have hηlam : |η * lam j| ≤ 1 / 8 := by
              rw [abs_mul, abs_of_pos hη_pos]
              calc η * |lam j| ≤ η * S := mul_le_mul_of_nonneg_left hj_le (le_of_lt hη_pos)
                _ = 1 / 8 := by dsimp [η]; field_simp
            have hlo : -(1 / 8 : ℝ) ≤ η * lam j := (abs_le.mp hηlam).1
            change 0 ≤ (1 / 4 : ℝ) + η * lam j
            linarith
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hSum0]
            simp [μ₀]
        have hπ_eq : π' (ι_t (μ₀ + η • lam)) = π' (ι_t μ₀) := by
          change M_t (μ₀ + η • lam) = M_t μ₀
          rw [map_add, map_smul, hM0, smul_zero, add_zero]
        have hι_eq : ι_t (μ₀ + η • lam) = ι_t μ₀ := hInj_π' hw₁ hw₀ hπ_eq
        ext j
        have hj_eq := congrArg (fun w => w (v_t j)) hι_eq
        rw [hEval_ι, hEval_ι] at hj_eq
        change (1 / 4 : ℝ) + η * (lam₁ j - lam₂ j) = 1 / 4 at hj_eq
        have hmul0 : η * (lam₁ j - lam₂ j) = 0 := by linarith
        rcases mul_eq_zero.mp hmul0 with hη0 | hsub0
        · linarith
        · linarith
      obtain ⟨L_t, hL_inv⟩ := LinearMap.exists_leftInverse_of_injective M_t hKer_M
      have hLM : ∀ lam : Fin 4 → ℝ, L_t (M_t lam) = lam := fun lam =>
        LinearMap.congr_fun hL_inv lam
      let B_t : (Fin N.n → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ) := ι_t.comp L_t
      let sumProj4 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ k : Fin 4, LinearMap.proj k
      let F_nonneg : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
        (List.finRange 4).map (fun k => (-((LinearMap.proj k).comp L_t), (0 : ℝ)))
      let F_sum : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
        [(sumProj4.comp L_t, (1 : ℝ)), (-(sumProj4.comp L_t), (-1 : ℝ))]
      let F_range : List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
        (List.finRange N.n).flatMap (fun i =>
          [((LinearMap.proj i).comp (M_t.comp L_t - LinearMap.id), (0 : ℝ)),
           (-((LinearMap.proj i).comp (M_t.comp L_t - LinearMap.id)), (0 : ℝ))])
      let F_t := F_nonneg ++ F_sum ++ F_range
      have hChar : ∀ z : Fin N.n → ℝ,
          z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t') ↔ ∀ fc ∈ F_t, fc.1 z ≤ fc.2 := by
        intro z
        constructor
        · rintro ⟨w, ⟨hw0, hw1, hwsupp⟩, rfl⟩
          let lam : Fin 4 → ℝ := fun j => w (v_t j)
          have hw_eq : w = ι_t lam := by
            ext u
            by_cases hu : u ∈ zhTetFinset t'
            · rw [← hImg_vt] at hu
              rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
              exact (hEval_ι lam j).symm
            · rw [hwsupp u hu]
              change 0 = (∑ j : Fin 4, lam j • Pi.single (v_t j) (1 : ℝ)) u
              rw [Finset.sum_apply]
              symm
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : u ≠ v_t j := by
                intro hEq; apply hu; rw [← hImg_vt]
                exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩
              simp [Pi.single_eq_of_ne hne]
          have hsum_lam : ∑ j : Fin 4, lam j = 1 := by
            rw [← hSum_ι lam, ← hw_eq, hw1]
          have hL_z : L_t (π' w) = lam := by
            rw [hw_eq]; exact hLM lam
          have hM_z : M_t (L_t (π' w)) = π' w := by
            rw [hL_z, hw_eq]; rfl
          intro fc hfc
          simp only [F_t, List.mem_append] at hfc
          rcases hfc with (hfc1 | hfc2) | hfc3
          · rcases List.mem_map.mp hfc1 with ⟨k, _, rfl⟩
            change -(L_t (π' w) k) ≤ 0
            rw [hL_z]; linarith [hw0 (v_t k)]
          · simp only [F_sum, List.mem_cons, List.not_mem_nil, or_false] at hfc2
            rcases hfc2 with rfl | rfl
            · change ∑ k : Fin 4, L_t (π' w) k ≤ 1
              rw [hL_z, hsum_lam]
            · change -(∑ k : Fin 4, L_t (π' w) k) ≤ -1
              rw [hL_z, hsum_lam]
          · rcases List.mem_flatMap.mp hfc3 with ⟨i, _, hi2⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2
            rcases hi2 with rfl | rfl
            · change (M_t (L_t (π' w)) - π' w) i ≤ 0
              rw [hM_z, sub_self]; simp
            · change -((M_t (L_t (π' w)) - π' w) i) ≤ 0
              rw [hM_z, sub_self]; simp
        · intro hAll
          have hnonneg : ∀ k : Fin 4, 0 ≤ L_t z k := by
            intro k
            have hmem : (-((LinearMap.proj k).comp L_t), (0 : ℝ)) ∈ F_t := by
              simp only [F_t, List.mem_append]; left; left
              exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
            have := hAll _ hmem
            change -(L_t z k) ≤ 0 at this
            linarith
          have hsum1 : ∑ k : Fin 4, L_t z k = 1 := by
            have hle1 : (sumProj4.comp L_t, (1 : ℝ)).1 z ≤ (sumProj4.comp L_t, (1 : ℝ)).2 :=
              hAll (sumProj4.comp L_t, (1 : ℝ)) (by simp [F_t, F_sum])
            have hge1 : (-(sumProj4.comp L_t), (-1 : ℝ)).1 z ≤ (-(sumProj4.comp L_t), (-1 : ℝ)).2 :=
              hAll (-(sumProj4.comp L_t), (-1 : ℝ)) (by simp [F_t, F_sum])
            change ∑ k : Fin 4, L_t z k ≤ 1 at hle1
            change -(∑ k : Fin 4, L_t z k) ≤ -1 at hge1
            linarith
          have hMz : M_t (L_t z) = z := by
            ext i
            let fc_pos : ((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
              ((LinearMap.proj i).comp (M_t.comp L_t - LinearMap.id), (0 : ℝ))
            let fc_neg : ((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
              (-((LinearMap.proj i).comp (M_t.comp L_t - LinearMap.id)), (0 : ℝ))
            have h1 : fc_pos.1 z ≤ fc_pos.2 := by
              apply hAll fc_pos
              simp only [F_t, List.mem_append]; right
              exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [fc_pos]⟩
            have h2 : fc_neg.1 z ≤ fc_neg.2 := by
              apply hAll fc_neg
              simp only [F_t, List.mem_append]; right
              exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [fc_neg]⟩
            change M_t (L_t z) i - z i ≤ 0 at h1
            change -(M_t (L_t z) i - z i) ≤ 0 at h2
            linarith
          exact ⟨ι_t (L_t z), hMem_ι (L_t z) hnonneg hsum1, hMz⟩
      refine ⟨B_t, F_t, hChar, ?_⟩
      rintro z ⟨w, hw, rfl⟩
      let lam : Fin 4 → ℝ := fun j => w (v_t j)
      have hw_eq : w = ι_t lam := by
        ext u
        by_cases hu : u ∈ zhTetFinset t'
        · rw [← hImg_vt] at hu
          rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
          exact (hEval_ι lam j).symm
        · rw [hw.2.2 u hu]
          change 0 = (∑ j : Fin 4, lam j • Pi.single (v_t j) (1 : ℝ)) u
          rw [Finset.sum_apply]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : u ≠ v_t j := by
            intro hEq; apply hu; rw [← hImg_vt]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq.symm⟩
          simp [Pi.single_eq_of_ne hne]
      rw [hLeftInv w ⟨t', ht', hw⟩]
      change w = ι_t (L_t (π' w))
      conv_rhs => rw [hw_eq]
      change w = ι_t (L_t (M_t lam))
      rw [hLM lam, ← hw_eq]

    obtain ⟨hCont_ψ, cells, hPart, hAff⟩ := hPA_ψ
    have hCont_comp : ContinuousOn (π'_inv ∘ ψ_N) X := hCont_inv.comp hCont_ψ hMaps_ψ
    let B_of : (t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n) → t' ∈ N'.tets →
        (Fin N.n → ℝ) →ₗ[ℝ] (Fin N'.n → ℝ) :=
      fun t' ht' => (hTetLeftInv t' ht').choose
    let F_of : (t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n) → t' ∈ N'.tets →
        List (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
      fun t' ht' => (hTetLeftInv t' ht').choose_spec.choose
    have hBF_spec : ∀ (t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n) (ht' : t' ∈ N'.tets),
        (∀ z : Fin N.n → ℝ,
          z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t') ↔ ∀ fc ∈ F_of t' ht', fc.1 z ≤ fc.2) ∧
        (∀ z ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t'), π'_inv z = B_of t' ht' z) :=
      fun t' ht' => (hTetLeftInv t' ht').choose_spec.choose_spec
    let A_of : (H : PolyCell3) → H ∈ cells → R3 →ᵃ[ℝ] (Fin N.n → ℝ) :=
      fun H hH => (hAff H hH).choose
    have hA_spec : ∀ (H : PolyCell3) (hH : H ∈ cells), Set.EqOn ψ_N (A_of H hH) (polyCellSet H) :=
      fun H hH => (hAff H hH).choose_spec
    let e0 : R3 := BraidClosure.mkR3 1 0 0
    let e1 : R3 := BraidClosure.mkR3 0 1 0
    let e2 : R3 := BraidClosure.mkR3 0 0 1
    have hR3_decomp : ∀ x : R3, x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
      intro x; ext i; fin_cases i <;> simp [e0, e1, e2, BraidClosure.mkR3]
    let pullFC : (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) → (((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) → R3 × ℝ :=
      fun A fc =>
        (BraidClosure.mkR3 (fc.1 (A.linear e0)) (fc.1 (A.linear e1)) (fc.1 (A.linear e2)),
         fc.2 - fc.1 (A 0))
    have hPullFC_eval : ∀ (A : R3 →ᵃ[ℝ] (Fin N.n → ℝ)) (fc : ((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (x : R3),
        inner ℝ (pullFC A fc).1 x = fc.1 (A x) - fc.1 (A 0) := by
      intro A fc x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have h0 : (pullFC A fc).1.ofLp 0 = fc.1 (A.linear e0) := by simp [pullFC, BraidClosure.mkR3]
      have h1 : (pullFC A fc).1.ofLp 1 = fc.1 (A.linear e1) := by simp [pullFC, BraidClosure.mkR3]
      have h2 : (pullFC A fc).1.ofLp 2 = fc.1 (A.linear e2) := by simp [pullFC, BraidClosure.mkR3]
      change x.ofLp 0 * (pullFC A fc).1.ofLp 0 + x.ofLp 1 * (pullFC A fc).1.ofLp 1 +
        x.ofLp 2 * (pullFC A fc).1.ofLp 2 = _
      rw [h0, h1, h2, hAffDecomp A x, map_add, add_sub_cancel_right]
      conv_rhs =>
        rw [hR3_decomp x]
        simp only [map_add, map_smul, smul_eq_mul]
    have hPullFC_le : ∀ (A : R3 →ᵃ[ℝ] (Fin N.n → ℝ)) (fc : ((Fin N.n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (x : R3),
        inner ℝ (pullFC A fc).1 x ≤ (pullFC A fc).2 ↔ fc.1 (A x) ≤ fc.2 := by
      intro A fc x
      rw [hPullFC_eval]
      dsimp [pullFC]
      constructor <;> (intro h; linarith)
    let allPlanes : List (R3 × ℝ) :=
      cells.attach.flatMap (fun ⟨H, hH⟩ =>
        N'.tets.attach.flatMap (fun ⟨t', ht'⟩ =>
          (F_of t' ht').map (pullFC (A_of H hH))))
    have hPW_cells : List.Pairwise
        (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) cells := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact hPart.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => Nat.ne_of_lt hij (Fin.mk.inj hEq))
    obtain ⟨hInt', hPW', hUnion', hSub', hSign'⟩ := hSplitMany allPlanes cells hPart.1 hPW_cells
    let cells' := ocSplitPolyCellsMany allPlanes cells
    have hPart' : IsPolyCellPartition X cells' := by
      refine ⟨hInt', ?_, hPart.2.2.trans hUnion'⟩
      intro i j hij
      rw [List.pairwise_iff_getElem] at hPW'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hPW' i.val j.val i.isLt j.isLt hlt
      · exact (hPW' j.val i.val j.isLt i.isLt hgt).symm
    refine ⟨hCont_comp, cells', hPart', ?_⟩
    intro K hK
    obtain ⟨H, hH, hKH⟩ := hSub' K hK
    obtain ⟨xStar, hxStar_int⟩ := hInt' K hK
    have hxStar_K : xStar ∈ polyCellSet K := interior_subset hxStar_int
    have hxStar_H : xStar ∈ polyCellSet H := hKH hxStar_K
    have hxStar_X : xStar ∈ X := by
      rw [hPart.2.2]; exact ⟨H, hH, hxStar_H⟩
    have hψ_mem : ψ_N xStar ∈ π' '' N'.carrier := by
      rw [hCarr_π']; exact hMaps_ψ hxStar_X
    rcases hψ_mem with ⟨wStar, ⟨t', ht', hwStar_tet⟩, hwStar_eq⟩
    have hAxStar_mem : A_of H hH xStar ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t') := by
      rw [← hA_spec H hH hxStar_H, ← hwStar_eq]
      exact ⟨wStar, hwStar_tet, rfl⟩
    have hAll_K : ∀ x ∈ polyCellSet K, A_of H hH x ∈ π' '' zhSimplexCarrier N'.n (zhTetFinset t') := by
      intro x hxK
      rw [(hBF_spec t' ht').1]
      intro fc hfc
      let q : R3 × ℝ := pullFC (A_of H hH) fc
      have hq_mem : q ∈ allPlanes := by
        dsimp [allPlanes, q]
        refine List.mem_flatMap.mpr ⟨⟨H, hH⟩, List.mem_attach _ _, ?_⟩
        refine List.mem_flatMap.mpr ⟨⟨t', ht'⟩, List.mem_attach _ _, ?_⟩
        exact List.mem_map.mpr ⟨fc, hfc, rfl⟩
      have hxStar_q : inner ℝ q.1 xStar ≤ q.2 := by
        rw [hPullFC_le]
        exact ((hBF_spec t' ht').1 _).mp hAxStar_mem fc hfc
      rw [← hPullFC_le]
      change inner ℝ q.1 x ≤ q.2
      rcases hSign' K hK q hq_mem with hle_all | hge_all
      · exact hle_all x hxK
      · by_cases hq0 : q.1 = 0
        · simp [hq0] at hxStar_q ⊢; exact hxStar_q
        · exfalso
          obtain ⟨r, hr_pos, hBallK⟩ := Metric.isOpen_iff.mp isOpen_interior xStar hxStar_int
          have hnorm : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
          let c : ℝ := r / (2 * ‖q.1‖)
          have hc : 0 < c := div_pos hr_pos (by linarith)
          let z : R3 := xStar - c • q.1
          have hz_ball : z ∈ Metric.ball xStar r := by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt hc)]
            have : c * ‖q.1‖ = r / 2 := by dsimp [c]; field_simp
            linarith
          have hz_ge : q.2 ≤ inner ℝ q.1 z := hge_all z (interior_subset (hBallK hz_ball))
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hz_ge
          have hpos_sq : 0 < c * ‖q.1‖ ^ 2 := mul_pos hc (sq_pos_of_pos hnorm)
          linarith
    refine ⟨(B_of t' ht').toAffineMap.comp (A_of H hH), ?_⟩
    intro x hxK
    change π'_inv (ψ_N x) = B_of t' ht' (A_of H hH x)
    rw [hA_spec H hH (hKH hxK)]
    exact (hBF_spec t' ht').2 _ (hAll_K x hxK)

  
  obtain ⟨hStarN', hInj_π', hCarr_π', hBdry_π', hRef5, hRef6⟩ := hRef
  have hCard4_N' : ∀ t' ∈ N'.tets, (zhTetFinset t').card = 4 := hStarN'.1.2.2.1
  have hVertTet_N' : ∀ v : Fin N'.n, ∃ t' ∈ N'.tets, v ∈ zhTetFinset t' := hStarN'.1.2.2.2.1
  have hCont_π' : Continuous π' := π'.continuous_of_finiteDimensional

  obtain ⟨hCl_Bin, hCl_Bout, hDisj_B, hUnion_B, _, _, _, hSub_Bin, hSub_Bout,
    hSurf10_N, hDisj_bicN, _⟩ := hSep
  obtain ⟨hOri_ja, _, hInj_ιa, _, _, _, hMaps_ba, hBic0_a, _, _, _, h12_ja⟩ := hSurf10_N j_a
  have hSlice_ja0 := (h12_ja (0 : ℝ) (by simp)).2
  simp only [zero_sub, zero_add] at hSlice_ja0

  obtain ⟨_, _, _, _, _, _, _, _, hComp_X0, hComp_Sall, _, _, hSall_union, hDisj_X0_rest,
    hCont_Ball, hInj_Ball, hMaps_Ball, hBall0, hCont_πsurf, _, hInv_Ball, hOpenCol22,
    hOpenUNew23, hDisj_UNew, hCompl_UNew, hBdry_pos, hBdry_neg, hSides_X0, hSides_inact,
    hDich30, hLoc31, hPA_Prism32, _⟩ := hColSys

  have hStarOppBall : ∀ v : Fin N'.n, Pi.single v (1 : ℝ) ∈ N'.carrier →
      ∃ r > 0, Metric.ball (π' (Pi.single v (1 : ℝ))) r ∩ N.carrier ⊆ π' '' (N'.closedStar v) := by
    intro v hv_carr
    let K_opp : Set (Fin N'.n → ℝ) := {w' ∈ N'.carrier | w' v = 0}
    have hComp_opp : IsCompact K_opp :=
      (hCompMan N').inter_right (isClosed_eq (continuous_apply v) continuous_const)
    have hClosed_img : IsClosed (π' '' K_opp) :=
      (hComp_opp.image hCont_π').isClosed
    have hNotMem : π' (Pi.single v (1 : ℝ)) ∉ π' '' K_opp := by
      rintro ⟨w', ⟨hw'_carr, hw'_v0⟩, hEq⟩
      have hw'_eq := hInj_π' hw'_carr hv_carr hEq
      rw [hw'_eq, Pi.single_eq_same] at hw'_v0
      norm_num at hw'_v0
    obtain ⟨r, hr_pos, hBall_compl⟩ :=
      Metric.isOpen_iff.mp hClosed_img.isOpen_compl _ hNotMem
    refine ⟨r, hr_pos, ?_⟩
    rintro z ⟨hz_ball, hz_carr⟩
    rw [← hCarr_π'] at hz_carr
    rcases hz_carr with ⟨w', hw'_carr, rfl⟩
    have hw'_v_ne : w' v ≠ 0 := by
      intro hv0
      exact hBall_compl hz_ball ⟨w', ⟨hw'_carr, hv0⟩, rfl⟩
    rcases hw'_carr with ⟨t', ht', hw'_tet⟩
    have hv_in_t' : v ∈ zhTetFinset t' := by
      by_contra hnot
      exact hw'_v_ne (hw'_tet.2.2 v hnot)
    exact ⟨w', ⟨t', ht', hv_in_t', hw'_tet⟩, rfl⟩

  
  have hCollarStars : ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
      (∀ t' ∈ N'.tets,
        Disjoint {w ∈ zhSimplexCarrier N'.n (zhTetFinset t') | ∀ v ∈ zhTetFinset t', 0 < w v}
          (π' ⁻¹' (B_all '' (S_all ×ˢ {s₀})) ∩ N'.carrier)) ∧
      (∀ v : Fin N'.n,
        Pi.single v (1 : ℝ) ∈ π' ⁻¹' (B_all '' (S_all ×ˢ {s₀})) ∩ N'.carrier →
        N'.closedStar v ⊆
          π' ⁻¹' (B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1))) ∩ N'.carrier ∧
        ∃ slicePos : Fin N'.n → R3,
          let sliceMap : (Fin N'.n → ℝ) → R3 := fun w => ∑ i : Fin N'.n, w i • slicePos i
          slicePos v = 0 ∧
          Set.InjOn sliceMap (N'.closedStar v) ∧
          (∀ w ∈ N'.closedStar v,
            (sliceMap w) 2 = 0 ↔
              w ∈ π' ⁻¹' (B_all '' (S_all ×ˢ {s₀})) ∩ N'.carrier) ∧
          (∀ w ∈ N'.closedStar v,
            0 ≤ (sliceMap w) 2 ↔
              w ∈ π' ⁻¹' (B_all '' (S_all ×ˢ Set.Icc s₀ (s₀ + 1))) ∩ N'.carrier) ∧
          (∃ ε > 0, Metric.ball (0 : R3) ε ⊆ sliceMap '' N'.closedStar v)) := by
    intro s₀ hs₀
    have hs₀_bounds : -1 ≤ s₀ ∧ s₀ ≤ 1 := by
      rcases hs₀ with rfl | rfl | rfl <;> constructor <;> norm_num
    have hs₀_in5 : s₀ ∈ ({-2, -1, 0, 1, 2} : Set ℝ) := by
      rcases hs₀ with rfl | rfl | rfl <;> simp
    refine ⟨?_, ?_⟩
    · intro t' ht'
      obtain ⟨t, ht, C, hC_sub, _, _, _, _, P₃, hP₃_sub, hConv_P₃, hInt_P₃, hTri_P₃, hOpen_sub⟩ :=
        hRef5 t' ht'
      have hDisj_P₃ := ((hDich30 t ht P₃ (hP₃_sub.trans hC_sub) hConv_P₃ hTri_P₃).2.2.2 hInt_P₃).1
      rw [Set.disjoint_left]
      intro w hw_open hw_slice
      exact Set.disjoint_left.mp hDisj_P₃ (hOpen_sub ⟨w, hw_open, rfl⟩)
        (Set.image_mono (Set.prod_mono Set.Subset.rfl (fun _ hs => by
          rcases Set.mem_singleton_iff.mp hs with rfl; exact hs₀_in5)) hw_slice.1)
    · intro v hv
      rcases hv with ⟨⟨⟨v_pt, s_v⟩, ⟨hv_pt, hs_v⟩, hBall_ev⟩, hv_carr⟩
      have hsv_eq : s_v = s₀ := hs_v
      subst s_v
      obtain ⟨χ_loc, V_loc, hχ0, _, _, _, hAff_loc, hInj_loc, hBall_loc⟩ :=
        hLoc31 v_pt hv_pt s₀ hs₀
      let Φ_loc : (Fin N.n → ℝ) → R3 :=
        fun z => BraidClosure.mkR3 (χ_loc (π_surf z)).1 (χ_loc (π_surf z)).2 (τ_B z - s₀)
      let slicePos : Fin N'.n → R3 := fun i => Φ_loc (π' (Pi.single i (1 : ℝ)))
      let sliceMap : (Fin N'.n → ℝ) → R3 := fun w => ∑ i : Fin N'.n, w i • slicePos i
      have hv_star_eval : ∀ w ∈ N'.closedStar v,
          w ∈ N'.carrier ∧
          π' w ∈ closure (V_loc ∩ N.carrier) ∩ B_all '' (S_all ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) ∧
          sliceMap w = Φ_loc (π' w) := by
        rintro w ⟨t', ht', hv_in_t', hw_tet⟩
        obtain ⟨t, ht, C, hC_sub, _, hConv_C, hSub_C, hSign_C, _⟩ := hRef5 t' ht'
        have hev_tet : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N'.n (zhTetFinset t') := by
          refine ⟨fun i => ?_, by simp, fun i hi => ?_⟩
          · by_cases hiv : i = v <;> simp [hiv]
          · have hne : i ≠ v := fun h => hi (h ▸ hv_in_t')
            exact Pi.single_eq_of_ne hne _
        have hBv_in_C : B_all (v_pt, s₀) ∈ C := by
          rw [hBall_ev]
          exact hSub_C ⟨Pi.single v (1 : ℝ), hev_tet, rfl⟩
        obtain ⟨hC_band, A_loc, hA_loc⟩ := hAff_loc t ht C hC_sub hConv_C hBv_in_C hSign_C
        have hπw_C : π' w ∈ C := hSub_C ⟨w, hw_tet, rfl⟩
        refine ⟨⟨t', ht', hw_tet⟩, hC_band hπw_C, ?_⟩
        have hTerm : ∀ i : Fin N'.n, w i • slicePos i = w i • A_loc (π' (Pi.single i (1 : ℝ))) := by
          intro i
          by_cases hi : i ∈ zhTetFinset t'
          · have hei_tet : Pi.single i (1 : ℝ) ∈ zhSimplexCarrier N'.n (zhTetFinset t') := by
              refine ⟨fun k => ?_, by simp, fun k hk => ?_⟩
              · by_cases hik : k = i <;> simp [hik]
              · have hne : k ≠ i := fun h => hk (h ▸ hi)
                exact Pi.single_eq_of_ne hne _
            have hπei_C : π' (Pi.single i (1 : ℝ)) ∈ C := hSub_C ⟨Pi.single i (1 : ℝ), hei_tet, rfl⟩
            dsimp [slicePos, Φ_loc]
            rw [← hA_loc _ hπei_C]
          · rw [hw_tet.2.2 i hi, zero_smul, zero_smul]
        calc sliceMap w
            = ∑ i : Fin N'.n, w i • A_loc (π' (Pi.single i (1 : ℝ))) :=
              Finset.sum_congr rfl fun i _ => hTerm i
          _ = ∑ i : Fin N'.n, (w i • A_loc.linear (π' (Pi.single i (1 : ℝ))) + w i • A_loc 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hAffDecomp A_loc (π' (Pi.single i (1 : ℝ))), smul_add]
          _ = A_loc.linear (π' (∑ i : Fin N'.n, w i • Pi.single i (1 : ℝ))) +
              (∑ i : Fin N'.n, w i) • A_loc 0 := by
              rw [Finset.sum_add_distrib, ← Finset.sum_smul, map_sum, map_sum]
              congr 1
              exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
          _ = A_loc (π' w) := by
              have hw_decomp : (∑ i : Fin N'.n, w i • Pi.single i (1 : ℝ)) = w := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [hw_decomp, hw_tet.2.1, one_smul, ← hAffDecomp A_loc (π' w)]
          _ = Φ_loc (π' w) := hA_loc _ hπw_C
      refine ⟨?_, slicePos, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases hv_star_eval w hw with ⟨hw_c, hband, _⟩
        exact ⟨hband.2, hw_c⟩
      · dsimp [slicePos, Φ_loc]
        rw [← hBall_ev]
        have hq_mem : (v_pt, s₀) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hv_pt, by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
        rw [(hInv_Ball _ hq_mem).1, (hInv_Ball _ hq_mem).2, hχ0, sub_self]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro w₁ hw₁ w₂ hw₂ hEq
        rcases hv_star_eval w₁ hw₁ with ⟨hw₁_c, hband₁, hEq₁⟩
        rcases hv_star_eval w₂ hw₂ with ⟨hw₂_c, hband₂, hEq₂⟩
        change sliceMap w₁ = sliceMap w₂ at hEq
        rw [hEq₁, hEq₂] at hEq
        exact hInj_π' hw₁_c hw₂_c (hInj_loc hband₁ hband₂ hEq)
      · intro w hw
        rcases hv_star_eval w hw with ⟨hw_c, hband, hEq_w⟩
        change (sliceMap w) 2 = 0 ↔ _
        rw [hEq_w]
        have h2 : (Φ_loc (π' w)) 2 = τ_B (π' w) - s₀ := by simp [Φ_loc, BraidClosure.mkR3]
        rw [h2]
        rcases hband.2 with ⟨⟨p, s⟩, ⟨hp, hs_lo, hs_hi⟩, hBp⟩
        have hps_mem : (p, s) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hp, by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
        have hτ : τ_B (π' w) = s := by rw [← hBp]; exact (hInv_Ball _ hps_mem).2
        rw [hτ]
        constructor
        · intro hs0
          have hs_eq : s = s₀ := by linarith
          exact ⟨⟨(p, s₀), ⟨hp, rfl⟩, hs_eq ▸ hBp⟩, hw_c⟩
        · rintro ⟨⟨⟨p', s'⟩, ⟨hp', hs'_eq⟩, hBp'⟩, _⟩
          have hs'0 : s' = s₀ := hs'_eq
          subst s'
          have hp'_mem : (p', s₀) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
            ⟨hp', by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
          have hpair := hInj_Ball hps_mem hp'_mem (hBp.trans hBp'.symm)
          have : s = s₀ := congrArg Prod.snd hpair
          linarith
      · intro w hw
        rcases hv_star_eval w hw with ⟨hw_c, hband, hEq_w⟩
        change 0 ≤ (sliceMap w) 2 ↔ _
        rw [hEq_w]
        have h2 : (Φ_loc (π' w)) 2 = τ_B (π' w) - s₀ := by simp [Φ_loc, BraidClosure.mkR3]
        rw [h2]
        rcases hband.2 with ⟨⟨p, s⟩, ⟨hp, hs_lo, hs_hi⟩, hBp⟩
        have hps_mem : (p, s) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hp, by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
        have hτ : τ_B (π' w) = s := by rw [← hBp]; exact (hInv_Ball _ hps_mem).2
        rw [hτ]
        constructor
        · intro hs_ge
          exact ⟨⟨(p, s), ⟨hp, by linarith, hs_hi⟩, hBp⟩, hw_c⟩
        · rintro ⟨⟨⟨p', s'⟩, ⟨hp', hs'_lo, hs'_hi⟩, hBp'⟩, _⟩
          have hp'_mem : (p', s') ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
            ⟨hp', by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
          have hpair := hInj_Ball hps_mem hp'_mem (hBp.trans hBp'.symm)
          have : s = s' := congrArg Prod.snd hpair
          linarith
      · obtain ⟨r, hr_pos, hBall_star⟩ := hStarOppBall v hv_carr
        rw [← hBall_ev] at hBall_star
        obtain ⟨δ, hδ_pos, hBall_δ⟩ := hBall_loc r hr_pos
        refine ⟨δ, hδ_pos, ?_⟩
        intro x hx
        rcases hBall_δ hx with ⟨z, ⟨hz_ballN, _⟩, rfl⟩
        rcases hBall_star hz_ballN with ⟨w', hw'_star, rfl⟩
        exact ⟨w', hw'_star, (hv_star_eval w' hw'_star).2.2⟩

  
  have hSlice_all : IsSSBCLocalTwoSidedSlice N' (π' ⁻¹' S_all ∩ N'.carrier)
      (π' ⁻¹' (B_all '' (S_all ×ˢ Set.Icc (0 : ℝ) 1)) ∩ N'.carrier) := by
    have hBall_zero_eq : B_all '' (S_all ×ˢ {(0 : ℝ)}) = S_all := by
      ext z
      constructor
      · rintro ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
        have hs0 : s = 0 := hs
        subst hs0; rw [hBall0 p hp]; exact hp
      · intro hz
        exact ⟨(z, 0), ⟨hz, rfl⟩, hBall0 z hz⟩
    obtain ⟨hDisj0, hStar0⟩ := hCollarStars 0 (by simp)
    rw [hBall_zero_eq] at hDisj0 hStar0
    simp only [zero_add] at hStar0
    refine ⟨?_, ?_, hDisj0, ?_, ?_⟩
    · exact (hComp_Sall.isClosed.preimage hCont_π').inter (hCompMan N').isClosed
    · rintro w ⟨hw_S, hw_c⟩
      refine ⟨hw_c, ?_⟩
      intro hw_bdry
      have hπ_bdry : π' w ∈ N.bdryCarrier := by
        rw [← hBdry_π']; exact ⟨w, hw_bdry, rfl⟩
      have hπ_not : π' w ∈ N.carrier \ N.bdryCarrier := by
        rw [← hBall0 (π' w) hw_S]
        exact (@hMaps_Ball (π' w, 0) ⟨hw_S, by norm_num, by norm_num⟩).1
      exact hπ_not.2 hπ_bdry
    · intro t' ht' s hs_sub hs_ne hHit
      obtain ⟨t, ht, P_s, hPs_sub, hConv_Ps, hTri_Ps, hOpen_Ps, hClos_Ps⟩ :=
        hRef6 t' ht' s hs_sub hs_ne
      rcases hHit with ⟨w₀, hw₀_open, hw₀_S, _⟩
      have hπw₀_Ps : π' w₀ ∈ P_s := hOpen_Ps ⟨w₀, hw₀_open, rfl⟩
      have hDich_Sall : P_s ⊆ S_all ∨ Disjoint P_s S_all :=
        (hDich30 t ht P_s hPs_sub hConv_Ps hTri_Ps).1 S_all (by simp)
      have hPs_in_Sall : P_s ⊆ S_all := by
        rcases hDich_Sall with hSub | hDisj
        · exact hSub
        · exfalso; exact Set.disjoint_left.mp hDisj hπw₀_Ps hw₀_S
      have hClos_sub : closure P_s ⊆ S_all := closure_minimal hPs_in_Sall hComp_Sall.isClosed
      intro w hw_s
      have hw_tet : w ∈ zhSimplexCarrier N'.n (zhTetFinset t') :=
        ⟨hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun his => hi (hs_sub his))⟩
      exact ⟨hClos_sub (hClos_Ps ⟨w, hw_s, rfl⟩), ⟨t', ht', hw_tet⟩⟩
    · intro v hv
      exact (hStar0 v hv).2

  
  have hSlice_origA : IsSSBCLocalTwoSidedSlice N'
      (π' ⁻¹' (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ N'.carrier)
      (π' ⁻¹' (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (0 : ℝ) 1)) ∩ N'.carrier) := by
    let S_a : Set (Fin N.n → ℝ) := pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier
    have hSa_bic0 : bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(0 : ℝ)}) = S_a := by
      ext z
      constructor
      · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        have hs0 : s = 0 := hs
        subst hs0; rw [hBic0_a u hu]; exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(u, 0), ⟨hu, rfl⟩, hBic0_a u hu⟩
    have hComp_Sa : IsCompact S_a :=
      (hCompSurf (S_fam j_a)).image (pbtcPushLinear (ι_fam j_a)).continuous_of_finiteDimensional
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hComp_Sa.isClosed.preimage hCont_π').inter (hCompMan N').isClosed
    · rintro w ⟨hw_Sa, hw_c⟩
      refine ⟨hw_c, ?_⟩
      intro hw_bdry
      have hπ_bdry : π' w ∈ N.bdryCarrier := by
        rw [← hBdry_π']; exact ⟨w, hw_bdry, rfl⟩
      change π' w ∈ S_a at hw_Sa
      rw [← hSa_bic0] at hw_Sa
      rcases hw_Sa with ⟨⟨u, s⟩, ⟨hu, hs⟩, hEq_b⟩
      have hs0 : s = 0 := hs
      subst hs0
      have hπ_int : π' w ∈ N.carrier \ N.bdryCarrier := by
        rw [← hEq_b]
        exact hMaps_ba ⟨hu, by norm_num, by norm_num⟩
      exact hπ_int.2 hπ_bdry
    · intro t' ht'
      obtain ⟨t, ht, C, hC_sub, _, _, _, _, P₃, hP₃_sub, hConv_P₃, hInt_P₃, hTri_P₃, hOpen_sub⟩ :=
        hRef5 t' ht'
      have hDisj_P₃ := ((hDich30 t ht P₃ (hP₃_sub.trans hC_sub) hConv_P₃ hTri_P₃).2.2.2 hInt_P₃).2
      rw [Set.disjoint_left]
      intro w hw_open hw_Sa
      exact Set.disjoint_left.mp hDisj_P₃ (hOpen_sub ⟨w, hw_open, rfl⟩) hw_Sa.1
    · intro t' ht' s hs_sub hs_ne hHit
      obtain ⟨t, ht, P_s, hPs_sub, hConv_Ps, hTri_Ps, hOpen_Ps, hClos_Ps⟩ :=
        hRef6 t' ht' s hs_sub hs_ne
      rcases hHit with ⟨w₀, hw₀_open, hw₀_Sa, _⟩
      have hπw₀_Ps : π' w₀ ∈ P_s := hOpen_Ps ⟨w₀, hw₀_open, rfl⟩
      have hDich_Sa : P_s ⊆ S_a ∨ Disjoint P_s S_a :=
        (hDich30 t ht P_s hPs_sub hConv_Ps hTri_Ps).1 S_a (by simp [S_a])
      have hPs_in_Sa : P_s ⊆ S_a := by
        rcases hDich_Sa with hSub | hDisj
        · exact hSub
        · exfalso; exact Set.disjoint_left.mp hDisj hπw₀_Ps hw₀_Sa
      have hClos_sub : closure P_s ⊆ S_a := closure_minimal hPs_in_Sa hComp_Sa.isClosed
      intro w hw_s
      have hw_tet : w ∈ zhSimplexCarrier N'.n (zhTetFinset t') :=
        ⟨hw_s.1, hw_s.2.1, fun i hi => hw_s.2.2 i (fun his => hi (hs_sub his))⟩
      exact ⟨hClos_sub (hClos_Ps ⟨w, hw_s, rfl⟩), ⟨t', ht', hw_tet⟩⟩
    · intro v hv
      rcases hv with ⟨⟨u₀, hu₀_carr, hz₀_eq⟩, hv_carr⟩
      let z₀ : Fin N.n → ℝ := π' (Pi.single v (1 : ℝ))
      have hz₀_u₀ : pbtcPushLinear (ι_fam j_a) u₀ = z₀ := hz₀_eq
      rcases hu₀_carr with ⟨f_u, hf_u, hu₀_sim⟩
      have hExists_vS : ∃ v_S : Fin (S_fam j_a).n, 0 < u₀ v_S := by
        by_contra hAllLe
        push Not at hAllLe
        have hSum0 : ∑ k : Fin (S_fam j_a).n, u₀ k = 0 :=
          Finset.sum_eq_zero fun k _ => le_antisymm (hAllLe k) (hu₀_sim.1 k)
        linarith [hu₀_sim.2.1]
      obtain ⟨v_S, hv_S_pos⟩ := hExists_vS
      let v_N : Fin N.n := ι_fam j_a v_S
      have hz₀_vN_pos : 0 < z₀ v_N := by
        rw [← hz₀_u₀]
        change 0 < (∑ k : Fin (S_fam j_a).n, u₀ k • Pi.single (ι_fam j_a k) (1 : ℝ)) (ι_fam j_a v_S)
        rw [Finset.sum_apply]
        have hterm : ∀ k : Fin (S_fam j_a).n,
            (u₀ k • Pi.single (ι_fam j_a k) (1 : ℝ)) (ι_fam j_a v_S) =
              if k = v_S then u₀ v_S else 0 := by
          intro k
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hk : k = v_S
          · subst hk; simp
          · have hne : ι_fam j_a k ≠ ι_fam j_a v_S := fun h => hk (hInj_ιa h)
            rw [Pi.single_eq_of_ne hne.symm, mul_zero]
            simp [hk]
        simpa [hterm] using hv_S_pos
      obtain ⟨f_S, hf_S, hvS_in_fS⟩ := hOri_ja.2.2.2.1 v_S
      have hevS_carr : Pi.single v_S (1 : ℝ) ∈ (S_fam j_a).carrier := by
        refine ⟨f_S, hf_S, fun k => ?_, by simp, fun k hk => ?_⟩
        · by_cases hkv : k = v_S <;> simp [hkv]
        · have hne : k ≠ v_S := fun h => hk (h ▸ hvS_in_fS)
          exact Pi.single_eq_of_ne hne _
      have hevN_bic0 : Pi.single v_N (1 : ℝ) ∈ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(0 : ℝ)}) := by
        rw [hSa_bic0]
        refine ⟨Pi.single v_S (1 : ℝ), hevS_carr, ?_⟩
        ext i
        change (∑ k : Fin (S_fam j_a).n,
          ((Pi.single v_S (1 : ℝ) : Fin (S_fam j_a).n → ℝ) k) •
            Pi.single (ι_fam j_a k) (1 : ℝ)) i = _
        rw [Finset.sum_eq_single v_S]
        · simp [v_N]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro h; exact False.elim (h (Finset.mem_univ v_S))
      have hStar_sub : ∀ w' ∈ N'.closedStar v, π' w' ∈ N.closedStar v_N := by
        rintro w' ⟨t', ht', hv_in_t', hw'_tet⟩
        obtain ⟨t, ht, C, hC_sub, _, _, hSub_C, _⟩ := hRef5 t' ht'
        have hev_tet : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N'.n (zhTetFinset t') := by
          refine ⟨fun k => ?_, by simp, fun k hk => ?_⟩
          · by_cases hkv : k = v <;> simp [hkv]
          · have hne : k ≠ v := fun h => hk (h ▸ hv_in_t')
            exact Pi.single_eq_of_ne hne _
        have hz₀_tet : z₀ ∈ zhSimplexCarrier N.n (zhTetFinset t) :=
          hC_sub (hSub_C ⟨Pi.single v (1 : ℝ), hev_tet, rfl⟩)
        have hvN_in_t : v_N ∈ zhTetFinset t := by
          by_contra hnot
          linarith [hz₀_tet.2.2 v_N hnot]
        exact ⟨t, ht, hvN_in_t, hC_sub (hSub_C ⟨w', hw'_tet, rfl⟩)⟩
      have hev_star : Pi.single v (1 : ℝ) ∈ N'.closedStar v := by
        rcases hv_carr with ⟨t', ht', hev_tet⟩
        have hv_in_t' : v ∈ zhTetFinset t' := by
          by_contra hnot
          have := hev_tet.2.2 v hnot
          simp at this
        exact ⟨t', ht', hv_in_t', hev_tet⟩
      have hz₀_starN : z₀ ∈ N.closedStar v_N := hStar_sub _ hev_star
      obtain ⟨_, slicePos_N, hvN_0, hInj_N, hZero_N, hPos_N, ε_N, hεN_pos, hBall_N⟩ :=
        hSlice_ja0 v_N hevN_bic0
      let L_N : (Fin N.n → ℝ) →ₗ[ℝ] R3 :=
        { toFun := fun z => ∑ i : Fin N.n, z i • slicePos_N i
          map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
      let p₀ : R3 := L_N z₀
      have hp₀_z2 : p₀ 2 = 0 := by
        refine (hZero_N z₀ hz₀_starN).mpr ?_
        rw [hSa_bic0]
        exact ⟨u₀, ⟨f_u, hf_u, hu₀_sim⟩, hz₀_u₀⟩
      have hLN_evN : L_N (Pi.single v_N (1 : ℝ)) = 0 := by
        change ∑ i : Fin N.n, ((Pi.single v_N (1 : ℝ) : Fin N.n → ℝ) i) • slicePos_N i = 0
        rw [Finset.sum_eq_single v_N]
        · simp [hvN_0]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact False.elim (h (Finset.mem_univ v_N))
      let slicePos' : Fin N'.n → R3 := fun i => L_N (π' (Pi.single i (1 : ℝ))) - p₀
      let sliceMap' : (Fin N'.n → ℝ) → R3 := fun w' => ∑ i : Fin N'.n, w' i • slicePos' i
      have hSliceMap'_eq : ∀ w' ∈ N'.closedStar v, sliceMap' w' = L_N (π' w') - p₀ := by
        rintro w' ⟨t', _, _, hw'_tet⟩
        calc sliceMap' w'
            = ∑ i : Fin N'.n, (w' i • L_N (π' (Pi.single i (1 : ℝ))) - w' i • p₀) :=
              Finset.sum_congr rfl fun i _ => smul_sub _ _ _
          _ = L_N (π' (∑ i : Fin N'.n, w' i • Pi.single i (1 : ℝ))) -
              (∑ i : Fin N'.n, w' i) • p₀ := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_smul, map_sum, map_sum]
              congr 1
              exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
          _ = L_N (π' w') - p₀ := by
              have hw_decomp : (∑ i : Fin N'.n, w' i • Pi.single i (1 : ℝ)) = w' := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [hw_decomp, hw'_tet.2.1, one_smul]
      refine ⟨slicePos', ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [slicePos', p₀, z₀]; exact sub_self _
      · intro w₁ hw₁ w₂ hw₂ hEq
        change sliceMap' w₁ = sliceMap' w₂ at hEq
        rw [hSliceMap'_eq w₁ hw₁, hSliceMap'_eq w₂ hw₂] at hEq
        have hLN_eq : L_N (π' w₁) = L_N (π' w₂) := sub_left_inj.mp hEq
        have hw₁_c : w₁ ∈ N'.carrier := by rcases hw₁ with ⟨t', ht', _, h⟩; exact ⟨t', ht', h⟩
        have hw₂_c : w₂ ∈ N'.carrier := by rcases hw₂ with ⟨t', ht', _, h⟩; exact ⟨t', ht', h⟩
        exact hInj_π' hw₁_c hw₂_c (hInj_N (hStar_sub w₁ hw₁) (hStar_sub w₂ hw₂) hLN_eq)
      · intro w' hw'
        have hw'_c : w' ∈ N'.carrier := by rcases hw' with ⟨t', ht', _, h⟩; exact ⟨t', ht', h⟩
        change (sliceMap' w') 2 = 0 ↔ _
        rw [hSliceMap'_eq w' hw']
        have hsub2 : (L_N (π' w') - p₀) 2 = (L_N (π' w')) 2 := by
          simp [PiLp.sub_apply, hp₀_z2]
        rw [hsub2]
        dsimp [L_N]
        rw [hZero_N (π' w') (hStar_sub w' hw'), hSa_bic0]
        exact ⟨fun h => ⟨h, hw'_c⟩, fun h => h.1⟩
      · intro w' hw'
        have hw'_c : w' ∈ N'.carrier := by rcases hw' with ⟨t', ht', _, h⟩; exact ⟨t', ht', h⟩
        change 0 ≤ (sliceMap' w') 2 ↔ _
        rw [hSliceMap'_eq w' hw']
        have hsub2 : (L_N (π' w') - p₀) 2 = (L_N (π' w')) 2 := by
          simp [PiLp.sub_apply, hp₀_z2]
        rw [hsub2]
        dsimp [L_N]
        rw [hPos_N (π' w') (hStar_sub w' hw')]
        exact ⟨fun h => ⟨h, hw'_c⟩, fun h => h.1⟩
      · obtain ⟨r₁, hr₁_pos, hBall_r₁⟩ := hStarOppBall v hv_carr
        let α : ℝ := min 1 (ε_N / (2 * (‖p₀‖ + 1)))
        have hα_pos : 0 < α := lt_min one_pos (div_pos hεN_pos (by positivity))
        have hα_le1 : α ≤ 1 := min_le_left _ _
        have hα_le_div : α ≤ ε_N / (2 * (‖p₀‖ + 1)) := min_le_right _ _
        have hαp₀_lt : ‖α • p₀‖ < ε_N / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
          have hp₀_lt : ‖p₀‖ < ‖p₀‖ + 1 := by linarith
          calc α * ‖p₀‖ < α * (‖p₀‖ + 1) := mul_lt_mul_of_pos_left hp₀_lt hα_pos
            _ ≤ (ε_N / (2 * (‖p₀‖ + 1))) * (‖p₀‖ + 1) :=
              mul_le_mul_of_nonneg_right hα_le_div (by positivity)
            _ = ε_N / 2 := by field_simp
        let q_α : Fin N.n → ℝ := (1 - α) • Pi.single v_N (1 : ℝ) + α • z₀
        have hqα_star : q_α ∈ N.closedStar v_N := by
          rcases hz₀_starN with ⟨t, ht, hvN_t, hz₀_tet⟩
          refine ⟨t, ht, hvN_t, ?_, ?_, ?_⟩
          · intro i
            simp only [q_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg (le_of_lt hα_pos) (hz₀_tet.1 i))
            by_cases hiv : i = v_N <;> simp [hiv]
          · simp only [q_α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            rw [hz₀_tet.2.1]; simp
          · intro i hi
            have hne : i ≠ v_N := fun h => hi (h ▸ hvN_t)
            simp [q_α, Pi.single_eq_of_ne hne, hz₀_tet.2.2 i hi]
        have hLN_qα : L_N q_α = α • p₀ := by
          dsimp [q_α, p₀]
          rw [map_add, map_smul, map_smul, hLN_evN, smul_zero, zero_add]
        let unscale : (Fin N.n → ℝ) → (Fin N.n → ℝ) :=
          fun z => α⁻¹ • (z - (1 - α) • Pi.single v_N (1 : ℝ))
        have hCont_unscale : Continuous unscale := by
          dsimp [unscale]
          fun_prop
        let O_good : Set (Fin N.n → ℝ) :=
          {z : Fin N.n → ℝ | 1 - α < z v_N ∧ dist (unscale z) z₀ < r₁}
        have hOpen_good : IsOpen O_good :=
          (isOpen_lt continuous_const (continuous_apply v_N)).inter
            (isOpen_lt (hCont_unscale.dist continuous_const) continuous_const)
        have hqα_good : q_α ∈ O_good := by
          refine ⟨?_, ?_⟩
          · change 1 - α < (1 - α) * ((Pi.single v_N (1 : ℝ) : Fin N.n → ℝ) v_N) + α * z₀ v_N
            rw [Pi.single_eq_same, mul_one]
            linarith [mul_pos hα_pos hz₀_vN_pos]
          · have hun : unscale q_α = z₀ := by
              dsimp [unscale, q_α]
              rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hα_pos), one_smul]
            rw [hun, dist_self]; exact hr₁_pos
        let K_bad : Set (Fin N.n → ℝ) := N.closedStar v_N \ O_good
        have hComp_bad : IsCompact K_bad := (hCompStar N v_N).diff hOpen_good
        have hClosed_Lbad : IsClosed (L_N '' K_bad) :=
          (hComp_bad.image L_N.continuous_of_finiteDimensional).isClosed
        have hNot_Lbad : α • p₀ ∉ L_N '' K_bad := by
          rintro ⟨z, ⟨hz_star, hz_not_good⟩, hz_eq⟩
          have hz_qα : z = q_α := hInj_N hz_star hqα_star (hz_eq.trans hLN_qα.symm)
          exact hz_not_good (hz_qα ▸ hqα_good)
        obtain ⟨δ₁, hδ₁_pos, hBall_δ₁⟩ :=
          Metric.isOpen_iff.mp hClosed_Lbad.isOpen_compl _ hNot_Lbad
        let δ : ℝ := min δ₁ (ε_N / 2)
        have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hεN_pos)
        let ε' : ℝ := δ / α
        have hε'_pos : 0 < ε' := div_pos hδ_pos hα_pos
        refine ⟨ε', hε'_pos, ?_⟩
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        have hαx_lt : ‖α • x‖ < δ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
          calc α * ‖x‖ < α * (δ / α) := mul_lt_mul_of_pos_left hx hα_pos
            _ = δ := mul_div_cancel₀ δ (ne_of_gt hα_pos)
        have hTarget_ballN : α • (p₀ + x) ∈ Metric.ball (0 : R3) ε_N := by
          rw [Metric.mem_ball, dist_zero_right, smul_add]
          have htri : ‖α • p₀ + α • x‖ ≤ ‖α • p₀‖ + ‖α • x‖ := norm_add_le _ _
          have hδ_le : δ ≤ ε_N / 2 := min_le_right _ _
          linarith
        have hTarget_not_bad : α • (p₀ + x) ∉ L_N '' K_bad := by
          apply hBall_δ₁
          rw [Metric.mem_ball, dist_eq_norm, smul_add, add_sub_cancel_left]
          exact lt_of_lt_of_le hαx_lt (min_le_left _ _)
        rcases hBall_N hTarget_ballN with ⟨z, hz_star, hz_LN⟩
        have hz_LN' : L_N z = α • (p₀ + x) := hz_LN
        have hz_good : z ∈ O_good := by
          by_contra hng
          exact hTarget_not_bad ⟨z, ⟨hz_star, hng⟩, hz_LN'⟩
        let w : Fin N.n → ℝ := unscale z
        have hw_carr : w ∈ N.carrier := by
          rcases hz_star with ⟨t, ht, hvN_t, hz_tet⟩
          refine ⟨t, ht, ?_, ?_, ?_⟩
          · intro i
            dsimp [w, unscale]
            by_cases hiv : i = v_N
            · subst hiv
              rw [Pi.single_eq_same, mul_one]
              exact mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (by linarith [hz_good.1])
            · rw [Pi.single_eq_of_ne hiv, mul_zero, sub_zero]
              exact mul_nonneg (inv_nonneg.mpr (le_of_lt hα_pos)) (hz_tet.1 i)
          · simp only [w, unscale, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hz_tet.2.1]; simp
            exact inv_mul_cancel₀ (ne_of_gt hα_pos)
          · intro i hi
            have hne : i ≠ v_N := fun h => hi (h ▸ hvN_t)
            simp [w, unscale, Pi.single_eq_of_ne hne, hz_tet.2.2 i hi]
        have hw_ball : w ∈ Metric.ball z₀ r₁ := hz_good.2
        rcases hBall_r₁ ⟨hw_ball, hw_carr⟩ with ⟨w', hw'_star, hw'_π⟩
        refine ⟨w', hw'_star, ?_⟩
        change sliceMap' w' = x
        rw [hSliceMap'_eq w' hw'_star, hw'_π]
        have hLN_w : L_N w = p₀ + x := by
          dsimp [w, unscale]
          rw [map_smul, map_sub, map_smul, hLN_evN, smul_zero, sub_zero, hz_LN',
            smul_smul, inv_mul_cancel₀ (ne_of_gt hα_pos), one_smul]
        rw [hLN_w, add_sub_cancel_left]

  
  refine ⟨hSlice_all, hSlice_origA, ?_⟩
  intro m' S_fam' ι_fam' hExt_all

  have hPreconnStar_N' : ∀ v : Fin N'.n, IsPreconnected (N'.closedStar v) := by
    intro v
    refine isPreconnected_of_forall (Pi.single v (1 : ℝ)) ?_
    rintro w ⟨t', ht', hv_t', hw_tet⟩
    refine ⟨zhSimplexCarrier N'.n (zhTetFinset t'), ?_, ?_, hw_tet,
      (hConvSimp N'.n (zhTetFinset t')).isPreconnected⟩
    · intro z hz
      exact ⟨t', ht', hv_t', hz⟩
    · refine ⟨fun i => ?_, by simp, fun i hi => ?_⟩
      · by_cases hiv : i = v <;> simp [hiv]
      · have hne : i ≠ v := fun h => hi (h ▸ hv_t')
        exact Pi.single_eq_of_ne hne _

  have hBdrySubCarr : N'.bdryCarrier ⊆ N'.carrier := by
    rintro w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    have hne : (N'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
      intro hnil; rw [hnil] at hlen1; simp at hlen1
    obtain ⟨t', ht'_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_filter.mp ht'_mem with ⟨ht', hsub_dec⟩
    have hf_sub : f ⊆ zhTetFinset t' := of_decide_eq_true hsub_dec
    exact ⟨t', ht', hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hBdry_iff : ∀ w ∈ N'.carrier, π' w ∈ N.bdryCarrier ↔ w ∈ N'.bdryCarrier := by
    intro w hw_c
    constructor
    · intro hπb
      rw [← hBdry_π'] at hπb
      rcases hπb with ⟨w_b, hw_b, hEq⟩
      have hw_eq : w_b = w := hInj_π' (hBdrySubCarr hw_b) hw_c hEq
      exact hw_eq ▸ hw_b
    · intro hwb
      rw [← hBdry_π']
      exact ⟨w, hwb, rfl⟩

  have hComp_N' : IsCompact N'.carrier := hCompMan N'
  have : CompactSpace ↥N'.carrier := isCompact_iff_compactSpace.mp hComp_N'
  let g_π : ↥N'.carrier → ↥N.carrier :=
    fun x => ⟨π' x.1, by rw [← hCarr_π']; exact ⟨x.1, x.2, rfl⟩⟩
  have hBij_gπ : Function.Bijective g_π := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hInj_π' x.2 y.2 (Subtype.ext_iff.mp hxy))
    · rintro ⟨z, hz⟩
      rw [← hCarr_π'] at hz
      rcases hz with ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hCont_gπ : Continuous g_π := (hCont_π'.comp continuous_subtype_val).subtype_mk _
  let e_π : ↥N'.carrier ≃ ↥N.carrier := Equiv.ofBijective g_π hBij_gπ
  have hCont_esymm : Continuous e_π.symm :=
    (show Continuous ⇑e_π from hCont_gπ).continuous_symm_of_equiv_compact_to_t2
  let π'_inv : (Fin N.n → ℝ) → (Fin N'.n → ℝ) :=
    fun z => if hz : z ∈ N.carrier then (e_π.symm ⟨z, hz⟩).1 else 0
  have hCont_inv : ContinuousOn π'_inv N.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq_res : N.carrier.domRestrict π'_inv = fun y : ↥N.carrier => (e_π.symm y).1 := by
      funext y; exact dif_pos y.2
    rw [hEq_res]
    exact continuous_subtype_val.comp hCont_esymm
  have hMaps_inv : Set.MapsTo π'_inv N.carrier N'.carrier := by
    intro z hz; dsimp [π'_inv]; rw [dif_pos hz]; exact (e_π.symm ⟨z, hz⟩).2
  have hLeft_inv : ∀ w ∈ N'.carrier, π'_inv (π' w) = w := by
    intro w hw
    have hz : π' w ∈ N.carrier := by rw [← hCarr_π']; exact ⟨w, hw, rfl⟩
    dsimp [π'_inv]
    rw [dif_pos hz]
    have hge : e_π ⟨w, hw⟩ = ⟨π' w, hz⟩ := rfl
    rw [← hge, e_π.symm_apply_apply]
  have hRight_inv : ∀ z ∈ N.carrier, π' (π'_inv z) = z := by
    intro z hz
    dsimp [π'_inv]
    rw [dif_pos hz]
    exact congrArg Subtype.val (e_π.apply_symm_apply ⟨z, hz⟩)

  obtain ⟨hExt1, hExt_disj, hExt_union, hExt_tris⟩ := hExt_all

  let bic_fam' : (j : Fin m') → (Fin (S_fam' j).n → ℝ) × ℝ → (Fin N'.n → ℝ) :=
    fun j q => π'_inv (B_all (π' (pbtcPushLinear (ι_fam' j) q.1), q.2))
  let U_pos' : Set (Fin N'.n → ℝ) := π' ⁻¹' U_pos_new ∩ N'.carrier
  let U_neg' : Set (Fin N'.n → ℝ) := π' ⁻¹' U_neg_new ∩ N'.carrier
  let U_in' : Set (Fin N'.n → ℝ) :=
    if U_pos = U_out ∧ U_neg = U_in then U_neg' else U_pos'
  let U_out' : Set (Fin N'.n → ℝ) :=
    if U_pos = U_out ∧ U_neg = U_in then U_pos' else U_neg'

  let S'_surf : Fin m' → Set (Fin N'.n → ℝ) :=
    fun j' => pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier
  let C_comp : Fin m' → Set (Fin N.n → ℝ) := fun j' => π' '' S'_surf j'

  have hS'_sub : ∀ j' : Fin m', S'_surf j' ⊆ π' ⁻¹' S_all ∩ N'.carrier := by
    intro j' w hw
    rw [← hExt_union]
    exact Set.mem_iUnion.mpr ⟨j', hw⟩

  have hCj'_sub : ∀ j' : Fin m', C_comp j' ⊆ S_all := by
    rintro j' _ ⟨w, hw, rfl⟩
    exact (hS'_sub j' hw).1

  have hComp_Cj' : ∀ j' : Fin m', IsCompact (C_comp j') := by
    intro j'
    exact ((hCompSurf (S_fam' j')).image
      (pbtcPushLinear (ι_fam' j')).continuous_of_finiteDimensional).image hCont_π'

  have hDisj_Cj' : ∀ i₁ i₂ : Fin m', i₁ ≠ i₂ → Disjoint (C_comp i₁) (C_comp i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have hw_eq : w₁ = w₂ := hInj_π' (hS'_sub i₁ hw₁).2 (hS'_sub i₂ hw₂).2 hEq.symm
    exact Set.disjoint_left.mp (hExt_disj i₁ i₂ hne) hw₁ (hw_eq ▸ hw₂)

  have hSall_sub_carr : S_all ⊆ N.carrier := by
    intro p hp
    rw [← hBall0 p hp]
    exact (hMaps_Ball ⟨hp, by norm_num, by norm_num⟩).1.1

  have hUnion_Cj' : (⋃ j' : Fin m', C_comp j') = S_all := by
    ext z
    simp only [C_comp, Set.mem_iUnion]
    constructor
    · rintro ⟨j', w, hw, rfl⟩
      exact (hS'_sub j' hw).1
    · intro hz
      have hz_c : z ∈ π' '' N'.carrier := by rw [hCarr_π']; exact hSall_sub_carr hz
      rcases hz_c with ⟨w, hw_c, rfl⟩
      have hw_sig : w ∈ ⋃ j' : Fin m', S'_surf j' := by
        rw [hExt_union]; exact ⟨hz, hw_c⟩
      rcases Set.mem_iUnion.mp hw_sig with ⟨j', hw_j'⟩
      exact ⟨j', w, hw_j', rfl⟩

  have hCl_compl_Cj' : ∀ j' : Fin m', IsClosed (S_all \ C_comp j') := by
    intro j'
    have hEq : S_all \ C_comp j' = ⋃ i ∈ Finset.univ.erase j', C_comp i := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hz_S, hz_not⟩
        rw [← hUnion_Cj'] at hz_S
        rcases Set.mem_iUnion.mp hz_S with ⟨i, hzi⟩
        refine ⟨i, ?_, hzi⟩
        intro hij; subst hij; exact hz_not hzi
      · rintro ⟨i, hne, hzi⟩
        exact ⟨hCj'_sub i hzi, fun hzj => Set.disjoint_left.mp (hDisj_Cj' i j' hne) hzi hzj⟩
    rw [hEq]
    exact (Finset.univ.erase j').finite_toSet.isClosed_biUnion
      fun i _ => (hComp_Cj' i).isClosed

  have hBic'_eval : ∀ (j' : Fin m') (q : (Fin (S_fam' j').n → ℝ) × ℝ),
      q ∈ (S_fam' j').carrier ×ˢ Set.Icc (-2 : ℝ) 2 →
      bic_fam' j' q ∈ N'.carrier \ N'.bdryCarrier ∧
      π' (bic_fam' j' q) = B_all (π' (pbtcPushLinear (ι_fam' j') q.1), q.2) ∧
      pecsLinEval u_N (π' (bic_fam' j' q)) ∈ Set.Ioo c_in c_out := by
    intro j' q hq
    have hp_Sall : π' (pbtcPushLinear (ι_fam' j') q.1) ∈ S_all :=
      hCj'_sub j' ⟨pbtcPushLinear (ι_fam' j') q.1, ⟨q.1, hq.1, rfl⟩, rfl⟩
    have hB_spec := @hMaps_Ball (π' (pbtcPushLinear (ι_fam' j') q.1), q.2) ⟨hp_Sall, hq.2⟩
    have hB_carr : B_all (π' (pbtcPushLinear (ι_fam' j') q.1), q.2) ∈ N.carrier := hB_spec.1.1
    have hπ_eq : π' (bic_fam' j' q) = B_all (π' (pbtcPushLinear (ι_fam' j') q.1), q.2) :=
      hRight_inv _ hB_carr
    have hbic_carr : bic_fam' j' q ∈ N'.carrier := hMaps_inv hB_carr
    have hbic_not_bdry : bic_fam' j' q ∉ N'.bdryCarrier := by
      intro hbdry
      exact hB_spec.1.2 (hπ_eq ▸ (hBdry_iff _ hbic_carr).mpr hbdry)
    exact ⟨⟨hbic_carr, hbic_not_bdry⟩, hπ_eq, hπ_eq ▸ hB_spec.2⟩

  have hBic'_img : ∀ (j' : Fin m') (I : Set ℝ), I ⊆ Set.Icc (-2 : ℝ) 2 →
      bic_fam' j' '' ((S_fam' j').carrier ×ˢ I) =
        π' ⁻¹' (B_all '' (C_comp j' ×ˢ I)) ∩ N'.carrier := by
    intro j' I hI
    ext w
    constructor
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      have hEv := hBic'_eval j' (u, s) ⟨hu, hI hs⟩
      refine ⟨?_, hEv.1.1⟩
      rw [Set.mem_preimage, hEv.2.1]
      exact ⟨(π' (pbtcPushLinear (ι_fam' j') u), s),
        ⟨⟨pbtcPushLinear (ι_fam' j') u, ⟨u, hu, rfl⟩, rfl⟩, hs⟩, rfl⟩
    · rintro ⟨⟨⟨p, s⟩, ⟨⟨w₀, ⟨u, hu, rfl⟩, rfl⟩, hs⟩, hBp⟩, hw_c⟩
      refine ⟨(u, s), ⟨hu, hs⟩, ?_⟩
      dsimp [bic_fam']
      rw [hBp]
      exact hLeft_inv w hw_c

  refine ⟨bic_fam', U_in', U_out', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hCl_Bin.preimage hCont_π').inter hComp_N'.isClosed
  · exact (hCl_Bout.preimage hCont_π').inter hComp_N'.isClosed
  · rw [Set.disjoint_left]
    rintro w ⟨hw_in, _⟩ ⟨hw_out, _⟩
    exact Set.disjoint_left.mp hDisj_B hw_in hw_out
  · ext w
    constructor
    · rintro (⟨hw_in, hw_c⟩ | ⟨hw_out, hw_c⟩)
      · exact (hBdry_iff w hw_c).mp (hUnion_B ▸ Or.inl hw_in)
      · exact (hBdry_iff w hw_c).mp (hUnion_B ▸ Or.inr hw_out)
    · intro hwb
      have hw_c : w ∈ N'.carrier := hBdrySubCarr hwb
      have hπb : π' w ∈ B_in ∪ B_out := hUnion_B.symm ▸ (hBdry_iff w hw_c).mpr hwb
      rcases hπb with hin | hout
      · exact Or.inl ⟨hin, hw_c⟩
      · exact Or.inr ⟨hout, hw_c⟩
  · obtain ⟨O_pos, O_neg, hOp_pos, hOp_neg, hEq_pos, hEq_neg⟩ := hOpenUNew23
    have hUpos'_eq : U_pos' = (π' ⁻¹' O_pos) ∩ N'.carrier := by
      ext w; simp only [U_pos', hEq_pos, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [← hCarr_π']; exact ⟨w, h2, rfl⟩⟩, h2⟩
    have hUneg'_eq : U_neg' = (π' ⁻¹' O_neg) ∩ N'.carrier := by
      ext w; simp only [U_neg', hEq_neg, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [← hCarr_π']; exact ⟨w, h2, rfl⟩⟩, h2⟩
    by_cases hbr : U_pos = U_out ∧ U_neg = U_in
    · refine ⟨π' ⁻¹' O_neg, π' ⁻¹' O_pos, hOp_neg.preimage hCont_π', hOp_pos.preimage hCont_π', ?_, ?_⟩
      · dsimp [U_in']; rw [if_pos hbr, hUneg'_eq]
      · dsimp [U_out']; rw [if_pos hbr, hUpos'_eq]
    · refine ⟨π' ⁻¹' O_pos, π' ⁻¹' O_neg, hOp_pos.preimage hCont_π', hOp_neg.preimage hCont_π', ?_, ?_⟩
      · dsimp [U_in']; rw [if_neg hbr, hUpos'_eq]
      · dsimp [U_out']; rw [if_neg hbr, hUneg'_eq]
  · have hDisj_pn : Disjoint U_pos' U_neg' := by
      rw [Set.disjoint_left]
      rintro w ⟨h1, _⟩ ⟨h2, _⟩
      exact Set.disjoint_left.mp hDisj_UNew h1 h2
    by_cases hbr : U_pos = U_out ∧ U_neg = U_in
    · dsimp [U_in', U_out']; rw [if_pos hbr, if_pos hbr]; exact hDisj_pn.symm
    · dsimp [U_in', U_out']; rw [if_neg hbr, if_neg hbr]; exact hDisj_pn
  · rw [hExt_union]
    have hCompl_pn : N'.carrier \ (π' ⁻¹' S_all ∩ N'.carrier) = U_pos' ∪ U_neg' := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, U_pos', U_neg']
      constructor
      · rintro ⟨hw_c, hnot⟩
        have hnotS : π' w ∉ S_all := fun hS => hnot ⟨hS, hw_c⟩
        have hπ_c : π' w ∈ N.carrier := by rw [← hCarr_π']; exact ⟨w, hw_c, rfl⟩
        have hmem_diff : π' w ∈ N.carrier \ S_all := ⟨hπ_c, hnotS⟩
        rw [hCompl_UNew] at hmem_diff
        rcases hmem_diff with hp | hn
        · exact Or.inl ⟨hp, hw_c⟩
        · exact Or.inr ⟨hn, hw_c⟩
      · rintro (⟨hp, hw_c⟩ | ⟨hn, hw_c⟩)
        · refine ⟨hw_c, fun ⟨hS, _⟩ => ?_⟩
          have : π' w ∈ N.carrier \ S_all := by rw [hCompl_UNew]; exact Or.inl hp
          exact this.2 hS
        · refine ⟨hw_c, fun ⟨hS, _⟩ => ?_⟩
          have : π' w ∈ N.carrier \ S_all := by rw [hCompl_UNew]; exact Or.inr hn
          exact this.2 hS
    rw [hCompl_pn]
    by_cases hbr : U_pos = U_out ∧ U_neg = U_in
    · dsimp [U_in', U_out']; rw [if_pos hbr, if_pos hbr, Set.union_comm]
    · dsimp [U_in', U_out']; rw [if_neg hbr, if_neg hbr]
  · rintro w ⟨hw_Bin, hw_c⟩
    have hπ_bdry : π' w ∈ N.bdryCarrier := hUnion_B ▸ Or.inl hw_Bin
    have hπ_Uin : π' w ∈ U_in := hSub_Bin hw_Bin
    by_cases hbr1 : U_pos = U_out ∧ U_neg = U_in
    · dsimp [U_in']; rw [if_pos hbr1]
      have hmem : π' w ∈ N.bdryCarrier ∩ U_neg := ⟨hπ_bdry, hbr1.2 ▸ hπ_Uin⟩
      rw [← hBdry_neg] at hmem
      exact ⟨hmem.2, hw_c⟩
    · have hbr2 : U_pos = U_in ∧ U_neg = U_out := hU_pair.resolve_left hbr1
      dsimp [U_in']; rw [if_neg hbr1]
      have hmem : π' w ∈ N.bdryCarrier ∩ U_pos := ⟨hπ_bdry, hbr2.1 ▸ hπ_Uin⟩
      rw [← hBdry_pos] at hmem
      exact ⟨hmem.2, hw_c⟩
  · rintro w ⟨hw_Bout, hw_c⟩
    have hπ_bdry : π' w ∈ N.bdryCarrier := hUnion_B ▸ Or.inr hw_Bout
    have hπ_Uout : π' w ∈ U_out := hSub_Bout hw_Bout
    by_cases hbr1 : U_pos = U_out ∧ U_neg = U_in
    · dsimp [U_out']; rw [if_pos hbr1]
      have hmem : π' w ∈ N.bdryCarrier ∩ U_pos := ⟨hπ_bdry, hbr1.1 ▸ hπ_Uout⟩
      rw [← hBdry_pos] at hmem
      exact ⟨hmem.2, hw_c⟩
    · have hbr2 : U_pos = U_in ∧ U_neg = U_out := hU_pair.resolve_left hbr1
      dsimp [U_out']; rw [if_neg hbr1]
      have hmem : π' w ∈ N.bdryCarrier ∩ U_neg := ⟨hπ_bdry, hbr2.2 ▸ hπ_Uout⟩
      rw [← hBdry_neg] at hmem
      exact ⟨hmem.2, hw_c⟩
  · intro j'
    obtain ⟨hOri', hPre', hInj_ι', hTri_tet'⟩ := hExt1 j'
    have hOpenC_pair := hOpenCol22 (C_comp j') (hCj'_sub j') (hComp_Cj' j').isClosed (hCl_compl_Cj' j')
    refine ⟨hOri', hPre', hInj_ι', hTri_tet', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · let pairMap : (Fin (S_fam' j').n → ℝ) × ℝ → (Fin N.n → ℝ) × ℝ :=
        fun q => (π' (pbtcPushLinear (ι_fam' j') q.1), q.2)
      have hCont_pair : Continuous pairMap :=
        (hCont_π'.comp ((pbtcPushLinear (ι_fam' j')).continuous_of_finiteDimensional.comp
          continuous_fst)).prodMk continuous_snd
      have hMaps_pair : Set.MapsTo pairMap
          ((S_fam' j').carrier ×ˢ Set.Icc (-2 : ℝ) 2)
          (S_all ×ˢ Set.Icc (-2 : ℝ) 2) :=
        fun q hq => ⟨hCj'_sub j' ⟨_, ⟨q.1, hq.1, rfl⟩, rfl⟩, hq.2⟩
      have hMaps_BN : Set.MapsTo B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) N.carrier :=
        fun r hr => (hMaps_Ball hr).1.1
      change ContinuousOn (π'_inv ∘ (B_all ∘ pairMap)) _
      exact hCont_inv.comp (hCont_Ball.comp hCont_pair.continuousOn hMaps_pair)
        (hMaps_BN.comp hMaps_pair)
    · intro q₁ hq₁ q₂ hq₂ hEq
      have hπ_eq : π' (bic_fam' j' q₁) = π' (bic_fam' j' q₂) := congrArg π' hEq
      rw [(hBic'_eval j' q₁ hq₁).2.1, (hBic'_eval j' q₂ hq₂).2.1] at hπ_eq
      have hp₁ : (π' (pbtcPushLinear (ι_fam' j') q₁.1), q₁.2) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
        ⟨hCj'_sub j' ⟨_, ⟨q₁.1, hq₁.1, rfl⟩, rfl⟩, hq₁.2⟩
      have hp₂ : (π' (pbtcPushLinear (ι_fam' j') q₂.1), q₂.2) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
        ⟨hCj'_sub j' ⟨_, ⟨q₂.1, hq₂.1, rfl⟩, rfl⟩, hq₂.2⟩
      have hPair_eq := hInj_Ball hp₁ hp₂ hπ_eq
      rcases Prod.mk.inj hPair_eq with ⟨hπu_eq, hs_eq⟩
      have hw₁_c : pbtcPushLinear (ι_fam' j') q₁.1 ∈ N'.carrier :=
        (hS'_sub j' ⟨q₁.1, hq₁.1, rfl⟩).2
      have hw₂_c : pbtcPushLinear (ι_fam' j') q₂.1 ∈ N'.carrier :=
        (hS'_sub j' ⟨q₂.1, hq₂.1, rfl⟩).2
      have hPush_eq : pbtcPushLinear (ι_fam' j') q₁.1 = pbtcPushLinear (ι_fam' j') q₂.1 :=
        hInj_π' hw₁_c hw₂_c hπu_eq
      have hu_eq : q₁.1 = q₂.1 := by
        ext k
        have hk := congrArg (fun w => w (ι_fam' j' k)) hPush_eq
        have hEval : ∀ u : Fin (S_fam' j').n → ℝ,
            (pbtcPushLinear (ι_fam' j') u) (ι_fam' j' k) = u k := by
          intro u
          change (∑ i : Fin (S_fam' j').n, u i • Pi.single (ι_fam' j' i) (1 : ℝ)) (ι_fam' j' k) = u k
          rw [Finset.sum_apply, Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            have hne : ι_fam' j' i ≠ ι_fam' j' k := fun h => hik (hInj_ι' h)
            simp [Pi.single_eq_of_ne hne.symm]
          · intro h; exact False.elim (h (Finset.mem_univ k))
        rw [hEval q₁.1, hEval q₂.1] at hk
        exact hk
      exact Prod.ext hu_eq hs_eq
    · intro q hq
      exact (hBic'_eval j' q hq).1
    · intro u hu
      have hp_S : π' (pbtcPushLinear (ι_fam' j') u) ∈ S_all :=
        hCj'_sub j' ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hw_c : pbtcPushLinear (ι_fam' j') u ∈ N'.carrier :=
        (hS'_sub j' ⟨u, hu, rfl⟩).2
      dsimp [bic_fam']
      rw [hBall0 _ hp_S]
      exact hLeft_inv _ hw_c
    · obtain ⟨O₁, hOp₁, hEq₁⟩ := hOpenC_pair.1
      refine ⟨π' ⁻¹' O₁, hOp₁.preimage hCont_π', ?_⟩
      rw [hBic'_img j' (Set.Ioo (-1 : ℝ) 1) (fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hw_O₁, hw_c⟩
        have hπ_c : π' w ∈ N.carrier := by rw [← hCarr_π']; exact ⟨w, hw_c, rfl⟩
        have hmem : π' w ∈ O₁ ∩ N.carrier := ⟨hw_O₁, hπ_c⟩
        rw [hEq₁] at hmem
        exact ⟨hmem, hw_c⟩
      · rintro ⟨hmem, hw_c⟩
        rw [← hEq₁] at hmem
        exact ⟨hmem.1, hw_c⟩
    · obtain ⟨O₂, hOp₂, hEq₂⟩ := hOpenC_pair.2
      refine ⟨π' ⁻¹' O₂, hOp₂.preimage hCont_π', ?_⟩
      rw [hBic'_img j' (Set.Ioo (-2 : ℝ) 2) (fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hw_O₂, hw_c⟩
        have hπ_c : π' w ∈ N.carrier := by rw [← hCarr_π']; exact ⟨w, hw_c, rfl⟩
        have hmem : π' w ∈ O₂ ∩ N.carrier := ⟨hw_O₂, hπ_c⟩
        rw [hEq₂] at hmem
        exact ⟨hmem, hw_c⟩
      · rintro ⟨hmem, hw_c⟩
        rw [← hEq₂] at hmem
        exact ⟨hmem.1, hw_c⟩
    · intro f hf
      let s : Finset (Fin N'.n) := (pbtcTriFinset f).image (ι_fam' j')
      obtain ⟨t', ht', hs_sub⟩ := hTri_tet' f hf
      have hs_ne : s.Nonempty :=
        ⟨ι_fam' j' f.1, Finset.mem_image.mpr ⟨f.1, by simp [pbtcTriFinset], rfl⟩⟩
      obtain ⟨t, ht, P_s, hPs_sub, hConv_Ps, hTri_Ps, _, hClos_Ps⟩ :=
        hRef6 t' ht' s hs_sub hs_ne
      let C_s : Set (Fin N.n → ℝ) := π' '' zhSimplexCarrier N'.n s
      have hClos_sub_tet : closure P_s ⊆ zhSimplexCarrier N.n (zhTetFinset t) :=
        closure_minimal hPs_sub (hCompSimp N.n (zhTetFinset t)).isClosed
      have hCs_sub_tet : C_s ⊆ zhSimplexCarrier N.n (zhTetFinset t) :=
        hClos_Ps.trans hClos_sub_tet
      have hConv_Cs : Convex ℝ C_s := (hConvSimp N'.n s).linear_image π'
      have hs_in_flat : s ∈ (List.finRange m').flatMap (fun i =>
          (S_fam' i).tris.map (fun g => (pbtcTriFinset g).image (ι_fam' i))) :=
        List.mem_flatMap.mpr ⟨j', List.mem_finRange j', List.mem_map.mpr ⟨f, hf, rfl⟩⟩
      have hSimp_s_sig : zhSimplexCarrier N'.n s ⊆ π' ⁻¹' S_all ∩ N'.carrier :=
        ((hExt_tris s).mp hs_in_flat).2.2
      have hCs_sub_Sall : C_s ⊆ S_all := by
        rintro _ ⟨w, hw_s, rfl⟩
        exact (hSimp_s_sig hw_s).1
      have hCs_sign : ∀ ℓ ∈ Λ, (∀ z ∈ C_s, pecsLinEval ℓ z ≤ 0) ∨ (∀ z ∈ C_s, 0 ≤ pecsLinEval ℓ z) := by
        intro ℓ hℓ
        have hCont_ℓ : Continuous (pecsLinEval ℓ) :=
          continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
        rcases hTri_Ps ℓ hℓ with hlt | heq | hgt
        · left
          have hSub : closure P_s ⊆ {z | pecsLinEval ℓ z ≤ 0} :=
            closure_minimal (fun z hz => le_of_lt (hlt z hz)) (isClosed_le hCont_ℓ continuous_const)
          exact fun z hz => hSub (hClos_Ps hz)
        · left
          have hSub : closure P_s ⊆ {z | pecsLinEval ℓ z ≤ 0} :=
            closure_minimal (fun z hz => le_of_eq (heq z hz)) (isClosed_le hCont_ℓ continuous_const)
          exact fun z hz => hSub (hClos_Ps hz)
        · right
          have hSub : closure P_s ⊆ {z | 0 ≤ pecsLinEval ℓ z} :=
            closure_minimal (fun z hz => le_of_lt (hgt z hz)) (isClosed_le continuous_const hCont_ℓ)
          exact fun z hz => hSub (hClos_Ps hz)
      have hVert_in_Cs : ∀ v_f ∈ pbtcTriFinset f,
          π' (Pi.single (ι_fam' j' v_f) (1 : ℝ)) ∈ C_s := by
        intro v_f hvf
        have hmem_s : ι_fam' j' v_f ∈ s := Finset.mem_image.mpr ⟨v_f, hvf, rfl⟩
        refine ⟨Pi.single (ι_fam' j' v_f) (1 : ℝ), ⟨fun i => ?_, by simp, fun i hi => ?_⟩, rfl⟩
        · by_cases hi : i = ι_fam' j' v_f <;> simp [hi]
        · have hne : i ≠ ι_fam' j' v_f := fun h => hi (h ▸ hmem_s)
          exact Pi.single_eq_of_ne hne _
      let p₀ : Fin N.n → ℝ := π' (Pi.single (ι_fam' j' f.1) (1 : ℝ))
      let p₁ : Fin N.n → ℝ := π' (Pi.single (ι_fam' j' f.2.1) (1 : ℝ))
      let p₂ : Fin N.n → ℝ := π' (Pi.single (ι_fam' j' f.2.2) (1 : ℝ))
      have hp₀_Cs : p₀ ∈ C_s := hVert_in_Cs f.1 (by simp [pbtcTriFinset])
      have hp₁_Cs : p₁ ∈ C_s := hVert_in_Cs f.2.1 (by simp [pbtcTriFinset])
      have hp₂_Cs : p₂ ∈ C_s := hVert_in_Cs f.2.2 (by simp [pbtcTriFinset])
      let ψ_N : R3 → (Fin N.n → ℝ) :=
        fun x => B_all ((1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂, x 2)
      have hPA_ψN : IsZHChartPAOn (pecsStdTriPrism3 (-2) 2) ψ_N :=
        hPA_Prism32 p₀ p₁ p₂ ⟨t, ht, C_s, hCs_sub_tet, hConv_Cs, hCs_sub_Sall,
          hp₀_Cs, hp₁_Cs, hp₂_Cs, hCs_sign⟩
      have hMaps_ψN : Set.MapsTo ψ_N (pecsStdTriPrism3 (-2) 2) N.carrier := by
        rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
        have hcomb_Cs : (1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂ ∈ C_s := by
          by_cases hx1_eq : x 1 = 1
          · have hx0_eq : x 0 = 0 := by linarith
            have h0_eq : 1 - x 0 - x 1 = 0 := by linarith
            rw [h0_eq, hx0_eq, hx1_eq, zero_smul, zero_smul, one_smul, add_zero, zero_add]
            exact hp₂_Cs
          · have hx1_lt : x 1 < 1 := lt_of_le_of_ne (by linarith) hx1_eq
            have hden_pos : 0 < 1 - x 1 := by linarith
            have hden_ne : (1 - x 1 : ℝ) ≠ 0 := ne_of_gt hden_pos
            let q_mid : Fin N.n → ℝ :=
              ((1 - x 0 - x 1) / (1 - x 1)) • p₀ + (x 0 / (1 - x 1)) • p₁
            have hq_Cs : q_mid ∈ C_s := by
              refine hConv_Cs hp₀_Cs hp₁_Cs (div_nonneg (by linarith) (le_of_lt hden_pos))
                (div_nonneg hx0 (le_of_lt hden_pos)) ?_
              field_simp; ring
            have hEq_comb : (1 - x 0 - x 1) • p₀ + x 0 • p₁ + x 1 • p₂ =
                (1 - x 1) • q_mid + x 1 • p₂ := by
              dsimp [q_mid]
              rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hden_ne, mul_div_cancel₀ _ hden_ne]
            rw [hEq_comb]
            exact hConv_Cs hq_Cs hp₂_Cs (le_of_lt hden_pos) hx1 (by ring)
        exact (hMaps_Ball ⟨hCs_sub_Sall hcomb_Cs, hlo, hhi⟩).1.1
      have hPushSingle : ∀ u_v : Fin (S_fam' j').n,
          pbtcPushLinear (ι_fam' j') (Pi.single u_v (1 : ℝ)) = Pi.single (ι_fam' j' u_v) (1 : ℝ) := by
        intro u_v; ext k
        change (∑ i : Fin (S_fam' j').n,
          ((Pi.single u_v (1 : ℝ) : Fin (S_fam' j').n → ℝ) i) • Pi.single (ι_fam' j' i) (1 : ℝ)) k = _
        rw [Finset.sum_eq_single u_v]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact False.elim (h (Finset.mem_univ u_v))
      have hFun_eq : (fun x : R3 => bic_fam' j' (pecsStdTriEmbed (S_fam' j').n f x, x 2)) =
          π'_inv ∘ ψ_N := by
        funext x
        dsimp [bic_fam', ψ_N, pecsStdTriEmbed, p₀, p₁, p₂]
        congr 2
        simp only [map_add, map_smul, hPushSingle]
      rw [hFun_eq]
      exact h_s1 N N' π' π'_inv (pecsStdTriPrism3 (-2) 2) ψ_N hCard4_N' hInj_π' hCarr_π'
        hCont_inv hLeft_inv hMaps_ψN hPA_ψN
    · intro s₀ hs₀
      have hs₀_bounds : -1 ≤ s₀ ∧ s₀ ≤ 1 := by
        rcases hs₀ with rfl | rfl | rfl <;> constructor <;> norm_num
      obtain ⟨hDisj_s₀, hStar_s₀⟩ := hCollarStars s₀ hs₀
      have hImg_sing := hBic'_img j' {s₀} (fun _ hs => by
        rcases Set.mem_singleton_iff.mp hs with rfl
        exact ⟨by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩)
      have hImg_band := hBic'_img j' (Set.Icc (s₀ - 1) (s₀ + 1))
        (fun _ hs => ⟨by linarith [hs.1, hs₀_bounds.1], by linarith [hs.2, hs₀_bounds.2]⟩)
      have hImg_half := hBic'_img j' (Set.Icc s₀ (s₀ + 1))
        (fun _ hs => ⟨by linarith [hs.1, hs₀_bounds.1], by linarith [hs.2, hs₀_bounds.2]⟩)
      refine ⟨?_, ?_⟩
      · intro t' ht'
        rw [hImg_sing]
        exact (hDisj_s₀ t' ht').mono_right (Set.inter_subset_inter_left _
          (Set.preimage_mono (Set.image_mono (Set.prod_mono (hCj'_sub j') Set.Subset.rfl))))
      · intro v hv
        rw [hImg_sing] at hv
        have hv_all : Pi.single v (1 : ℝ) ∈ π' ⁻¹' (B_all '' (S_all ×ˢ {s₀})) ∩ N'.carrier :=
          ⟨Set.image_mono (Set.prod_mono (hCj'_sub j') Set.Subset.rfl) hv.1, hv.2⟩
        obtain ⟨hSub_star_all, slicePos, hv0, hInj_sl, hZero_sl, hPos_sl, ε, hε_pos, hBall_sl⟩ :=
          hStar_s₀ v hv_all
        have hMaps_star_col : Set.MapsTo π' (N'.closedStar v)
            (B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2)) := by
          intro w hw
          have hSubI : Set.Icc (s₀ - 1) (s₀ + 1) ⊆ Set.Icc (-2 : ℝ) 2 :=
            fun _ hs => ⟨by linarith [hs.1, hs₀_bounds.1], by linarith [hs.2, hs₀_bounds.2]⟩
          exact Set.image_mono (Set.prod_mono Set.Subset.rfl hSubI) (hSub_star_all hw).1
        have hCont_pin : ContinuousOn (π_surf ∘ π') (N'.closedStar v) :=
          hCont_πsurf.comp hCont_π'.continuousOn hMaps_star_col
        let Img_star := (π_surf ∘ π') '' (N'.closedStar v)
        have hPre_Img : IsPreconnected Img_star := (hPreconnStar_N' v).image _ hCont_pin
        have hSub_Img : Img_star ⊆ C_comp j' ∪ (S_all \ C_comp j') := by
          rintro _ ⟨w, hw, rfl⟩
          rcases hMaps_star_col hw with ⟨⟨p, s⟩, hps, hBp⟩
          change π_surf (π' w) ∈ _
          rw [← hBp, (hInv_Ball _ hps).1]
          by_cases hpC : p ∈ C_comp j'
          · exact Or.inl hpC
          · exact Or.inr ⟨hps.1, hpC⟩
        have hDisj_Img : Img_star ∩ (C_comp j' ∩ (S_all \ C_comp j')) = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hzC, _, hzNotC⟩; exact hzNotC hzC
        have hDich_Img : Img_star ⊆ C_comp j' ∨ Img_star ⊆ S_all \ C_comp j' :=
          (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Img)
            (C_comp j') (S_all \ C_comp j') (hComp_Cj' j').isClosed (hCl_compl_Cj' j')
            hSub_Img hDisj_Img
        obtain ⟨t'_v, ht'_v, hv_in_tv⟩ := hVertTet_N' v
        have hev_star : Pi.single v (1 : ℝ) ∈ N'.closedStar v := by
          refine ⟨t'_v, ht'_v, hv_in_tv, fun i => ?_, by simp, fun i hi => ?_⟩
          · by_cases hiv : i = v <;> simp [hiv]
          · have hne : i ≠ v := fun h => hi (h ▸ hv_in_tv)
            exact Pi.single_eq_of_ne hne _
        rcases hv.1 with ⟨⟨v_pt, s_v⟩, ⟨hv_pt_C, hs_v⟩, hBv⟩
        have hsv0 : s_v = s₀ := hs_v
        rw [hsv0] at hBv
        have hv_pt_Img : v_pt ∈ Img_star := by
          refine ⟨Pi.single v (1 : ℝ), hev_star, ?_⟩
          change π_surf (π' (Pi.single v (1 : ℝ))) = v_pt
          rw [← hBv]
          exact (hInv_Ball (v_pt, s₀)
            ⟨hCj'_sub j' hv_pt_C, by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩).1
        have hImg_in_C : Img_star ⊆ C_comp j' := by
          rcases hDich_Img with hL | hR
          · exact hL
          · exfalso; exact (hR hv_pt_Img).2 hv_pt_C
        have hPin_iff : ∀ (I : Set ℝ), I ⊆ Set.Icc (-2 : ℝ) 2 → ∀ w ∈ N'.closedStar v,
            w ∈ π' ⁻¹' (B_all '' (S_all ×ˢ I)) ∩ N'.carrier ↔
              w ∈ π' ⁻¹' (B_all '' (C_comp j' ×ˢ I)) ∩ N'.carrier := by
          intro I hI w hw_star
          constructor
          · rintro ⟨⟨⟨p, s⟩, ⟨hp, hs⟩, hBp⟩, hw_c⟩
            have hp_C : p ∈ C_comp j' := by
              have hp_Img : p ∈ Img_star := by
                refine ⟨w, hw_star, ?_⟩
                change π_surf (π' w) = p
                rw [← hBp]
                exact (hInv_Ball (p, s) ⟨hp, hI hs⟩).1
              exact hImg_in_C hp_Img
            exact ⟨⟨(p, s), ⟨hp_C, hs⟩, hBp⟩, hw_c⟩
          · rintro ⟨h1, hw_c⟩
            exact ⟨Set.image_mono (Set.prod_mono (hCj'_sub j') Set.Subset.rfl) h1, hw_c⟩
        refine ⟨?_, slicePos, hv0, hInj_sl, ?_, ?_, ε, hε_pos, hBall_sl⟩
        · rw [hImg_band]
          intro w hw
          exact (hPin_iff _ (fun _ hs => ⟨by linarith [hs.1, hs₀_bounds.1],
            by linarith [hs.2, hs₀_bounds.2]⟩) w hw).mp (hSub_star_all hw)
        · intro w hw
          rw [hImg_sing, ← hPin_iff _ (fun _ hs => by
            rcases Set.mem_singleton_iff.mp hs with rfl
            exact ⟨by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩) w hw]
          exact hZero_sl w hw
        · intro w hw
          rw [hImg_half, ← hPin_iff _ (fun _ hs => ⟨by linarith [hs.1, hs₀_bounds.1],
            by linarith [hs.2, hs₀_bounds.2]⟩) w hw]
          exact hPos_sl w hw
  · intro j₁' j₂' hne
    rw [hBic'_img j₁' _ Set.Subset.rfl, hBic'_img j₂' _ Set.Subset.rfl, Set.disjoint_left]
    rintro w ⟨⟨⟨p₁, s₁⟩, ⟨hp₁, hs₁⟩, hBp₁⟩, _⟩ ⟨⟨⟨p₂, s₂⟩, ⟨hp₂, hs₂⟩, hBp₂⟩, _⟩
    have hpair := hInj_Ball ⟨hCj'_sub j₁' hp₁, hs₁⟩ ⟨hCj'_sub j₂' hp₂, hs₂⟩ (hBp₁.trans hBp₂.symm)
    have hp_eq : p₁ = p₂ := congrArg Prod.fst hpair
    exact Set.disjoint_left.mp (hDisj_Cj' j₁' j₂' hne) hp₁ (hp_eq ▸ hp₂)
  · intro j'
    obtain ⟨hOri', hPre', _, _⟩ := hExt1 j'
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil _ hOri'.1
    have hf₀_carr : Pi.single f₀.1 (1 : ℝ) ∈ (S_fam' j').carrier := by
      refine ⟨f₀, hf₀, fun i => ?_, by simp, fun i hi => ?_⟩
      · by_cases hi1 : i = f₀.1 <;> simp [hi1]
      · have hne : i ≠ f₀.1 := fun h => hi (by simp [h, pbtcTriFinset])
        exact Pi.single_eq_of_ne hne _
    have hCj'_ne : (C_comp j').Nonempty :=
      ⟨_, ⟨pbtcPushLinear (ι_fam' j') (Pi.single f₀.1 (1 : ℝ)), ⟨_, hf₀_carr, rfl⟩, rfl⟩⟩
    have hPre_Cj' : IsPreconnected (C_comp j') :=
      (hPre'.image _ (pbtcPushLinear (ι_fam' j')).continuous_of_finiteDimensional.continuousOn).image
        _ hCont_π'.continuousOn
    let S_orig : Fin m → Set (Fin N.n → ℝ) :=
      fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
    have hComp_Sorig : ∀ j : Fin m, IsCompact (S_orig j) :=
      fun j => (hCompSurf (S_fam j)).image (pbtcPushLinear (ι_fam j)).continuous_of_finiteDimensional
    have hDisj_Sorig : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (S_orig j₁) (S_orig j₂) := by
      intro j₁ j₂ hne
      have hSub_bic : ∀ j : Fin m, S_orig j ⊆ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
        rintro j _ ⟨u, hu, rfl⟩
        exact ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, (hSurf10_N j).2.2.2.2.2.2.2.1 u hu⟩
      exact (hDisj_bicN j₁ j₂ hne).mono (hSub_bic j₁) (hSub_bic j₂)
    let U_rest : Set (Fin N.n → ℝ) := ⋃ j ∈ Finset.univ.erase j_a, S_orig j
    have hCl_Urest : IsClosed U_rest :=
      (Finset.univ.erase j_a).finite_toSet.isClosed_biUnion fun j _ => (hComp_Sorig j).isClosed
    have hSub_X0_rest : C_comp j' ⊆ X_0 ∪ U_rest := by
      have := hCj'_sub j'
      rwa [hSall_union] at this
    have hEmpty_X0_rest : C_comp j' ∩ (X_0 ∩ U_rest) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hDisj_X0_rest, Set.inter_empty]
    have hDich_X0 : C_comp j' ⊆ X_0 ∨ C_comp j' ⊆ U_rest :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Cj') X_0 U_rest
        hComp_X0.isClosed hCl_Urest hSub_X0_rest hEmpty_X0_rest
    have hSide_Cj' :
        (∀ p ∈ C_comp j',
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_neg_new) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_pos_new)) ∨
        (∀ p ∈ C_comp j',
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_pos_new) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_neg_new)) := by
      rcases hDich_X0 with hInX0 | hInRest
      · exact Or.inl fun p hp => hSides_X0 p (hInX0 hp)
      · have hPinJ : ∀ (J : Finset (Fin m)), J ⊆ Finset.univ.erase j_a →
            C_comp j' ⊆ (⋃ j ∈ J, S_orig j) → ∃ j ∈ J, C_comp j' ⊆ S_orig j := by
          intro J
          induction J using Finset.induction_on with
          | empty =>
            intro _ hSubEmpty
            rcases hCj'_ne with ⟨z, hz⟩
            have := hSubEmpty hz
            simp at this
          | @insert j₀ J' hj₀_notin ih =>
            intro hJ_sub hSubIns
            have hJ'_sub : J' ⊆ Finset.univ.erase j_a :=
              fun j hj => hJ_sub (Finset.mem_insert_of_mem hj)
            let V_J' : Set (Fin N.n → ℝ) := ⋃ j ∈ J', S_orig j
            have hCl_VJ' : IsClosed V_J' :=
              J'.finite_toSet.isClosed_biUnion fun j _ => (hComp_Sorig j).isClosed
            have hSubU : C_comp j' ⊆ S_orig j₀ ∪ V_J' := by
              intro z hz
              have hz' := hSubIns hz
              simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hz'
              rcases hz' with ⟨j, rfl | hjJ', hzj⟩
              · exact Or.inl hzj
              · exact Or.inr (Set.mem_biUnion hjJ' hzj)
            have hDisj_j₀ : C_comp j' ∩ (S_orig j₀ ∩ V_J') = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, hzj₀, hzV⟩
              rcases Set.mem_iUnion₂.mp hzV with ⟨j, hjJ', hzj⟩
              have hne : j₀ ≠ j := fun h => hj₀_notin (h ▸ hjJ')
              exact Set.disjoint_left.mp (hDisj_Sorig j₀ j hne) hzj₀ hzj
            rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Cj')
                (S_orig j₀) V_J' (hComp_Sorig j₀).isClosed hCl_VJ' hSubU hDisj_j₀ with hL | hR
            · exact ⟨j₀, Finset.mem_insert_self j₀ J', hL⟩
            · obtain ⟨j, hjJ', hSub_j⟩ := ih hJ'_sub hR
              exact ⟨j, Finset.mem_insert_of_mem hjJ', hSub_j⟩
        obtain ⟨j, hj_er, hSub_j⟩ := hPinJ (Finset.univ.erase j_a) Finset.Subset.rfl hInRest
        have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hj_er).1
        rcases hSides_inact j hj_ne with h1 | h2
        · exact Or.inl fun p hp => h1 p (hSub_j hp)
        · exact Or.inr fun p hp => h2 p (hSub_j hp)
    have hLiftSide : ∀ (u : Fin (S_fam' j').n → ℝ) (hu : u ∈ (S_fam' j').carrier) (s : ℝ),
        s ∈ Set.Icc (-2 : ℝ) 2 →
        bic_fam' j' (u, s) ∈ N'.carrier ∧
        π' (bic_fam' j' (u, s)) = B_all (π' (pbtcPushLinear (ι_fam' j') u), s) ∧
        π' (pbtcPushLinear (ι_fam' j') u) ∈ C_comp j' := by
      intro u hu s hs
      have hEv := hBic'_eval j' (u, s) ⟨hu, hs⟩
      exact ⟨hEv.1.1, hEv.2.1, ⟨pbtcPushLinear (ι_fam' j') u, ⟨u, hu, rfl⟩, rfl⟩⟩
    by_cases hbr1 : U_pos = U_out ∧ U_neg = U_in
    · rcases hSide_Cj' with hA | hB
      · left
        intro u hu
        refine ⟨?_, ?_⟩
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨hs.1, by linarith [hs.2]⟩
          dsimp [U_in']; rw [if_pos hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hA _ hpC).1 s hs
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨by linarith [hs.1], hs.2⟩
          dsimp [U_out']; rw [if_pos hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hA _ hpC).2 s hs
      · right
        intro u hu
        refine ⟨?_, ?_⟩
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨hs.1, by linarith [hs.2]⟩
          dsimp [U_out']; rw [if_pos hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hB _ hpC).1 s hs
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨by linarith [hs.1], hs.2⟩
          dsimp [U_in']; rw [if_pos hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hB _ hpC).2 s hs
    · rcases hSide_Cj' with hA | hB
      · right
        intro u hu
        refine ⟨?_, ?_⟩
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨hs.1, by linarith [hs.2]⟩
          dsimp [U_out']; rw [if_neg hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hA _ hpC).1 s hs
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨by linarith [hs.1], hs.2⟩
          dsimp [U_in']; rw [if_neg hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hA _ hpC).2 s hs
      · left
        intro u hu
        refine ⟨?_, ?_⟩
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨hs.1, by linarith [hs.2]⟩
          dsimp [U_in']; rw [if_neg hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hB _ hpC).1 s hs
        · intro s hs
          obtain ⟨hc, hπ, hpC⟩ := hLiftSide u hu s ⟨by linarith [hs.1], hs.2⟩
          dsimp [U_out']; rw [if_neg hbr1]
          refine ⟨?_, hc⟩; rw [Set.mem_preimage, hπ]; exact (hB _ hpC).2 s hs
  · intro j' q hq
    exact (hBic'_eval j' q hq).2.2

