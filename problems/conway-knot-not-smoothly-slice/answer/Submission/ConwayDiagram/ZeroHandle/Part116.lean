import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part115

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ad_proper_slice_and_measure_step : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (a b : Fin K.n),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      ¬ (a ∈ Finset.univ.image v_r2_K ∪ Finset.univ.image v_r3_K ∧
         b ∈ Finset.univ.image v_r2_K ∪ Finset.univ.image v_r3_K) →
      (∀ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t → Disjoint (zhTetFinset t) X₀) →
      let K' := fc1iMidBisect K a b
      let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1iMidIncl LinearMap.id a b
      let σ_inv : (Fin K.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
        Fin.lastCases (2 * max 0 (min (z a) (z b)))
          (fun i => z i - (if i = a ∨ i = b then max 0 (min (z a) (z b)) else 0))
      (IsFC1CombMan3 K' ∧
        ∀ f' : Finset (Fin K'.n),
          K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) →
      (ContinuousOn σ_inv K.carrier ∧
        Set.MapsTo π K'.carrier K.carrier ∧
        Set.MapsTo σ_inv K.carrier K'.carrier ∧
        (∀ w' ∈ K'.carrier, σ_inv (π w') = w') ∧
        (∀ w ∈ K.carrier, π (σ_inv w) = w) ∧
        (∀ w' ∈ K'.carrier, w' ∈ K'.bdryCarrier ↔ π w' ∈ K.bdryCarrier)) →
      ((∀ i : Fin K.n, π (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
        π (Pi.single (Fin.last K.n) 1) =
          (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) →
      (∀ t' ∈ K'.tets, ∃ t ∈ K.tets, ∃ A_sub : R3 →ᵃ[ℝ] R3,
        π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
        (∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t) ∧
        A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
        (∀ u ∈ stdTetSet3, π (zhStdTetEmbed K'.n t' u) = zhStdTetEmbed K.n t (A_sub u))) →
      (∀ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        fc1iMapTet4 Fin.castSucc t ∈ K'.tets) →
      ((∀ t' ∈ K'.tets,
          Fin.last K.n ∈ zhTetFinset t' ∨
          ∃ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
            t' = fc1iMapTet4 Fin.castSucc t) ∧
        (∀ u v : Fin K.n,
          (∃ t' ∈ K'.tets, Fin.castSucc u ∈ zhTetFinset t' ∧ Fin.castSucc v ∈ zhTetFinset t') →
          (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t))) →
      let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := fc1iMidIncl ι_K a b
      let T_K'_m := K'.carrier ∩ π ⁻¹' T_K_m
      let T_K'_p := K'.carrier ∩ π ⁻¹' T_K_p
      let v_r2' : Fin 4 → Fin K'.n := Fin.castSucc ∘ v_r2_K
      let v_r3' : Fin 4 → Fin K'.n := Fin.castSucc ∘ v_r3_K
      let S_mid_K' := ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2')
      let X₀' : Finset (Fin K'.n) := X₀.image Fin.castSucc
      let ψ_K' := ψ_K ∘ π
      let y₂_K' := y₂_K ∘ π
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2' v_r3' X₀' ψ_K' y₂_K' ∧
      cut2CompMeasure K' X₀' = cut2CompMeasure K X₀ ∧
      (∀ C_star ∈ fc1SurfComps K X₀,
        C_star.image Fin.castSucc ∈ fc1SurfComps K' X₀' ∧
        cut2CompWeight K' X₀' (C_star.image Fin.castSucc) = cut2CompWeight K X₀ C_star ∧
        Set.MapsTo σ_inv
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star))))
          (surf2Carrier K'.n
            ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_star.image Fin.castSucc)))) ∧
        Set.MapsTo π
          (surf2Carrier K'.n
            ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_star.image Fin.castSucc))))
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star))))) :=
by
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K a b
    hSlice _hab hEdge hNotBothSh hDisjX0
  dsimp only [fc1iMidBisect]
  intro hManBdry hBij hSingle hParentSub hUnsplit hElimAdj
  let K_bis : ZHCombMan3 :=
    { n := K.n + 1
      tets := K.tets.flatMap (fun t =>
        if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
        else
          [fc1iMapTet4 Fin.castSucc t]) }
  let π : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1iMidIncl LinearMap.id a b
  let σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fun z =>
    Fin.lastCases (2 * max 0 (min (z a) (z b)))
      (fun i => z i - (if i = a ∨ i = b then max 0 (min (z a) (z b)) else 0))
  let ι_K' : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := fc1iMidIncl ι_K a b
  let T_K'_m : Set (Fin (K.n + 1) → ℝ) := K_bis.carrier ∩ π ⁻¹' T_K_m
  let T_K'_p : Set (Fin (K.n + 1) → ℝ) := K_bis.carrier ∩ π ⁻¹' T_K_p
  let v_r2' : Fin 4 → Fin (K.n + 1) := Fin.castSucc ∘ v_r2_K
  let v_r3' : Fin 4 → Fin (K.n + 1) := Fin.castSucc ∘ v_r3_K
  let S_mid_K' : Set (Fin (K.n + 1) → ℝ) :=
    ⋃ i : Fin 4, zhSimplexCarrier (K.n + 1) ((Finset.univ.erase i).image v_r2')
  let X₀' : Finset (Fin (K.n + 1)) := X₀.image Fin.castSucc
  let ψ_K' : (Fin (K.n + 1) → ℝ) → AddCircle (1 : ℝ) := ψ_K ∘ π
  let y₂_K' : (Fin (K.n + 1) → ℝ) → AddCircle (1 : ℝ) := y₂_K ∘ π
  change IsFC1CombMan3 K_bis ∧
    (∀ f' : Finset (Fin (K.n + 1)),
      K_bis.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) at hManBdry
  change ContinuousOn σ_inv K.carrier ∧
    Set.MapsTo π K_bis.carrier K.carrier ∧
    Set.MapsTo σ_inv K.carrier K_bis.carrier ∧
    (∀ w' ∈ K_bis.carrier, σ_inv (π w') = w') ∧
    (∀ w ∈ K.carrier, π (σ_inv w) = w) ∧
    (∀ w' ∈ K_bis.carrier, w' ∈ K_bis.bdryCarrier ↔ π w' ∈ K.bdryCarrier) at hBij
  change (∀ i : Fin K.n, π (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
    π (Pi.single (Fin.last K.n) 1) =
      (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 at hSingle
  change ∀ t' ∈ K_bis.tets, ∃ t ∈ K.tets, ∃ A_sub : R3 →ᵃ[ℝ] R3,
    π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
    (∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t) ∧
    A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
    (∀ u ∈ stdTetSet3, π (zhStdTetEmbed (K.n + 1) t' u) = zhStdTetEmbed K.n t (A_sub u)) at hParentSub
  change ∀ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
    fc1iMapTet4 Fin.castSucc t ∈ K_bis.tets at hUnsplit
  change (∀ t' ∈ K_bis.tets,
      Fin.last K.n ∈ zhTetFinset t' ∨
      ∃ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
        t' = fc1iMapTet4 Fin.castSucc t) ∧
    (∀ u v : Fin K.n,
      (∃ t' ∈ K_bis.tets, Fin.castSucc u ∈ zhTetFinset t' ∧ Fin.castSucc v ∈ zhTetFinset t') →
      (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t)) at hElimAdj
  change IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K_bis ι_K' T_K'_m T_K'_p S_mid_K' v_r2' v_r3' X₀' ψ_K' y₂_K' ∧
    cut2CompMeasure K_bis X₀' = cut2CompMeasure K X₀ ∧
    (∀ C_star ∈ fc1SurfComps K X₀,
      C_star.image Fin.castSucc ∈ fc1SurfComps K_bis X₀' ∧
      cut2CompWeight K_bis X₀' (C_star.image Fin.castSucc) = cut2CompWeight K X₀ C_star ∧
      Set.MapsTo σ_inv
        (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star))))
        (surf2Carrier (K.n + 1)
          ((fc1SurfTris K_bis X₀').filter (fun f => decide (f ⊆ C_star.image Fin.castSucc)))) ∧
      Set.MapsTo π
        (surf2Carrier (K.n + 1)
          ((fc1SurfTris K_bis X₀').filter (fun f => decide (f ⊆ C_star.image Fin.castSucc))))
        (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star)))))
  obtain ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
    _hFC1_K, hPre_K, hInj_K, hImg_K,
    hCl_m, hCl_p, _hCl_s,
    hDisj_mp, hDisj_ms, hDisj_ps,
    hBdry_K, hImg_m, hImg_p, hShell_K,
    hRef_M1, hSafe_K,
    hCont_ψ, hCont_y2, hPhi_y2, hHom_K,
    hSlab_m, hSlab_p, hZero_r3, hAffLift_K, hLoopRefl_K,
    hSurfVerts_K, hSurfLvl_K, hNo4_K, hZeroChord_K,
    hBdryVert_K, hBdryEdge_K, hBdryCarrSub_K,
    hCoorient_K, hLinks_K⟩ := hSlice
  obtain ⟨hInj_r2, hInj_r3, hNe_r23, hImg_r2, hImg_r3, hSmid_K_eq, hPatIn_K, hPatOnly_K⟩ := hShell_K
  obtain ⟨hCont_σ, hMaps_π, hMaps_σ, hLeft_σπ, hRight_πσ, hBdryIff_π⟩ := hBij

  have hg : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
    Fin.castSucc_injective K.n

  
  have hIotaEq : ∀ w' : Fin (K.n + 1) → ℝ, ι_K' w' = ι_K (π w') := by
    intro w'
    change fc1iMidIncl ι_K a b w' = ι_K (fc1iMidIncl LinearMap.id a b w')
    simp only [fc1iMidIncl, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      map_add, map_sum, map_smul]

  have hIotaComp : (ι_K' : (Fin (K.n + 1) → ℝ) → (Fin W₁₁.n → ℝ)) = ι_K ∘ π :=
    funext hIotaEq

  have hPiZeroLast : ∀ w' : Fin (K.n + 1) → ℝ, w' (Fin.last K.n) = 0 →
      ∀ i : Fin K.n, π w' i = w' (Fin.castSucc i) := by
    intro w' hw0 i
    change (fc1iMidIncl LinearMap.id a b w') i = w' (Fin.castSucc i)
    simp only [fc1iMidIncl, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      hw0, zero_smul, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

  have hSigmaZeroAB : ∀ z : Fin K.n → ℝ,
      (∀ i : Fin K.n, 0 ≤ z i) → (z a = 0 ∨ z b = 0) →
      σ_inv z (Fin.last K.n) = 0 ∧ ∀ i : Fin K.n, σ_inv z (Fin.castSucc i) = z i := by
    intro z _ hab0
    have htheta : max 0 (min (z a) (z b)) = 0 := by
      apply max_eq_left
      rcases hab0 with hza | hzb
      · rw [hza]; exact min_le_left 0 (z b)
      · rw [hzb]; exact min_le_right (z a) 0
    refine ⟨?_, fun i => ?_⟩
    · dsimp only [σ_inv]
      rw [Fin.lastCases_last, htheta, mul_zero]
    · dsimp only [σ_inv]
      rw [Fin.lastCases_castSucc, htheta, ite_self, sub_zero]

  have hSimpMono : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)},
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hsub w ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i (fun his₁ => hi (hsub his₁))⟩

  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f t
    simp [fc1iMapTet4, zhTetFinset]

  have hBisectParent : ∀ t' ∈ K_bis.tets, ∃ t ∈ K.tets,
      (∀ y : Fin K.n, Fin.castSucc y ∈ zhTetFinset t' → y ∈ zhTetFinset t) ∧
      ((a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∨
       (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t)) := by
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
    refine ⟨t, ht, ?_, ?_⟩
    · intro y hy
      have hRepCast : ∀ (c x : Fin K.n), fc1iRepVert c x = Fin.castSucc y → x = y := by
        intro c x
        unfold fc1iRepVert
        split_ifs with hxc
        · intro hEq; exact absurd hEq.symm (Fin.castSucc_ne_last y)
        · intro hEq; exact hg hEq
      split_ifs at ht'_in with hab_t
      · rcases List.mem_cons.mp ht'_in with hEq | ht'_in2
        · rw [hEq, hMapTetFinset] at hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
          exact (hRepCast _ x hxy) ▸ hx
        · rw [List.mem_singleton.mp ht'_in2, hMapTetFinset] at hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
          exact (hRepCast _ x hxy) ▸ hx
      · rw [List.mem_singleton.mp ht'_in, hMapTetFinset] at hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
        exact (hg hxy) ▸ hx
    · split_ifs at ht'_in with hab_t
      · exact Or.inl hab_t
      · exact Or.inr ⟨hab_t, List.mem_singleton.mp ht'_in⟩

  have hBdrySubCarr : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hpos : 0 < (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by omega
    obtain ⟨t, ht_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨ht_mem, hf_sub⟩ := List.mem_filter.mp ht_filt
    exact ⟨t, ht_mem, hSimpMono (of_decide_eq_true hf_sub) hw_f⟩

  have hSigmaImgCarr : σ_inv '' K.carrier = K_bis.carrier := by
    apply Set.Subset.antisymm
    · exact Set.mapsTo_iff_image_subset.mp hMaps_σ
    · intro w' hw'
      exact ⟨π w', hMaps_π hw', hLeft_σπ w' hw'⟩

  have hPiImgCarr : π '' K_bis.carrier = K.carrier := by
    apply Set.Subset.antisymm
    · exact Set.mapsTo_iff_image_subset.mp hMaps_π
    · intro w hw
      exact ⟨σ_inv w, hMaps_σ hw, hRight_πσ w hw⟩

  have hCont_π : Continuous π := by
    change Continuous (fun w' : Fin (K.n + 1) → ℝ =>
      (∑ i : Fin K.n, w' (Fin.castSucc i) • Pi.single i (1 : ℝ)) +
      w' (Fin.last K.n) • ((1 / 2 : ℝ) • Pi.single a (1 : ℝ) + (1 / 2 : ℝ) • Pi.single b (1 : ℝ)))
    exact (continuous_finsetSum Finset.univ (fun i _ =>
      (continuous_apply (Fin.castSucc i)).smul continuous_const)).add
      ((continuous_apply (Fin.last K.n)).smul continuous_const)

  have hClosedSimp : ∀ (N : ℕ) (s : Finset (Fin N)), IsClosed (zhSimplexCarrier N s) := by
    intro N s
    have hEq : zhSimplexCarrier N s =
        (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
        {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
        (⋂ i : Fin N, if i ∈ s then Set.univ else {w : Fin N → ℝ | w i = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun i => ?_⟩
        by_cases his : i ∈ s
        · simp [his]
        · simp [his, h3 i his]
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun i his => ?_⟩
        have hi := h3 i
        simp [his] at hi
        exact hi
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases his : i ∈ s
    · simp [his, isClosed_univ]
    · simp [his, isClosed_eq (continuous_apply i) continuous_const]

  have hClosedCarr : IsClosed K_bis.carrier := by
    suffices hL : ∀ L : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
        IsClosed {w : Fin (K.n + 1) → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset t)} from
      hL K_bis.tets
    intro L
    induction L with
    | nil =>
      convert isClosed_empty
      ext w; simp
    | cons hd tl ih =>
      have hEq : {w : Fin (K.n + 1) → ℝ | ∃ t ∈ hd :: tl, w ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset t)} =
          zhSimplexCarrier (K.n + 1) (zhTetFinset hd) ∪
          {w : Fin (K.n + 1) → ℝ | ∃ t ∈ tl, w ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset t)} := by
        ext w; simp [or_and_right, exists_or]
      rw [hEq]
      exact (hClosedSimp (K.n + 1) (zhTetFinset hd)).union ih

  
  let V_shell : Finset (Fin K.n) := Finset.univ.image v_r2_K ∪ Finset.univ.image v_r3_K
  let shellTetK : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      (Fin K.n × Fin K.n × Fin K.n × Fin K.n) := fun pat =>
    (if pat.2.2.2.2.1 then v_r2_K pat.1 else v_r3_K pat.1,
     if pat.2.2.2.2.2.1 then v_r2_K pat.2.1 else v_r3_K pat.2.1,
     if pat.2.2.2.2.2.2.1 then v_r2_K pat.2.2.1 else v_r3_K pat.2.2.1,
     if pat.2.2.2.2.2.2.2 then v_r2_K pat.2.2.2.1 else v_r3_K pat.2.2.2.1)

  have hShellTetSub : ∀ pat, zhTetFinset (shellTetK pat) ⊆ V_shell := by
    intro pat v hv
    have hSlot : ∀ (cond : Bool) (idx : Fin 4),
        (if cond then v_r2_K idx else v_r3_K idx) ∈ V_shell := by
      intro cond idx
      cases cond
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
    simp only [shellTetK, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact hSlot _ _

  have hShellTetUnsplit : ∀ pat ∈ wtShell12Pattern,
      fc1iMapTet4 Fin.castSucc (shellTetK pat) ∈ K_bis.tets := by
    intro pat hpat
    apply hUnsplit (shellTetK pat) (hPatIn_K pat hpat)
    intro ⟨ha_in, hb_in⟩
    exact hNotBothSh ⟨hShellTetSub pat ha_in, hShellTetSub pat hb_in⟩

  have hSmidPull : S_mid_K' = K_bis.carrier ∩ π ⁻¹' S_mid_K := by
    ext w'
    constructor
    · intro hw'
      rw [Set.mem_iUnion] at hw'
      rcases hw' with ⟨i, hw'_fi⟩
      let F_i : Finset (Fin K.n) := (Finset.univ.erase i).image v_r2_K
      have hFi_img : (Finset.univ.erase i).image v_r2' = F_i.image Fin.castSucc := by
        dsimp [F_i, v_r2']
        rw [Finset.image_image]
      rw [hFi_img] at hw'_fi
      have hPatCover : ∃ pat ∈ wtShell12Pattern, F_i ⊆ zhTetFinset (shellTetK pat) := by
        fin_cases i
        · refine ⟨(1, 1, 3, 2, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          fin_cases j <;> simp at hj ⊢ <;> simp [shellTetK, zhTetFinset]
        · refine ⟨(0, 0, 2, 3, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          fin_cases j <;> simp at hj ⊢ <;> simp [shellTetK, zhTetFinset]
        · refine ⟨(0, 0, 3, 1, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          fin_cases j <;> simp at hj ⊢ <;> simp [shellTetK, zhTetFinset]
        · refine ⟨(0, 0, 1, 2, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          fin_cases j <;> simp at hj ⊢ <;> simp [shellTetK, zhTetFinset]
      obtain ⟨pat_i, hpat_i, hFi_sub⟩ := hPatCover
      have hw'_carr : w' ∈ K_bis.carrier := by
        refine ⟨fc1iMapTet4 Fin.castSucc (shellTetK pat_i), hShellTetUnsplit pat_i hpat_i, ?_⟩
        refine hSimpMono ?_ hw'_fi
        rw [hMapTetFinset]
        exact Finset.image_subset_image hFi_sub
      have hw'_last : w' (Fin.last K.n) = 0 := by
        apply hw'_fi.2.2 (Fin.last K.n)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        exact Fin.castSucc_ne_last k hk
      have hπ_eval : ∀ k : Fin K.n, π w' k = w' (Fin.castSucc k) := hPiZeroLast w' hw'_last
      have hπ_in_Fi : π w' ∈ zhSimplexCarrier K.n F_i := by
        refine ⟨fun k => ?_, ?_, fun k hk_not => ?_⟩
        · rw [hπ_eval k]; exact hw'_fi.1 (Fin.castSucc k)
        · have hsum := hw'_fi.2.1
          rw [Fin.sum_univ_castSucc, hw'_last, add_zero] at hsum
          rw [Finset.sum_congr rfl (fun k _ => hπ_eval k)]
          exact hsum
        · rw [hπ_eval k]
          apply hw'_fi.2.2 (Fin.castSucc k)
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxk⟩
          exact hk_not ((hg hxk) ▸ hx)
      refine ⟨hw'_carr, ?_⟩
      rw [Set.mem_preimage, hSmid_K_eq, Set.mem_iUnion]
      exact ⟨i, hπ_in_Fi⟩
    · rintro ⟨hw'_carr, hw'_pre⟩
      rw [Set.mem_preimage, hSmid_K_eq, Set.mem_iUnion] at hw'_pre
      rcases hw'_pre with ⟨i, hπ_fi⟩
      let F_i : Finset (Fin K.n) := (Finset.univ.erase i).image v_r2_K
      have hFi_sub_sh : F_i ⊆ V_shell := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hab0 : π w' a = 0 ∨ π w' b = 0 := by
        by_cases ha_fi : a ∈ F_i
        · right
          apply hπ_fi.2.2 b
          intro hb_fi
          exact hNotBothSh ⟨hFi_sub_sh ha_fi, hFi_sub_sh hb_fi⟩
        · left
          exact hπ_fi.2.2 a ha_fi
      obtain ⟨hσ_last, hσ_cast⟩ := hSigmaZeroAB (π w') hπ_fi.1 hab0
      have hσ_eq : σ_inv (π w') = w' := hLeft_σπ w' hw'_carr
      rw [hσ_eq] at hσ_last hσ_cast
      rw [Set.mem_iUnion]
      refine ⟨i, ?_⟩
      have hFi_img : (Finset.univ.erase i).image v_r2' = F_i.image Fin.castSucc := by
        dsimp [F_i, v_r2']
        rw [Finset.image_image]
      rw [hFi_img]
      refine ⟨fun j => ?_, ?_, fun j hj_not => ?_⟩
      · refine Fin.lastCases ?_ ?_ j
        · rw [hσ_last]
        · intro k; rw [hσ_cast k]; exact hπ_fi.1 k
      · rw [Fin.sum_univ_castSucc, hσ_last, add_zero,
          Finset.sum_congr rfl (fun k _ => hσ_cast k)]
        exact hπ_fi.2.1
      · revert hj_not
        refine Fin.lastCases ?_ ?_ j
        · intro _; exact hσ_last
        · intro k hk_not
          rw [hσ_cast k]
          exact hπ_fi.2.2 k (fun hk_in => hk_not (Finset.mem_image_of_mem Fin.castSucc hk_in))

  have hShell' : wtHasOuterShell12 W₁₁ K_bis t₀ ι_K' S_mid_K' r₂ r₃ v_r2' v_r3' := by
    have hMapSlot : ∀ (cond : Bool) (idx : Fin 4),
        (if cond then v_r2' idx else v_r3' idx) =
          Fin.castSucc (if cond then v_r2_K idx else v_r3_K idx) := by
      intro cond idx; cases cond <;> rfl
    refine ⟨hg.comp hInj_r2, hg.comp hInj_r3,
      fun i j h => hNe_r23 i j (hg h),
      fun j => by
        dsimp only [v_r2', Function.comp_apply]
        rw [hIotaEq, hSingle.1 (v_r2_K j), hImg_r2 j],
      fun j => by
        dsimp only [v_r3', Function.comp_apply]
        rw [hIotaEq, hSingle.1 (v_r3_K j), hImg_r3 j],
      rfl, ?_, ?_⟩
    · intro pat hpat
      dsimp only
      have hEq : (if pat.2.2.2.2.1 then v_r2' pat.1 else v_r3' pat.1,
                  if pat.2.2.2.2.2.1 then v_r2' pat.2.1 else v_r3' pat.2.1,
                  if pat.2.2.2.2.2.2.1 then v_r2' pat.2.2.1 else v_r3' pat.2.2.1,
                  if pat.2.2.2.2.2.2.2 then v_r2' pat.2.2.2.1 else v_r3' pat.2.2.2.1) =
          fc1iMapTet4 Fin.castSucc (shellTetK pat) := by
        simp only [fc1iMapTet4, shellTetK, hMapSlot]
      rw [hEq]
      exact hShellTetUnsplit pat hpat
    · intro t' ht' ⟨j, hj⟩
      obtain ⟨t, ht, hVertBack, hDich⟩ := hBisectParent t' ht'
      have hj_t : v_r2_K j ∈ zhTetFinset t := hVertBack (v_r2_K j) hj
      obtain ⟨pat, hpat, ht_eq⟩ := hPatOnly_K t ht ⟨j, hj_t⟩
      have ht_sh : t = shellTetK pat := ht_eq
      rcases hDich with ⟨ha_t, hb_t⟩ | ⟨_, ht'_eq⟩
      · exfalso
        rw [ht_sh] at ha_t hb_t
        exact hNotBothSh ⟨hShellTetSub pat ha_t, hShellTetSub pat hb_t⟩
      · refine ⟨pat, hpat, ?_⟩
        dsimp only
        rw [ht'_eq, ht_sh]
        simp only [fc1iMapTet4, shellTetK, hMapSlot]

  
  obtain ⟨t_ab, ht_ab, ha_tab, hb_tab⟩ := hEdge
  have hDisj_tab : Disjoint (zhTetFinset t_ab) X₀ := hDisjX0 t_ab ht_ab ⟨ha_tab, hb_tab⟩
  have ha_not_X0 : a ∉ X₀ := Finset.disjoint_left.mp hDisj_tab ha_tab
  have hb_not_X0 : b ∉ X₀ := Finset.disjoint_left.mp hDisj_tab hb_tab

  have hX0'_tet : ∀ t' ∈ K_bis.tets, (zhTetFinset t' ∩ X₀').Nonempty →
      ∃ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
        t' = fc1iMapTet4 Fin.castSucc t ∧ (zhTetFinset t ∩ X₀).Nonempty := by
    intro t' ht' ⟨v', hv'⟩
    obtain ⟨hv'_t', hv'_X0'⟩ := Finset.mem_inter.mp hv'
    rcases Finset.mem_image.mp hv'_X0' with ⟨x, hx_X0, rfl⟩
    obtain ⟨t, ht, hVertBack, hDich⟩ := hBisectParent t' ht'
    have hx_t : x ∈ zhTetFinset t := hVertBack x hv'_t'
    rcases hDich with hab_t | ⟨hnot_ab, ht'_eq⟩
    · exfalso
      exact Finset.disjoint_left.mp (hDisjX0 t ht hab_t) hx_t hx_X0
    · exact ⟨t, ht, hnot_ab, ht'_eq, ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx_X0⟩⟩⟩

  let tris := fc1SurfTris K X₀
  let tris' := fc1SurfTris K_bis X₀'

  have hTrisSubX0 : ∀ f ∈ tris, f ⊆ X₀ := by
    intro f hf
    exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).1

  have hPerm : List.Perm tris' (tris.map (fun f => f.image Fin.castSucc)) := by
    have hNodup' : tris'.Nodup := (Finset.nodup_toList _).filter _
    have hNodup : (tris.map (fun f => f.image Fin.castSucc)).Nodup :=
      ((Finset.nodup_toList _).filter _).map (Finset.image_injective hg)
    rw [List.perm_ext_iff_of_nodup hNodup' hNodup]
    intro f'
    constructor
    · intro hf'
      obtain ⟨hf'_pow, hf'_tet⟩ := List.mem_filter.mp hf'
      obtain ⟨hf'_sub, hf'_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf'_pow)
      obtain ⟨t', ht', hf'_t'⟩ := of_decide_eq_true hf'_tet
      obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by omega : 0 < f'.card)
      obtain ⟨t, ht, _, ht'_eq, _⟩ :=
        hX0'_tet t' ht' ⟨v', Finset.mem_inter.mpr ⟨hf'_t' hv', hf'_sub hv'⟩⟩
      obtain ⟨f, hf_sub, rfl⟩ := Finset.subset_image_iff.mp hf'_sub
      have hf_card : f.card = 3 := (Finset.card_image_of_injective f hg).symm.trans hf'_card
      rw [ht'_eq, hMapTetFinset] at hf'_t'
      have hf_t : f ⊆ zhTetFinset t := (Finset.image_subset_image_iff hg).mp hf'_t'
      refine List.mem_map.mpr ⟨f, ?_, rfl⟩
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf_sub, hf_card⟩),
        decide_eq_true ⟨t, ht, hf_t⟩⟩
    · intro hf'_map
      rcases List.mem_map.mp hf'_map with ⟨f, hf, rfl⟩
      obtain ⟨hf_pow, hf_tet⟩ := List.mem_filter.mp hf
      obtain ⟨hf_sub, hf_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)
      obtain ⟨t, ht, hf_t⟩ := of_decide_eq_true hf_tet
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
      have hnot_ab : ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) := by
        intro hab_t
        exact Finset.disjoint_left.mp (hDisjX0 t ht hab_t) (hf_t hx) (hf_sub hx)
      have ht' : fc1iMapTet4 Fin.castSucc t ∈ K_bis.tets := hUnsplit t ht hnot_ab
      have hf'_sub : f.image Fin.castSucc ⊆ X₀' := Finset.image_subset_image hf_sub
      have hf'_card : (f.image Fin.castSucc).card = 3 := by
        rw [Finset.card_image_of_injective f hg, hf_card]
      have hf'_t' : f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
        rw [hMapTetFinset]
        exact Finset.image_subset_image hf_t
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr
        (Finset.mem_powersetCard.mpr ⟨hf'_sub, hf'_card⟩),
        decide_eq_true ⟨_, ht', hf'_t'⟩⟩

  have hSimplexMaps : ∀ s : Finset (Fin K.n), s ⊆ X₀ →
      Set.MapsTo σ_inv (simplexCarrier K.n s) (simplexCarrier (K.n + 1) (s.image Fin.castSucc)) ∧
      Set.MapsTo π (simplexCarrier (K.n + 1) (s.image Fin.castSucc)) (simplexCarrier K.n s) := by
    intro s hs
    refine ⟨fun w hw => ?_, fun w' hw' => ?_⟩
    · have hwa : w a = 0 := hw.2.2 a (fun ha_s => ha_not_X0 (hs ha_s))
      obtain ⟨hσ_last, hσ_cast⟩ := hSigmaZeroAB w hw.1 (Or.inl hwa)
      refine ⟨fun j => ?_, ?_, fun j hj_not => ?_⟩
      · refine Fin.lastCases ?_ ?_ j
        · rw [hσ_last]
        · intro i; rw [hσ_cast i]; exact hw.1 i
      · change (∑ j : Fin (K.n + 1), σ_inv w j) = 1
        rw [Fin.sum_univ_castSucc (f := σ_inv w), hσ_last, add_zero,
          Finset.sum_congr rfl (fun i _ => hσ_cast i)]
        exact hw.2.1
      · revert hj_not
        refine Fin.lastCases ?_ ?_ j
        · intro _; exact hσ_last
        · intro i hi_not
          rw [hσ_cast i]
          exact hw.2.2 i (fun hi_s => hi_not (Finset.mem_image_of_mem Fin.castSucc hi_s))
    · have hw'_last : w' (Fin.last K.n) = 0 := by
        apply hw'.2.2 (Fin.last K.n)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      have hπ_eval : ∀ i : Fin K.n, π w' i = w' (Fin.castSucc i) := hPiZeroLast w' hw'_last
      refine ⟨fun i => ?_, ?_, fun i hi_not => ?_⟩
      · rw [hπ_eval i]; exact hw'.1 (Fin.castSucc i)
      · have hsum := hw'.2.1
        rw [Fin.sum_univ_castSucc, hw'_last, add_zero] at hsum
        rw [Finset.sum_congr rfl (fun i _ => hπ_eval i)]
        exact hsum
      · rw [hπ_eval i]
        apply hw'.2.2 (Fin.castSucc i)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hxi⟩
        exact hi_not ((hg hxi) ▸ hx)

  
  have hPermFiltSub : ∀ (L : List (Finset (Fin K.n))) (L' : List (Finset (Fin (K.n + 1)))),
      List.Perm L' (L.map (fun f => f.image Fin.castSucc)) →
      ∀ s : Finset (Fin K.n),
        (L'.filter (fun f' => decide (s.image Fin.castSucc ⊆ f'))).length =
          (L.filter (fun f => decide (s ⊆ f))).length := by
    intro L L' hP s
    rw [(hP.filter _).length_eq, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr (fun f _ => ?_)
    simp only [Function.comp_apply, decide_eq_decide]
    exact Finset.image_subset_image_iff hg

  have hPermVerts : ∀ (L : List (Finset (Fin K.n))) (L' : List (Finset (Fin (K.n + 1)))),
      List.Perm L' (L.map (fun f => f.image Fin.castSucc)) →
      surf2Verts (K.n + 1) L' = (surf2Verts K.n L).image Fin.castSucc := by
    intro L L' hP
    ext v'
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨f', hf', hv'⟩
      rcases List.mem_map.mp (hP.mem_iff.mp hf') with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact ⟨v, ⟨f, hf, hv⟩, rfl⟩
    · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
      exact ⟨f.image Fin.castSucc, hP.mem_iff.mpr (List.mem_map_of_mem hf),
        Finset.mem_image_of_mem Fin.castSucc hv⟩

  have hPermEdges : ∀ (L : List (Finset (Fin K.n))) (L' : List (Finset (Fin (K.n + 1)))),
      List.Perm L' (L.map (fun f => f.image Fin.castSucc)) →
      surf2Edges (K.n + 1) L' = (surf2Edges K.n L).image (fun e => e.image Fin.castSucc) := by
    intro L L' hP
    ext e'
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨he'_card, f', hf', he'_sub⟩
      rcases List.mem_map.mp (hP.mem_iff.mp hf') with ⟨f, hf, rfl⟩
      obtain ⟨e, he_sub, rfl⟩ := Finset.subset_image_iff.mp he'_sub
      have he_card : e.card = 2 := (Finset.card_image_of_injective e hg).symm.trans he'_card
      exact ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
    · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
      exact ⟨(Finset.card_image_of_injective e hg).trans he_card,
        f.image Fin.castSucc, hP.mem_iff.mpr (List.mem_map_of_mem hf),
        Finset.image_subset_image he_sub⟩

  have hPermBdryEdges : ∀ (L : List (Finset (Fin K.n))) (L' : List (Finset (Fin (K.n + 1)))),
      List.Perm L' (L.map (fun f => f.image Fin.castSucc)) →
      surf2BdryEdges (K.n + 1) L' = (surf2BdryEdges K.n L).image (fun e => e.image Fin.castSucc) := by
    intro L L' hP
    ext e'
    simp only [surf2BdryEdges, Finset.mem_filter, hPermEdges L L' hP, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hlen⟩
      rw [hPermFiltSub L L' hP e] at hlen
      exact ⟨e, ⟨he, hlen⟩, rfl⟩
    · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, (hPermFiltSub L L' hP e).trans hlen⟩

  
  have hAdjIff : ∀ x y : Fin K.n,
      fc1SurfAdj tris' (Fin.castSucc x) (Fin.castSucc y) ↔ fc1SurfAdj tris x y := by
    intro x y
    constructor
    · rintro ⟨f', hf', hx', hy'⟩
      rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
      rcases Finset.mem_image.mp hx' with ⟨x₀, hx₀, hxx₀⟩
      rcases Finset.mem_image.mp hy' with ⟨y₀, hy₀, hyy₀⟩
      exact ⟨f, hf, (hg hxx₀) ▸ hx₀, (hg hyy₀) ▸ hy₀⟩
    · rintro ⟨f, hf, hx, hy⟩
      exact ⟨f.image Fin.castSucc, hPerm.mem_iff.mpr (List.mem_map_of_mem hf),
        Finset.mem_image_of_mem Fin.castSucc hx, Finset.mem_image_of_mem Fin.castSucc hy⟩

  have hRTGIff : ∀ v u : Fin K.n,
      Relation.ReflTransGen (fc1SurfAdj tris') (Fin.castSucc v) (Fin.castSucc u) ↔
        Relation.ReflTransGen (fc1SurfAdj tris) v u := by
    intro v u
    constructor
    · have hPull : ∀ w' : Fin (K.n + 1),
          Relation.ReflTransGen (fc1SurfAdj tris') w' (Fin.castSucc u) →
          ∀ x : Fin K.n, w' = Fin.castSucc x → Relation.ReflTransGen (fc1SurfAdj tris) x u := by
        intro w' hrtg
        refine Relation.ReflTransGen.head_induction_on hrtg ?_ ?_
        · intro x hx
          exact (hg hx.symm) ▸ Relation.ReflTransGen.refl
        · intro a' c' hadj _ ih x ha'
          subst ha'
          rcases hadj with ⟨f', hf', hx', hc'⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp hc' with ⟨y, hy, rfl⟩
          have hadj_xy : fc1SurfAdj tris x y :=
            (hAdjIff x y).mp ⟨f.image Fin.castSucc,
              hPerm.mem_iff.mpr (List.mem_map_of_mem hf), hx',
              Finset.mem_image_of_mem Fin.castSucc hy⟩
          exact Relation.ReflTransGen.head hadj_xy (ih y rfl)
      intro h
      exact hPull (Fin.castSucc v) h v rfl
    · intro hrtg
      refine Relation.ReflTransGen.head_induction_on hrtg ?_ ?_
      · exact Relation.ReflTransGen.refl
      · intro x y hadj _ ih
        exact Relation.ReflTransGen.head ((hAdjIff x y).mpr hadj) ih

  have hCompVertsEq : ∀ v : Fin K.n,
      fc1CompVerts K_bis X₀' (Fin.castSucc v) = (fc1CompVerts K X₀ v).image Fin.castSucc := by
    intro v
    ext u'
    simp only [fc1CompVerts, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hu'_X0', hrtg'⟩
      rcases Finset.mem_image.mp hu'_X0' with ⟨u, hu_X0, rfl⟩
      exact ⟨u, ⟨hu_X0, (hRTGIff v u).mp hrtg'⟩, rfl⟩
    · rintro ⟨u, ⟨hu_X0, hrtg⟩, rfl⟩
      exact ⟨Finset.mem_image_of_mem Fin.castSucc hu_X0, (hRTGIff v u).mpr hrtg⟩

  have hSurfCompsEq :
      fc1SurfComps K_bis X₀' = (fc1SurfComps K X₀).image (Finset.image Fin.castSucc) := by
    unfold fc1SurfComps
    dsimp only [X₀']
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun v _ => hCompVertsEq v)

  have hPermCompTris : ∀ C : Finset (Fin K.n),
      List.Perm
        (tris'.filter (fun f' => decide (f' ⊆ C.image Fin.castSucc)))
        ((tris.filter (fun f => decide (f ⊆ C))).map (fun f => f.image Fin.castSucc)) := by
    intro C
    have h1 := hPerm.filter (fun f' => decide (f' ⊆ C.image Fin.castSucc))
    rw [List.filter_map] at h1
    have h2 : tris.filter ((fun f' => decide (f' ⊆ C.image Fin.castSucc)) ∘
          (fun f => f.image Fin.castSucc)) =
        tris.filter (fun f => decide (f ⊆ C)) := by
      refine List.filter_congr (fun f _ => ?_)
      simp only [Function.comp_apply, decide_eq_decide]
      exact Finset.image_subset_image_iff hg
    rwa [h2] at h1

  have hWeightEq : ∀ C : Finset (Fin K.n),
      cut2CompWeight K_bis X₀' (C.image Fin.castSucc) = cut2CompWeight K X₀ C := by
    intro C
    unfold cut2CompWeight
    dsimp only [cut2SurfTris]
    have hPC := hPermCompTris C
    have hCardC : (C.image Fin.castSucc).card = C.card :=
      Finset.card_image_of_injective C hg
    have hEdgesC := hPermEdges _ _ hPC
    have hCardE :
        (surf2Edges (K.n + 1) (tris'.filter (fun f' => decide (f' ⊆ C.image Fin.castSucc)))).card =
          (surf2Edges K.n (tris.filter (fun f => decide (f ⊆ C)))).card := by
      rw [hEdgesC]
      exact Finset.card_image_of_injective _ (Finset.image_injective hg)
    have hLenF :
        (tris'.filter (fun f' => decide (f' ⊆ C.image Fin.castSucc))).length =
          (tris.filter (fun f => decide (f ⊆ C))).length :=
      hPC.length_eq.trans (List.length_map _)
    have hBdryC := hPermBdryEdges _ _ hPC
    have hBdryNe :
        (surf2BdryEdges (K.n + 1) (tris'.filter (fun f' => decide (f' ⊆ C.image Fin.castSucc)))).Nonempty ↔
          (surf2BdryEdges K.n (tris.filter (fun f => decide (f ⊆ C)))).Nonempty := by
      rw [hBdryC]
      exact Finset.image_nonempty
    change @ite _ (surf2BdryEdges (K.n + 1) (tris'.filter (fun f' => decide (f' ⊆ C.image Fin.castSucc)))).Nonempty
        (Classical.propDecidable _) _ _ =
      @ite _ (surf2BdryEdges K.n (tris.filter (fun f => decide (f ⊆ C)))).Nonempty
        (Classical.propDecidable _) _ _
    rw [hCardC, hCardE, hLenF]
    exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _ hBdryNe rfl rfl

  have hMeasureEq : cut2CompMeasure K_bis X₀' = cut2CompMeasure K X₀ := by
    unfold cut2CompMeasure cut2SurfComps
    rw [hSurfCompsEq, Finset.sum_image (Finset.image_injective hg).injOn]
    exact Finset.sum_congr rfl (fun C _ => hWeightEq C)

  
  refine ⟨?_, hMeasureEq, ?_⟩
  · 
    refine ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
      hManBdry.1,
      ?_, ?_, ?_,
      hClosedCarr.inter (hCl_m.preimage hCont_π),
      hClosedCarr.inter (hCl_p.preimage hCont_π),
      isClosed_iUnion_of_finite (fun i => hClosedSimp (K.n + 1) _),
      ?_, ?_, ?_,
      ?_, ?_, ?_,
      hShell',
      ?_, ?_,
      hCont_ψ.comp hCont_π.continuousOn hMaps_π,
      hCont_y2.comp hCont_π.continuousOn hMaps_π,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [← hSigmaImgCarr]
      exact hPre_K.image σ_inv hCont_σ
    · 
      intro w'₁ hw'₁ w'₂ hw'₂ hEq
      rw [hIotaEq w'₁, hIotaEq w'₂] at hEq
      have hπ_eq : π w'₁ = π w'₂ := hInj_K (hMaps_π hw'₁) (hMaps_π hw'₂) hEq
      calc w'₁ = σ_inv (π w'₁) := (hLeft_σπ w'₁ hw'₁).symm
        _ = σ_inv (π w'₂) := by rw [hπ_eq]
        _ = w'₂ := hLeft_σπ w'₂ hw'₂
    · 
      rw [hIotaComp, Set.image_comp, hPiImgCarr, hImg_K]
    · 
      rw [Set.disjoint_left]
      intro w' hw'm hw'p
      exact Set.disjoint_left.mp hDisj_mp hw'm.2 hw'p.2
    · 
      rw [hSmidPull, Set.disjoint_left]
      intro w' hw'm hw's
      exact Set.disjoint_left.mp hDisj_ms hw'm.2 hw's.2
    · 
      rw [hSmidPull, Set.disjoint_left]
      intro w' hw'p hw's
      exact Set.disjoint_left.mp hDisj_ps hw'p.2 hw's.2
    · 
      rw [hSmidPull]
      ext w'
      constructor
      · intro hw'
        have hw'_carr : w' ∈ K_bis.carrier := hBdrySubCarr K_bis hw'
        have hπ_bdry : π w' ∈ K.bdryCarrier := (hBdryIff_π w' hw'_carr).mp hw'
        rw [hBdry_K] at hπ_bdry
        rcases hπ_bdry with (hm | hp) | hs
        · exact Or.inl (Or.inl ⟨hw'_carr, hm⟩)
        · exact Or.inl (Or.inr ⟨hw'_carr, hp⟩)
        · exact Or.inr ⟨hw'_carr, hs⟩
      · intro hw'
        have hw'_both : w' ∈ K_bis.carrier ∧ π w' ∈ T_K_m ∪ T_K_p ∪ S_mid_K := by
          rcases hw' with (⟨hc, hm⟩ | ⟨hc, hp⟩) | ⟨hc, hs⟩
          · exact ⟨hc, Or.inl (Or.inl hm)⟩
          · exact ⟨hc, Or.inl (Or.inr hp)⟩
          · exact ⟨hc, Or.inr hs⟩
        rw [← hBdry_K] at hw'_both
        exact (hBdryIff_π w' hw'_both.1).mpr hw'_both.2
    · 
      have hSub_m : T_K_m ⊆ K.carrier := fun w hw =>
        hBdrySubCarr K (by rw [hBdry_K]; exact Or.inl (Or.inl hw))
      have hπ_m : π '' T_K'_m = T_K_m := by
        apply Set.Subset.antisymm
        · rintro _ ⟨w', ⟨_, hm⟩, rfl⟩; exact hm
        · intro w hw
          exact ⟨σ_inv w, ⟨hMaps_σ (hSub_m hw), by rw [Set.mem_preimage, hRight_πσ w (hSub_m hw)]; exact hw⟩,
            hRight_πσ w (hSub_m hw)⟩
      rw [hIotaComp, Set.image_comp, hπ_m, hImg_m]
    · 
      have hSub_p : T_K_p ⊆ K.carrier := fun w hw =>
        hBdrySubCarr K (by rw [hBdry_K]; exact Or.inl (Or.inr hw))
      have hπ_p : π '' T_K'_p = T_K_p := by
        apply Set.Subset.antisymm
        · rintro _ ⟨w', ⟨_, hp⟩, rfl⟩; exact hp
        · intro w hw
          exact ⟨σ_inv w, ⟨hMaps_σ (hSub_p hw), by rw [Set.mem_preimage, hRight_πσ w (hSub_p hw)]; exact hw⟩,
            hRight_πσ w (hSub_p hw)⟩
      rw [hIotaComp, Set.image_comp, hπ_p, hImg_p]
    · 
      intro t' ht'
      obtain ⟨t, ht, _A_sub, hSubSimp, _, _, _⟩ := hParentSub t' ht'
      obtain ⟨t₁, ht₁, hSubM1⟩ := hRef_M1 t ht
      refine ⟨t₁, ht₁, ?_⟩
      rw [hIotaComp, Set.image_comp]
      exact (Set.image_mono hSubSimp).trans hSubM1
    · 
      obtain ⟨α_safe, hα_lo, hα_hi, hDisj_X1_α, hDisj_tet_α⟩ := hSafe_K
      refine ⟨α_safe, hα_lo, hα_hi, hDisj_X1_α, fun t' ht' ⟨v', hv'⟩ => ?_⟩
      obtain ⟨hv'_t', hv'_X0'⟩ := Finset.mem_inter.mp hv'
      rcases Finset.mem_image.mp hv'_X0' with ⟨x, hx_X0, rfl⟩
      obtain ⟨t, ht, _A_sub, hSubSimp, hVertSub, _, _⟩ := hParentSub t' ht'
      have hx_t : x ∈ zhTetFinset t := hVertSub x hv'_t'
      have hSubImg : ι_K' '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆
          ι_K '' zhSimplexCarrier K.n (zhTetFinset t) := by
        rw [hIotaComp, Set.image_comp]
        exact Set.image_mono hSubSimp
      exact Disjoint.mono_left hSubImg
        (hDisj_tet_α t ht ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx_X0⟩⟩)
    · 
      intro w' hw' w₁ hw₁ hEq
      rw [hIotaEq w'] at hEq
      exact hPhi_y2 (π w') (hMaps_π hw') w₁ hw₁ hEq
    · 
      obtain ⟨G_K, hCont_GK, hGK_0, hGK_1, hGK_bdry⟩ := hHom_K
      refine ⟨fun p => G_K (p.1, π p.2), ?_, ?_, ?_, ?_⟩
      · exact hCont_GK.comp
          (continuous_fst.prodMk (hCont_π.comp continuous_snd)).continuousOn
          (fun p hp => ⟨hp.1, hMaps_π hp.2⟩)
      · intro w' hw' w₁ hw₁ hEq
        rw [hIotaEq w'] at hEq
        exact hGK_0 (π w') (hMaps_π hw') w₁ hw₁ hEq
      · intro w' hw'
        exact hGK_1 (π w') (hMaps_π hw')
      · intro s hs w' hw'
        have hπ_mp : π w' ∈ T_K_m ∪ T_K_p := by
          rcases hw' with hm | hp
          · exact Or.inl hm.2
          · exact Or.inr hp.2
        exact hGK_bdry s hs (π w') hπ_mp
    · 
      intro w' hw'
      rw [hIotaEq w']
      exact hSlab_m (π w') hw'.2
    · 
      intro w' hw'
      rw [hIotaEq w']
      exact hSlab_p (π w') hw'.2
    · 
      intro w' hw' hMem
      rw [hIotaEq w'] at hMem
      exact hZero_r3 (π w') (hMaps_π hw') hMem
    · 
      intro t' ht'
      obtain ⟨t, ht, A_sub, _, _, hMaps_A, hEmb_eq⟩ := hParentSub t' ht'
      obtain ⟨ℓ_t, m_t, hOsc, hLift⟩ := hAffLift_K t ht
      refine ⟨ℓ_t.comp A_sub, m_t.comp A_sub, fun u hu v hv => ?_, fun u hu => ?_⟩
      · simp only [AffineMap.comp_apply]
        exact hOsc (A_sub u) (hMaps_A (Set.mem_image_of_mem A_sub hu))
          (A_sub v) (hMaps_A (Set.mem_image_of_mem A_sub hv))
      · dsimp only [K_bis, ψ_K', y₂_K', Function.comp_apply, AffineMap.comp_apply]
        rw [hEmb_eq u hu]
        exact hLift (A_sub u) (hMaps_A (Set.mem_image_of_mem A_sub hu))
    · 
      intro γ' hCont_γ' hPer_γ' hMaps_γ' hNull_tor
      have hNull_K : IsZHNullhomotopicLoopIn K.carrier (π ∘ γ') :=
        hLoopRefl_K (π ∘ γ') (hCont_π.comp_continuousOn hCont_γ')
          (by simp [Function.comp_apply, hPer_γ'])
          (hMaps_π.comp hMaps_γ')
          hNull_tor
      obtain ⟨H, p₀, hp₀, hCont_H, hIn_H, hPer_H, hEnd_H⟩ := hNull_K
      refine ⟨σ_inv ∘ H, σ_inv p₀, hMaps_σ hp₀,
        hCont_σ.comp hCont_H (fun q hq => hIn_H q.1 hq.1 q.2 hq.2),
        fun s hs t ht => hMaps_σ (hIn_H s hs t ht),
        fun s hs => by simp [Function.comp_apply, hPer_H s hs],
        fun t ht => ⟨?_, ?_⟩⟩
      · change σ_inv (H (0, t)) = γ' t
        rw [(hEnd_H t ht).1]
        exact hLeft_σπ (γ' t) (hMaps_γ' ht)
      · change σ_inv (H (1, t)) = σ_inv p₀
        rw [(hEnd_H t ht).2]
    · 
      rw [hPermVerts tris tris' hPerm, hSurfVerts_K]
    · 
      intro w' hw'
      constructor
      · intro hψ
        have hπ_surf : π w' ∈ surf2Carrier K.n tris :=
          (hSurfLvl_K (π w') (hMaps_π hw')).mp hψ
        rcases hπ_surf with ⟨f, hf, hπ_f⟩
        refine ⟨f.image Fin.castSucc, hPerm.mem_iff.mpr (List.mem_map_of_mem hf), ?_⟩
        rw [← hLeft_σπ w' hw']
        exact (hSimplexMaps f (hTrisSubX0 f hf)).1 hπ_f
      · rintro ⟨f', hf', hw'_f'⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
        have hπ_f : π w' ∈ simplexCarrier K.n f :=
          (hSimplexMaps f (hTrisSubX0 f hf)).2 hw'_f'
        exact (hSurfLvl_K (π w') (hMaps_π hw')).mpr ⟨f, hf, hπ_f⟩
    · 
      intro t' ht' hSub'
      rcases hElimAdj.1 t' ht' with hLast | ⟨t, ht, _, rfl⟩
      · have hLastX0' : Fin.last K.n ∈ X₀' := hSub' hLast
        rcases Finset.mem_image.mp hLastX0' with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      · rw [hMapTetFinset] at hSub'
        exact hNo4_K t ht ((Finset.image_subset_image_iff hg).mp hSub')
    · 
      intro e' he'_card he'_sub ⟨t', ht', he'_t'⟩
      obtain ⟨e, he_sub, rfl⟩ := Finset.subset_image_iff.mp he'_sub
      have he_card : e.card = 2 := (Finset.card_image_of_injective e hg).symm.trans he'_card
      obtain ⟨t, ht, _A_sub, _, hVertSub, _, _⟩ := hParentSub t' ht'
      have he_t : e ⊆ zhTetFinset t :=
        fun x hx => hVertSub x (he'_t' (Finset.mem_image_of_mem Fin.castSucc hx))
      have he_in : e ∈ surf2Edges K.n tris := hZeroChord_K e he_card he_sub ⟨t, ht, he_t⟩
      rw [hPermEdges tris tris' hPerm]
      exact Finset.mem_image_of_mem _ he_in
    · 
      intro v' hv'
      rcases Finset.mem_image.mp hv' with ⟨v, hv_X0, rfl⟩
      have hLHS : (∃ f_b', K_bis.isBdryFace f_b' ∧ Fin.castSucc v ∈ f_b') ↔
          (∃ f_b, K.isBdryFace f_b ∧ v ∈ f_b) := by
        constructor
        · rintro ⟨f_b', hfb', hmem'⟩
          obtain ⟨f_b, hfb, rfl⟩ := (hManBdry.2 f_b').mp hfb'
          rcases Finset.mem_image.mp hmem' with ⟨x, hx, hxv⟩
          exact ⟨f_b, hfb, (hg hxv) ▸ hx⟩
        · rintro ⟨f_b, hfb, hmem⟩
          exact ⟨f_b.image Fin.castSucc, (hManBdry.2 _).mpr ⟨f_b, hfb, rfl⟩,
            Finset.mem_image_of_mem Fin.castSucc hmem⟩
      have hRHS : (∃ e' ∈ surf2BdryEdges (K.n + 1) tris', Fin.castSucc v ∈ e') ↔
          (∃ e ∈ surf2BdryEdges K.n tris, v ∈ e) := by
        rw [hPermBdryEdges tris tris' hPerm]
        constructor
        · rintro ⟨e', he'_img, hmem'⟩
          rcases Finset.mem_image.mp he'_img with ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp hmem' with ⟨x, hx, hxv⟩
          exact ⟨e, he, (hg hxv) ▸ hx⟩
        · rintro ⟨e, he, hmem⟩
          exact ⟨e.image Fin.castSucc, Finset.mem_image_of_mem _ he,
            Finset.mem_image_of_mem Fin.castSucc hmem⟩
      exact hLHS.trans ((hBdryVert_K v hv_X0).trans hRHS.symm)
    · 
      intro e' he'_card he'_sub
      obtain ⟨e, he_sub, rfl⟩ := Finset.subset_image_iff.mp he'_sub
      have he_card : e.card = 2 := (Finset.card_image_of_injective e hg).symm.trans he'_card
      have hLHS : (∃ f_b', K_bis.isBdryFace f_b' ∧ e.image Fin.castSucc ⊆ f_b') ↔
          (∃ f_b, K.isBdryFace f_b ∧ e ⊆ f_b) := by
        constructor
        · rintro ⟨f_b', hfb', hsub'⟩
          obtain ⟨f_b, hfb, rfl⟩ := (hManBdry.2 f_b').mp hfb'
          exact ⟨f_b, hfb, (Finset.image_subset_image_iff hg).mp hsub'⟩
        · rintro ⟨f_b, hfb, hsub⟩
          exact ⟨f_b.image Fin.castSucc, (hManBdry.2 _).mpr ⟨f_b, hfb, rfl⟩,
            Finset.image_subset_image hsub⟩
      have hRHS : e.image Fin.castSucc ∈ surf2BdryEdges (K.n + 1) tris' ↔
          e ∈ surf2BdryEdges K.n tris := by
        rw [hPermBdryEdges tris tris' hPerm]
        exact ⟨fun h => by
          rcases Finset.mem_image.mp h with ⟨e₀, he₀, hEq⟩
          exact (Finset.image_injective hg hEq) ▸ he₀,
          fun he => Finset.mem_image_of_mem _ he⟩
      exact hLHS.trans ((hBdryEdge_K e he_card he_sub).trans hRHS.symm)
    · 
      rintro w' ⟨e', he', hw'_e'⟩
      have he'_edge : e' ∈ surf2Edges (K.n + 1) tris' := (Finset.mem_filter.mp he').1
      obtain ⟨_, f', hf', he'_f'⟩ := (Finset.mem_filter.mp he'_edge).2
      obtain ⟨_, hf'_tet⟩ := List.mem_filter.mp hf'
      obtain ⟨t', ht', hf'_t'⟩ := of_decide_eq_true hf'_tet
      have hw'_carr : w' ∈ K_bis.carrier :=
        ⟨t', ht', hSimpMono (he'_f'.trans hf'_t') hw'_e'⟩
      rw [hPermBdryEdges tris tris' hPerm] at he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      have he_edge : e ∈ surf2Edges K.n tris := (Finset.mem_filter.mp he).1
      obtain ⟨_, f, hf, he_f⟩ := (Finset.mem_filter.mp he_edge).2
      have he_X0 : e ⊆ X₀ := he_f.trans (hTrisSubX0 f hf)
      have hπ_e : π w' ∈ simplexCarrier K.n e := (hSimplexMaps e he_X0).2 hw'_e'
      have hπ_mp : π w' ∈ T_K_m ∪ T_K_p := hBdryCarrSub_K (π w') ⟨e, he, hπ_e⟩
      rcases hπ_mp with hm | hp
      · exact Or.inl ⟨hw'_carr, hm⟩
      · exact Or.inr ⟨hw'_carr, hp⟩
    · 
      obtain ⟨h_K, hh_X0, hh_tet, hh_tri⟩ := hCoorient_K
      let h_K' : Fin (K.n + 1) → ℝ := Fin.lastCases 0 h_K
      refine ⟨h_K', ?_, ?_, ?_⟩
      · intro v' hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        dsimp only [h_K']
        rw [Fin.lastCases_castSucc]
        exact hh_X0 v hv
      · intro t' ht' hne'
        obtain ⟨t, ht, _, rfl, hne⟩ := hX0'_tet t' ht' hne'
        obtain ⟨hBound_t, hSum_t, hSide_t⟩ := hh_tet t ht hne
        refine ⟨?_, ?_, ?_⟩
        · intro v' hv'
          rw [hMapTetFinset] at hv'
          rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
          have hv_b := hBound_t v hv
          have hh_eq : h_K' (Fin.castSucc v) = h_K v := Fin.lastCases_castSucc v
          rw [hh_eq]
          refine ⟨hv_b.1, hv_b.2.trans ?_⟩
          exact ⟨fun hv_in => Finset.mem_image_of_mem Fin.castSucc hv_in,
            fun hv'_in => by
              rcases Finset.mem_image.mp hv'_in with ⟨x, hx, hxv⟩
              exact (hg hxv) ▸ hx⟩
        · intro w' hw'
          rw [hMapTetFinset] at hw'
          have hw'_last : w' (Fin.last K.n) = 0 := by
            apply hw'.2.2 (Fin.last K.n)
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
            exact Fin.castSucc_ne_last x hx
          have hπ_eval : ∀ i : Fin K.n, π w' i = w' (Fin.castSucc i) := hPiZeroLast w' hw'_last
          have hπ_in_t : π w' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
            refine ⟨fun i => ?_, ?_, fun i hi_not => ?_⟩
            · rw [hπ_eval i]; exact hw'.1 (Fin.castSucc i)
            · have hsum := hw'.2.1
              rw [Fin.sum_univ_castSucc, hw'_last, add_zero] at hsum
              rw [Finset.sum_congr rfl (fun i _ => hπ_eval i)]
              exact hsum
            · rw [hπ_eval i]
              apply hw'.2.2 (Fin.castSucc i)
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨x, hx, hxi⟩
              exact hi_not ((hg hxi) ▸ hx)
          change ψ_K (π w') = QuotientAddGroup.mk (∑ j : Fin (K.n + 1), w' j * h_K' j)
          rw [hSum_t (π w') hπ_in_t]
          congr 1
          rw [Fin.sum_univ_castSucc, hw'_last, zero_mul, add_zero]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hh_eq : h_K' (Fin.castSucc i) = h_K i := Fin.lastCases_castSucc i
          rw [hπ_eval i, hh_eq]
        · rcases hSide_t with hNeg | hPos
          · left
            intro v' hv'
            obtain ⟨hv'_t', hv'_not⟩ := Finset.mem_sdiff.mp hv'
            rw [hMapTetFinset] at hv'_t'
            rcases Finset.mem_image.mp hv'_t' with ⟨v, hv_t, rfl⟩
            have hv_not : v ∉ X₀ := fun hv_in => hv'_not (Finset.mem_image_of_mem Fin.castSucc hv_in)
            have hh_eq : h_K' (Fin.castSucc v) = h_K v := Fin.lastCases_castSucc v
            rw [hh_eq]
            exact hNeg v (Finset.mem_sdiff.mpr ⟨hv_t, hv_not⟩)
          · right
            intro v' hv'
            obtain ⟨hv'_t', hv'_not⟩ := Finset.mem_sdiff.mp hv'
            rw [hMapTetFinset] at hv'_t'
            rcases Finset.mem_image.mp hv'_t' with ⟨v, hv_t, rfl⟩
            have hv_not : v ∉ X₀ := fun hv_in => hv'_not (Finset.mem_image_of_mem Fin.castSucc hv_in)
            have hh_eq : h_K' (Fin.castSucc v) = h_K v := Fin.lastCases_castSucc v
            rw [hh_eq]
            exact hPos v (Finset.mem_sdiff.mpr ⟨hv_t, hv_not⟩)
      · intro f' hf'
        rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
        obtain ⟨hNotBdry_f, ⟨t_neg, ht_neg, hf_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hf_pos, hgt_pos⟩⟩ :=
          hh_tri f hf
        have hf_sub : f ⊆ X₀ := hTrisSubX0 f hf
        have hf_card : f.card = 3 :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).2
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        refine ⟨?_, ?_, ?_⟩
        · intro hBdry'
          obtain ⟨f₀, hf₀, hEqImg⟩ := (hManBdry.2 _).mp hBdry'
          exact hNotBdry_f ((Finset.image_injective hg hEqImg.symm) ▸ hf₀)
        · have hnot_ab_neg : ¬ (a ∈ zhTetFinset t_neg ∧ b ∈ zhTetFinset t_neg) :=
            fun hab_t => Finset.disjoint_left.mp (hDisjX0 t_neg ht_neg hab_t)
              (hf_neg hx₀) (hf_sub hx₀)
          refine ⟨fc1iMapTet4 Fin.castSucc t_neg, hUnsplit t_neg ht_neg hnot_ab_neg, ?_, ?_⟩
          · rw [hMapTetFinset]; exact Finset.image_subset_image hf_neg
          · intro v' hv'
            obtain ⟨hv'_t', hv'_not⟩ := Finset.mem_sdiff.mp hv'
            rw [hMapTetFinset] at hv'_t'
            rcases Finset.mem_image.mp hv'_t' with ⟨v, hv_t, rfl⟩
            have hv_not : v ∉ f := fun hv_f => hv'_not (Finset.mem_image_of_mem Fin.castSucc hv_f)
            have hh_eq : h_K' (Fin.castSucc v) = h_K v := Fin.lastCases_castSucc v
            rw [hh_eq]
            exact hlt_neg v (Finset.mem_sdiff.mpr ⟨hv_t, hv_not⟩)
        · have hnot_ab_pos : ¬ (a ∈ zhTetFinset t_pos ∧ b ∈ zhTetFinset t_pos) :=
            fun hab_t => Finset.disjoint_left.mp (hDisjX0 t_pos ht_pos hab_t)
              (hf_pos hx₀) (hf_sub hx₀)
          refine ⟨fc1iMapTet4 Fin.castSucc t_pos, hUnsplit t_pos ht_pos hnot_ab_pos, ?_, ?_⟩
          · rw [hMapTetFinset]; exact Finset.image_subset_image hf_pos
          · intro v' hv'
            obtain ⟨hv'_t', hv'_not⟩ := Finset.mem_sdiff.mp hv'
            rw [hMapTetFinset] at hv'_t'
            rcases Finset.mem_image.mp hv'_t' with ⟨v, hv_t, rfl⟩
            have hv_not : v ∉ f := fun hv_f => hv'_not (Finset.mem_image_of_mem Fin.castSucc hv_f)
            have hh_eq : h_K' (Fin.castSucc v) = h_K v := Fin.lastCases_castSucc v
            rw [hh_eq]
            exact hgt_pos v (Finset.mem_sdiff.mpr ⟨hv_t, hv_not⟩)
    · 
      obtain ⟨hEdgeMult_K, hVertLinks_K⟩ := hLinks_K
      refine ⟨?_, ?_⟩
      · intro e' he'
        rw [hPermEdges tris tris' hPerm] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        change (tris'.filter (fun f' => decide (e.image Fin.castSucc ⊆ f'))).length = 1 ∨
          (tris'.filter (fun f' => decide (e.image Fin.castSucc ⊆ f'))).length = 2
        rw [hPermFiltSub tris tris' hPerm e]
        exact hEdgeMult_K e he
      · intro v' hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv_X0, rfl⟩
        obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hVertLinks_K v hv_X0
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        let lkEdges' := (tris'.filter (fun f' => decide (Fin.castSucc v ∈ f'))).map
          (fun f' => f' \ {Fin.castSucc v})
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        have hPermLk : List.Perm lkEdges' (lkEdges.map (fun s => s.image Fin.castSucc)) := by
          have hp1 := hPerm.filter (fun f' => decide (Fin.castSucc v ∈ f'))
          rw [List.filter_map] at hp1
          have hp2 : tris.filter ((fun f' => decide (Fin.castSucc v ∈ f')) ∘
                (fun f => f.image Fin.castSucc)) =
              tris.filter (fun f => decide (v ∈ f)) := by
            refine List.filter_congr (fun f _ => ?_)
            simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
            exact ⟨fun ⟨x, hx, hxv⟩ => (hg hxv) ▸ hx, fun hv_f => ⟨v, hv_f, rfl⟩⟩
          rw [hp2] at hp1
          have hp3 := hp1.map (fun f' => f' \ {Fin.castSucc v})
          rw [List.map_map] at hp3
          have hp4 : ((fun f' => f' \ {Fin.castSucc v}) ∘ (fun f : Finset (Fin K.n) => f.image Fin.castSucc)) =
              (fun s => s.image Fin.castSucc) ∘ (fun f : Finset (Fin K.n) => f \ {v}) := by
            funext f
            simp only [Function.comp_apply]
            rw [Finset.image_sdiff f {v} hg, Finset.image_singleton]
          rwa [hp4, ← List.map_map] at hp3
        have hLkVertsEq : lkVerts' = lkVerts.image Fin.castSucc := by
          ext u'
          simp only [lkVerts', lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨s', hs', hu'⟩
            rcases List.mem_map.mp (hPermLk.mem_iff.mp hs') with ⟨s, hs, rfl⟩
            rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
          · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
            exact ⟨s.image Fin.castSucc, hPermLk.mem_iff.mpr (List.mem_map_of_mem hs),
              Finset.mem_image_of_mem Fin.castSucc hu⟩
        have hLkDegEq : ∀ u : Fin K.n,
            (lkEdges'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
              (lkEdges.filter (fun s => decide (u ∈ s))).length := by
          intro u
          rw [(hPermLk.filter _).length_eq, List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr (fun s _ => ?_)
          simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
          exact ⟨fun ⟨x, hx, hxu⟩ => (hg hxu) ▸ hx, fun hu_s => ⟨u, hu_s, rfl⟩⟩
        have hBdryVertIff : (∃ e' ∈ surf2BdryEdges (K.n + 1) tris', Fin.castSucc v ∈ e') ↔
            (∃ e ∈ surf2BdryEdges K.n tris, v ∈ e) := by
          rw [hPermBdryEdges tris tris' hPerm]
          constructor
          · rintro ⟨e', he'_img, hmem'⟩
            rcases Finset.mem_image.mp he'_img with ⟨e, he, rfl⟩
            rcases Finset.mem_image.mp hmem' with ⟨x, hx, hxv⟩
            exact ⟨e, he, (hg hxv) ▸ hx⟩
          · rintro ⟨e, he, hmem⟩
            exact ⟨e.image Fin.castSucc, Finset.mem_image_of_mem _ he,
              Finset.mem_image_of_mem Fin.castSucc hmem⟩
        change IsSimpleGraphConn lkVerts' lkEdges' ∧
          ((∃ e' ∈ surf2BdryEdges (K.n + 1) tris', Fin.castSucc v ∈ e') →
            (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
            ∀ u' ∈ lkVerts',
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges (K.n + 1) tris', Fin.castSucc v ∈ e') →
            ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2)
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨by rw [hLkVertsEq]; exact hLkConn.1.image Fin.castSucc, ?_⟩
          intro u'₁ hu'₁ u'₂ hu'₂
          rw [hLkVertsEq] at hu'₁ hu'₂
          rcases Finset.mem_image.mp hu'₁ with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hu'₂ with ⟨u₂, hu₂, rfl⟩
          have hw := hLkConn.2 u₁ hu₁ u₂ hu₂
          refine Relation.ReflTransGen.head_induction_on hw ?_ ?_
          · exact Relation.ReflTransGen.refl
          · rintro x y ⟨s, hs, hx, hy⟩ _ ih
            exact Relation.ReflTransGen.head
              ⟨s.image Fin.castSucc, hPermLk.mem_iff.mpr (List.mem_map_of_mem hs),
                Finset.mem_image_of_mem Fin.castSucc hx,
                Finset.mem_image_of_mem Fin.castSucc hy⟩ ih
        · intro hBdry'
          obtain ⟨hCard2, hDeg12⟩ := hLkBdry (hBdryVertIff.mp hBdry')
          refine ⟨?_, ?_⟩
          · have hFiltEq :
                lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                  (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image
                    Fin.castSucc := by
              ext u'
              simp only [hLkVertsEq, Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, hdeg'⟩
                rw [hLkDegEq u] at hdeg'
                exact ⟨u, ⟨hu, hdeg'⟩, rfl⟩
              · rintro ⟨u, ⟨hu, hdeg⟩, rfl⟩
                exact ⟨⟨u, hu, rfl⟩, (hLkDegEq u).trans hdeg⟩
            rw [hFiltEq, Finset.card_image_of_injective _ hg]
            exact hCard2
          · intro u' hu'
            rw [hLkVertsEq] at hu'
            rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
            rw [hLkDegEq u]
            exact hDeg12 u hu
        · intro hNotBdry' u' hu'
          have hDeg2 := hLkInt (fun hB => hNotBdry' (hBdryVertIff.mpr hB))
          rw [hLkVertsEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hLkDegEq u]
          exact hDeg2 u hu
  · 
    intro C_star hC
    refine ⟨by rw [hSurfCompsEq]; exact Finset.mem_image_of_mem _ hC,
      hWeightEq C_star, ?_, ?_⟩
    · rintro w ⟨f, hf_C, hw_f⟩
      obtain ⟨hf_tris, _⟩ := List.mem_filter.mp hf_C
      exact ⟨f.image Fin.castSucc,
        (hPermCompTris C_star).mem_iff.mpr (List.mem_map_of_mem hf_C),
        (hSimplexMaps f (hTrisSubX0 f hf_tris)).1 hw_f⟩
    · rintro w' ⟨f', hf'_C', hw'_f'⟩
      rcases List.mem_map.mp ((hPermCompTris C_star).mem_iff.mp hf'_C') with ⟨f, hf_C, rfl⟩
      obtain ⟨hf_tris, _⟩ := List.mem_filter.mp hf_C
      exact ⟨f, hf_C, (hSimplexMaps f (hTrisSubX0 f hf_tris)).2 hw'_f'⟩


theorem cut2ad_handle_and_cell_pullback_step : (∀ (planes : List (R3 × ℝ)) (cells : List PolyCell3),
      IsPolyCellPartition (closedCube3 1) cells →
      let cells' := ocSplitPolyCellsMany planes cells
      IsPolyCellPartition (closedCube3 1) cells' ∧
      (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ cells', ∀ p ∈ planes,
        (∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x))) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ C_star : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid : ℝ)
      (E_box : R3 → (Fin K.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K.n × Fin K.n × Fin K.n × Fin K.n))
      (a b : Fin K.n),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K C_star σ_attach α_mid E_box →
      IsPolyCellPartition (closedCube3 1) cells_E →
      (∀ H ∈ cells_E,
        t_of_cell H ∈ K.tets ∧
        E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset (t_of_cell H)) ∧
        ∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H)) →
      let K' := fc1iMidBisect K a b
      let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1iMidIncl LinearMap.id a b
      let σ_inv : (Fin K.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
        Fin.lastCases (2 * max 0 (min (z a) (z b)))
          (fun i => z i - (if i = a ∨ i = b then max 0 (min (z a) (z b)) else 0))
      let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := fc1iMidIncl ι_K a b
      let T_K'_m := K'.carrier ∩ π ⁻¹' T_K_m
      let T_K'_p := K'.carrier ∩ π ⁻¹' T_K_p
      let v_r2' : Fin 4 → Fin K'.n := Fin.castSucc ∘ v_r2_K
      let v_r3' : Fin 4 → Fin K'.n := Fin.castSucc ∘ v_r3_K
      let S_mid_K' := ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2')
      let X₀' : Finset (Fin K'.n) := X₀.image Fin.castSucc
      let C_star' : Finset (Fin K'.n) := C_star.image Fin.castSucc
      let ψ_K' := ψ_K ∘ π
      let y₂_K' := y₂_K ∘ π
      let E_box' := σ_inv ∘ E_box
      (ContinuousOn σ_inv K.carrier ∧
        Set.MapsTo π K'.carrier K.carrier ∧
        Set.MapsTo σ_inv K.carrier K'.carrier ∧
        (∀ w' ∈ K'.carrier, σ_inv (π w') = w') ∧
        (∀ w ∈ K.carrier, π (σ_inv w) = w) ∧
        (∀ w' ∈ K'.carrier, w' ∈ K'.bdryCarrier ↔ π w' ∈ K.bdryCarrier)) →
      (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
        ∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t) →
      (∀ t ∈ K.tets,
        (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
          fc1iMapTet4 Fin.castSucc t ∈ K'.tets ∧
          ∃ L₀ : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
            Set.EqOn σ_inv L₀ (zhSimplexCarrier K.n (zhTetFinset t)) ∧
            σ_inv '' zhSimplexCarrier K.n (zhTetFinset t) ⊆
              zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 Fin.castSucc t))) ∧
        (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t →
          ∃ L_le L_ge : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
            Set.EqOn σ_inv L_le {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ∧
            σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ⊆
              zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) ∧
            Set.EqOn σ_inv L_ge {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ∧
            σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ⊆
              zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)))) →
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2' v_r3' X₀' ψ_K' y₂_K' →
      (C_star' ∈ fc1SurfComps K' X₀' ∧
        cut2CompWeight K' X₀' C_star' = cut2CompWeight K X₀ C_star ∧
        Set.MapsTo σ_inv
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star))))
          (surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_star')))) ∧
        Set.MapsTo π
          (surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_star'))))
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star))))) →
      ∃ (cells_E' : List PolyCell3)
        (t_of_cell' : PolyCell3 → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
        IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K' ι_K' X₀' ψ_K' C_star' σ_attach α_mid E_box' ∧
        IsPolyCellPartition (closedCube3 1) cells_E' ∧
        (∀ H' ∈ cells_E',
          t_of_cell' H' ∈ K'.tets ∧
          E_box' '' polyCellSet H' ⊆ zhSimplexCarrier K'.n (zhTetFinset (t_of_cell' H')) ∧
          ∃ A_H' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn E_box' A_H' (polyCellSet H')) ∧
        (∀ q ∈ closedCube3 1, π (E_box' q) = E_box q) :=
by
  classical
  intro hPolySplit W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ C_star ψ_K y₂_K σ_attach α_mid
    E_box cells_E t_of_cell a b
    hSlice hHandle hPart_E hCells_E
    K' π σ_inv ι_K' T_K'_m T_K'_p v_r2' v_r3' S_mid_K' X₀' C_star' ψ_K' y₂_K' E_box'
    hBij hParentWeak hSplitL hSlice' hCstar_step

  obtain ⟨hCont_σ, hMaps_π, hMaps_σ, hLeft_σ, hRight_σ, hBdry_iff⟩ := hBij

  obtain ⟨_hCstar_mem, hPosWt, hSig, hr3_amid, hamid_hi, hDisj_X1_Cmid, hDisj_X0_Cmid,
    hCont_E, hInj_E, hMaps_E_int, hDisj_E_Cmid, _hCells_exist,
    ⟨O_box, hOpen_O, hEq_O⟩, hSurf_iff_E, hSurf_Cstar_E, hNotNull_E,
    ⟨u_box, hu_cont, hu_lift, hu_eq, hu_in, hu_out⟩⟩ := hHandle

  have hEq_carr : ∀ q ∈ closedCube3 1, E_box q ∈ K.carrier :=
    fun q hq => (hMaps_E_int (Set.mem_image_of_mem E_box hq)).1

  have hEq_not_bdry : ∀ q ∈ closedCube3 1, E_box q ∉ K.bdryCarrier :=
    fun q hq => (hMaps_E_int (Set.mem_image_of_mem E_box hq)).2

  have hE'q_carr : ∀ q ∈ closedCube3 1, E_box' q ∈ K'.carrier :=
    fun q hq => hMaps_σ (hEq_carr q hq)

  have hPiE' : ∀ q ∈ closedCube3 1, π (E_box' q) = E_box q :=
    fun q hq => hRight_σ (E_box q) (hEq_carr q hq)

  have hIotaEq : ∀ w' : Fin K'.n → ℝ, ι_K' w' = ι_K (π w') := by
    intro w'
    change fc1iMidIncl ι_K a b w' = ι_K (fc1iMidIncl LinearMap.id a b w')
    simp only [fc1iMidIncl, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq,
      map_add, map_sum, map_smul]

  have hCont_π : Continuous π := LinearMap.continuous_of_finiteDimensional π

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hq_basis : ∀ q : R3, q = q 0 • e₀ + q 1 • e₁ + q 2 • e₂ := by
    intro q
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  let planeOfAff : (R3 →ᵃ[ℝ] (Fin K.n → ℝ)) → R3 × ℝ := fun A =>
    let ℓ : R3 → ℝ := fun v => (A.linear v) a - (A.linear v) b
    (BraidClosure.mkR3 (ℓ e₀) (ℓ e₁) (ℓ e₂), (A 0) b - (A 0) a)

  have hPlaneId : ∀ (A : R3 →ᵃ[ℝ] (Fin K.n → ℝ)) (q : R3),
      (A q) a - (A q) b = inner ℝ (planeOfAff A).1 q - (planeOfAff A).2 := by
    intro A q
    let ℓ : R3 → ℝ := fun v => (A.linear v) a - (A.linear v) b
    have hAq : A q = A.linear q + A 0 := by
      simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : R3) q
    have hLin : A.linear q = q 0 • A.linear e₀ + q 1 • A.linear e₁ + q 2 • A.linear e₂ := by
      conv_lhs => rw [hq_basis q]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hInner : inner ℝ (planeOfAff A).1 q = q 0 * ℓ e₀ + q 1 * ℓ e₁ + q 2 * ℓ e₂ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [planeOfAff, ℓ, BraidClosure.mkR3, RCLike.inner_apply]
    rw [hAq, hLin, hInner]
    dsimp only [planeOfAff, ℓ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

  let A_of : ∀ H ∈ cells_E, R3 →ᵃ[ℝ] (Fin K.n → ℝ) :=
    fun H hH => Classical.choose (hCells_E H hH).2.2
  have hEq_A_of : ∀ (H : PolyCell3) (hH : H ∈ cells_E),
      Set.EqOn E_box (A_of H hH) (polyCellSet H) :=
    fun H hH => Classical.choose_spec (hCells_E H hH).2.2

  let planes : List (R3 × ℝ) :=
    cells_E.attach.map (fun p => planeOfAff (A_of p.1 p.2))
  let cells_E' : List PolyCell3 := ocSplitPolyCellsMany planes cells_E

  obtain ⟨hPart_E', hRefines, hSignDef⟩ := hPolySplit planes cells_E hPart_E

  have hSubcellEx : ∀ H' ∈ cells_E',
      ∃ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
        t' ∈ K'.tets ∧
        E_box' '' polyCellSet H' ⊆ zhSimplexCarrier K'.n (zhTetFinset t') ∧
        ∃ A_H' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn E_box' A_H' (polyCellSet H') := by
    intro H' hH'
    obtain ⟨H, hH, hSub⟩ := hRefines H' hH'
    let t := t_of_cell H
    let A_H := A_of H hH
    have ht : t ∈ K.tets := (hCells_E H hH).1
    have hSimp_H : E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset t) :=
      (hCells_E H hH).2.1
    have hEq_A : Set.EqOn E_box A_H (polyCellSet H) := hEq_A_of H hH
    by_cases hab : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · obtain ⟨L_le, L_ge, hEq_le, hImg_le, hEq_ge, hImg_ge⟩ := (hSplitL t ht).2 hab
      have hp_mem : planeOfAff A_H ∈ planes :=
        List.mem_map_of_mem (f := fun p : {x // x ∈ cells_E} => planeOfAff (A_of p.1 p.2))
          (List.mem_attach cells_E ⟨H, hH⟩)
      rcases hSignDef H' hH' (planeOfAff A_H) hp_mem with hSide_le | hSide_ge
      · have ht'_mem : fc1iMapTet4 (fc1iRepVert a) t ∈ K'.tets :=
          List.mem_flatMap.mpr ⟨t, ht, by simp [hab]⟩
        refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ht'_mem, ?_, L_le.toAffineMap.comp A_H, ?_⟩
        · rintro _ ⟨q, hq', rfl⟩
          have hqH : q ∈ polyCellSet H := hSub hq'
          have hEq_in : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
            hSimp_H (Set.mem_image_of_mem E_box hqH)
          have hDiff : (E_box q) a - (E_box q) b =
              inner ℝ (planeOfAff A_H).1 q - (planeOfAff A_H).2 := by
            rw [hEq_A hqH]
            exact hPlaneId A_H q
          have hle_ab : (E_box q) a ≤ (E_box q) b := by linarith [hSide_le q hq', hDiff]
          exact hImg_le (Set.mem_image_of_mem σ_inv ⟨hEq_in, hle_ab⟩)
        · intro q hq'
          have hqH : q ∈ polyCellSet H := hSub hq'
          have hEq_in : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
            hSimp_H (Set.mem_image_of_mem E_box hqH)
          have hDiff : (E_box q) a - (E_box q) b =
              inner ℝ (planeOfAff A_H).1 q - (planeOfAff A_H).2 := by
            rw [hEq_A hqH]
            exact hPlaneId A_H q
          have hle_ab : (E_box q) a ≤ (E_box q) b := by linarith [hSide_le q hq', hDiff]
          change σ_inv (E_box q) = L_le (A_H q)
          rw [hEq_le ⟨hEq_in, hle_ab⟩, hEq_A hqH]
      · have ht'_mem : fc1iMapTet4 (fc1iRepVert b) t ∈ K'.tets :=
          List.mem_flatMap.mpr ⟨t, ht, by simp [hab]⟩
        refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ht'_mem, ?_, L_ge.toAffineMap.comp A_H, ?_⟩
        · rintro _ ⟨q, hq', rfl⟩
          have hqH : q ∈ polyCellSet H := hSub hq'
          have hEq_in : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
            hSimp_H (Set.mem_image_of_mem E_box hqH)
          have hDiff : (E_box q) a - (E_box q) b =
              inner ℝ (planeOfAff A_H).1 q - (planeOfAff A_H).2 := by
            rw [hEq_A hqH]
            exact hPlaneId A_H q
          have hge_ab : (E_box q) b ≤ (E_box q) a := by linarith [hSide_ge q hq', hDiff]
          exact hImg_ge (Set.mem_image_of_mem σ_inv ⟨hEq_in, hge_ab⟩)
        · intro q hq'
          have hqH : q ∈ polyCellSet H := hSub hq'
          have hEq_in : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
            hSimp_H (Set.mem_image_of_mem E_box hqH)
          have hDiff : (E_box q) a - (E_box q) b =
              inner ℝ (planeOfAff A_H).1 q - (planeOfAff A_H).2 := by
            rw [hEq_A hqH]
            exact hPlaneId A_H q
          have hge_ab : (E_box q) b ≤ (E_box q) a := by linarith [hSide_ge q hq', hDiff]
          change σ_inv (E_box q) = L_ge (A_H q)
          rw [hEq_ge ⟨hEq_in, hge_ab⟩, hEq_A hqH]
    · obtain ⟨ht'_mem, L₀, hEq_L₀, hImg_L₀⟩ := (hSplitL t ht).1 hab
      refine ⟨fc1iMapTet4 Fin.castSucc t, ht'_mem, ?_, L₀.toAffineMap.comp A_H, ?_⟩
      · rintro _ ⟨q, hq', rfl⟩
        have hqH : q ∈ polyCellSet H := hSub hq'
        have hEq_in : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
          hSimp_H (Set.mem_image_of_mem E_box hqH)
        exact hImg_L₀ (Set.mem_image_of_mem σ_inv hEq_in)
      · intro q hq'
        have hqH : q ∈ polyCellSet H := hSub hq'
        have hEq_in : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
          hSimp_H (Set.mem_image_of_mem E_box hqH)
        change σ_inv (E_box q) = L₀ (A_H q)
        rw [hEq_L₀ hEq_in, hEq_A hqH]

  let t_of_cell' : PolyCell3 → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) := fun H' =>
    if h : H' ∈ cells_E' then
      Classical.choose (hSubcellEx H' h)
    else
      (Fin.last K.n, Fin.last K.n, Fin.last K.n, Fin.last K.n)

  have hCells_E' : ∀ H' ∈ cells_E',
      t_of_cell' H' ∈ K'.tets ∧
      E_box' '' polyCellSet H' ⊆ zhSimplexCarrier K'.n (zhTetFinset (t_of_cell' H')) ∧
      ∃ A_H' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn E_box' A_H' (polyCellSet H') := by
    intro H' hH'
    simp only [t_of_cell', hH', ↓reduceDIte]
    exact Classical.choose_spec (hSubcellEx H' hH')

  have hLevel_K : ∀ w ∈ K.carrier,
      ψ_K w = QuotientAddGroup.mk c₁ ↔ w ∈ surf2Carrier K.n (fc1SurfTris K X₀) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hSlice
    exact h

  have hLevel_K' : ∀ w' ∈ K'.carrier,
      ψ_K' w' = QuotientAddGroup.mk c₁ ↔ w' ∈ surf2Carrier K'.n (fc1SurfTris K' X₀') := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hSlice'
    exact h

  have hRimInCube : ∀ t ∈ Set.Icc (0 : ℝ) 1, (3 / 4 : ℝ) • zhSqRim t ∈ closedCube3 1 := by
    have hRim1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3, |zhSqRim t i| ≤ 1 := by
      rintro t ⟨ht0, ht1⟩ i
      dsimp only [zhSqRim]
      split_ifs with h1 h2 h3 <;>
        fin_cases i <;>
        simp only [BraidClosure.mkR3, WithLp.ofLp_toLp] <;>
        norm_num <;>
        rw [abs_le] <;>
        constructor <;>
        linarith
    intro t ht i
    have h1 := hRim1 t ht i
    have h0 := abs_nonneg (zhSqRim t i)
    change |(3 / 4 : ℝ) * zhSqRim t i| ≤ 1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    linarith

  refine ⟨cells_E', t_of_cell', ?_, hPart_E', hCells_E', hPiE'⟩
  refine ⟨hCstar_step.1, ?_, hSig, hr3_amid, hamid_hi, hDisj_X1_Cmid, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCstar_step.2.1]
    exact hPosWt
  · intro t' ht' hNonempty
    rcases hNonempty with ⟨v', hv'_inter⟩
    obtain ⟨hv'_t', hv'_X0'⟩ := Finset.mem_inter.mp hv'_inter
    rcases Finset.mem_image.mp hv'_X0' with ⟨v, hv_X0, rfl⟩
    obtain ⟨t, ht, hSub_t, hVert_t⟩ := hParentWeak t' ht'
    have hv_t : v ∈ zhTetFinset t := hVert_t v hv'_t'
    have hDisj_t := hDisj_X0_Cmid t ht ⟨v, Finset.mem_inter.mpr ⟨hv_t, hv_X0⟩⟩
    refine Disjoint.mono_left ?_ hDisj_t
    rintro _ ⟨w', hw', rfl⟩
    rw [hIotaEq w']
    exact Set.mem_image_of_mem ι_K (hSub_t (Set.mem_image_of_mem π hw'))
  · exact hCont_σ.comp hCont_E (fun q hq => hEq_carr q hq)
  · intro q₁ hq₁ q₂ hq₂ hEq
    apply hInj_E hq₁ hq₂
    calc E_box q₁ = π (E_box' q₁) := (hPiE' q₁ hq₁).symm
      _ = π (E_box' q₂) := congrArg π hEq
      _ = E_box q₂ := hPiE' q₂ hq₂
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hE'q_carr q hq, fun hbdry => hEq_not_bdry q hq ?_⟩
    rw [← hPiE' q hq]
    exact (hBdry_iff (E_box' q) (hE'q_carr q hq)).mp hbdry
  · refine Disjoint.mono_left ?_ hDisj_E_Cmid
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [hIotaEq (E_box' q), hPiE' q hq]
    exact Set.mem_image_of_mem ι_K (Set.mem_image_of_mem E_box hq)
  · refine ⟨cells_E', hPart_E', fun H' hH' => ?_⟩
    obtain ⟨ht'_mem, hSub_simp', hAff'⟩ := hCells_E' H' hH'
    exact ⟨hAff', ⟨t_of_cell' H', ht'_mem, hSub_simp'⟩⟩
  · refine ⟨π ⁻¹' O_box, hOpen_O.preimage hCont_π, ?_⟩
    ext w'
    constructor
    · rintro ⟨hw'_O, hw'_carr⟩
      have hπ_in : π w' ∈ E_box '' openCube3 (31 / 32) := by
        rw [← hEq_O]
        exact ⟨hw'_O, hMaps_π hw'_carr⟩
      rcases hπ_in with ⟨q, hq, hEq_q⟩
      refine ⟨q, hq, ?_⟩
      change σ_inv (E_box q) = w'
      rw [hEq_q]
      exact hLeft_σ w' hw'_carr
    · rintro ⟨q, hq_open, rfl⟩
      have hq : q ∈ closedCube3 1 := fun i => le_of_lt (lt_trans (hq_open i) (by norm_num))
      refine ⟨?_, hE'q_carr q hq⟩
      change π (E_box' q) ∈ O_box
      rw [hPiE' q hq]
      have h_in : E_box q ∈ O_box ∩ K.carrier := by
        rw [hEq_O]
        exact Set.mem_image_of_mem E_box hq_open
      exact h_in.1
  · intro q hq
    rw [← hLevel_K' (E_box' q) (hE'q_carr q hq)]
    change ψ_K (π (E_box' q)) = QuotientAddGroup.mk c₁ ↔ _
    rw [hPiE' q hq, hLevel_K (E_box q) (hEq_carr q hq)]
    exact hSurf_iff_E q hq
  · intro q hq hm
    exact hCstar_step.2.2.1 (hSurf_Cstar_E q hq hm)
  · rintro ⟨H', p₀', hp₀'_mem, hCont_H', hMaps_H', hPer_H', hEnds_H'⟩
    apply hNotNull_E
    refine ⟨π ∘ H', π p₀', hCstar_step.2.2.2 hp₀'_mem, hCont_π.comp_continuousOn hCont_H',
      ?_, ?_, ?_⟩
    · intro s hs t ht
      exact hCstar_step.2.2.2 (hMaps_H' s hs t ht)
    · intro s hs
      exact congrArg π (hPer_H' s hs)
    · intro t ht
      refine ⟨?_, congrArg π (hEnds_H' t ht).2⟩
      change π (H' (0, t)) = E_box ((3 / 4 : ℝ) • zhSqRim t)
      rw [(hEnds_H' t ht).1, hPiE' _ (hRimInCube t ht)]
  · refine ⟨u_box, hu_cont, ?_, hu_eq, hu_in, hu_out⟩
    intro q hq
    change ψ_K (π (E_box' q)) = QuotientAddGroup.mk (u_box q)
    rw [hPiE' q hq]
    exact hu_lift q hq


theorem cut2ad_shell_isolation_and_box_pullback : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
        (C_star : Finset (Fin K.n))
        (σ_attach α_mid : ℝ)
        (E_box : R3 → (Fin K.n → ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K C_star σ_attach α_mid E_box →
        ∃ (K₁ : ZHCombMan3)
          (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
          (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
          (X₀₁ C_star₁ : Finset (Fin K₁.n))
          (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
          (E_box₁ : R3 → (Fin K₁.n → ℝ))
          (u_box : R3 → ℝ)
          (cells_E₁ : List PolyCell3)
          (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
          IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
            K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ ∧
          Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
            C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ ∧
          cut2CompMeasure K₁ X₀₁ = cut2CompMeasure K X₀ :=
by
  classical
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    _hMan_W11 _hBdry_W11 _ht0 _hInj_ι1 hInter_X1_M1
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K C_star σ_attach α_mid E_box
    hSlice₀ hHandle₀

  
  
  
  have hPolySplit :
      ∀ (X : Set R3) (planes : List (R3 × ℝ)) (cells : List PolyCell3),
        IsPolyCellPartition X cells →
        let cells' := ocSplitPolyCellsMany planes cells
        IsPolyCellPartition X cells' ∧
        (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ cells', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x)) := by
    have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hPairwiseEq :
        ∀ cells : List PolyCell3,
          (∀ i j : Fin cells.length, i ≠ j →
            Disjoint (interior (polyCellSet cells[i])) (interior (polyCellSet cells[j]))) ↔
          List.Pairwise
            (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) cells := by
      intro cells
      rw [List.pairwise_iff_getElem]
      constructor
      · intro h i j hi hj hij
        exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => Nat.ne_of_lt hij (Fin.ext_iff.mp heq))
      · intro h i j hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact h i.val j.val i.isLt j.isLt hlt
        · exact absurd (Fin.ext heq) hij
        · exact (h j.val i.val j.isLt i.isLt hgt).symm
    have hOpenPull :
        ∀ (H : PolyCell3) (n : R3) (c : ℝ),
          (interior (polyCellSet H)).Nonempty →
          (∃ y ∈ polyCellSet H, inner ℝ n y < c) →
          (interior {x ∈ polyCellSet H | inner ℝ n x ≤ c}).Nonempty := by
      rintro H n c ⟨x₀, hx₀⟩ ⟨y, hyC, hyn⟩
      obtain ⟨r₀, hr₀_pos, hBall₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
      let a : ℝ := c - inner ℝ n y
      have ha_pos : 0 < a := by dsimp [a]; linarith
      let M : ℝ := |inner ℝ n x₀ - inner ℝ n y| + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      let t : ℝ := min (1 / 2) (a / (2 * M))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos ha_pos (by linarith))
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ a / (2 * M) := min_le_right _ _
      have h1t_nonneg : 0 ≤ 1 - t := by linarith
      let z : R3 := (1 - t) • y + t • x₀
      have hz_lt : inner ℝ n z < c := by
        have hcalc : inner ℝ n z = inner ℝ n y + t * (inner ℝ n x₀ - inner ℝ n y) := by
          dsimp [z]
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          ring
        have hdiff_le : inner ℝ n x₀ - inner ℝ n y ≤ M := by
          dsimp [M]; linarith [le_abs_self (inner ℝ n x₀ - inner ℝ n y)]
        have hmul_le : t * (inner ℝ n x₀ - inner ℝ n y) ≤ a / 2 := by
          calc t * (inner ℝ n x₀ - inner ℝ n y)
              ≤ t * M := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt ht_pos)
            _ ≤ (a / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le_div (le_of_lt hM_pos)
            _ = a / 2 := by field_simp [ne_of_gt hM_pos]
        dsimp [a] at hmul_le ha_pos
        linarith
      have hz_intC : z ∈ interior (polyCellSet H) := by
        refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos ht_pos hr₀_pos))
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm] at hu
        let w : R3 := x₀ + t⁻¹ • (u - z)
        have hw_ball : w ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff_w : w - x₀ = t⁻¹ • (u - z) := by dsimp [w]; abel
          rw [hdiff_w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
          exact (inv_mul_lt_iff₀ ht_pos).mpr hu
        have hwC : w ∈ polyCellSet H := hBall₀ hw_ball
        have hu_eq : (1 - t) • y + t • w = u := by
          dsimp [w, z]
          rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
          abel
        rw [← hu_eq]
        exact hConvCell H hyC hwC h1t_nonneg (le_of_lt ht_pos) (by ring)
      let U : Set R3 := interior (polyCellSet H) ∩ {u : R3 | inner ℝ n u < c}
      have hU_open : IsOpen U :=
        isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      have hU_sub : U ⊆ {x ∈ polyCellSet H | inner ℝ n x ≤ c} :=
        fun u hu => ⟨interior_subset hu.1, le_of_lt hu.2⟩
      exact ⟨z, interior_maximal hU_sub hU_open ⟨hz_intC, hz_lt⟩⟩
    have hSingleCell :
        ∀ (p : R3 × ℝ) (H : PolyCell3),
          (interior (polyCellSet H)).Nonempty →
          let L := ocSplitPolyCellByPlane p H
          (∀ H' ∈ L,
            (interior (polyCellSet H')).Nonempty ∧
            polyCellSet H' ⊆ polyCellSet H ∧
            ((∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
             (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x))) ∧
          List.Pairwise
            (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) L ∧
          polyCellSet H = {x : R3 | ∃ H' ∈ L, x ∈ polyCellSet H'} := by
      intro p H hIntH
      by_cases hp0 : p.1 = 0
      · have hL_eq : ocSplitPolyCellByPlane p H = [H] := by
          unfold ocSplitPolyCellByPlane
          split_ifs with hd
          · rfl
          · exact absurd (@decide_eq_true (p.1 = 0) (Classical.propDecidable _) hp0) hd
        dsimp only
        rw [hL_eq]
        refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
        · intro H' hH'
          rw [List.mem_singleton] at hH'
          subst hH'
          refine ⟨hIntH, Set.Subset.rfl, ?_⟩
          rcases le_total p.2 0 with hle | hge
          · right; intro x _; rw [hp0, inner_zero_left]; exact hle
          · left; intro x _; rw [hp0, inner_zero_left]; exact hge
        · ext x; simp
      · let H_pos : PolyCell3 := H ++ [p]
        let H_neg : PolyCell3 := H ++ [(-p.1, -p.2)]
        have hPosSet : polyCellSet H_pos = {x ∈ polyCellSet H | inner ℝ p.1 x ≤ p.2} := by
          ext x
          simp only [H_pos, polyCellSet, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
          exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), h p (Or.inr rfl)⟩,
            fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (fun hqp => hqp ▸ h2)⟩
        have hNegSet : polyCellSet H_neg = {x ∈ polyCellSet H | p.2 ≤ inner ℝ p.1 x} := by
          ext x
          simp only [H_neg, polyCellSet, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
          refine ⟨fun h => ⟨fun q hq => h q (Or.inl hq), ?_⟩, fun ⟨h1, h2⟩ q hq => ?_⟩
          · have hn := h (-p.1, -p.2) (Or.inr rfl)
            dsimp at hn; rw [inner_neg_left] at hn; linarith
          · rcases hq with hqH | rfl
            · exact h1 q hqH
            · dsimp; rw [inner_neg_left]; linarith
        have hNegSet' : polyCellSet H_neg = {x ∈ polyCellSet H | inner ℝ (-p.1) x ≤ -p.2} := by
          ext x
          simp only [H_neg, polyCellSet, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
          exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), h (-p.1, -p.2) (Or.inr rfl)⟩,
            fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (fun hqp => hqp ▸ h2)⟩
        have hL_eq :
            ocSplitPolyCellByPlane p H =
              ([H_pos, H_neg]).filter (fun H' =>
                @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)) := by
          unfold ocSplitPolyCellByPlane
          split_ifs with hd
          · exact absurd (@of_decide_eq_true (p.1 = 0) (Classical.propDecidable _) hd) hp0
          · rfl
        have hDisjPosNeg :
            Disjoint (interior (polyCellSet H_pos)) (interior (polyCellSet H_neg)) := by
          rw [Set.disjoint_left]
          intro x hx_pos hx_neg
          obtain ⟨r₁, hr₁, hB₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_pos)
          obtain ⟨r₂, hr₂, hB₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_neg)
          have hx_le : inner ℝ p.1 x ≤ p.2 := (hPosSet ▸ interior_subset hx_pos).2
          have hx_ge : p.2 ≤ inner ℝ p.1 x := (hNegSet ▸ interior_subset hx_neg).2
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let r : ℝ := min r₁ r₂
          have hr : 0 < r := lt_min hr₁ hr₂
          let δ : ℝ := r / (2 * ‖p.1‖)
          have hδ_pos : 0 < δ := div_pos hr (by positivity)
          let y : R3 := x + δ • p.1
          have hy_dist : dist y x < r := by
            rw [dist_eq_norm, show y - x = δ • p.1 by dsimp [y]; abel, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have hcalc : δ * ‖p.1‖ = r / 2 := by
              dsimp [δ]; field_simp [ne_of_gt hnorm_pos]
            linarith
          have hy_pos : y ∈ polyCellSet H_pos :=
            hB₁ (Metric.mem_ball.mpr (lt_of_lt_of_le hy_dist (min_le_left _ _)))
          have hy_le : inner ℝ p.1 y ≤ p.2 := (hPosSet ▸ hy_pos).2
          have hy_inner : inner ℝ p.1 y = inner ℝ p.1 x + δ * ‖p.1‖ ^ 2 := by
            dsimp [y]
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hpos_term : 0 < δ * ‖p.1‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hnorm_pos)
          linarith
        dsimp only
        rw [hL_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro H' hH'
          obtain ⟨hMem, hDec⟩ := List.mem_filter.mp hH'
          have hNonempty : (interior (polyCellSet H')).Nonempty := of_decide_eq_true hDec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · exact ⟨hNonempty, fun x hx => (hPosSet ▸ hx).1,
              Or.inl (fun x hx => (hPosSet ▸ hx).2)⟩
          · exact ⟨hNonempty, fun x hx => (hNegSet ▸ hx).1,
              Or.inr (fun x hx => (hNegSet ▸ hx).2)⟩
        · cases hb1 : @decide (interior (polyCellSet H_pos)).Nonempty (Classical.propDecidable _) <;>
          cases hb2 : @decide (interior (polyCellSet H_neg)).Nonempty (Classical.propDecidable _) <;>
          simp [List.filter, hb1, hb2, hDisjPosNeg]
        · ext x
          simp only [Set.mem_setOf_eq]
          constructor
          · intro hxC
            by_cases hIntPos : (interior (polyCellSet H_pos)).Nonempty
            · have hMemPos :
                  H_pos ∈ ([H_pos, H_neg]).filter (fun H' =>
                    @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)) :=
                List.mem_filter.mpr ⟨by simp, decide_eq_true hIntPos⟩
              by_cases hIntNeg : (interior (polyCellSet H_neg)).Nonempty
              · have hMemNeg :
                    H_neg ∈ ([H_pos, H_neg]).filter (fun H' =>
                      @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)) :=
                  List.mem_filter.mpr ⟨by simp, decide_eq_true hIntNeg⟩
                rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
                · exact ⟨H_pos, hMemPos, hPosSet ▸ ⟨hxC, hle⟩⟩
                · exact ⟨H_neg, hMemNeg, hNegSet ▸ ⟨hxC, hge⟩⟩
              · have hNoStrict : ¬ ∃ y ∈ polyCellSet H, inner ℝ (-p.1) y < -p.2 := by
                  intro hex
                  exact hIntNeg (hNegSet' ▸ hOpenPull H (-p.1) (-p.2) hIntH hex)
                have hle : inner ℝ p.1 x ≤ p.2 := by
                  by_contra hgt
                  apply hNoStrict
                  refine ⟨x, hxC, ?_⟩
                  rw [inner_neg_left]
                  linarith
                exact ⟨H_pos, hMemPos, hPosSet ▸ ⟨hxC, hle⟩⟩
            · have hNoStrict : ¬ ∃ y ∈ polyCellSet H, inner ℝ p.1 y < p.2 := by
                intro hex
                exact hIntPos (hPosSet ▸ hOpenPull H p.1 p.2 hIntH hex)
              have hSubNeg : polyCellSet H ⊆ polyCellSet H_neg := by
                intro y hy
                rw [hNegSet]
                refine ⟨hy, ?_⟩
                by_contra hlt
                exact hNoStrict ⟨y, hy, by linarith⟩
              have hIntNeg : (interior (polyCellSet H_neg)).Nonempty :=
                hIntH.mono (interior_mono hSubNeg)
              have hMemNeg :
                  H_neg ∈ ([H_pos, H_neg]).filter (fun H' =>
                    @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)) :=
                List.mem_filter.mpr ⟨by simp, decide_eq_true hIntNeg⟩
              exact ⟨H_neg, hMemNeg, hSubNeg hxC⟩
          · rintro ⟨H', hH', hxH'⟩
            obtain ⟨hMem, _⟩ := List.mem_filter.mp hH'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · exact (hPosSet ▸ hxH').1
            · exact (hNegSet ▸ hxH').1
    have hSplitList :
        ∀ (X : Set R3) (p : R3 × ℝ) (cells : List PolyCell3),
          IsPolyCellPartition X cells →
          let cells' := ocSplitPolyCellsList p cells
          IsPolyCellPartition X cells' ∧
          (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
          (∀ H' ∈ cells',
            (∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x)) := by
      intro X p cells hPart
      rcases hPart with ⟨hNonempty, hDisjIdx, rfl⟩
      have hPW :
          List.Pairwise
            (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) cells :=
        (hPairwiseEq cells).mp hDisjIdx
      clear hDisjIdx
      suffices hAux :
          let cells' := ocSplitPolyCellsList p cells
          (∀ H' ∈ cells', (interior (polyCellSet H')).Nonempty) ∧
          List.Pairwise
            (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) cells' ∧
          ({x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} =
            {x : R3 | ∃ H' ∈ cells', x ∈ polyCellSet H'}) ∧
          (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
          (∀ H' ∈ cells',
            (∀ x ∈ polyCellSet H', inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 x)) by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hAux
        exact ⟨⟨h1, (hPairwiseEq _).mpr h2, h3⟩, h4, h5⟩
      induction cells with
      | nil =>
        simp [ocSplitPolyCellsList]
      | cons H rest ih =>
        obtain ⟨hRelH, hPW_rest⟩ := List.pairwise_cons.mp hPW
        have hIntH : (interior (polyCellSet H)).Nonempty := hNonempty H (List.mem_cons_self)
        have hNonempty_rest : ∀ H₁ ∈ rest, (interior (polyCellSet H₁)).Nonempty :=
          fun H₁ hH₁ => hNonempty H₁ (List.mem_cons_of_mem H hH₁)
        obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih hNonempty_rest hPW_rest
        obtain ⟨hs1, hs2, hs3⟩ := hSingleCell p H hIntH
        dsimp only [ocSplitPolyCellsList]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro H' hH'
          rcases List.mem_append.mp hH' with hL | hR
          · exact (hs1 H' hL).1
          · exact ih1 H' hR
        · rw [List.pairwise_append]
          refine ⟨hs2, ih2, ?_⟩
          intro H₁ hH₁ H₂ hH₂
          obtain ⟨H_par, hH_par, hSub₂⟩ := ih4 H₂ hH₂
          exact (hRelH H_par hH_par).mono (interior_mono (hs1 H₁ hH₁).2.1) (interior_mono hSub₂)
        · ext x
          simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append]
          constructor
          · rintro ⟨H₀, rfl | hMemRest, hx₀⟩
            · rw [hs3] at hx₀
              rcases hx₀ with ⟨H', hH', hxH'⟩
              exact ⟨H', Or.inl hH', hxH'⟩
            · have hx_rest : x ∈ {y : R3 | ∃ H₁ ∈ rest, y ∈ polyCellSet H₁} := ⟨H₀, hMemRest, hx₀⟩
              rw [ih3] at hx_rest
              rcases hx_rest with ⟨H', hH', hxH'⟩
              exact ⟨H', Or.inr hH', hxH'⟩
          · rintro ⟨H', hL | hR, hxH'⟩
            · exact ⟨H, Or.inl rfl, (hs1 H' hL).2.1 hxH'⟩
            · have hx_rest : x ∈ {y : R3 | ∃ H' ∈ ocSplitPolyCellsList p rest, y ∈ polyCellSet H'} :=
                ⟨H', hR, hxH'⟩
              rw [← ih3] at hx_rest
              rcases hx_rest with ⟨H₀, hMemRest, hx₀⟩
              exact ⟨H₀, Or.inr hMemRest, hx₀⟩
        · intro H' hH'
          rcases List.mem_append.mp hH' with hL | hR
          · exact ⟨H, List.mem_cons_self, (hs1 H' hL).2.1⟩
          · obtain ⟨H₀, hH₀, hSub⟩ := ih4 H' hR
            exact ⟨H₀, List.mem_cons_of_mem H hH₀, hSub⟩
        · intro H' hH'
          rcases List.mem_append.mp hH' with hL | hR
          · exact (hs1 H' hL).2.2
          · exact ih5 H' hR
    intro X planes
    induction planes with
    | nil =>
      intro cells hPart
      exact ⟨hPart, fun H' hH' => ⟨H', hH', Set.Subset.rfl⟩, fun _ _ _ hp => absurd hp List.not_mem_nil⟩
    | cons p ps ih =>
      intro cells hPart
      obtain ⟨hPart₁, hSub₁, hSign₁⟩ := hSplitList X p cells hPart
      obtain ⟨hPart₂, hSub₂, hSign₂⟩ := ih (ocSplitPolyCellsList p cells) hPart₁
      dsimp only [ocSplitPolyCellsMany]
      refine ⟨hPart₂, ?_, ?_⟩
      · intro H' hH'
        obtain ⟨H₁, hH₁, hSub_21⟩ := hSub₂ H' hH'
        obtain ⟨H₀, hH₀, hSub_10⟩ := hSub₁ H₁ hH₁
        exact ⟨H₀, hH₀, hSub_21.trans hSub_10⟩
      · intro H' hH' q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · obtain ⟨H₁, hH₁, hSub_21⟩ := hSub₂ H' hH'
          rcases hSign₁ H₁ hH₁ with hle | hge
          · exact Or.inl (fun x hx => hle x (hSub_21 hx))
          · exact Or.inr (fun x hx => hge x (hSub_21 hx))
        · exact hSign₂ H' hH' q hq_ps

  
  
  
  have hConvStdTet : Convex ℝ stdTetSet3 := by
    rintro x ⟨hx0, hx1, hx2, hxs⟩ y ⟨hy0, hy1, hy2, hys⟩ a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    calc (a * x 0 + b * y 0) + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
        = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
      _ = 1 := by linarith

  have hBaryMem : wtBary3 ∈ stdTetSet3 := by
    dsimp [wtBary3, stdTetSet3, BraidClosure.mkR3]
    norm_num

  have hHomTetMono :
      ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → 0 < β → wtClosedHomTet α ⊆ wtClosedHomTet β := by
    rintro α β hα0 hαβ hβ_pos _ ⟨v, hv, rfl⟩
    let c : ℝ := α / β
    have hc0 : 0 ≤ c := div_nonneg hα0 (le_of_lt hβ_pos)
    have hc1 : c ≤ 1 := (div_le_one hβ_pos).mpr hαβ
    have h1c0 : 0 ≤ 1 - c := by linarith
    let w : R3 := (1 - c) • wtBary3 + c • v
    have hw_mem : w ∈ stdTetSet3 := hConvStdTet hBaryMem hv h1c0 hc0 (by ring)
    refine ⟨w, hw_mem, ?_⟩
    dsimp [w]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have hmul : β * c = α := by dsimp [c]; exact mul_div_cancel₀ α (ne_of_gt hβ_pos)
    have hcoef : (1 - β) + β * (1 - c) = 1 - α := by linarith
    rw [hmul, hcoef]

  have hEmbAff :
      ∀ (x y : R3) (s₁ s₂ : ℝ), s₁ + s₂ = 1 →
        zhStdTetEmbed W₁₁.n t₀ (s₁ • x + s₂ • y) =
          s₁ • zhStdTetEmbed W₁₁.n t₀ x + s₂ • zhStdTetEmbed W₁₁.n t₀ y := by
    intro x y s₁ s₂ hs
    ext k
    simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, PiLp.add_apply, PiLp.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 1 - (s₁ * x 0 + s₂ * y 0) - (s₁ * x 1 + s₂ * y 1) - (s₁ * x 2 + s₂ * y 2) =
        s₁ * (1 - x 0 - x 1 - x 2) + s₂ * (1 - y 0 - y 1 - y 2) := by
      calc 1 - (s₁ * x 0 + s₂ * y 0) - (s₁ * x 1 + s₂ * y 1) - (s₁ * x 2 + s₂ * y 2)
          = (s₁ + s₂) - (s₁ * x 0 + s₂ * y 0) - (s₁ * x 1 + s₂ * y 1) - (s₁ * x 2 + s₂ * y 2) := by
              rw [hs]
        _ = s₁ * (1 - x 0 - x 1 - x 2) + s₂ * (1 - y 0 - y 1 - y 2) := by ring
    dsimp [Matrix.vecHead, Matrix.vecTail]
    rw [h1]
    ring

  let C_mid : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid

  have hConvCmid : Convex ℝ C_mid := by
    rintro _ ⟨u₁, ⟨v₁, hv₁, rfl⟩, rfl⟩ _ ⟨u₂, ⟨v₂, hv₂, rfl⟩, rfl⟩ s₁ s₂ hs₁ hs₂ hs
    refine ⟨(1 - α_mid) • wtBary3 + α_mid • (s₁ • v₁ + s₂ • v₂),
      ⟨s₁ • v₁ + s₂ • v₂, hConvStdTet hv₁ hv₂ hs₁ hs₂ hs, rfl⟩, ?_⟩
    have hcomb :
        (1 - α_mid) • wtBary3 + α_mid • (s₁ • v₁ + s₂ • v₂) =
          s₁ • ((1 - α_mid) • wtBary3 + α_mid • v₁) +
          s₂ • ((1 - α_mid) • wtBary3 + α_mid • v₂) := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (1 - α_mid) * wtBary3 i + α_mid * (s₁ * v₁ i + s₂ * v₂ i)
          = (s₁ + s₂) * ((1 - α_mid) * wtBary3 i) + α_mid * (s₁ * v₁ i + s₂ * v₂ i) := by
              rw [hs, one_mul]
        _ = s₁ * ((1 - α_mid) * wtBary3 i + α_mid * v₁ i) +
            s₂ * ((1 - α_mid) * wtBary3 i + α_mid * v₂ i) := by ring
    rw [hcomb, hEmbAff _ _ s₁ s₂ hs]

  have hHomVertMem : ∀ (r : ℝ) (j : Fin 4), wtHomTetVert r j ∈ wtClosedHomTet r := by
    intro r j
    refine ⟨![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
      BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j, ?_, rfl⟩
    fin_cases j <;> simp [stdTetSet3, BraidClosure.mkR3]

  have hSingleInSimplex :
      ∀ {n : ℕ} {s : Finset (Fin n)} {u : Fin n},
        u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hu
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = u
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · exact Pi.single_eq_of_ne (fun h : i = u => hi (h.symm ▸ hu)) 1

  have hShellProps :
      ∀ (K_s : ZHCombMan3)
        (ι_s : (Fin K_s.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_m_s T_p_s S_mid_s : Set (Fin K_s.n → ℝ))
        (v_r2_s v_r3_s : Fin 4 → Fin K_s.n)
        (X₀_s C_star_s : Finset (Fin K_s.n))
        (ψ_s y₂_s : (Fin K_s.n → ℝ) → AddCircle (1 : ℝ))
        (E_s : R3 → (Fin K_s.n → ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K_s ι_s T_m_s T_p_s S_mid_s v_r2_s v_r3_s X₀_s ψ_s y₂_s →
        IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K_s ι_s X₀_s ψ_s C_star_s σ_attach α_mid E_s →
        let V_sh : Finset (Fin K_s.n) := Finset.univ.image v_r2_s ∪ Finset.univ.image v_r3_s
        (∀ u ∈ V_sh, ι_s (Pi.single u 1) ∈ C_mid) ∧
        (∀ j : Fin 4, ∀ f_b : Finset (Fin K_s.n), K_s.isBdryFace f_b → v_r3_s j ∉ f_b) ∧
        (∀ t ∈ K_s.tets, (zhTetFinset t ∩ V_sh).Nonempty →
          (zhTetFinset t ⊆ V_sh ∧
            ∀ v ∈ zhTetFinset t,
              (∃ f_b : Finset (Fin K_s.n), K_s.isBdryFace f_b ∧ v ∈ f_b) →
              v ∈ Finset.univ.image v_r2_s) ∨
          (∃ j : Fin 4, v_r3_s j ∈ zhTetFinset t ∧
            Disjoint (zhTetFinset t) (Finset.univ.image v_r2_s))) ∧
        (∀ t ∈ K_s.tets, (zhTetFinset t ∩ V_sh).Nonempty → Disjoint (zhTetFinset t) X₀_s) := by
    intro K_s ι_s T_m_s T_p_s S_mid_s v_r2_s v_r3_s X₀_s C_star_s ψ_s y₂_s E_s hSl hHa
    obtain ⟨hr2_lo, hr2_r3, _hr3_hi, _hc1_lo, _hc1_hi, _hFC1, _hPre, _hInj, _hImg,
      _hCl_m, _hCl_p, _hCl_s, _hDisj_mp, _hDisj_ms, _hDisj_ps, hBdry_s,
      hImg_m, hImg_p, hShell_s, _⟩ := hSl
    obtain ⟨_hCstar, _hPosWt, _hSig, hr3_amid, _hamid_hi, hDisj_X1_Cmid, hDisj_X0_Cmid, _⟩ := hHa
    obtain ⟨_hInj2, _hInj3, hNe23, hVr2_img, hVr3_img, hSmid_eq, _hPatIn, hVr2_tet⟩ := hShell_s
    have hr2_0 : 0 ≤ r₂ := by linarith
    have hr3_0 : 0 ≤ r₃ := by linarith
    have hamid_pos : 0 < α_mid := by linarith
    have hSub_r2 : wtClosedHomTet r₂ ⊆ wtClosedHomTet α_mid :=
      hHomTetMono hr2_0 (le_of_lt (lt_trans hr2_r3 hr3_amid)) hamid_pos
    have hSub_r3 : wtClosedHomTet r₃ ⊆ wtClosedHomTet α_mid :=
      hHomTetMono hr3_0 (le_of_lt hr3_amid) hamid_pos
    intro V_sh
    have hVertCmid : ∀ u ∈ V_sh, ι_s (Pi.single u 1) ∈ C_mid := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu2 | hu3
      · rcases Finset.mem_image.mp hu2 with ⟨j, _, rfl⟩
        rw [hVr2_img j]
        exact Set.mem_image_of_mem _ (hSub_r2 (hHomVertMem r₂ j))
      · rcases Finset.mem_image.mp hu3 with ⟨j, _, rfl⟩
        rw [hVr3_img j]
        exact Set.mem_image_of_mem _ (hSub_r3 (hHomVertMem r₃ j))
    have hVr3Int : ∀ j : Fin 4, ∀ f_b : Finset (Fin K_s.n), K_s.isBdryFace f_b → v_r3_s j ∉ f_b := by
      intro j f_b hfb hMem
      let a := v_r3_s j
      have ha_bdry : Pi.single a (1 : ℝ) ∈ K_s.bdryCarrier :=
        ⟨f_b, hfb, hSingleInSimplex hMem⟩
      rw [hBdry_s] at ha_bdry
      have ha_Cmid : ι_s (Pi.single a 1) ∈ C_mid :=
        hVertCmid a (Finset.mem_union_right _ (Finset.mem_image_of_mem v_r3_s (Finset.mem_univ j)))
      rcases ha_bdry with (ha_m | ha_p) | ha_s
      · have h_in : ι_s (Pi.single a 1) ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := by
          rw [Set.image_union, ← hImg_m]
          exact Or.inl (Set.mem_image_of_mem ι_s ha_m)
        rw [← hInter_X1_M1] at h_in
        exact Set.disjoint_left.mp hDisj_X1_Cmid h_in.1 ha_Cmid
      · have h_in : ι_s (Pi.single a 1) ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := by
          rw [Set.image_union, ← hImg_p]
          exact Or.inr (Set.mem_image_of_mem ι_s ha_p)
        rw [← hInter_X1_M1] at h_in
        exact Set.disjoint_left.mp hDisj_X1_Cmid h_in.1 ha_Cmid
      · rw [hSmid_eq, Set.mem_iUnion] at ha_s
        rcases ha_s with ⟨i, ha_fi⟩
        have ha_mem_fi : a ∈ (Finset.univ.erase i).image v_r2_s := by
          by_contra hnot
          have h0 := ha_fi.2.2 a hnot
          simp at h0
        rcases Finset.mem_image.mp ha_mem_fi with ⟨k, _, hk_eq⟩
        exact hNe23 k j hk_eq
    refine ⟨hVertCmid, hVr3Int, ?_, ?_⟩
    · intro t ht hNonempty
      by_cases hex2 : ∃ i : Fin 4, v_r2_s i ∈ zhTetFinset t
      · left
        obtain ⟨pat, _hpat, ht_eq⟩ := hVr2_tet t ht hex2
        have hSubVsh : zhTetFinset t ⊆ V_sh := by
          intro v hv
          rw [ht_eq] at hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
          have hSlotIn : ∀ (b : Bool) (idx : Fin 4),
              (if b then v_r2_s idx else v_r3_s idx) ∈ V_sh := by
            intro b idx
            cases b
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
          rcases hv with rfl | rfl | rfl | rfl
          · exact hSlotIn _ _
          · exact hSlotIn _ _
          · exact hSlotIn _ _
          · exact hSlotIn _ _
        refine ⟨hSubVsh, ?_⟩
        intro v hv ⟨f_b, hfb, hv_fb⟩
        rcases Finset.mem_union.mp (hSubVsh hv) with hv2 | hv3
        · exact hv2
        · rcases Finset.mem_image.mp hv3 with ⟨j, _, rfl⟩
          exact absurd hv_fb (hVr3Int j f_b hfb)
      · right
        have hDisj2 : Disjoint (zhTetFinset t) (Finset.univ.image v_r2_s) := by
          rw [Finset.disjoint_right]
          intro x hx hxt
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hex2 ⟨i, hxt⟩
        rcases hNonempty with ⟨u, hu_inter⟩
        obtain ⟨hu_t, hu_sh⟩ := Finset.mem_inter.mp hu_inter
        rcases Finset.mem_union.mp hu_sh with hu2 | hu3
        · exact absurd hu2 (Finset.disjoint_left.mp hDisj2 hu_t)
        · rcases Finset.mem_image.mp hu3 with ⟨j, _, rfl⟩
          exact ⟨j, hu_t, hDisj2⟩
    · intro t ht ⟨u, hu_inter⟩
      obtain ⟨hu_t, hu_sh⟩ := Finset.mem_inter.mp hu_inter
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (zhTetFinset t ∩ X₀_s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hDisjTet := hDisj_X0_Cmid t ht hne'
      have hu_img : ι_s (Pi.single u 1) ∈ ι_s '' zhSimplexCarrier K_s.n (zhTetFinset t) :=
        Set.mem_image_of_mem ι_s (hSingleInSimplex hu_t)
      exact Set.disjoint_left.mp hDisjTet hu_img (hVertCmid u hu_sh)

  
  let V_shell₀ : Finset (Fin K.n) := Finset.univ.image v_r2_K ∪ Finset.univ.image v_r3_K
  let μ₀ : (Fin K.n → ℝ) → ℝ := fun w => ∑ u ∈ V_shell₀, w u

  have hExistsGap : ∃ R : ℕ, 1 ≤ R ∧ ∀ q ∈ closedCube3 1, μ₀ (E_box q) < 1 - (1 / 2 : ℝ) ^ R := by
    obtain ⟨hVertCmid₀, _⟩ :=
      hShellProps K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ C_star ψ_K y₂_K E_box hSlice₀ hHandle₀
    obtain ⟨_, _, _, _, _, _, _, hCont_E0, _, hMaps_E0, hDisj_E0_Cmid, _⟩ := hHandle₀
    have hLtOne : ∀ q ∈ closedCube3 1, μ₀ (E_box q) < 1 := by
      intro q hq
      have hEq_carr : E_box q ∈ K.carrier := (hMaps_E0 (Set.mem_image_of_mem E_box hq)).1
      rcases hEq_carr with ⟨t_q, _ht_q, hNonneg_q, hSum1_q, _⟩
      have hSplitSum :
          ∑ x ∈ Finset.univ \ V_shell₀, E_box q x + μ₀ (E_box q) = 1 := by
        have hs := Finset.sum_sdiff (f := fun x => E_box q x) (Finset.subset_univ V_shell₀)
        rwa [hSum1_q] at hs
      have hCompNonneg : 0 ≤ ∑ x ∈ Finset.univ \ V_shell₀, E_box q x :=
        Finset.sum_nonneg (fun x _ => hNonneg_q x)
      have hLe1 : μ₀ (E_box q) ≤ 1 := by linarith
      rcases lt_or_eq_of_le hLe1 with hlt | heq
      · exact hlt
      · exfalso
        have hCompZero : ∑ x ∈ Finset.univ \ V_shell₀, E_box q x = 0 := by linarith
        have hZeroOut : ∀ x ∈ Finset.univ \ V_shell₀, E_box q x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hNonneg_q x)).mp hCompZero
        have hExpand : E_box q = ∑ u ∈ V_shell₀, E_box q u • Pi.single u (1 : ℝ) := by
          calc E_box q
              = ∑ i : Fin K.n, E_box q i • Pi.single i (1 : ℝ) := by
                  ext j; simp [Finset.sum_apply, Pi.single_apply]
            _ = ∑ u ∈ V_shell₀, E_box q u • Pi.single u (1 : ℝ) := by
                  refine (Finset.sum_subset (Finset.subset_univ V_shell₀) ?_).symm
                  intro x hx_univ hx_not
                  rw [hZeroOut x (Finset.mem_sdiff.mpr ⟨hx_univ, hx_not⟩), zero_smul]
        have hImgExpand :
            ι_K (E_box q) = ∑ u ∈ V_shell₀, E_box q u • ι_K (Pi.single u 1) := by
          conv_lhs => rw [hExpand]
          rw [map_sum]
          exact Finset.sum_congr rfl (fun u _ => map_smul ι_K (E_box q u) _)
        have hInCmid : ι_K (E_box q) ∈ C_mid := by
          rw [hImgExpand]
          exact hConvCmid.sum_mem (fun u _ => hNonneg_q u) heq (fun u hu => hVertCmid₀ u hu)
        have hInImg : ι_K (E_box q) ∈ ι_K '' (E_box '' closedCube3 1) :=
          Set.mem_image_of_mem ι_K (Set.mem_image_of_mem E_box hq)
        exact Set.disjoint_left.mp hDisj_E0_Cmid hInImg hInCmid
    have hCompCube1 : IsCompact (closedCube3 1) := by
      have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hCl : IsClosed (closedCube3 1) := by
        have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hCubeNonempty : (closedCube3 1).Nonempty :=
      ⟨0, fun i => by simp⟩
    have hContMu : Continuous μ₀ :=
      continuous_finset_sum V_shell₀ (fun u _ => continuous_apply u)
    have hContF : ContinuousOn (fun q => μ₀ (E_box q)) (closedCube3 1) :=
      hContMu.comp_continuousOn hCont_E0
    obtain ⟨q_max, hq_max, hMax⟩ := hCompCube1.exists_isMaxOn hCubeNonempty hContF
    have hMaxLe : ∀ q ∈ closedCube3 1, μ₀ (E_box q) ≤ μ₀ (E_box q_max) :=
      isMaxOn_iff.mp hMax
    have hMaxLt1 : μ₀ (E_box q_max) < 1 := hLtOne q_max hq_max
    obtain ⟨R₀, hR₀⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 1 - μ₀ (E_box q_max))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨R₀ + 1, Nat.le_add_left 1 R₀, ?_⟩
    intro q hq
    have hq_le := hMaxLe q hq
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ R₀ := pow_pos (by norm_num) R₀
    have hpow_succ : (1 / 2 : ℝ) ^ (R₀ + 1) < (1 / 2 : ℝ) ^ R₀ := by
      rw [pow_succ]
      linarith
    linarith

  obtain ⟨R, hR_ge1, hGap_R⟩ := hExistsGap

  
  
  
  have hMuLinear :
      ∀ (a b : ℝ) (w₁ w₂ : Fin K.n → ℝ),
        μ₀ (a • w₁ + b • w₂) = a * μ₀ w₁ + b * μ₀ w₂ := by
    intro a b w₁ w₂
    dsimp [μ₀]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

  have hMuSingleShell :
      ∀ u ∈ V_shell₀, μ₀ (Pi.single u 1) = 1 := by
    intro u hu
    dsimp [μ₀]
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hxu; exact Pi.single_eq_of_ne hxu 1
    · intro hnot; exact absurd hu hnot

  
  have hRound :
      ∀ (c : ℝ), c ≤ 1 →
      ∀ (m : ℕ)
        (K_c : ZHCombMan3)
        (ι_c : (Fin K_c.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_m_c T_p_c S_mid_c : Set (Fin K_c.n → ℝ))
        (v_r2_c v_r3_c : Fin 4 → Fin K_c.n)
        (X₀_c C_star_c : Finset (Fin K_c.n))
        (ψ_c y₂_c : (Fin K_c.n → ℝ) → AddCircle (1 : ℝ))
        (E_c : R3 → (Fin K_c.n → ℝ))
        (cells_c : List PolyCell3)
        (t_cell_c : PolyCell3 → (Fin K_c.n × Fin K_c.n × Fin K_c.n × Fin K_c.n))
        (π_acc : (Fin K_c.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
        let V_sh_c : Finset (Fin K_c.n) := Finset.univ.image v_r2_c ∪ Finset.univ.image v_r3_c
        let B_c : Finset (Fin 4 × Fin K_c.n) :=
          Finset.univ.filter (fun p =>
            p.2 ∉ V_sh_c ∧
            (∃ t ∈ K_c.tets, v_r3_c p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
            (μ₀ (π_acc (Pi.single p.2 1)) < (1 + c) / 2 ∨
             ∃ f_b : Finset (Fin K_c.n), K_c.isBdryFace f_b ∧ p.2 ∈ f_b))
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K_c ι_c T_m_c T_p_c S_mid_c v_r2_c v_r3_c X₀_c ψ_c y₂_c →
        IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K_c ι_c X₀_c ψ_c C_star_c σ_attach α_mid E_c →
        IsPolyCellPartition (closedCube3 1) cells_c →
        (∀ H ∈ cells_c,
          t_cell_c H ∈ K_c.tets ∧
          E_c '' polyCellSet H ⊆ zhSimplexCarrier K_c.n (zhTetFinset (t_cell_c H)) ∧
          ∃ A_H : R3 →ᵃ[ℝ] (Fin K_c.n → ℝ), Set.EqOn E_c A_H (polyCellSet H)) →
        cut2CompMeasure K_c X₀_c = cut2CompMeasure K X₀ →
        Set.MapsTo π_acc K_c.carrier K.carrier →
        (∀ j : Fin 4, π_acc (Pi.single (v_r2_c j) 1) = Pi.single (v_r2_K j) 1) →
        (∀ j : Fin 4, π_acc (Pi.single (v_r3_c j) 1) = Pi.single (v_r3_K j) 1) →
        (∀ q ∈ closedCube3 1, π_acc (E_c q) = E_box q) →
        (∀ j : Fin 4, ∀ u : Fin K_c.n,
          u ∉ V_sh_c →
          (∃ t ∈ K_c.tets, v_r3_c j ∈ zhTetFinset t ∧ u ∈ zhTetFinset t) →
          c ≤ μ₀ (π_acc (Pi.single u 1))) →
        B_c.card = m →
        ∃ (K_n : ZHCombMan3)
          (ι_n : (Fin K_n.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (T_m_n T_p_n S_mid_n : Set (Fin K_n.n → ℝ))
          (v_r2_n v_r3_n : Fin 4 → Fin K_n.n)
          (X₀_n C_star_n : Finset (Fin K_n.n))
          (ψ_n y₂_n : (Fin K_n.n → ℝ) → AddCircle (1 : ℝ))
          (E_n : R3 → (Fin K_n.n → ℝ))
          (cells_n : List PolyCell3)
          (t_cell_n : PolyCell3 → (Fin K_n.n × Fin K_n.n × Fin K_n.n × Fin K_n.n))
          (π_n : (Fin K_n.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
          let V_sh_n : Finset (Fin K_n.n) := Finset.univ.image v_r2_n ∪ Finset.univ.image v_r3_n
          IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
            K_n ι_n T_m_n T_p_n S_mid_n v_r2_n v_r3_n X₀_n ψ_n y₂_n ∧
          IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K_n ι_n X₀_n ψ_n C_star_n σ_attach α_mid E_n ∧
          IsPolyCellPartition (closedCube3 1) cells_n ∧
          (∀ H ∈ cells_n,
            t_cell_n H ∈ K_n.tets ∧
            E_n '' polyCellSet H ⊆ zhSimplexCarrier K_n.n (zhTetFinset (t_cell_n H)) ∧
            ∃ A_H : R3 →ᵃ[ℝ] (Fin K_n.n → ℝ), Set.EqOn E_n A_H (polyCellSet H)) ∧
          cut2CompMeasure K_n X₀_n = cut2CompMeasure K X₀ ∧
          Set.MapsTo π_n K_n.carrier K.carrier ∧
          (∀ j : Fin 4, π_n (Pi.single (v_r2_n j) 1) = Pi.single (v_r2_K j) 1) ∧
          (∀ j : Fin 4, π_n (Pi.single (v_r3_n j) 1) = Pi.single (v_r3_K j) 1) ∧
          (∀ q ∈ closedCube3 1, π_n (E_n q) = E_box q) ∧
          (∀ j : Fin 4, ∀ u : Fin K_n.n,
            u ∉ V_sh_n →
            (∃ t ∈ K_n.tets, v_r3_n j ∈ zhTetFinset t ∧ u ∈ zhTetFinset t) →
            (1 + c) / 2 ≤ μ₀ (π_n (Pi.single u 1)) ∧
            (∀ f_b : Finset (Fin K_n.n), K_n.isBdryFace f_b → u ∉ f_b)) := by
    intro c hc_le1 m
    refine Nat.strongRecOn m ?_
    intro m_cur ih K_c ι_c T_m_c T_p_c S_mid_c v_r2_c v_r3_c X₀_c C_star_c
      ψ_c y₂_c E_c cells_c t_cell_c π_acc V_sh_c B_c
      hSl_c hHa_c hPart_c hCells_c hMeas_c hMaps_πc hVr2_πc hVr3_πc hE_πc hWt_c hCard_B
    by_cases hB_ne : B_c.Nonempty
    · obtain ⟨⟨j₀, u₀⟩, hp₀_mem⟩ := hB_ne
      obtain ⟨_, hu₀_not_sh, hEdge₀, _⟩ := Finset.mem_filter.mp hp₀_mem
      dsimp only at hu₀_not_sh hEdge₀
      let a : Fin K_c.n := v_r3_c j₀
      let b : Fin K_c.n := u₀
      have ha_sh : a ∈ V_sh_c :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem v_r3_c (Finset.mem_univ j₀))
      have hab_ne : a ≠ b := by
        intro hEq
        apply hu₀_not_sh
        dsimp [b] at hEq
        exact hEq ▸ ha_sh
      have hNotBothSh : ¬ (a ∈ V_sh_c ∧ b ∈ V_sh_c) := fun h => hu₀_not_sh h.2
      obtain ⟨_, hVr3Int_c, _, hDisjX0_c⟩ :=
        hShellProps K_c ι_c T_m_c T_p_c S_mid_c v_r2_c v_r3_c X₀_c C_star_c ψ_c y₂_c E_c
          hSl_c hHa_c
      have hNotBdryEdge : ∀ f_b : Finset (Fin K_c.n), K_c.isBdryFace f_b → ¬ (a ∈ f_b ∧ b ∈ f_b) :=
        fun f_b hfb h => hVr3Int_c j₀ f_b hfb h.1
      have hDisjAB_X0 :
          ∀ t ∈ K_c.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t → Disjoint (zhTetFinset t) X₀_c :=
        fun t ht h => hDisjX0_c t ht ⟨a, Finset.mem_inter.mpr ⟨h.1, ha_sh⟩⟩
      have hFC1_c : IsFC1CombMan3 K_c := hSl_c.2.2.2.2.2.1
      obtain ⟨hManBdry', hBij', hSingle', hParentSub', hSplitL', hElimAdj'⟩ :=
        cut2ad_mid_bisect_man3_and_pl_homeo K_c a b hFC1_c hab_ne hEdge₀ hNotBdryEdge
      obtain ⟨hSl', hMeas_step', hComps'⟩ :=
        cut2ad_proper_slice_and_measure_step W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus
          g'₁_slab φ₁ r₂ r₃ c₁ K_c ι_c T_m_c T_p_c S_mid_c v_r2_c v_r3_c X₀_c ψ_c y₂_c a b
          hSl_c hab_ne hEdge₀ hNotBothSh hDisjAB_X0
          hManBdry' hBij' hSingle' hParentSub'
          (fun t ht hnot => (hSplitL' t ht).1 hnot |>.1)
          ⟨hElimAdj'.1, hElimAdj'.2.2⟩
      have hCstar_mem : C_star_c ∈ fc1SurfComps K_c X₀_c := hHa_c.1
      have hCstar_step := hComps' C_star_c hCstar_mem
      have hParentWeak' :
          ∀ t' ∈ (fc1iMidBisect K_c a b).tets, ∃ t ∈ K_c.tets,
            fc1iMidIncl LinearMap.id a b ''
                zhSimplexCarrier (fc1iMidBisect K_c a b).n (zhTetFinset t') ⊆
              zhSimplexCarrier K_c.n (zhTetFinset t) ∧
            ∀ i : Fin K_c.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t := by
        intro t' ht'
        obtain ⟨t, ht, _A_sub, hSub, hVert, _, _⟩ := hParentSub' t' ht'
        exact ⟨t, ht, hSub, hVert⟩
      obtain ⟨cells', t_cell', hHa', hPart', hCells', hPiE'⟩ :=
        cut2ad_handle_and_cell_pullback_step (hPolySplit (closedCube3 1))
          W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K_c ι_c T_m_c T_p_c S_mid_c v_r2_c v_r3_c X₀_c C_star_c ψ_c y₂_c
          σ_attach α_mid E_c cells_c t_cell_c a b
          hSl_c hHa_c hPart_c hCells_c
          hBij' hParentWeak' hSplitL' hSl' hCstar_step
      let K' := fc1iMidBisect K_c a b
      let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K_c.n → ℝ) := fc1iMidIncl LinearMap.id a b
      let σ_inv : (Fin K_c.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
        Fin.lastCases (2 * max 0 (min (z a) (z b)))
          (fun i => z i - (if i = a ∨ i = b then max 0 (min (z a) (z b)) else 0))
      let ι' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := fc1iMidIncl ι_c a b
      let T_m' := K'.carrier ∩ π ⁻¹' T_m_c
      let T_p' := K'.carrier ∩ π ⁻¹' T_p_c
      let v_r2' : Fin 4 → Fin K'.n := Fin.castSucc ∘ v_r2_c
      let v_r3' : Fin 4 → Fin K'.n := Fin.castSucc ∘ v_r3_c
      let S_mid' := ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2')
      let X₀' : Finset (Fin K'.n) := X₀_c.image Fin.castSucc
      let C_star' : Finset (Fin K'.n) := C_star_c.image Fin.castSucc
      let ψ' := ψ_c ∘ π
      let y₂' := y₂_c ∘ π
      let E' := σ_inv ∘ E_c
      let π_acc' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := π_acc.comp π
      let V_sh' : Finset (Fin K'.n) := Finset.univ.image v_r2' ∪ Finset.univ.image v_r3'
      let B' : Finset (Fin 4 × Fin K'.n) :=
        Finset.univ.filter (fun p =>
          p.2 ∉ V_sh' ∧
          (∃ t' ∈ K'.tets, v_r3' p.1 ∈ zhTetFinset t' ∧ p.2 ∈ zhTetFinset t') ∧
          (μ₀ (π_acc' (Pi.single p.2 1)) < (1 + c) / 2 ∨
           ∃ f_b' : Finset (Fin K'.n), K'.isBdryFace f_b' ∧ p.2 ∈ f_b'))
      have hCastInVsh' : ∀ w : Fin K_c.n, Fin.castSucc w ∈ V_sh' ↔ w ∈ V_sh_c := by
        intro w
        have hEqVsh : V_sh' = V_sh_c.image Fin.castSucc := by
          dsimp [V_sh', V_sh_c, v_r2', v_r3']
          rw [Finset.image_union, Finset.image_image, Finset.image_image]
          rfl
        rw [hEqVsh]
        exact ⟨fun hm => by
          rcases Finset.mem_image.mp hm with ⟨x, hx, hxw⟩
          exact (Fin.castSucc_injective K_c.n hxw) ▸ hx,
          fun hw => Finset.mem_image_of_mem Fin.castSucc hw⟩
      have hMuLast : (1 + c) / 2 ≤ μ₀ (π_acc' (Pi.single (Fin.last K_c.n) 1)) := by
        have hπ_last :
            π_acc' (Pi.single (Fin.last K_c.n) 1) =
              (1 / 2 : ℝ) • Pi.single (v_r3_K j₀) 1 +
              (1 / 2 : ℝ) • π_acc (Pi.single b 1) := by
          change π_acc (π (Pi.single (Fin.last K_c.n) 1)) = _
          rw [hSingle'.2, map_add, map_smul, map_smul, hVr3_πc j₀]
        rw [hπ_last, hMuLinear]
        have hMuA : μ₀ (Pi.single (v_r3_K j₀) 1) = 1 :=
          hMuSingleShell (v_r3_K j₀)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem v_r3_K (Finset.mem_univ j₀)))
        have hMuB : c ≤ μ₀ (π_acc (Pi.single b 1)) :=
          hWt_c j₀ b hu₀_not_sh hEdge₀
        rw [hMuA]
        linarith
      have hLastNotBdry : ∀ f_b' : Finset (Fin K'.n), K'.isBdryFace f_b' → Fin.last K_c.n ∉ f_b' := by
        intro f_b' hfb' hMem
        obtain ⟨f_b, _, rfl⟩ := (hManBdry'.2 f_b').mp hfb'
        rcases Finset.mem_image.mp hMem with ⟨x, _, hEq⟩
        exact Fin.castSucc_ne_last x hEq
      have hWt' :
          ∀ j : Fin 4, ∀ u' : Fin K'.n,
            u' ∉ V_sh' →
            (∃ t' ∈ K'.tets, v_r3' j ∈ zhTetFinset t' ∧ u' ∈ zhTetFinset t') →
            c ≤ μ₀ (π_acc' (Pi.single u' 1)) := by
        intro j u'
        refine Fin.lastCases ?_ ?_ u'
        · intro _ _
          linarith [hMuLast]
        · intro w hu'_not hAdj'
          have hw_not : w ∉ V_sh_c := fun hw => hu'_not ((hCastInVsh' w).mpr hw)
          have hAdj_w : ∃ t ∈ K_c.tets, v_r3_c j ∈ zhTetFinset t ∧ w ∈ zhTetFinset t :=
            hElimAdj'.2.2 (v_r3_c j) w hAdj'
          have hπ_w : π_acc' (Pi.single (Fin.castSucc w) 1) = π_acc (Pi.single w 1) := by
            change π_acc (π (Pi.single (Fin.castSucc w) 1)) = _
            rw [hSingle'.1 w]
          rw [hπ_w]
          exact hWt_c j w hw_not hAdj_w
      have hSubB' :
          B' ⊆ (B_c.erase (j₀, u₀)).image (fun p : Fin 4 × Fin K_c.n => (p.1, Fin.castSucc p.2)) := by
        rintro ⟨j, u'⟩ hp'
        obtain ⟨_, hu'_not, hAdj', hBad'⟩ := Finset.mem_filter.mp hp'
        dsimp only at hu'_not hAdj' hBad'
        revert hu'_not hAdj' hBad'
        refine Fin.lastCases ?_ ?_ u'
        · intro _ _ hBad'
          exfalso
          rcases hBad' with hLt | ⟨f_b', hfb', hMem⟩
          · linarith [hMuLast]
          · exact hLastNotBdry f_b' hfb' hMem
        · intro w hu'_not hAdj' hBad'
          have hw_not : w ∉ V_sh_c := fun hw => hu'_not ((hCastInVsh' w).mpr hw)
          have hAdj_w : ∃ t ∈ K_c.tets, v_r3_c j ∈ zhTetFinset t ∧ w ∈ zhTetFinset t :=
            hElimAdj'.2.2 (v_r3_c j) w hAdj'
          have hπ_w : π_acc' (Pi.single (Fin.castSucc w) 1) = π_acc (Pi.single w 1) := by
            change π_acc (π (Pi.single (Fin.castSucc w) 1)) = _
            rw [hSingle'.1 w]
          have hBad_w :
              μ₀ (π_acc (Pi.single w 1)) < (1 + c) / 2 ∨
              ∃ f_b : Finset (Fin K_c.n), K_c.isBdryFace f_b ∧ w ∈ f_b := by
            rcases hBad' with hLt | ⟨f_b', hfb', hMem'⟩
            · left; rwa [hπ_w] at hLt
            · right
              obtain ⟨f_b, hfb, rfl⟩ := (hManBdry'.2 f_b').mp hfb'
              rcases Finset.mem_image.mp hMem' with ⟨x, hx, hxw⟩
              exact ⟨f_b, hfb, (Fin.castSucc_injective K_c.n hxw) ▸ hx⟩
          have hNe_pair : (j, w) ≠ (j₀, u₀) := by
            intro hEq
            rcases Prod.mk.injEq j w j₀ u₀ ▸ hEq with ⟨rfl, rfl⟩
            rcases hAdj' with ⟨t', ht', ha', hb'⟩
            exact hElimAdj'.2.1 t' ht' ⟨ha', hb'⟩
          have hMem_Bc : (j, w) ∈ B_c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_not, hAdj_w, hBad_w⟩
          exact Finset.mem_image.mpr ⟨(j, w), Finset.mem_erase.mpr ⟨hNe_pair, hMem_Bc⟩, rfl⟩
      have hCardLt : B'.card < m_cur := by
        calc B'.card
            ≤ ((B_c.erase (j₀, u₀)).image
                (fun p : Fin 4 × Fin K_c.n => (p.1, Fin.castSucc p.2))).card :=
                Finset.card_le_card hSubB'
          _ ≤ (B_c.erase (j₀, u₀)).card := Finset.card_image_le
          _ < B_c.card := Finset.card_erase_lt_of_mem hp₀_mem
          _ = m_cur := hCard_B
      exact ih B'.card hCardLt K' ι' T_m' T_p' S_mid' v_r2' v_r3' X₀' C_star'
        ψ' y₂' E' cells' t_cell' π_acc'
        hSl' hHa' hPart' hCells' (hMeas_step'.trans hMeas_c)
        (hMaps_πc.comp hBij'.2.1)
        (fun j => by
          change π_acc (π (Pi.single (Fin.castSucc (v_r2_c j)) 1)) = _
          rw [hSingle'.1, hVr2_πc j])
        (fun j => by
          change π_acc (π (Pi.single (Fin.castSucc (v_r3_c j)) 1)) = _
          rw [hSingle'.1, hVr3_πc j])
        (fun q hq => by
          change π_acc (π (E' q)) = _
          rw [hPiE' q hq, hE_πc q hq])
        hWt' rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
      refine ⟨K_c, ι_c, T_m_c, T_p_c, S_mid_c, v_r2_c, v_r3_c, X₀_c, C_star_c,
        ψ_c, y₂_c, E_c, cells_c, t_cell_c, π_acc,
        hSl_c, hHa_c, hPart_c, hCells_c, hMeas_c, hMaps_πc, hVr2_πc, hVr3_πc, hE_πc, ?_⟩
      intro j u hu_not hAdj
      have hNotMem : (j, u) ∉ B_c := by simp [hB_ne]
      have hNotBad :
          ¬ (μ₀ (π_acc (Pi.single u 1)) < (1 + c) / 2 ∨
             ∃ f_b : Finset (Fin K_c.n), K_c.isBdryFace f_b ∧ u ∈ f_b) := by
        intro hBad
        exact hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_not, hAdj, hBad⟩)
      exact ⟨not_lt.mp (fun hlt => hNotBad (Or.inl hlt)),
        fun f_b hfb hu_fb => hNotBad (Or.inr ⟨f_b, hfb, hu_fb⟩)⟩

  
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨cells_E₀, hPart₀, hCells₀⟩, _, _, _, _, _⟩ :=
    id hHandle₀
  have hK_tets_ne : K.tets ≠ [] := hSlice₀.2.2.2.2.2.1.1
  let t_of_cell₀ : PolyCell3 → (Fin K.n × Fin K.n × Fin K.n × Fin K.n) := fun H =>
    if h : H ∈ cells_E₀ then Classical.choose (hCells₀ H h).2 else K.tets.head hK_tets_ne
  have hCellsInit :
      ∀ H ∈ cells_E₀,
        t_of_cell₀ H ∈ K.tets ∧
        E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset (t_of_cell₀ H)) ∧
        ∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H) := by
    intro H hH
    have hEq : t_of_cell₀ H = Classical.choose (hCells₀ H hH).2 := dif_pos hH
    obtain ⟨ht_mem, hSub⟩ := Classical.choose_spec (hCells₀ H hH).2
    rw [hEq]
    exact ⟨ht_mem, hSub, (hCells₀ H hH).1⟩

  
  have hOuter :
      ∀ r : ℕ,
        ∃ (K_r : ZHCombMan3)
          (ι_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (T_m_r T_p_r S_mid_r : Set (Fin K_r.n → ℝ))
          (v_r2_r v_r3_r : Fin 4 → Fin K_r.n)
          (X₀_r C_star_r : Finset (Fin K_r.n))
          (ψ_r y₂_r : (Fin K_r.n → ℝ) → AddCircle (1 : ℝ))
          (E_r : R3 → (Fin K_r.n → ℝ))
          (cells_r : List PolyCell3)
          (t_cell_r : PolyCell3 → (Fin K_r.n × Fin K_r.n × Fin K_r.n × Fin K_r.n))
          (π_r : (Fin K_r.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
          let V_sh_r : Finset (Fin K_r.n) := Finset.univ.image v_r2_r ∪ Finset.univ.image v_r3_r
          IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
            K_r ι_r T_m_r T_p_r S_mid_r v_r2_r v_r3_r X₀_r ψ_r y₂_r ∧
          IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K_r ι_r X₀_r ψ_r C_star_r σ_attach α_mid E_r ∧
          IsPolyCellPartition (closedCube3 1) cells_r ∧
          (∀ H ∈ cells_r,
            t_cell_r H ∈ K_r.tets ∧
            E_r '' polyCellSet H ⊆ zhSimplexCarrier K_r.n (zhTetFinset (t_cell_r H)) ∧
            ∃ A_H : R3 →ᵃ[ℝ] (Fin K_r.n → ℝ), Set.EqOn E_r A_H (polyCellSet H)) ∧
          cut2CompMeasure K_r X₀_r = cut2CompMeasure K X₀ ∧
          Set.MapsTo π_r K_r.carrier K.carrier ∧
          (∀ j : Fin 4, π_r (Pi.single (v_r2_r j) 1) = Pi.single (v_r2_K j) 1) ∧
          (∀ j : Fin 4, π_r (Pi.single (v_r3_r j) 1) = Pi.single (v_r3_K j) 1) ∧
          (∀ q ∈ closedCube3 1, π_r (E_r q) = E_box q) ∧
          (∀ j : Fin 4, ∀ u : Fin K_r.n,
            u ∉ V_sh_r →
            (∃ t ∈ K_r.tets, v_r3_r j ∈ zhTetFinset t ∧ u ∈ zhTetFinset t) →
            1 - (1 / 2 : ℝ) ^ r ≤ μ₀ (π_r (Pi.single u 1))) ∧
          (1 ≤ r →
            ∀ j : Fin 4, ∀ u : Fin K_r.n,
              u ∉ V_sh_r →
              (∃ t ∈ K_r.tets, v_r3_r j ∈ zhTetFinset t ∧ u ∈ zhTetFinset t) →
              ∀ f_b : Finset (Fin K_r.n), K_r.isBdryFace f_b → u ∉ f_b) := by
    intro r
    induction r with
    | zero =>
      refine ⟨K, ι_K, T_K_m, T_K_p, S_mid_K, v_r2_K, v_r3_K, X₀, C_star,
        ψ_K, y₂_K, E_box, cells_E₀, t_of_cell₀, LinearMap.id,
        hSlice₀, hHandle₀, hPart₀, hCellsInit, rfl,
        fun _ hw => hw, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro _ u _ _
        simp only [pow_zero, sub_self, LinearMap.id_apply]
        refine Finset.sum_nonneg (fun x _ => ?_)
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [Pi.single_eq_of_ne hxu]
      · intro h10; omega
    | succ r ih =>
      rcases ih with ⟨K_r, ι_r, T_m_r, T_p_r, S_mid_r, v_r2_r, v_r3_r, X₀_r, C_star_r,
        ψ_r, y₂_r, E_r, cells_r, t_cell_r, π_r,
        hSl_r, hHa_r, hPart_r, hCells_r, hMeas_r, hMaps_r, hVr2_r, hVr3_r, hE_r, hWt_r, _⟩
      have hc_le1 : 1 - (1 / 2 : ℝ) ^ r ≤ 1 := by
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := pow_nonneg (by norm_num) r
        linarith
      obtain ⟨K_n, ι_n, T_m_n, T_p_n, S_mid_n, v_r2_n, v_r3_n, X₀_n, C_star_n,
          ψ_n, y₂_n, E_n, cells_n, t_cell_n, π_n,
          hSl_n, hHa_n, hPart_n, hCells_n, hMeas_n, hMaps_n, hVr2_n, hVr3_n, hE_n, hPost_n⟩ :=
        hRound (1 - (1 / 2 : ℝ) ^ r) hc_le1 _
          K_r ι_r T_m_r T_p_r S_mid_r v_r2_r v_r3_r X₀_r C_star_r
          ψ_r y₂_r E_r cells_r t_cell_r π_r
          hSl_r hHa_r hPart_r hCells_r hMeas_r hMaps_r hVr2_r hVr3_r hE_r hWt_r rfl
      have hArith : (1 + (1 - (1 / 2 : ℝ) ^ r)) / 2 = 1 - (1 / 2 : ℝ) ^ (r + 1) := by
        rw [pow_succ]; ring
      refine ⟨K_n, ι_n, T_m_n, T_p_n, S_mid_n, v_r2_n, v_r3_n, X₀_n, C_star_n,
        ψ_n, y₂_n, E_n, cells_n, t_cell_n, π_n,
        hSl_n, hHa_n, hPart_n, hCells_n, hMeas_n, hMaps_n, hVr2_n, hVr3_n, hE_n, ?_, ?_⟩
      · intro j u hu_not hAdj
        have hle := (hPost_n j u hu_not hAdj).1
        rwa [hArith] at hle
      · intro _ j u hu_not hAdj f_b hfb
        exact (hPost_n j u hu_not hAdj).2 f_b hfb

  
  obtain ⟨K₁, ι_K₁, T_K₁_m, T_K₁_p, S_mid_K₁, v_r2_1, v_r3_1, X₀₁, C_star₁,
      ψ_K₁, y₂_K₁, E_box₁, cells_E₁, t_of_cell₁, π_R,
      hSlice₁, hHandle₁, hPart₁, hCells₁, hMeas₁, _hMaps_R, hVr2_R, hVr3_R, hE_R,
      hWt_R, hNoBdry_R⟩ := hOuter R

  have hNoBdry₁ := hNoBdry_R hR_ge1
  let V_shell₁ : Finset (Fin K₁.n) := Finset.univ.image v_r2_1 ∪ Finset.univ.image v_r3_1

  obtain ⟨_, hVr3Int₁, hDich₁, hDisjX0₁⟩ :=
    hShellProps K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁ ψ_K₁ y₂_K₁ E_box₁
      hSlice₁ hHandle₁

  have hShellIso₁ : Cut2ADShellIsolated K₁ v_r2_1 v_r3_1 := by
    intro t ht hNonempty v hv ⟨f_b, hfb, hv_fb⟩
    rcases hDich₁ t ht hNonempty with ⟨_, hBdryToR2⟩ | ⟨j₀, hj₀_t, hDisj2⟩
    · exact hBdryToR2 v hv ⟨f_b, hfb, hv_fb⟩
    · exfalso
      have hv_not_r2 : v ∉ Finset.univ.image v_r2_1 := Finset.disjoint_left.mp hDisj2 hv
      have hv_not_r3 : v ∉ Finset.univ.image v_r3_1 := by
        intro hv3
        rcases Finset.mem_image.mp hv3 with ⟨j, _, rfl⟩
        exact hVr3Int₁ j f_b hfb hv_fb
      have hv_not_sh : v ∉ V_shell₁ := by
        intro hv_sh
        rcases Finset.mem_union.mp hv_sh with h2 | h3
        · exact hv_not_r2 h2
        · exact hv_not_r3 h3
      exact hNoBdry₁ j₀ v hv_not_sh ⟨t, ht, hj₀_t, hv⟩ f_b hfb hv_fb

  have hTetSep₁ :
      ∀ t ∈ K₁.tets, (zhTetFinset t ∩ V_shell₁).Nonempty →
        Disjoint (zhTetFinset t) X₀₁ ∧
        Disjoint (zhSimplexCarrier K₁.n (zhTetFinset t)) (E_box₁ '' closedCube3 1) := by
    intro t ht hNonempty
    refine ⟨hDisjX0₁ t ht hNonempty, ?_⟩
    have hVertWt : ∀ w ∈ zhTetFinset t, 1 - (1 / 2 : ℝ) ^ R ≤ μ₀ (π_R (Pi.single w 1)) := by
      intro w hw
      by_cases hw_sh : w ∈ V_shell₁
      · have hOne : μ₀ (π_R (Pi.single w 1)) = 1 := by
          rcases Finset.mem_union.mp hw_sh with hw2 | hw3
          · rcases Finset.mem_image.mp hw2 with ⟨j, _, rfl⟩
            rw [hVr2_R j]
            exact hMuSingleShell (v_r2_K j)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem v_r2_K (Finset.mem_univ j)))
          · rcases Finset.mem_image.mp hw3 with ⟨j, _, rfl⟩
            rw [hVr3_R j]
            exact hMuSingleShell (v_r3_K j)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem v_r3_K (Finset.mem_univ j)))
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R := pow_nonneg (by norm_num) R
        linarith
      · rcases hDich₁ t ht hNonempty with ⟨hSub, _⟩ | ⟨j₀, hj₀_t, _⟩
        · exact absurd (hSub hw) hw_sh
        · exact hWt_R j₀ w hw_sh ⟨t, ht, hj₀_t, hw⟩
    rw [Set.disjoint_left]
    rintro z ⟨hz_nonneg, hz_sum1, hz_supp⟩ ⟨q, hq, rfl⟩
    have hz_eq : E_box₁ q = ∑ w ∈ zhTetFinset t, E_box₁ q w • Pi.single w (1 : ℝ) := by
      calc E_box₁ q
          = ∑ i : Fin K₁.n, E_box₁ q i • Pi.single i (1 : ℝ) := by
              ext k; simp [Finset.sum_apply, Pi.single_apply]
        _ = ∑ w ∈ zhTetFinset t, E_box₁ q w • Pi.single w (1 : ℝ) := by
              refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
              intro i _ hi_not
              rw [hz_supp i hi_not, zero_smul]
    have hz_sum_tet : ∑ w ∈ zhTetFinset t, E_box₁ q w = 1 := by
      rw [← hz_sum1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi_not => hz_supp i hi_not)
    have hPiExpand :
        π_R (E_box₁ q) = ∑ w ∈ zhTetFinset t, E_box₁ q w • π_R (Pi.single w 1) := by
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun w _ => map_smul π_R (E_box₁ q w) _)
    have hMuExpand :
        μ₀ (π_R (E_box₁ q)) = ∑ w ∈ zhTetFinset t, E_box₁ q w * μ₀ (π_R (Pi.single w 1)) := by
      rw [hPiExpand]
      dsimp [μ₀]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun w _ => (Finset.mul_sum _ _ _).symm)
    have hMuGe : 1 - (1 / 2 : ℝ) ^ R ≤ μ₀ (π_R (E_box₁ q)) := by
      rw [hMuExpand]
      calc 1 - (1 / 2 : ℝ) ^ R
          = (∑ w ∈ zhTetFinset t, E_box₁ q w) * (1 - (1 / 2 : ℝ) ^ R) := by
              rw [hz_sum_tet, one_mul]
        _ = ∑ w ∈ zhTetFinset t, E_box₁ q w * (1 - (1 / 2 : ℝ) ^ R) := Finset.sum_mul _ _ _
        _ ≤ ∑ w ∈ zhTetFinset t, E_box₁ q w * μ₀ (π_R (Pi.single w 1)) :=
              Finset.sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left (hVertWt w hw) (hz_nonneg w))
    have hMuLt : μ₀ (π_R (E_box₁ q)) < 1 - (1 / 2 : ℝ) ^ R := by
      rw [hE_R q hq]
      exact hGap_R q hq
    linarith

  have hCellsDisj₁ :
      ∀ H ∈ cells_E₁,
        t_of_cell₁ H ∈ K₁.tets ∧
        Disjoint (zhTetFinset (t_of_cell₁ H)) V_shell₁ ∧
        E_box₁ '' polyCellSet H ⊆ zhSimplexCarrier K₁.n (zhTetFinset (t_of_cell₁ H)) ∧
        ∃ A_H : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn E_box₁ A_H (polyCellSet H) := by
    intro H hH
    obtain ⟨ht_mem, hSubSimp, hAff⟩ := hCells₁ H hH
    refine ⟨ht_mem, ?_, hSubSimp, hAff⟩
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : (zhTetFinset (t_of_cell₁ H) ∩ V_shell₁).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨q₀, hq₀_int⟩ := hPart₁.1 H hH
    have hq₀_cell : q₀ ∈ polyCellSet H := interior_subset hq₀_int
    have hq₀_cube : q₀ ∈ closedCube3 1 := by
      rw [hPart₁.2.2]
      exact ⟨H, hH, hq₀_cell⟩
    have hDisjSimp := (hTetSep₁ (t_of_cell₁ H) ht_mem hne').2
    exact Set.disjoint_left.mp hDisjSimp
      (hSubSimp (Set.mem_image_of_mem E_box₁ hq₀_cell))
      (Set.mem_image_of_mem E_box₁ hq₀_cube)

  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      u_box, hu_cont, hu_lift, hu_eq, hu_in, hu_out⟩ := id hHandle₁

  exact ⟨K₁, ι_K₁, T_K₁_m, T_K₁_p, S_mid_K₁, v_r2_1, v_r3_1, X₀₁, C_star₁,
    ψ_K₁, y₂_K₁, E_box₁, u_box, cells_E₁, t_of_cell₁,
    hSlice₁,
    ⟨hShellIso₁, hTetSep₁, hHandle₁, hPart₁, hCellsDisj₁,
      hu_cont, hu_lift, hu_eq, hu_in, hu_out⟩,
    hMeas₁⟩


theorem c2a_local_arr_faces_and_bary_glue : ∀ {N_W : ℕ} (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      K₁.tets ≠ [] →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K₁.n, ∃ t ∈ K₁.tets, v ∈ zhTetFinset t) →
      0 < δ_mesh →
      1 ≤ M_grid →
      6 * c2aLipConst ι_K₁ < δ_mesh * (M_grid : ℝ) →
      (∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ) →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ :=
by
  classical
  intro N_W K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ
    hArr _hTetsNe _hNodup hCard4 hNonIso hδ_pos hM_ge1 hMeshBound hCoordSub

  have hM_pos_nat : 0 < M_grid := by omega
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_ne : (M_grid : ℝ) ≠ 0 := ne_of_gt hM_pos

  
  have hInnerR3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hCoordLeNorm : ∀ (v : R3) (i : Fin 3), |v i| ≤ ‖v‖ := by
    intro v i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

  
  let δBary : R3 → Fin 4 → ℝ := fun v r =>
    match r.val with
    | 0 => -v 0 - v 1 - v 2
    | 1 => v 0
    | 2 => v 1
    | _ => v 2

  have hStdBarySub : ∀ (x y : R3) (r : Fin 4),
      c2aStdBary x r - c2aStdBary y r = δBary (x - y) r := by
    intro x y r
    fin_cases r <;> simp [c2aStdBary, δBary] <;> ring

  have hStdBaryAdd : ∀ (x d : R3) (r : Fin 4),
      c2aStdBary (x + d) r = c2aStdBary x r + δBary d r := by
    intro x d r
    fin_cases r <;> simp [c2aStdBary, δBary] <;> ring

  have hStdBaryAffine : ∀ (a b : ℝ) (x y : R3) (r : Fin 4),
      a + b = 1 →
      c2aStdBary (a • x + b • y) r = a * c2aStdBary x r + b * c2aStdBary y r := by
    intro a b x y r hab
    fin_cases r <;> simp [c2aStdBary]
    · change 1 - (a * x 0 + b * y 0) - (a * x 1 + b * y 1) - (a * x 2 + b * y 2) =
        a * (1 - x 0 - x 1 - x 2) + b * (1 - y 0 - y 1 - y 2)
      linear_combination -hab

  have hδBaryZero : ∀ r : Fin 4, δBary 0 r = 0 := by
    intro r; fin_cases r <;> simp [δBary]

  have hδBaryAdd : ∀ (u v : R3) (r : Fin 4), δBary (u + v) r = δBary u r + δBary v r := by
    intro u v r; fin_cases r <;> simp [δBary] <;> ring

  have hδBarySub : ∀ (u v : R3) (r : Fin 4), δBary (u - v) r = δBary u r - δBary v r := by
    intro u v r; fin_cases r <;> simp [δBary] <;> ring

  have hδBarySmul : ∀ (c : ℝ) (v : R3) (r : Fin 4), δBary (c • v) r = c * δBary v r := by
    intro c v r; fin_cases r <;> simp [δBary] <;> ring

  have hδBarySum : ∀ v : R3, ∑ r : Fin 4, δBary v r = 0 := by
    intro v
    rw [Fin.sum_univ_four]
    simp [δBary]
    ring

  have hδBaryBound : ∀ (v : R3) (r : Fin 4), |δBary v r| ≤ 3 * ‖v‖ := by
    intro v r
    have h0 := hCoordLeNorm v 0
    have h1 := hCoordLeNorm v 1
    have h2 := hCoordLeNorm v 2
    have hn : 0 ≤ ‖v‖ := norm_nonneg v
    fin_cases r <;> simp [δBary]
    · rw [abs_le]; constructor <;> linarith [(abs_le.mp h0).1, (abs_le.mp h0).2,
        (abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2]
    · linarith
    · linarith
    · linarith

  have hStdTetIff : ∀ u : R3, u ∈ stdTetSet3 ↔ ∀ r : Fin 4, 0 ≤ c2aStdBary u r := by
    intro u
    constructor
    · rintro ⟨h0, h1, h2, hsum⟩ r
      fin_cases r <;> simp [c2aStdBary] <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [c2aStdBary] at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩

  have hOpenTetIff : ∀ u : R3, u ∈ wtOpenTet3 ↔ ∀ r : Fin 4, 0 < c2aStdBary u r := by
    intro u
    constructor
    · rintro ⟨h0, h1, h2, hsum⟩ r
      fin_cases r <;> simp [c2aStdBary] <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [c2aStdBary] at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩

  have hStdTetSubCube2 : ∀ u ∈ stdTetSet3, u ∈ closedCube3 2 := by
    intro u hu i
    rcases hu with ⟨h0, h1, h2, hsum⟩
    fin_cases i
    · change |u 0| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 1| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hStdTetNormLe2 : ∀ u ∈ stdTetSet3, ‖u‖ ≤ 2 := by
    intro u hu
    rcases hu with ⟨h0, h1, h2, hsum⟩
    have hnsq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnsq
    simp only [Real.norm_eq_abs, sq_abs] at hnsq
    have hn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCornerBary : ∀ r s : Fin 4,
      c2aStdBary (c2aStdCorner r) s = if s = r then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [c2aStdCorner, c2aStdBary, BraidClosure.mkR3]

  have hCornerInTet : ∀ r : Fin 4, c2aStdCorner r ∈ stdTetSet3 := by
    intro r
    rw [hStdTetIff]
    intro s
    rw [hCornerBary]
    split_ifs <;> norm_num

  
  have hEmbedEqSum : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      zhStdTetEmbed K₁.n t u =
        ∑ r : Fin 4, c2aStdBary u r • Pi.single (c2aTetSlot t r) (1 : ℝ) := by
    intro t u
    ext j
    rw [Fin.sum_univ_four]
    simp [zhStdTetEmbed, zhTetBaryComb, c2aStdBary, c2aTetSlot]

  have hEmbedSumOne : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      ∑ j : Fin K₁.n, (zhStdTetEmbed K₁.n t u) j = 1 := by
    intro t u
    rw [hEmbedEqSum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hSingle1 : ∀ v : Fin K₁.n, ∑ j : Fin K₁.n, (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j = 1 := by
      intro v; simp
    simp only [← Finset.mul_sum, hSingle1, mul_one, Fin.sum_univ_four]
    simp [c2aStdBary]
    ring

  have hPullEval : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (α : Fin K₁.n → ℝ) (u : R3),
      zhRefEvalLin α (zhStdTetEmbed K₁.n t u) =
        inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
    intro t α u
    dsimp [zhRefEvalLin, zhRefPullPlane]
    rw [hInnerR3, hMkR3_0, hMkR3_1, hMkR3_2, hEmbedEqSum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hSingleSum : ∀ (v : Fin K₁.n) (c : ℝ),
        (∑ j : Fin K₁.n, α j * (c * (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) j)) = c * α v := by
      intro v c
      rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
    rw [Fin.sum_univ_four, hSingleSum, hSingleSum, hSingleSum, hSingleSum]
    simp [c2aStdBary, c2aTetSlot]
    ring

  have hTetFinsetEqImage : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      Finset.univ.image (c2aTetSlot t) = zhTetFinset t := by
    intro t
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp [c2aTetSlot]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp [c2aTetSlot]⟩
      · exact ⟨1, by simp [c2aTetSlot]⟩
      · exact ⟨2, by simp [c2aTetSlot]⟩
      · exact ⟨3, by simp [c2aTetSlot]⟩

  have hSlotInj : ∀ t ∈ K₁.tets, Function.Injective (c2aTetSlot t) := by
    intro t ht
    have hc4 : (Finset.univ.image (c2aTetSlot t)).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [hTetFinsetEqImage, hCard4 t ht]
      simp
    have hinjOn := Finset.card_image_iff.mp hc4
    intro r₁ r₂ hEq
    exact hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) hEq

  have hEmbedAtSlot : ∀ t ∈ K₁.tets, ∀ (u : R3) (r : Fin 4),
      (zhStdTetEmbed K₁.n t u) (c2aTetSlot t r) = c2aStdBary u r := by
    intro t ht u r
    have hinj := hSlotInj t ht
    rw [hEmbedEqSum, Finset.sum_apply, Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      have hne : c2aTetSlot t r ≠ c2aTetSlot t b := fun h => hb (hinj h.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

  have hEmbedOutside : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (j : Fin K₁.n),
      j ∉ zhTetFinset t → (zhStdTetEmbed K₁.n t u) j = 0 := by
    intro t u j hj
    rw [← hTetFinsetEqImage] at hj
    rw [hEmbedEqSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : j ≠ c2aTetSlot t r := fun h =>
      hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h.symm⟩)
    simp [Pi.single_eq_of_ne hne]

  have hProjEmbed : ∀ t ∈ K₁.tets, ∀ u : R3,
      c2aTetCoordProj t (zhStdTetEmbed K₁.n t u) = u := by
    intro t ht u
    have h1 : (zhStdTetEmbed K₁.n t u) t.2.1 = u 0 := hEmbedAtSlot t ht u 1
    have h2 : (zhStdTetEmbed K₁.n t u) t.2.2.1 = u 1 := hEmbedAtSlot t ht u 2
    have h3 : (zhStdTetEmbed K₁.n t u) t.2.2.2 = u 2 := hEmbedAtSlot t ht u 3
    ext i
    fin_cases i <;> simp [c2aTetCoordProj, BraidClosure.mkR3, h1, h2, h3]

  
  let coordFunc : Fin K₁.n → ℕ → (Fin K₁.n → ℝ) := fun v k j =>
    (if j = v then (M_grid : ℝ) else 0) - (k : ℝ)

  have hCoordFuncInL : ∀ (v : Fin K₁.n) (k : ℕ), k ≤ M_grid → coordFunc v k ∈ ℒ := by
    intro v k hk
    apply hCoordSub
    dsimp [zhRefCoordFuncs, coordFunc]
    refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

  have hEvalCoordFunc : ∀ (v : Fin K₁.n) (k : ℕ) (w : Fin K₁.n → ℝ),
      (∑ j : Fin K₁.n, w j = 1) →
      zhRefEvalLin (coordFunc v k) w = (M_grid : ℝ) * w v - (k : ℝ) := by
    intro v k w hsum
    dsimp [zhRefEvalLin, coordFunc]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  
  have hC5 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 →
      HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) := by
    intro t _ht _hc4
    refine ⟨by norm_num, by omega, ?_, ?_⟩
    · intro p hp
      dsimp [zhRefTetPlanes] at hp
      rcases List.mem_append.mp hp with hgrid | hpull
      · dsimp [arrGridPlanes] at hgrid
        rcases List.mem_flatMap.mp hgrid with ⟨j, _, hk⟩
        rcases List.mem_map.mp hk with ⟨k, _, rfl⟩
        intro hzero
        have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun x : R3 => x j) hzero
        fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
      · have hdec := (List.mem_filter.mp hpull).2
        exact @of_decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hdec
    · intro p hp
      exact List.mem_append_left _ hp

  
  let realSign3 : ℝ → Fin 3 := fun d =>
    if d < 0 then 0 else if d = 0 then 1 else 2

  have hRealSign3PosIff : ∀ d : ℝ, realSign3 d = 2 ↔ 0 < d := by
    intro d
    dsimp [realSign3]
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · have h0 : (if d < 0 then (0 : Fin 3) else if d = 0 then 1 else 2) = 0 := by simp [hneg]
      rw [h0]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.mpr (le_of_lt hneg))⟩
    · simp
    · have h2 : (if d < 0 then (0 : Fin 3) else if d = 0 then 1 else 2) = 2 := by
        simp [not_lt.mpr (le_of_lt hpos), ne_of_gt hpos]
      rw [h2]
      exact ⟨fun _ => hpos, fun _ => rfl⟩

  have hRealSign3ZeroIff : ∀ d : ℝ, realSign3 d = 1 ↔ d = 0 := by
    intro d
    dsimp [realSign3]
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · have h0 : (if d < 0 then (0 : Fin 3) else if d = 0 then 1 else 2) = 0 := by simp [hneg]
      rw [h0]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt hneg)⟩
    · simp
    · have h2 : (if d < 0 then (0 : Fin 3) else if d = 0 then 1 else 2) = 2 := by
        simp [not_lt.mpr (le_of_lt hpos), ne_of_gt hpos]
      rw [h2]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_gt hpos)⟩

  have hPtSignEq : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i =
        realSign3 (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2) := by
    intro planes x i
    dsimp [arrPtSign, realSign3]
    by_cases hlt : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2
    · have hlt' : inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 < 0 :=
        sub_lt_zero.mpr hlt
      simp only [hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 < 0) :=
        fun h => hlt (sub_lt_zero.mp h)
      simp only [hlt, hlt', ↓reduceIte]
      by_cases heq : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2
      · have heq' : inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 = 0 :=
          sub_eq_zero.mpr heq
        have hL : (if inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2
            then (1 : Fin 3) else 2) = 1 := by simp [heq]
        have hR : (if inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 = 0
            then (1 : Fin 3) else 2) = 1 := by simp [heq']
        rw [hL, hR]
      · have heq' : ¬ (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 = 0) :=
          sub_ne_zero.mpr heq
        simp only [heq, heq', ↓reduceIte]

  have hPtSignEq1Iff : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔
        inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro planes x i
    rw [hPtSignEq, hRealSign3ZeroIff, sub_eq_zero]

  have hGlobSignEq : ∀ (w : Fin K₁.n → ℝ) (idx : Fin ℒ.length),
      zhRefGlobSign ℒ w idx = realSign3 (zhRefEvalLin (ℒ[idx.val]'idx.isLt) w) := by
    intro w idx
    rfl

  have hRealSignScale : ∀ {c : ℝ} (hc : 0 < c) (d : ℝ),
      realSign3 (c * d) = realSign3 d := by
    intro c hc d
    dsimp [realSign3]
    by_cases hlt : d < 0
    · have hlt' : c * d < 0 := mul_neg_of_pos_of_neg hc hlt
      simp only [hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ (c * d < 0) := fun h => hlt (by nlinarith)
      simp only [hlt, hlt', ↓reduceIte]
      by_cases heq : d = 0
      · subst heq; simp
      · have heq' : ¬ (c * d = 0) := mul_ne_zero (ne_of_gt hc) heq
        simp only [heq, heq', ↓reduceIte]

  
  have hC6 : ∀ t ∈ K₁.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
      arrSignLe (arrPtSign (zhRefTetPlanes M_grid ℒ t) u)
                (arrPtSign (zhRefTetPlanes M_grid ℒ t) u') ↔
      arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u))
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u')) := by
    intro t ht u hu u' hu'
    let planes_t := zhRefTetPlanes M_grid ℒ t
    constructor
    · intro hLoc idx
      let α := ℒ[idx.val]'idx.isLt
      let p := zhRefPullPlane t α
      have hα_mem : α ∈ ℒ := List.getElem_mem idx.isLt
      have hu_ev : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u) idx =
          realSign3 (inner ℝ p.1 u - p.2) := by
        rw [hGlobSignEq, hPullEval]
      have hu'_ev : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u') idx =
          realSign3 (inner ℝ p.1 u' - p.2) := by
        rw [hGlobSignEq, hPullEval]
      rw [hu_ev, hu'_ev]
      by_cases hp0 : p.1 = 0
      · left
        simp [hp0]
      · have hp_mem : p ∈ planes_t := by
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
          · exact List.mem_map.mpr ⟨α, hα_mem, rfl⟩
          · exact @decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hp0
        rcases List.mem_iff_getElem.mp hp_mem with ⟨k, hk, hget⟩
        have hstep := hLoc ⟨k, hk⟩
        rw [hPtSignEq, hPtSignEq] at hstep
        dsimp only [planes_t] at hstep
        rwa [hget] at hstep
    · intro hGlob i_p
      let p := planes_t[i_p.val]'i_p.isLt
      have hp_mem : p ∈ planes_t := List.getElem_mem i_p.isLt
      rw [hPtSignEq, hPtSignEq]
      change (realSign3 (inner ℝ p.1 u - p.2) = realSign3 (inner ℝ p.1 u' - p.2)) ∨
        realSign3 (inner ℝ p.1 u - p.2) = 1
      rcases List.mem_append.mp hp_mem with hgrid | hpull
      · dsimp [arrGridPlanes] at hgrid
        rcases List.mem_flatMap.mp hgrid with ⟨j, _, hk_map⟩
        rcases List.mem_map.mp hk_map with ⟨k_real, hk_range, hp_eq⟩
        rcases List.mem_flatMap.mp hk_range with ⟨k, hk_nat_range, hk_sing⟩
        have hk_real_eq : k_real = (k : ℝ) := List.mem_singleton.mp hk_sing
        subst hk_real_eq
        have hk_lt : k < 4 * M_grid + 1 := by
          have := List.mem_range.mp hk_nat_range; omega
        have hp1 : p.1 = arrAxisVec j := (congrArg Prod.fst hp_eq).symm
        have hp2 : p.2 = ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ) := by
          have hp2_raw : p.2 = -2 + (k : ℝ) * (2 / ((2 * M_grid : ℕ) : ℝ)) :=
            (congrArg Prod.snd hp_eq).symm
          rw [hp2_raw]
          push_cast
          field_simp [hM_ne]
          ring
        have hAxisDot : ∀ x : R3, inner ℝ p.1 x = x j := by
          intro x
          rw [hp1, hInnerR3]
          fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]
        have hu_bounds : 0 ≤ u j ∧ u j ≤ 1 := by
          rcases hu with ⟨h0, h1, h2, hs⟩
          fin_cases j
          · change 0 ≤ u 0 ∧ u 0 ≤ 1; exact ⟨h0, by linarith⟩
          · change 0 ≤ u 1 ∧ u 1 ≤ 1; exact ⟨h1, by linarith⟩
          · change 0 ≤ u 2 ∧ u 2 ≤ 1; exact ⟨h2, by linarith⟩
        have hu'_bounds : 0 ≤ u' j ∧ u' j ≤ 1 := by
          rcases hu' with ⟨h0, h1, h2, hs⟩
          fin_cases j
          · change 0 ≤ u' 0 ∧ u' 0 ≤ 1; exact ⟨h0, by linarith⟩
          · change 0 ≤ u' 1 ∧ u' 1 ≤ 1; exact ⟨h1, by linarith⟩
          · change 0 ≤ u' 2 ∧ u' 2 ≤ 1; exact ⟨h2, by linarith⟩
        rw [hAxisDot u, hAxisDot u']
        by_cases hk_lo : k < 2 * M_grid
        · have hk_r : (k : ℝ) < 2 * (M_grid : ℝ) := by exact_mod_cast hk_lo
          have hp2_neg : p.2 < 0 := by
            rw [hp2]
            exact div_neg_of_neg_of_pos (by linarith) hM_pos
          have hd1 : 0 < u j - p.2 := by linarith [hu_bounds.1]
          have hd2 : 0 < u' j - p.2 := by linarith [hu'_bounds.1]
          left
          dsimp [realSign3]
          split_ifs <;> first | rfl | linarith
        · by_cases hk_hi : 3 * M_grid < k
          · have hk_r : 3 * (M_grid : ℝ) < (k : ℝ) := by exact_mod_cast hk_hi
            have hp2_gt1 : 1 < p.2 := by
              rw [hp2, lt_div_iff₀ hM_pos]
              linarith
            have hd1 : u j - p.2 < 0 := by linarith [hu_bounds.2]
            have hd2 : u' j - p.2 < 0 := by linarith [hu'_bounds.2]
            left
            dsimp [realSign3]
            split_ifs <;> first | rfl | linarith
          · let m : ℕ := k - 2 * M_grid
            have hm_le : m ≤ M_grid := by omega
            have hm_cast : (m : ℝ) = (k : ℝ) - 2 * (M_grid : ℝ) := by
              have hle : 2 * M_grid ≤ k := by omega
              have h_eq : m + 2 * M_grid = k := Nat.sub_add_cancel hle
              have h_r : (m : ℝ) + 2 * (M_grid : ℝ) = (k : ℝ) := by exact_mod_cast h_eq
              linarith
            let r_j : Fin 4 := ⟨j.val + 1, by omega⟩
            have hBaryRj : ∀ x : R3, c2aStdBary x r_j = x j := by
              intro x; fin_cases j <;> rfl
            let v_j : Fin K₁.n := c2aTetSlot t r_j
            have hα_in : coordFunc v_j m ∈ ℒ := hCoordFuncInL v_j m hm_le
            rcases List.mem_iff_getElem.mp hα_in with ⟨idx, hidx, hget_α⟩
            have hScaleEq : ∀ x : R3,
                zhRefEvalLin (ℒ[idx]'hidx) (zhStdTetEmbed K₁.n t x) =
                  (M_grid : ℝ) * (x j - p.2) := by
              intro x
              rw [hget_α, hEvalCoordFunc v_j m _ (hEmbedSumOne t x),
                  hEmbedAtSlot t ht x r_j, hBaryRj x, hp2, ← hm_cast]
              field_simp [hM_ne]
            have hstep := hGlob ⟨idx, hidx⟩
            rw [hGlobSignEq, hGlobSignEq] at hstep
            dsimp only at hstep
            rw [hScaleEq u, hScaleEq u', hRealSignScale hM_pos, hRealSignScale hM_pos] at hstep
            exact hstep
      · rcases List.mem_map.mp (List.mem_filter.mp hpull).1 with ⟨α, hα_mem, hpull_eq⟩
        rcases List.mem_iff_getElem.mp hα_mem with ⟨idx, hidx, hget_α⟩
        have hstep := hGlob ⟨idx, hidx⟩
        rw [hGlobSignEq, hGlobSignEq] at hstep
        dsimp only at hstep
        rw [hget_α, hPullEval, hPullEval, hpull_eq] at hstep
        exact hstep

  
  have hFacetPlane : ∀ t ∈ K₁.tets, ∀ r : Fin 4,
      ∃ i_r : Fin (zhRefTetPlanes M_grid ℒ t).length,
        let p_r := (zhRefTetPlanes M_grid ℒ t)[i_r.val]'i_r.isLt
        (∀ x : R3, inner ℝ p_r.1 x - p_r.2 = (M_grid : ℝ) * c2aStdBary x r) ∧
        (∀ v : R3, inner ℝ p_r.1 v = (M_grid : ℝ) * δBary v r) ∧
        p_r.1 ≠ 0 := by
    intro t ht r
    let α_r := coordFunc (c2aTetSlot t r) 0
    have hα_in : α_r ∈ ℒ := hCoordFuncInL (c2aTetSlot t r) 0 (Nat.zero_le M_grid)
    let p_r := zhRefPullPlane t α_r
    have hEvalX : ∀ x : R3, inner ℝ p_r.1 x - p_r.2 = (M_grid : ℝ) * c2aStdBary x r := by
      intro x
      rw [← hPullEval t α_r x, hEvalCoordFunc _ 0 _ (hEmbedSumOne t x), hEmbedAtSlot t ht x r]
      ring
    have hEvalV : ∀ v : R3, inner ℝ p_r.1 v = (M_grid : ℝ) * δBary v r := by
      intro v
      have h1 := hEvalX v
      have h0 := hEvalX 0
      rw [inner_zero_right] at h0
      have hsub : inner ℝ p_r.1 v = (M_grid : ℝ) * (c2aStdBary v r - c2aStdBary 0 r) := by
        linarith
      rw [hsub, hStdBarySub v 0 r, sub_zero]
    have hp_ne : p_r.1 ≠ 0 := by
      intro hzero
      let v_test : R3 :=
        if r.val = 2 then BraidClosure.mkR3 0 1 0
        else if r.val = 3 then BraidClosure.mkR3 0 0 1
        else BraidClosure.mkR3 1 0 0
      have hdot := hEvalV v_test
      rw [hzero, inner_zero_left] at hdot
      fin_cases r <;> simp [v_test, δBary, BraidClosure.mkR3] at hdot <;> linarith [hM_pos]
    have hp_mem : p_r ∈ zhRefTetPlanes M_grid ℒ t := by
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
      · exact List.mem_map.mpr ⟨α_r, hα_in, rfl⟩
      · exact @decide_eq_true (p_r.1 ≠ 0) (Classical.propDecidable _) hp_ne
    rcases List.mem_iff_getElem.mp hp_mem with ⟨idx, hidx, hget⟩
    refine ⟨⟨idx, hidx⟩, ?_⟩
    dsimp only
    simpa only [hget] using ⟨hEvalX, hEvalV, hp_ne⟩

  
  have hRelIntSubClosed : ∀ (planes : List (R3 × ℝ))
      (hSpec : ArrPosetDiamondAndCarrierSpec planes 2 (2 * M_grid))
      (τ : ArrSign planes.length),
      τ ∈ arrRealizable planes 2 →
      arrRelInt planes 2 τ ⊆ arrClosedFace planes 2 τ := by
    intro planes hSpec τ hτ x hx
    rw [hSpec.2.2.2.2.1 τ hτ x hx.1, hx.2]
    exact hSpec.1 τ

  
  have hC7 : ∀ t ∈ K₁.tets, ∀ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ↔
        arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ ⊆ stdTetSet3) ∧
      (∀ r : Fin 4,
        c2aStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r = 0 ↔
          ∀ x ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ, c2aStdBary x r = 0) := by
    intro t ht τ hτ
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht (hCard4 t ht))
    let b := arrBary planes_t 2 τ
    have hb_rel : b ∈ arrRelInt planes_t 2 τ := (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ).2.2.1
    have hb_cl : b ∈ arrClosedFace planes_t 2 τ := hRelIntSubClosed planes_t hSpec τ hτ hb_rel
    constructor
    · constructor
      · intro hb_tet x hx
        rw [hStdTetIff] at hb_tet ⊢
        intro r
        obtain ⟨i_r, hEvX, _, _⟩ := hFacetPlane t ht r
        let p_r := planes_t[i_r.val]'i_r.isLt
        have hb_nonneg : 0 ≤ inner ℝ p_r.1 b - p_r.2 := by
          rw [hEvX b]; exact mul_nonneg (le_of_lt hM_pos) (hb_tet r)
        have hτ_ne0 : τ i_r ≠ 0 := by
          intro h0
          rw [← hb_rel.2] at h0
          dsimp [arrPtSign] at h0
          split_ifs at h0 with hlt
          · change inner ℝ p_r.1 b < p_r.2 at hlt; linarith
          · contradiction
          · contradiction
        have hx_ge : p_r.2 ≤ inner ℝ p_r.1 x := (hx.2 i_r).2 hτ_ne0
        have hx_prod : 0 ≤ (M_grid : ℝ) * c2aStdBary x r := by
          rw [← hEvX x]; linarith
        exact nonneg_of_mul_nonneg_right hx_prod hM_pos
      · intro hsub
        exact hsub hb_cl
    · intro r
      constructor
      · intro hb_zero x hx
        obtain ⟨i_r, hEvX, _, _⟩ := hFacetPlane t ht r
        let p_r := planes_t[i_r.val]'i_r.isLt
        have hb_eq : inner ℝ p_r.1 b = p_r.2 := by
          have := hEvX b
          rw [hb_zero, mul_zero] at this
          linarith
        have hτ_eq1 : τ i_r = 1 := by
          rw [← hb_rel.2]
          dsimp [arrPtSign]
          split_ifs with hlt
          · change inner ℝ p_r.1 b < p_r.2 at hlt; linarith
          · rfl
          all_goals linarith
        have hle : inner ℝ p_r.1 x ≤ p_r.2 := (hx.2 i_r).1 (by rw [hτ_eq1]; decide)
        have hge : p_r.2 ≤ inner ℝ p_r.1 x := (hx.2 i_r).2 (by rw [hτ_eq1]; decide)
        have hx_diff : inner ℝ p_r.1 x - p_r.2 = 0 := by linarith
        rw [hEvX x] at hx_diff
        exact (mul_eq_zero.mp hx_diff).resolve_left hM_ne
      · intro hall
        exact hall b hb_cl

  
  have hC15 : ∀ t ∈ K₁.tets,
      ∀ τ_a ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      ∀ τ_b ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      arrSignLe τ_a τ_b →
      arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b ∈ stdTetSet3 →
      let w_a := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_a)
      let w_b := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ_b)
      dist w_a w_b < δ_mesh ∧ dist (ι_K₁ w_a) (ι_K₁ w_b) < δ_mesh := by
    intro t ht τ_a hτ_a τ_b hτ_b hLe _hb_tet
    dsimp only
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht (hCard4 t ht))
    let u_a := arrBary planes_t 2 τ_a
    let u_b := arrBary planes_t 2 τ_b
    let w_a := zhStdTetEmbed K₁.n t u_a
    let w_b := zhStdTetEmbed K₁.n t u_b
    have hu_a_cl_a : u_a ∈ arrClosedFace planes_t 2 τ_a :=
      hRelIntSubClosed planes_t hSpec τ_a hτ_a (hSpec.2.2.2.2.2.2.2.2.2.1 τ_a hτ_a).2.2.1
    have hu_a_cl_b : u_a ∈ arrClosedFace planes_t 2 τ_b :=
      ((hSpec.2.2.2.2.2.1 τ_a hτ_a τ_b hτ_b).mpr hLe) hu_a_cl_a
    have hu_b_cl_b : u_b ∈ arrClosedFace planes_t 2 τ_b :=
      hRelIntSubClosed planes_t hSpec τ_b hτ_b (hSpec.2.2.2.2.2.2.2.2.2.1 τ_b hτ_b).2.2.1
    have hDiamRaw : ‖u_a - u_b‖ < 2 * ((2 : ℝ) / ((2 * M_grid : ℕ) : ℝ)) :=
      hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ_b hτ_b u_a hu_a_cl_b u_b hu_b_cl_b
    have hDiam : ‖u_a - u_b‖ < 2 / (M_grid : ℝ) := by
      have hEq : 2 * ((2 : ℝ) / ((2 * M_grid : ℕ) : ℝ)) = 2 / (M_grid : ℝ) := by
        push_cast; field_simp [hM_ne]
      rwa [hEq] at hDiamRaw
    have hCoordDiffLt : ∀ i : Fin K₁.n, |w_a i - w_b i| < 6 / (M_grid : ℝ) := by
      intro i
      have hle3 : |w_a i - w_b i| ≤ 3 * ‖u_a - u_b‖ := by
        dsimp only [w_a, w_b]
        by_cases hi : i ∈ zhTetFinset t
        · rw [← hTetFinsetEqImage] at hi
          rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
          rw [hEmbedAtSlot t ht u_a r, hEmbedAtSlot t ht u_b r, hStdBarySub]
          exact hδBaryBound (u_a - u_b) r
        · rw [hEmbedOutside t u_a i hi, hEmbedOutside t u_b i hi, sub_self, abs_zero]
          exact mul_nonneg (by norm_num) (norm_nonneg _)
      calc |w_a i - w_b i|
          ≤ 3 * ‖u_a - u_b‖ := hle3
        _ < 3 * (2 / (M_grid : ℝ)) := mul_lt_mul_of_pos_left hDiam (by norm_num)
        _ = 6 / (M_grid : ℝ) := by ring
    have hLipGe1 : 1 ≤ c2aLipConst ι_K₁ := le_max_left 1 _
    have hSixDivLt : 6 / (M_grid : ℝ) < δ_mesh := by
      rw [div_lt_iff₀ hM_pos]
      linarith
    constructor
    · rw [dist_pi_lt_iff hδ_pos]
      intro i
      rw [Real.dist_eq]
      exact lt_trans (hCoordDiffLt i) hSixDivLt
    · let d : Fin K₁.n → ℝ := w_a - w_b
      have hd_expand : d = ∑ i : Fin K₁.n, d i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hMapSub : ι_K₁ w_a - ι_K₁ w_b =
          ∑ i : Fin K₁.n, d i • ι_K₁ (Pi.single i (1 : ℝ)) := by
        calc ι_K₁ w_a - ι_K₁ w_b = ι_K₁ d := (map_sub ι_K₁ w_a w_b).symm
          _ = ι_K₁ (∑ i : Fin K₁.n, d i • Pi.single i (1 : ℝ)) := by rw [← hd_expand]
          _ = ∑ i : Fin K₁.n, d i • ι_K₁ (Pi.single i (1 : ℝ)) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul ι_K₁ _ _
      let S : ℝ := ∑ i : Fin K₁.n, ‖ι_K₁ (Pi.single i (1 : ℝ))‖
      have hSLtLip : S < c2aLipConst ι_K₁ := by
        dsimp [c2aLipConst]
        exact lt_of_lt_of_le (by linarith) (le_max_right 1 (1 + S))
      have hSixDivPos : 0 < 6 / (M_grid : ℝ) := div_pos (by norm_num) hM_pos
      calc dist (ι_K₁ w_a) (ι_K₁ w_b)
          = ‖ι_K₁ w_a - ι_K₁ w_b‖ := dist_eq_norm _ _
        _ = ‖∑ i : Fin K₁.n, d i • ι_K₁ (Pi.single i (1 : ℝ))‖ := by rw [hMapSub]
        _ ≤ ∑ i : Fin K₁.n, ‖d i • ι_K₁ (Pi.single i (1 : ℝ))‖ := norm_sum_le _ _
        _ = ∑ i : Fin K₁.n, |d i| * ‖ι_K₁ (Pi.single i (1 : ℝ))‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin K₁.n, (6 / (M_grid : ℝ)) * ‖ι_K₁ (Pi.single i (1 : ℝ))‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right (le_of_lt (hCoordDiffLt i)) (norm_nonneg _)
        _ = (6 / (M_grid : ℝ)) * S := by rw [← Finset.mul_sum]
        _ < (6 / (M_grid : ℝ)) * c2aLipConst ι_K₁ :=
            mul_lt_mul_of_pos_left hSLtLip hSixDivPos
        _ = (6 * c2aLipConst ι_K₁) / (M_grid : ℝ) := by ring
        _ < δ_mesh := (div_lt_iff₀ hM_pos).mpr hMeshBound

  
  
  

  have hEmbedSimplex : ∀ t ∈ K₁.tets, ∀ u ∈ stdTetSet3,
      zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t ht u hu
    refine ⟨?_, hEmbedSumOne t u, fun i hi => hEmbedOutside t u i hi⟩
    intro i
    by_cases hi : i ∈ zhTetFinset t
    · rw [← hTetFinsetEqImage] at hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      rw [hEmbedAtSlot t ht u r]
      exact (hStdTetIff u).mp hu r
    · rw [hEmbedOutside t u i hi]

  have hProjSimplex : ∀ t ∈ K₁.tets, ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      c2aTetCoordProj t w ∈ stdTetSet3 ∧
      zhStdTetEmbed K₁.n t (c2aTetCoordProj t w) = w := by
    intro t ht w hw
    rcases hw with ⟨hw_nonneg, hw_sum, hw_out⟩
    have hSlotSum : ∑ r : Fin 4, w (c2aTetSlot t r) = 1 := by
      have h1 : ∑ r : Fin 4, w (c2aTetSlot t r) = ∑ j ∈ Finset.univ.image (c2aTetSlot t), w j :=
        (Finset.sum_image (fun r₁ _ r₂ _ h => hSlotInj t ht h)).symm
      rw [h1, hTetFinsetEqImage]
      have h2 : ∑ j ∈ zhTetFinset t, w j = ∑ j : Fin K₁.n, w j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw_out j hj)
      rw [h2, hw_sum]
    rw [Fin.sum_univ_four] at hSlotSum
    simp [c2aTetSlot] at hSlotSum
    let x := c2aTetCoordProj t w
    have hx0 : x 0 = w t.2.1 := by simp [x, c2aTetCoordProj, BraidClosure.mkR3]
    have hx1 : x 1 = w t.2.2.1 := by simp [x, c2aTetCoordProj, BraidClosure.mkR3]
    have hx2 : x 2 = w t.2.2.2 := by simp [x, c2aTetCoordProj, BraidClosure.mkR3]
    have hx_tet : x ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hx0]; exact hw_nonneg t.2.1
      · rw [hx1]; exact hw_nonneg t.2.2.1
      · rw [hx2]; exact hw_nonneg t.2.2.2
      · rw [hx0, hx1, hx2]; linarith [hw_nonneg t.1]
    refine ⟨hx_tet, ?_⟩
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · rw [← hTetFinsetEqImage] at hj
      rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      rw [hEmbedAtSlot t ht x r]
      fin_cases r <;> simp [c2aStdBary, c2aTetSlot, hx0, hx1, hx2]
      linarith
    · rw [hEmbedOutside t x j hj, hw_out j hj]

  have hEmbedAvg : ∀ {β : Type} (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (V₀ : Finset β), V₀.Nonempty → ∀ g : β → R3,
      zhStdTetEmbed K₁.n t (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) =
        ((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, zhStdTetEmbed K₁.n t (g a) := by
    intro β t V₀ hV₀ g
    have hcard_ne : (V₀.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hV₀)
    have hBaryAvg : ∀ r : Fin 4,
        c2aStdBary (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) r =
          ((V₀.card : ℝ)⁻¹) * ∑ a ∈ V₀, c2aStdBary (g a) r := by
      intro r
      have hc : ∀ i : Fin 3,
          (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) i = ((V₀.card : ℝ)⁻¹) * ∑ a ∈ V₀, g a i := by
        intro i
        change ((V₀.card : ℝ)⁻¹) * (∑ a ∈ V₀, g a) i = ((V₀.card : ℝ)⁻¹) * ∑ a ∈ V₀, g a i
        rw [WithLp.ofLp_sum, Finset.sum_apply]
      fin_cases r <;> simp only [c2aStdBary]
      · simp only [Fin.isValue, hc 0, hc 1, hc 2, sub_eq_add_neg,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        field_simp [hcard_ne]
      · exact hc 0
      · exact hc 1
      · exact hc 2
    ext j
    rw [hEmbedEqSum]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hBaryAvg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hEmbedEqSum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

  have hClosedFaceImgEq : ∀ t ∈ K₁.tets,
      ∀ μ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      arrBary (zhRefTetPlanes M_grid ℒ t) 2 μ ∈ stdTetSet3 →
      zhStdTetEmbed K₁.n t '' arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 μ =
        {w : Fin K₁.n → ℝ | w ∈ K₁.carrier ∧
          arrSignLe (zhRefGlobSign ℒ w)
            (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 μ)))} := by
    intro t ht μ hμ hb_tet
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht (hCard4 t ht))
    let b_μ := arrBary planes_t 2 μ
    have hb_rel : b_μ ∈ arrRelInt planes_t 2 μ := (hSpec.2.2.2.2.2.2.2.2.2.1 μ hμ).2.2.1
    have hcl_sub : arrClosedFace planes_t 2 μ ⊆ stdTetSet3 :=
      (hC7 t ht μ hμ).1.mp hb_tet
    ext w
    constructor
    · rintro ⟨x, hx_cl, rfl⟩
      have hx_tet : x ∈ stdTetSet3 := hcl_sub hx_cl
      have hw_carr : zhStdTetEmbed K₁.n t x ∈ K₁.carrier :=
        ⟨t, ht, hEmbedSimplex t ht x hx_tet⟩
      have hSignLoc : arrSignLe (arrPtSign planes_t x) (arrPtSign planes_t b_μ) := by
        rw [hb_rel.2]
        exact (hSpec.2.2.2.2.1 μ hμ x hx_cl.1).mp hx_cl
      exact ⟨hw_carr, (hC6 t ht x hx_tet b_μ hb_tet).mp hSignLoc⟩
    · rintro ⟨⟨t', _ht', hw_nonneg, hw_sum, _⟩, hGlobLe⟩
      have hw_out : ∀ j : Fin K₁.n, j ∉ zhTetFinset t → w j = 0 := by
        intro j hj
        have hα_in : coordFunc j 0 ∈ ℒ := hCoordFuncInL j 0 (Nat.zero_le M_grid)
        rcases List.mem_iff_getElem.mp hα_in with ⟨idx, hidx, hget⟩
        have hb_ev : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t b_μ) ⟨idx, hidx⟩ = 1 := by
          rw [hGlobSignEq]
          dsimp only
          rw [hget, hEvalCoordFunc j 0 _ (hEmbedSumOne t b_μ), hEmbedOutside t b_μ j hj]
          simp [realSign3]
        have hw_sign1 : zhRefGlobSign ℒ w ⟨idx, hidx⟩ = 1 := by
          rcases hGlobLe ⟨idx, hidx⟩ with h1 | h2
          · rw [h1, hb_ev]
          · exact h2
        rw [hGlobSignEq] at hw_sign1
        dsimp only at hw_sign1
        rw [hget, hEvalCoordFunc j 0 w hw_sum] at hw_sign1
        dsimp [realSign3] at hw_sign1
        have hprod_zero : (M_grid : ℝ) * w j - (0 : ℕ) = 0 := by
          split_ifs at hw_sign1 with hlt heq
          · contradiction
          · exact heq
          · contradiction
        simp only [Nat.cast_zero, sub_zero] at hprod_zero
        exact (mul_eq_zero.mp hprod_zero).resolve_left hM_ne
      have hw_simp : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ⟨hw_nonneg, hw_sum, hw_out⟩
      obtain ⟨hx_tet, hx_eq⟩ := hProjSimplex t ht w hw_simp
      let x := c2aTetCoordProj t w
      have hSignLoc : arrSignLe (arrPtSign planes_t x) μ := by
        rw [← hb_rel.2]
        apply (hC6 t ht x hx_tet b_μ hb_tet).mpr
        rwa [hx_eq]
      have hx_cl : x ∈ arrClosedFace planes_t 2 μ :=
        (hSpec.2.2.2.2.1 μ hμ x (hStdTetSubCube2 x hx_tet)).mpr hSignLoc
      exact ⟨x, hx_cl, hx_eq⟩

  have hRepPtRank0 : ∀ (planes : List (R3 × ℝ))
      (hSpec : ArrPosetDiamondAndCarrierSpec planes 2 (2 * M_grid))
      (ν : ArrSign planes.length),
      ν ∈ arrRealizable planes 2 →
      arrRank planes ν = 0 →
      arrRepPt planes 2 ν = arrBary planes 2 ν := by
    intro planes hSpec ν hν hrk0
    have hne : (arrRelInt planes 2 ν).Nonempty :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν |>.2
    have hrep_mem : arrRepPt planes 2 ν ∈ arrRelInt planes 2 ν := by
      dsimp [arrRepPt]
      split_ifs
      · exact Classical.choose_spec hne
    rw [(hSpec.2.2.2.2.2.2.2.2.2.2.1 ν hν hrk0).1] at hrep_mem
    exact Set.mem_singleton_iff.mp hrep_mem

  
  have hC8 : ∀ t_A ∈ K₁.tets, ∀ τ_A ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_A) 2,
      ∀ t_B ∈ K₁.tets, ∀ τ_B ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t_B) 2,
      arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A ∈ stdTetSet3 →
      arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B ∈ stdTetSet3 →
      let w_A := zhStdTetEmbed K₁.n t_A (arrBary (zhRefTetPlanes M_grid ℒ t_A) 2 τ_A)
      let w_B := zhStdTetEmbed K₁.n t_B (arrBary (zhRefTetPlanes M_grid ℒ t_B) 2 τ_B)
      zhRefGlobSign ℒ w_A = zhRefGlobSign ℒ w_B → w_A = w_B := by
    let transfer0 : ∀ (t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        ArrSign (zhRefTetPlanes M_grid ℒ t₁).length →
        ArrSign (zhRefTetPlanes M_grid ℒ t₂).length := fun t₁ t₂ ν₁ =>
      arrPtSign (zhRefTetPlanes M_grid ℒ t₂)
        (c2aTetCoordProj t₂ (zhStdTetEmbed K₁.n t₁ (arrRepPt (zhRefTetPlanes M_grid ℒ t₁) 2 ν₁)))
    have hTransferStep : ∀ (t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (ht₁ : t₁ ∈ K₁.tets) (ht₂ : t₂ ∈ K₁.tets)
        (τ₁ : ArrSign (zhRefTetPlanes M_grid ℒ t₁).length)
        (τ₂ : ArrSign (zhRefTetPlanes M_grid ℒ t₂).length)
        (hτ₁ : τ₁ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t₁) 2)
        (hτ₂ : τ₂ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t₂) 2)
        (hb₁ : arrBary (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁ ∈ stdTetSet3)
        (hb₂ : arrBary (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂ ∈ stdTetSet3),
        zhStdTetEmbed K₁.n t₁ '' arrClosedFace (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁ =
          zhStdTetEmbed K₁.n t₂ '' arrClosedFace (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂ →
        ∀ ν₁ ∈ arrVerts0 (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁,
          let ν₂ := transfer0 t₁ t₂ ν₁
          ν₂ ∈ arrVerts0 (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂ ∧
          transfer0 t₂ t₁ ν₂ = ν₁ ∧
          zhStdTetEmbed K₁.n t₁ (arrRepPt (zhRefTetPlanes M_grid ℒ t₁) 2 ν₁) =
            zhStdTetEmbed K₁.n t₂ (arrRepPt (zhRefTetPlanes M_grid ℒ t₂) 2 ν₂) := by
      intro t₁ t₂ ht₁ ht₂ τ₁ τ₂ hτ₁ hτ₂ hb₁ hb₂ hImgEq ν₁ hν₁
      dsimp only
      let planes₁ := zhRefTetPlanes M_grid ℒ t₁
      let planes₂ := zhRefTetPlanes M_grid ℒ t₂
      have hSpec₁ := hArr planes₁ 2 (2 * M_grid) (hC5 t₁ ht₁ (hCard4 t₁ ht₁))
      have hSpec₂ := hArr planes₂ 2 (2 * M_grid) (hC5 t₂ ht₂ (hCard4 t₂ ht₂))
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν₁ with ⟨hν₁_real, hrk₁, hLe₁⟩
      let u₁ := arrRepPt planes₁ 2 ν₁
      have hu₁_eq_bary : u₁ = arrBary planes₁ 2 ν₁ := hRepPtRank0 planes₁ hSpec₁ ν₁ hν₁_real hrk₁
      have hu₁_rel : u₁ ∈ arrRelInt planes₁ 2 ν₁ := by
        rw [hu₁_eq_bary]; exact (hSpec₁.2.2.2.2.2.2.2.2.2.1 ν₁ hν₁_real).2.2.1
      have hu₁_cl_ν₁ : u₁ ∈ arrClosedFace planes₁ 2 ν₁ :=
        hRelIntSubClosed planes₁ hSpec₁ ν₁ hν₁_real hu₁_rel
      have hu₁_cl_τ₁ : u₁ ∈ arrClosedFace planes₁ 2 τ₁ :=
        ((hSpec₁.2.2.2.2.2.1 ν₁ hν₁_real τ₁ hτ₁).mpr hLe₁) hu₁_cl_ν₁
      have hu₁_tet : u₁ ∈ stdTetSet3 := (hC7 t₁ ht₁ τ₁ hτ₁).1.mp hb₁ hu₁_cl_τ₁
      have hbary_ν₁_tet : arrBary planes₁ 2 ν₁ ∈ stdTetSet3 := by rwa [← hu₁_eq_bary]
      have hSingletonDown :
          {w : Fin K₁.n → ℝ | w ∈ K₁.carrier ∧
            arrSignLe (zhRefGlobSign ℒ w) (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t₁ u₁))} =
          ({zhStdTetEmbed K₁.n t₁ u₁} : Set (Fin K₁.n → ℝ)) := by
        have h1 := hClosedFaceImgEq t₁ ht₁ ν₁ hν₁_real hbary_ν₁_tet
        rw [(hSpec₁.2.2.2.2.2.2.2.2.2.2.1 ν₁ hν₁_real hrk₁).2, Set.image_singleton, ← hu₁_eq_bary] at h1
        exact h1.symm
      have hEmbIn2 : zhStdTetEmbed K₁.n t₁ u₁ ∈ zhStdTetEmbed K₁.n t₂ '' arrClosedFace planes₂ 2 τ₂ := by
        rw [← hImgEq]
        exact ⟨u₁, hu₁_cl_τ₁, rfl⟩
      rcases hEmbIn2 with ⟨x₂, hx₂_cl, hx₂_eq⟩
      have hx₂_tet : x₂ ∈ stdTetSet3 := (hC7 t₂ ht₂ τ₂ hτ₂).1.mp hb₂ hx₂_cl
      have hx₂_proj : c2aTetCoordProj t₂ (zhStdTetEmbed K₁.n t₁ u₁) = x₂ := by
        rw [← hx₂_eq, hProjEmbed t₂ ht₂ x₂]
      let ν₂ := transfer0 t₁ t₂ ν₁
      have hν₂_eq : ν₂ = arrPtSign planes₂ x₂ := by
        dsimp [ν₂, transfer0]
        rw [hx₂_proj]
      have hν₂_real_rel := hSpec₂.2.2.2.1 x₂ (hStdTetSubCube2 x₂ hx₂_tet)
      rw [← hν₂_eq] at hν₂_real_rel
      have hν₂_real : ν₂ ∈ arrRealizable planes₂ 2 := hν₂_real_rel.1
      have hx₂_rel : x₂ ∈ arrRelInt planes₂ 2 ν₂ := hν₂_real_rel.2
      have hLe₂ : arrSignLe ν₂ τ₂ := by
        rw [hν₂_eq]
        exact (hSpec₂.2.2.2.2.1 τ₂ hτ₂ x₂ hx₂_cl.1).mp hx₂_cl
      have hrk₂ : arrRank planes₂ ν₂ = 0 := by
        by_contra hrk_ne
        have hrk_pos : 0 < arrRank planes₂ ν₂ := Nat.pos_of_ne_zero hrk_ne
        obtain ⟨μ₂, hμ₂_real, ⟨hLe_μν, hNe_μν⟩, _⟩ :=
          hSpec₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ν₂ hν₂_real hrk_pos
        let v₂ := arrBary planes₂ 2 μ₂
        have hv₂_rel : v₂ ∈ arrRelInt planes₂ 2 μ₂ :=
          (hSpec₂.2.2.2.2.2.2.2.2.2.1 μ₂ hμ₂_real).2.2.1
        have hv₂_ne : v₂ ≠ x₂ := by
          intro hEqV
          apply hNe_μν
          rw [← hv₂_rel.2, hEqV, hν₂_eq]
        have hv₂_cl_μ : v₂ ∈ arrClosedFace planes₂ 2 μ₂ :=
          hRelIntSubClosed planes₂ hSpec₂ μ₂ hμ₂_real hv₂_rel
        have hv₂_cl_ν : v₂ ∈ arrClosedFace planes₂ 2 ν₂ :=
          ((hSpec₂.2.2.2.2.2.1 μ₂ hμ₂_real ν₂ hν₂_real).mpr hLe_μν) hv₂_cl_μ
        have hv₂_cl_τ : v₂ ∈ arrClosedFace planes₂ 2 τ₂ :=
          ((hSpec₂.2.2.2.2.2.1 ν₂ hν₂_real τ₂ hτ₂).mpr hLe₂) hv₂_cl_ν
        have hv₂_tet : v₂ ∈ stdTetSet3 := (hC7 t₂ ht₂ τ₂ hτ₂).1.mp hb₂ hv₂_cl_τ
        have hSignLocV : arrSignLe (arrPtSign planes₂ v₂) (arrPtSign planes₂ x₂) := by
          rw [hv₂_rel.2, ← hν₂_eq]; exact hLe_μν
        have hSignGlobV : arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t₂ v₂))
            (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t₁ u₁)) := by
          rw [← hx₂_eq]
          exact (hC6 t₂ ht₂ v₂ hv₂_tet x₂ hx₂_tet).mp hSignLocV
        have hv₂_in_sing : zhStdTetEmbed K₁.n t₂ v₂ ∈
            ({zhStdTetEmbed K₁.n t₁ u₁} : Set (Fin K₁.n → ℝ)) := by
          rw [← hSingletonDown]
          exact ⟨⟨t₂, ht₂, hEmbedSimplex t₂ ht₂ v₂ hv₂_tet⟩, hSignGlobV⟩
        have hEmbEqV : zhStdTetEmbed K₁.n t₂ v₂ = zhStdTetEmbed K₁.n t₂ x₂ := by
          rw [Set.mem_singleton_iff.mp hv₂_in_sing, hx₂_eq]
        have hv₂_eq : v₂ = x₂ := by
          calc v₂ = c2aTetCoordProj t₂ (zhStdTetEmbed K₁.n t₂ v₂) := (hProjEmbed t₂ ht₂ v₂).symm
            _ = c2aTetCoordProj t₂ (zhStdTetEmbed K₁.n t₂ x₂) := by rw [hEmbEqV]
            _ = x₂ := hProjEmbed t₂ ht₂ x₂
        exact hv₂_ne hv₂_eq
      have hν₂_mem : ν₂ ∈ arrVerts0 planes₂ 2 τ₂ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hν₂_real, hrk₂, hLe₂⟩
      have hx₂_eq_rep : x₂ = arrRepPt planes₂ 2 ν₂ := by
        have hx₂_in_sing : x₂ ∈ ({arrBary planes₂ 2 ν₂} : Set R3) := by
          rw [← (hSpec₂.2.2.2.2.2.2.2.2.2.2.1 ν₂ hν₂_real hrk₂).1]
          exact hx₂_rel
        rw [Set.mem_singleton_iff.mp hx₂_in_sing, ← hRepPtRank0 planes₂ hSpec₂ ν₂ hν₂_real hrk₂]
      have hPtEq : zhStdTetEmbed K₁.n t₁ u₁ = zhStdTetEmbed K₁.n t₂ (arrRepPt planes₂ 2 ν₂) := by
        rw [← hx₂_eq_rep, hx₂_eq]
      have hBack : transfer0 t₂ t₁ ν₂ = ν₁ := by
        dsimp [transfer0]
        rw [← hPtEq, hProjEmbed t₁ ht₁ u₁, hu₁_rel.2]
      exact ⟨hν₂_mem, hBack, hPtEq⟩

    intro t_A ht_A τ_A hτ_A t_B ht_B τ_B hτ_B hb_A hb_B
    dsimp only
    intro hSignEq
    let planes_A := zhRefTetPlanes M_grid ℒ t_A
    let planes_B := zhRefTetPlanes M_grid ℒ t_B
    have hSpec_A := hArr planes_A 2 (2 * M_grid) (hC5 t_A ht_A (hCard4 t_A ht_A))
    have hSpec_B := hArr planes_B 2 (2 * M_grid) (hC5 t_B ht_B (hCard4 t_B ht_B))
    have hImgEq : zhStdTetEmbed K₁.n t_A '' arrClosedFace planes_A 2 τ_A =
        zhStdTetEmbed K₁.n t_B '' arrClosedFace planes_B 2 τ_B := by
      rw [hClosedFaceImgEq t_A ht_A τ_A hτ_A hb_A,
          hClosedFaceImgEq t_B ht_B τ_B hτ_B hb_B, hSignEq]
    have hFwd := hTransferStep t_A t_B ht_A ht_B τ_A τ_B hτ_A hτ_B hb_A hb_B hImgEq
    have hBwd := hTransferStep t_B t_A ht_B ht_A τ_B τ_A hτ_B hτ_A hb_B hb_A hImgEq.symm
    let V_A := arrVerts0 planes_A 2 τ_A
    let V_B := arrVerts0 planes_B 2 τ_B
    have hVA_ne : V_A.Nonempty := (hSpec_A.2.2.2.2.2.2.2.2.2.1 τ_A hτ_A).1
    have hVB_ne : V_B.Nonempty := (hSpec_B.2.2.2.2.2.2.2.2.2.1 τ_B hτ_B).1
    have hCardEq : V_A.card = V_B.card :=
      Finset.card_nbij' (transfer0 t_A t_B) (transfer0 t_B t_A)
        (fun a ha => (hFwd a ha).1)
        (fun b hb => (hBwd b hb).1)
        (fun a ha => (hFwd a ha).2.1)
        (fun b hb => (hBwd b hb).2.1)
    have hSumEq : (∑ ν ∈ V_A, zhStdTetEmbed K₁.n t_A (arrRepPt planes_A 2 ν)) =
        (∑ ν ∈ V_B, zhStdTetEmbed K₁.n t_B (arrRepPt planes_B 2 ν)) :=
      Finset.sum_nbij' (transfer0 t_A t_B) (transfer0 t_B t_A)
        (fun a ha => (hFwd a ha).1)
        (fun b hb => (hBwd b hb).1)
        (fun a ha => (hFwd a ha).2.1)
        (fun b hb => (hBwd b hb).2.1)
        (fun a ha => (hFwd a ha).2.2)
    change zhStdTetEmbed K₁.n t_A (((V_A.card : ℝ)⁻¹) • ∑ ν ∈ V_A, arrRepPt planes_A 2 ν) =
      zhStdTetEmbed K₁.n t_B (((V_B.card : ℝ)⁻¹) • ∑ ν ∈ V_B, arrRepPt planes_B 2 ν)
    rw [hEmbedAvg t_A V_A hVA_ne, hEmbedAvg t_B V_B hVB_ne, hCardEq, hSumEq]

  
  have hOrigVertAsBary : ∀ v : Fin K₁.n,
      ∃ t ∈ K₁.tets, ∃ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
        arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ∧
        Pi.single v (1 : ℝ) = zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) := by
    intro v
    obtain ⟨t, ht, hvt⟩ := hNonIso v
    rw [← hTetFinsetEqImage] at hvt
    rcases Finset.mem_image.mp hvt with ⟨r, _, hslot⟩
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht (hCard4 t ht))
    let P_r := c2aStdCorner r
    have hP_tet : P_r ∈ stdTetSet3 := hCornerInTet r
    have hEmbCorner : zhStdTetEmbed K₁.n t P_r = Pi.single v (1 : ℝ) := by
      rw [hEmbedEqSum, Finset.sum_eq_single r]
      · simp [P_r, hCornerBary r r, hslot]
      · intro s _ hs
        simp [P_r, hCornerBary r s, hs]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    let τ_r := arrPtSign planes_t P_r
    obtain ⟨hτ_real, hP_rel⟩ := hSpec.2.2.2.1 P_r (hStdTetSubCube2 P_r hP_tet)
    have hDirBot : arrDirSubmod planes_t τ_r = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro d hd
      have hZeroOther : ∀ s : Fin 4, s ≠ r → δBary d s = 0 := by
        intro s hs_ne
        obtain ⟨i_s, hEvX, hEvV, _⟩ := hFacetPlane t ht s
        let p_s := planes_t[i_s.val]'i_s.isLt
        have hPs_zero : c2aStdBary P_r s = 0 := by
          rw [hCornerBary r s, if_neg hs_ne]
        have hτ_is1 : τ_r i_s = 1 := by
          dsimp [τ_r]
          rw [hPtSignEq1Iff]
          have hSub0 := hEvX P_r
          rw [hPs_zero, mul_zero] at hSub0
          exact sub_eq_zero.mp hSub0
        have hInnerZero : inner ℝ p_s.1 d = 0 := hd i_s hτ_is1
        rw [hEvV d] at hInnerZero
        exact (mul_eq_zero.mp hInnerZero).resolve_left hM_ne
      have hSum0 := hδBarySum d
      rw [Fin.sum_univ_four] at hSum0
      have hd_coords : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by
        fin_cases r
        · have h1 := hZeroOther 1 (by decide)
          have h2 := hZeroOther 2 (by decide)
          have h3 := hZeroOther 3 (by decide)
          simp [δBary] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
        · have h0 := hZeroOther 0 (by decide)
          have h2 := hZeroOther 2 (by decide)
          have h3 := hZeroOther 3 (by decide)
          simp [δBary] at h0 h2 h3
          exact ⟨by linarith, h2, h3⟩
        · have h0 := hZeroOther 0 (by decide)
          have h1 := hZeroOther 1 (by decide)
          have h3 := hZeroOther 3 (by decide)
          simp [δBary] at h0 h1 h3
          exact ⟨h1, by linarith, h3⟩
        · have h0 := hZeroOther 0 (by decide)
          have h1 := hZeroOther 1 (by decide)
          have h2 := hZeroOther 2 (by decide)
          simp [δBary] at h0 h1 h2
          exact ⟨h1, h2, by linarith⟩
      ext q
      fin_cases q <;> [exact hd_coords.1; exact hd_coords.2.1; exact hd_coords.2.2]
    have hrk0 : arrRank planes_t τ_r = 0 := by
      dsimp [arrRank]
      rw [hDirBot]
      exact finrank_bot ℝ R3
    have hP_eq_bary : P_r = arrBary planes_t 2 τ_r := by
      have hsing := (hSpec.2.2.2.2.2.2.2.2.2.2.1 τ_r hτ_real hrk0).1
      rw [hsing] at hP_rel
      exact Set.mem_singleton_iff.mp hP_rel
    refine ⟨t, ht, τ_r, hτ_real, ?_, ?_⟩
    · rwa [← hP_eq_bary]
    · rw [← hP_eq_bary, hEmbCorner]

  
  have hCandProps : ∀ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ,
      (∃ t ∈ K₁.tets, ∃ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
        arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ stdTetSet3 ∧
        w = zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ)) ∧
      (∀ s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1, w s = 0) := by
    intro w hw
    dsimp [c2aCandPts] at hw
    rcases List.mem_append.mp hw with hOrig | hTets
    · rcases List.mem_map.mp hOrig with ⟨v, hv_filt, rfl⟩
      have hv_not : v ∉ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
        of_decide_eq_true (List.mem_filter.mp hv_filt).2
      refine ⟨hOrigVertAsBary v, ?_⟩
      intro s hs
      have hne : s ≠ v := fun hEq => hv_not (hEq ▸ hs)
      simp [Pi.single_eq_of_ne hne]
    · rcases List.mem_flatMap.mp hTets with ⟨t, ht, hw_t⟩
      let planes_t := zhRefTetPlanes M_grid ℒ t
      have hSpec := hArr planes_t 2 (2 * M_grid) (hC5 t ht (hCard4 t ht))
      have hZeroShellFromFree : ∀ u : R3,
          (∀ r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t, c2aStdBary u r = 0) →
          ∀ s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1, (zhStdTetEmbed K₁.n t u) s = 0 := by
        intro u hu_free s hs
        by_cases hs_tet : s ∈ zhTetFinset t
        · rw [← hTetFinsetEqImage] at hs_tet
          rcases Finset.mem_image.mp hs_tet with ⟨r, _, rfl⟩
          rw [hEmbedAtSlot t ht u r]
          apply hu_free r
          exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hs⟩
        · exact hEmbedOutside t u s hs_tet
      split at hw_t
      · next hS0 =>
        rcases List.mem_map.mp hw_t with ⟨u, _, rfl⟩
        let ch_t := zhRefTetChambers M_grid ℒ t
        let V_act := arrActiveVerts planes_t 2 ch_t
        let τ_sub := V_act.equivFin.symm u
        have hPosEq : (zhRefTetComb M_grid ℒ t).pos u = arrBary planes_t 2 τ_sub.1 := rfl
        rw [hPosEq]
        rcases Finset.mem_biUnion.mp τ_sub.2 with ⟨F, hF, hτ_in_F⟩
        have hFlag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF).2
        rcases hFlag with ⟨hF0, hF1, hF2, hF3_ch, _, _, _, _, hLe01, hLe12, hLe23⟩
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF3_ch with
          ⟨hF3_real, _, hF3_tet⟩
        have hτ_real_le : τ_sub.1 ∈ arrRealizable planes_t 2 ∧ arrSignLe τ_sub.1 F.2.2.2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in_F
          rcases hτ_in_F with h0 | h1 | h2 | h3
          · rw [h0]
            exact ⟨hF0, hSpec.2.1 _ _ _ hLe01 (hSpec.2.1 _ _ _ hLe12 hLe23)⟩
          · rw [h1]
            exact ⟨hF1, hSpec.2.1 _ _ _ hLe12 hLe23⟩
          · rw [h2]
            exact ⟨hF2, hLe23⟩
          · rw [h3]
            exact ⟨hF3_real, hSpec.1 _⟩
        have hb_cl : arrBary planes_t 2 τ_sub.1 ∈ arrClosedFace planes_t 2 F.2.2.2 := by
          have h1 := hRelIntSubClosed planes_t hSpec τ_sub.1 hτ_real_le.1
            (hSpec.2.2.2.2.2.2.2.2.2.1 τ_sub.1 hτ_real_le.1).2.2.1
          exact ((hSpec.2.2.2.2.2.1 τ_sub.1 hτ_real_le.1 F.2.2.2 hF3_real).mpr hτ_real_le.2) h1
        have hb_tet : arrBary planes_t 2 τ_sub.1 ∈ stdTetSet3 :=
          (hC7 t ht F.2.2.2 hF3_real).1.mp hF3_tet hb_cl
        refine ⟨⟨t, ht, τ_sub.1, hτ_real_le.1, hb_tet, rfl⟩, ?_⟩
        apply hZeroShellFromFree
        intro r hr
        rw [hS0] at hr
        cases hr
      · next r₀ hS1 =>
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl_mem : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          Finset.mem_toList.mp hfl_list
        rcases (Finset.mem_filter.mp hfl_mem).2 with
          ⟨hfl0, hfl1, hfl2_ch, _, _, hLe01, hLe12⟩
        rcases Finset.mem_filter.mp hfl2_ch with ⟨hfl2_real, _, hfl2_free⟩
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hτ_real_le : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ fl.2.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact ⟨hfl0, hSpec.2.1 _ _ _ hLe01 hLe12⟩
          · exact ⟨hfl1, hLe12⟩
          · exact ⟨hfl2_real, hSpec.1 _⟩
        have hb_cl : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 fl.2.2 := by
          have h1 := hRelIntSubClosed planes_t hSpec τ hτ_real_le.1
            (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real_le.1).2.2.1
          exact ((hSpec.2.2.2.2.2.1 τ hτ_real_le.1 fl.2.2 hfl2_real).mpr hτ_real_le.2) h1
        have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 :=
          (hC7 t ht fl.2.2 hfl2_real).1.mp hfl2_free.1 hb_cl
        refine ⟨⟨t, ht, τ, hτ_real_le.1, hb_tet, rfl⟩, ?_⟩
        apply hZeroShellFromFree
        intro r hr
        exact ((hC7 t ht fl.2.2 hfl2_real).2 r).mp (hfl2_free.2 r hr) _ hb_cl
      · next r₀ r₁ hS2 =>
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl_mem : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          Finset.mem_toList.mp hfl_list
        rcases (Finset.mem_filter.mp hfl_mem).2 with ⟨hfl0, hfl1_ch, _, hLe01⟩
        rcases Finset.mem_filter.mp hfl1_ch with ⟨hfl1_real, _, hfl1_free⟩
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hτ_real_le : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ fl.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · exact ⟨hfl0, hLe01⟩
          · exact ⟨hfl1_real, hSpec.1 _⟩
        have hb_cl : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 fl.2 := by
          have h1 := hRelIntSubClosed planes_t hSpec τ hτ_real_le.1
            (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real_le.1).2.2.1
          exact ((hSpec.2.2.2.2.2.1 τ hτ_real_le.1 fl.2 hfl1_real).mpr hτ_real_le.2) h1
        have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 :=
          (hC7 t ht fl.2 hfl1_real).1.mp hfl1_free.1 hb_cl
        refine ⟨⟨t, ht, τ, hτ_real_le.1, hb_tet, rfl⟩, ?_⟩
        apply hZeroShellFromFree
        intro r hr
        exact ((hC7 t ht fl.2 hfl1_real).2 r).mp (hfl1_free.2 r hr) _ hb_cl
      · cases hw_t

  
  have hOmegaPtSpec : ∀ j : Fin (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card,
      c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ j ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ ∧
      zhRefGlobSign ℒ (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ j) =
        ((c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm j).1 := by
    intro j
    dsimp [c2aOmegaPt]
    let ω_sub := (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm j
    have hex : ∃ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ, zhRefGlobSign ℒ w = ω_sub.1 :=
      List.mem_map.mp (List.mem_toFinset.mp ω_sub.2)
    exact Classical.choose_spec hex

  
  have hC9 : ∀ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ,
      ∀ hω : zhRefGlobSign ℒ w ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ,
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
          (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w) hω) = w := by
    intro w hw hω
    dsimp [c2aVertPt, c2aEmbOmega]
    rw [Fin.addCases_right]
    let j := (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin ⟨zhRefGlobSign ℒ w, hω⟩
    obtain ⟨hw_ch_cand, hw_ch_sign⟩ := hOmegaPtSpec j
    have hSymm : ((c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm j).1 =
        zhRefGlobSign ℒ w := by
      dsimp [j]
      rw [Equiv.symm_apply_apply]
    rw [hSymm] at hw_ch_sign
    obtain ⟨⟨t₁, ht₁, τ₁, hτ₁, hb₁, hEq₁⟩, _⟩ := hCandProps _ hw_ch_cand
    obtain ⟨⟨t₂, ht₂, τ₂, hτ₂, hb₂, hEq₂⟩, _⟩ := hCandProps w hw
    rw [hEq₁, hEq₂] at hw_ch_sign ⊢
    exact hC8 t₁ ht₁ τ₁ hτ₁ t₂ ht₂ τ₂ hτ₂ hb₁ hb₂ hw_ch_sign

  
  have hC10 : ∀ v : Fin K₁.n,
      c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
        (Pi.single (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ v) 1) = Pi.single v 1 := by
    intro v
    have hIotaSingle : ∀ q : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ),
        c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ (Pi.single q 1) =
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
      intro q
      change ∑ u : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ),
          (Pi.single q (1 : ℝ) : Fin _ → ℝ) u • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ u = _
      rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hq; exact False.elim (hq (Finset.mem_univ q))
    rw [hIotaSingle]
    dsimp [c2aMapOldVert]
    split_ifs with hv
    · dsimp [c2aVertPt, c2aEmbShell]
      rw [Fin.addCases_left, Equiv.symm_apply_apply]
    · have hmem : Pi.single v (1 : ℝ) ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ :=
        List.mem_append_left _
          (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩, rfl⟩)
      exact hC9 (Pi.single v (1 : ℝ)) hmem _

  
  have hC11 : Function.Injective (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ) := by
    refine Fin.addCases
      (motive := fun x => ∀ y,
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ x =
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ y → x = y)
      (fun i₁ => ?_) (fun j₁ => ?_)
    · refine Fin.addCases
        (motive := fun y =>
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (Fin.castAdd _ i₁) =
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ y → Fin.castAdd _ i₁ = y)
        (fun i₂ hEq => ?_) (fun j₂ hEq => ?_)
      · dsimp [c2aVertPt] at hEq
        rw [Fin.addCases_left, Fin.addCases_left] at hEq
        let s₁ := (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i₁
        let s₂ := (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i₂
        have hs_eq : s₁.1 = s₂.1 := by
          by_contra hne
          have h1 : (Pi.single s₁.1 (1 : ℝ) : Fin K₁.n → ℝ) s₁.1 =
              (Pi.single s₂.1 (1 : ℝ) : Fin K₁.n → ℝ) s₁.1 := congrFun hEq s₁.1
          simp [Pi.single_eq_of_ne hne] at h1
        have hi_eq : i₁ = i₂ :=
          (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm.injective (Subtype.ext hs_eq)
        exact congrArg (Fin.castAdd _) hi_eq
      · exfalso
        dsimp [c2aVertPt] at hEq
        rw [Fin.addCases_left, Fin.addCases_right] at hEq
        let s₁ := (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i₁
        have hVal := congrFun hEq s₁.1
        have hZero := (hCandProps _ (hOmegaPtSpec j₂).1).2 s₁.1 s₁.2
        rw [Pi.single_eq_same, hZero] at hVal
        norm_num at hVal
    · refine Fin.addCases
        (motive := fun y =>
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (Fin.natAdd _ j₁) =
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ y → Fin.natAdd _ j₁ = y)
        (fun i₂ hEq => ?_) (fun j₂ hEq => ?_)
      · exfalso
        dsimp [c2aVertPt] at hEq
        rw [Fin.addCases_right, Fin.addCases_left] at hEq
        let s₂ := (c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i₂
        have hVal := congrFun hEq s₂.1
        have hZero := (hCandProps _ (hOmegaPtSpec j₁).1).2 s₂.1 s₂.2
        rw [hZero, Pi.single_eq_same] at hVal
        norm_num at hVal
      · dsimp [c2aVertPt] at hEq
        rw [Fin.addCases_right, Fin.addCases_right] at hEq
        have hSignEq := congrArg (zhRefGlobSign ℒ) hEq
        rw [(hOmegaPtSpec j₁).2, (hOmegaPtSpec j₂).2] at hSignEq
        have hj_eq : j₁ = j₂ :=
          (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm.injective (Subtype.ext hSignEq)
        exact congrArg (Fin.natAdd _) hj_eq

  
  
  

  
  have hAvoidMargin : ∀ (ps : List (R3 × ℝ)) (z₀ : R3) (δ₀ : ℝ), 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
        ∀ q ∈ ps, inner ℝ q.1 z₀ ≠ q.2 → δ * (‖q.1‖ + 1) ≤ |inner ℝ q.1 z₀ - q.2| := by
    intro ps z₀ δ₀ hδ₀
    induction ps with
    | nil => exact ⟨δ₀, hδ₀, le_rfl, by simp⟩
    | cons p rest ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_rest⟩ := ih
      by_cases hp : inner ℝ p.1 z₀ = p.2
      · refine ⟨δ₁, hδ₁_pos, hδ₁_le, fun q hq hq_ne => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact False.elim (hq_ne hp)
        · exact hδ₁_rest q hq_rest hq_ne
      · let gap : ℝ := |inner ℝ p.1 z₀ - p.2|
        have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hp)
        let denom : ℝ := ‖p.1‖ + 1
        have hdenom_pos : 0 < denom := by dsimp [denom]; linarith [norm_nonneg p.1]
        let δ : ℝ := min δ₁ (gap / denom)
        have hδ_pos' : 0 < δ := lt_min hδ₁_pos (div_pos hgap_pos hdenom_pos)
        refine ⟨δ, hδ_pos', le_trans (min_le_left _ _) hδ₁_le, fun q hq hq_ne => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · calc δ * denom
              ≤ (gap / denom) * denom :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hdenom_pos)
            _ = gap := div_mul_cancel₀ gap (ne_of_gt hdenom_pos)
        · calc δ * (‖q.1‖ + 1)
              ≤ δ₁ * (‖q.1‖ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [norm_nonneg q.1])
            _ ≤ |inner ℝ q.1 z₀ - q.2| := hδ₁_rest q hq_rest hq_ne

  
  have hAvoidSubspace : ∀ (W : Submodule ℝ R3) (ps : List (R3 × ℝ)) (y₀ : R3) (ρ : ℝ),
      0 < ρ →
      ∃ d ∈ W, ‖d‖ < ρ ∧
        ∀ q ∈ ps, (∃ w ∈ W, inner ℝ q.1 w ≠ 0) → inner ℝ q.1 (y₀ + d) ≠ q.2 := by
    intro W ps y₀
    induction ps with
    | nil =>
      intro ρ hρ
      exact ⟨0, W.zero_mem, by simpa using hρ, by simp⟩
    | cons p rest ih =>
      intro ρ hρ
      obtain ⟨d₀, hd₀_mem, hd₀_norm, hd₀_rest⟩ := ih (ρ / 2) (by linarith)
      let z₀ : R3 := y₀ + d₀
      by_cases hNeed : (∃ w ∈ W, inner ℝ p.1 w ≠ 0) ∧ inner ℝ p.1 z₀ = p.2
      · rcases hNeed with ⟨⟨w_p, hw_p_mem, hw_p_ne⟩, hp_eq⟩
        have hw_ne0 : w_p ≠ 0 := fun h0 => hw_p_ne (by rw [h0, inner_zero_right])
        have hw_norm_pos : 0 < ‖w_p‖ := norm_pos_iff.mpr hw_ne0
        obtain ⟨δ, hδ_pos', hδ_le, hδ_margin⟩ :=
          hAvoidMargin rest z₀ (ρ / 2) (by linarith)
        let s : ℝ := δ / (2 * ‖w_p‖)
        have hs_pos : 0 < s := div_pos hδ_pos' (by linarith)
        have hs_norm : ‖s • w_p‖ = δ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          dsimp [s]
          field_simp [ne_of_gt hw_norm_pos]
        let d : R3 := d₀ + s • w_p
        have hd_mem : d ∈ W := W.add_mem hd₀_mem (W.smul_mem s hw_p_mem)
        have hd_norm : ‖d‖ < ρ := by
          calc ‖d₀ + s • w_p‖
              ≤ ‖d₀‖ + ‖s • w_p‖ := norm_add_le _ _
            _ = ‖d₀‖ + δ / 2 := by rw [hs_norm]
            _ < ρ / 2 + ρ / 4 := by linarith
            _ < ρ := by linarith
        refine ⟨d, hd_mem, hd_norm, fun q hq hq_ex => ?_⟩
        have hy_eq : y₀ + d = z₀ + s • w_p := by dsimp [z₀, d]; abel
        rw [hy_eq]
        rcases List.mem_cons.mp hq with hqp | hq_rest
        · rw [hqp, inner_add_right, real_inner_smul_right, hp_eq]
          intro hEqSum
          have hmul0 : s * inner ℝ p.1 w_p = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).elim (ne_of_gt hs_pos) hw_p_ne
        · have hz₀_ne : inner ℝ q.1 z₀ ≠ q.2 := hd₀_rest q hq_rest hq_ex
          have hmarg := hδ_margin q hq_rest hz₀_ne
          have hpert_le : |inner ℝ q.1 (s • w_p)| ≤ ‖q.1‖ * (δ / 2) := by
            calc |inner ℝ q.1 (s • w_p)|
                ≤ ‖q.1‖ * ‖s • w_p‖ := abs_real_inner_le_norm q.1 (s • w_p)
              _ = ‖q.1‖ * (δ / 2) := by rw [hs_norm]
          have hstrict : |inner ℝ q.1 (s • w_p)| < |inner ℝ q.1 z₀ - q.2| := by
            have hlt_m : ‖q.1‖ * (δ / 2) < δ * (‖q.1‖ + 1) := by
              have hq_nn : 0 ≤ ‖q.1‖ := norm_nonneg q.1
              nlinarith
            exact lt_of_le_of_lt hpert_le (lt_of_lt_of_le hlt_m hmarg)
          intro hEqQ
          rw [inner_add_right] at hEqQ
          have hneg : inner ℝ q.1 (s • w_p) = -(inner ℝ q.1 z₀ - q.2) := by linarith
          have habs_eq : |inner ℝ q.1 (s • w_p)| = |inner ℝ q.1 z₀ - q.2| := by
            rw [hneg, abs_neg]
          linarith
      · refine ⟨d₀, hd₀_mem, by linarith, fun q hq hq_ex => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact fun hp_eq => hNeed ⟨hq_ex, hp_eq⟩
        · exact hd₀_rest q hq_rest hq_ex

  
  have hDenseUnionEq : ∀ (planes : List (R3 × ℝ))
      (_hSpec : ArrPosetDiamondAndCarrierSpec planes 2 (2 * M_grid))
      (S : Finset (ArrSign planes.length)) (T : Set R3),
      (∀ τ ∈ S, τ ∈ arrRealizable planes 2) →
      (⋃ τ ∈ S, arrClosedFace planes 2 τ) ⊆ T →
      (∀ u ∈ T, ∀ r : ℝ, 0 < r → ∃ τ ∈ S, ∃ z ∈ arrClosedFace planes 2 τ, dist u z < r) →
      (⋃ τ ∈ S, arrClosedFace planes 2 τ) = T := by
    intro planes hSpec S T hS_real hSub hDense
    let U_set : Set R3 := ⋃ τ ∈ S, arrClosedFace planes 2 τ
    have hClosedU : IsClosed U_set := by
      refine S.finite_toSet.isClosed_biUnion fun τ hτ => ?_
      exact (hSpec.2.2.2.2.2.2.1 τ (hS_real τ hτ)).2.1.isClosed
    refine Set.Subset.antisymm hSub (fun u hu => ?_)
    change u ∈ U_set
    rw [← hClosedU.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨τ, hτ, z, hz, hdist⟩ := hDense u hu r hr
    exact ⟨z, Set.mem_biUnion hτ hz, hdist⟩

  
  have hDetShift1 : ∀ X Y Z : R3, det3Vec X (X + Y) (X + Z) = det3Vec X Y Z := by
    intro X Y Z
    dsimp [det3Vec]
    change X 0 * ((X 1 + Y 1) * (X 2 + Z 2) - (X 2 + Y 2) * (X 1 + Z 1)) -
        X 1 * ((X 0 + Y 0) * (X 2 + Z 2) - (X 2 + Y 2) * (X 0 + Z 0)) +
        X 2 * ((X 0 + Y 0) * (X 1 + Z 1) - (X 1 + Y 1) * (X 0 + Z 0)) = _
    ring

  have hDetShift2 : ∀ X Y Z : R3, det3Vec X Y (Y + Z) = det3Vec X Y Z := by
    intro X Y Z
    dsimp [det3Vec]
    change X 0 * (Y 1 * (Y 2 + Z 2) - Y 2 * (Y 1 + Z 1)) -
        X 1 * (Y 0 * (Y 2 + Z 2) - Y 2 * (Y 0 + Z 0)) +
        X 2 * (Y 0 * (Y 1 + Z 1) - Y 1 * (Y 0 + Z 0)) = _
    ring

  have hGramDet : ∀ A B C X Y Z : R3,
      det3Vec A B C * det3Vec X Y Z =
        inner ℝ A X * (inner ℝ B Y * inner ℝ C Z - inner ℝ B Z * inner ℝ C Y) -
        inner ℝ A Y * (inner ℝ B X * inner ℝ C Z - inner ℝ B Z * inner ℝ C X) +
        inner ℝ A Z * (inner ℝ B X * inner ℝ C Y - inner ℝ B Y * inner ℝ C X) := by
    intro A B C X Y Z
    simp only [det3Vec, hInnerR3]
    ring

  
  have hPtSignSameBary : ∀ t ∈ K₁.tets, ∀ x y : R3,
      arrPtSign (zhRefTetPlanes M_grid ℒ t) x = arrPtSign (zhRefTetPlanes M_grid ℒ t) y →
      ∀ r : Fin 4,
        (0 < c2aStdBary x r → 0 < c2aStdBary y r) ∧
        (c2aStdBary x r = 0 → c2aStdBary y r = 0) := by
    intro t ht x y hEqSign r
    obtain ⟨i_r, hEvX, _, _⟩ := hFacetPlane t ht r
    have h_ir : arrPtSign (zhRefTetPlanes M_grid ℒ t) x i_r =
        arrPtSign (zhRefTetPlanes M_grid ℒ t) y i_r := congrFun hEqSign i_r
    rw [hPtSignEq, hPtSignEq, hEvX x, hEvX y,
        hRealSignScale hM_pos, hRealSignScale hM_pos] at h_ir
    exact ⟨fun hx => (hRealSign3PosIff _).mp (h_ir ▸ (hRealSign3PosIff _).mpr hx),
           fun hx => (hRealSign3ZeroIff _).mp (h_ir ▸ (hRealSign3ZeroIff _).mpr hx)⟩

  have hFinrankR3 : Module.finrank ℝ R3 = 3 := by
    simpa using finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)

  
  have hC12 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = []),
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      ch_t.Nonempty ∧
      (∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
      (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 ∧
      Function.Injective (c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0) := by
    intro t ht h0
    dsimp only
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    have hGrid := hC5 t ht (hCard4 t ht)
    have hSpec := hArr planes_t 2 (2 * M_grid) hGrid
    have hChProps : ∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3 := by
      intro τ hτ
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ with
        ⟨hτ_real, hrk3, hb_tet⟩
      have hb_cl_sub : arrClosedFace planes_t 2 τ ⊆ stdTetSet3 :=
        (hC7 t ht τ hτ_real).1.mp hb_tet
      have hτ_ne1 : ∀ i : Fin planes_t.length, τ i ≠ 1 :=
        (hSpec.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ_real hrk3).1
      have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real).2.2.1
      have hb_open : arrBary planes_t 2 τ ∈ wtOpenTet3 := by
        rw [hOpenTetIff]
        intro r
        have hnonneg : 0 ≤ c2aStdBary (arrBary planes_t 2 τ) r :=
          (hStdTetIff _).mp hb_tet r
        obtain ⟨i_r, hEvX, _, _⟩ := hFacetPlane t ht r
        have hne0 : c2aStdBary (arrBary planes_t 2 τ) r ≠ 0 := by
          intro hzero
          apply hτ_ne1 i_r
          rw [← hb_rel.2, hPtSignEq1Iff]
          have hSub0 := hEvX (arrBary planes_t 2 τ)
          rw [hzero, mul_zero] at hSub0
          exact sub_eq_zero.mp hSub0
        exact lt_of_le_of_ne hnonneg hne0.symm
      exact ⟨hτ_real, hrk3, hb_open, hb_cl_sub⟩

    have hDense0 : ∀ u ∈ stdTetSet3, ∀ r : ℝ, 0 < r →
        ∃ τ ∈ ch_t, ∃ z ∈ arrClosedFace planes_t 2 τ, dist u z < r := by
      intro u hu r hr
      let u_c : R3 := wtBary3
      have huc_bary : ∀ s : Fin 4, c2aStdBary u_c s = 1 / 4 := by
        intro s
        fin_cases s <;> simp [u_c, wtBary3, c2aStdBary, BraidClosure.mkR3] <;> norm_num
      have huc_tet : u_c ∈ stdTetSet3 := by
        rw [hStdTetIff]; intro s; rw [huc_bary s]; norm_num
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le12 : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_ler8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • u_c
      have hy₀_bary : ∀ s : Fin 4, θ / 4 ≤ c2aStdBary y₀ s := by
        intro s
        rw [hStdBaryAffine (1 - θ) θ u u_c s (by ring), huc_bary s]
        have hu_s : 0 ≤ c2aStdBary u s := (hStdTetIff u).mp hu s
        nlinarith
      have hy₀_dist : ‖y₀ - u‖ ≤ r / 2 := by
        have hsub : y₀ - u = θ • (u_c - u) := by dsimp [y₀]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hnorm_uc : ‖u_c‖ ≤ 2 := hStdTetNormLe2 u_c huc_tet
        have hnorm_u : ‖u‖ ≤ 2 := hStdTetNormLe2 u hu
        have htri : ‖u_c - u‖ ≤ 4 := by
          calc ‖u_c - u‖ ≤ ‖u_c‖ + ‖u‖ := norm_sub_le _ _
            _ ≤ 4 := by linarith
        nlinarith
      let ρ₀ : ℝ := min (θ / 16) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      obtain ⟨d, _, hd_norm, hd_avoid⟩ := hAvoidSubspace ⊤ planes_t y₀ ρ₀ hρ₀_pos
      let z : R3 := y₀ + d
      have hz_pos : ∀ s : Fin 4, 0 < c2aStdBary z s := by
        intro s
        rw [hStdBaryAdd]
        have hdb := (abs_le.mp (hδBaryBound d s)).1
        have hd_lt16 : ‖d‖ < θ / 16 := lt_of_lt_of_le hd_norm (min_le_left _ _)
        linarith [hy₀_bary s]
      have hz_tet : z ∈ stdTetSet3 :=
        (hStdTetIff z).mpr (fun s => le_of_lt (hz_pos s))
      have hz_dist : dist u z < r := by
        rw [dist_comm, dist_eq_norm]
        have hsub_z : z - u = (y₀ - u) + d := by dsimp [z]; abel
        rw [hsub_z]
        have hd_ltr4 : ‖d‖ < r / 4 := lt_of_lt_of_le hd_norm (min_le_right _ _)
        calc ‖(y₀ - u) + d‖ ≤ ‖y₀ - u‖ + ‖d‖ := norm_add_le _ _
          _ < r / 2 + r / 4 := by linarith
          _ < r := by linarith
      let τ : ArrSign planes_t.length := arrPtSign planes_t z
      obtain ⟨hτ_real, hz_rel⟩ := hSpec.2.2.2.1 z (hStdTetSubCube2 z hz_tet)
      have hDirTop : arrDirSubmod planes_t τ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro v i hi
        exfalso
        let q := planes_t[i.val]'i.isLt
        have hq_mem : q ∈ planes_t := List.getElem_mem i.isLt
        have hq_ne0 : q.1 ≠ 0 := hGrid.2.2.1 q hq_mem
        have hq_ex : ∃ w ∈ (⊤ : Submodule ℝ R3), inner ℝ q.1 w ≠ 0 := by
          refine ⟨q.1, Submodule.mem_top, ?_⟩
          rw [real_inner_self_eq_norm_sq]
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_ne0)
        have hz_ne_q : inner ℝ q.1 z ≠ q.2 := hd_avoid q hq_mem hq_ex
        exact hz_ne_q ((hPtSignEq1Iff planes_t z i).mp hi)
      have hrk3 : arrRank planes_t τ = 3 := by
        dsimp [arrRank]
        rw [hDirTop, finrank_top, hFinrankR3]
      have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ hτ_real).2.2.1
      have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 := by
        rw [hStdTetIff]
        intro s
        have hSignEq : arrPtSign planes_t z = arrPtSign planes_t (arrBary planes_t 2 τ) := by
          rw [hb_rel.2]
        exact le_of_lt ((hPtSignSameBary t ht z (arrBary planes_t 2 τ) hSignEq s).1 (hz_pos s))
      have hτ_ch : τ ∈ ch_t :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ_real, hrk3, hb_tet⟩
      exact ⟨τ, hτ_ch, z, hRelIntSubClosed planes_t hSpec τ hτ_real hz_rel, hz_dist⟩

    have hChNe : ch_t.Nonempty := by
      have hbc_tet : wtBary3 ∈ stdTetSet3 := by
        dsimp [stdTetSet3, wtBary3, BraidClosure.mkR3]; norm_num
      obtain ⟨τ, hτ, _⟩ := hDense0 wtBary3 hbc_tet 1 (by norm_num)
      exact ⟨τ, hτ⟩

    have hUnion0 : (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 := by
      refine hDenseUnionEq planes_t hSpec ch_t stdTetSet3
        (fun τ hτ => (hChProps τ hτ).1) ?_ hDense0
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hx_cl⟩
      exact (hChProps τ hτ).2.2.2 hx_cl

    have hInjEmb : Function.Injective (c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0) := by
      have hCombSpec := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        ch_t hChNe (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
      obtain ⟨hActIff, hInjVertOf, _, hPosVertOf, _⟩ := hCombSpec
      intro u₁ u₂ hEqEmb
      dsimp [c2aEmbFreeTet, c2aEmbOmega] at hEqEmb
      have hNatAddInj : ∀ {a b : Fin (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).card},
          Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card a =
            Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card b → a = b := by
        intro a b h
        exact Fin.ext (by simpa [Fin.natAdd] using congrArg Fin.val h)
      have hEqFin := hNatAddInj hEqEmb
      have hEqSub := (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.injective hEqFin
      have hEqGlob : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u₁)) =
          zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos u₂)) :=
        Subtype.ext_iff.mp hEqSub
      let σ₁ := arrVertOf planes_t 2 ch_t u₁
      let σ₂ := arrVertOf planes_t 2 ch_t u₂
      have hPos1 : (zhRefTetComb M_grid ℒ t).pos u₁ = arrBary planes_t 2 σ₁ :=
        (hPosVertOf u₁).2
      have hPos2 : (zhRefTetComb M_grid ℒ t).pos u₂ = arrBary planes_t 2 σ₂ :=
        (hPosVertOf u₂).2
      obtain ⟨hσ₁_real, τ₃_1, hτ₃_1, hLe₁⟩ := (hActIff σ₁).mp (hPosVertOf u₁).1
      obtain ⟨hσ₂_real, τ₃_2, hτ₃_2, hLe₂⟩ := (hActIff σ₂).mp (hPosVertOf u₂).1
      have hb₁_tet : arrBary planes_t 2 σ₁ ∈ stdTetSet3 := by
        apply (hChProps τ₃_1 hτ₃_1).2.2.2
        exact ((hSpec.2.2.2.2.2.1 σ₁ hσ₁_real τ₃_1 (hChProps τ₃_1 hτ₃_1).1).mpr hLe₁)
          (hRelIntSubClosed planes_t hSpec σ₁ hσ₁_real
            (hSpec.2.2.2.2.2.2.2.2.2.1 σ₁ hσ₁_real).2.2.1)
      have hb₂_tet : arrBary planes_t 2 σ₂ ∈ stdTetSet3 := by
        apply (hChProps τ₃_2 hτ₃_2).2.2.2
        exact ((hSpec.2.2.2.2.2.1 σ₂ hσ₂_real τ₃_2 (hChProps τ₃_2 hτ₃_2).1).mpr hLe₂)
          (hRelIntSubClosed planes_t hSpec σ₂ hσ₂_real
            (hSpec.2.2.2.2.2.2.2.2.2.1 σ₂ hσ₂_real).2.2.1)
      rw [hPos1, hPos2] at hEqGlob
      have hRel1 : arrPtSign planes_t (arrBary planes_t 2 σ₁) = σ₁ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 σ₁ hσ₁_real).2.2.1.2
      have hRel2 : arrPtSign planes_t (arrBary planes_t 2 σ₂) = σ₂ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 σ₂ hσ₂_real).2.2.1.2
      have hLe12 : arrSignLe σ₁ σ₂ := by
        rw [← hRel1, ← hRel2]
        apply (hC6 t ht _ hb₁_tet _ hb₂_tet).mpr
        rw [hEqGlob]
        exact fun _ => Or.inl rfl
      have hLe21 : arrSignLe σ₂ σ₁ := by
        rw [← hRel2, ← hRel1]
        apply (hC6 t ht _ hb₂_tet _ hb₁_tet).mpr
        rw [hEqGlob]
        exact fun _ => Or.inl rfl
      exact hInjVertOf (hSpec.2.2.1 σ₁ σ₂ hLe12 hLe21)

    exact ⟨hChNe, hChProps, hUnion0, hInjEmb⟩

  
  have hThirdFin4 : ∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by decide

  have hC13 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets) (r₀ : Fin 4),
      c2aSSlots K₁ v_r2_1 v_r3_1 t = [r₀] →
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let F₂ := {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0}
      (c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t).Nonempty ∧
      (⋃ τ₂ ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t, arrClosedFace planes_t 2 τ₂) = F₂ ∧
      (∀ τ₂ ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
        ∀ s : Fin 4, s ≠ r₀ → 0 < c2aStdBary (arrBary planes_t 2 τ₂) s) ∧
      (∀ fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        u₀ ∈ F₂ ∧ u₁ ∈ F₂ ∧ u₂ ∈ F₂ ∧
        det3Vec (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) (u₂ - c2aStdCorner r₀) ≠ 0) := by
    intro t ht r₀ h1
    dsimp only
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let F₂ : Set R3 := {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0}
    let ch2 := c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t
    have hGrid := hC5 t ht (hCard4 t ht)
    have hSpec := hArr planes_t 2 (2 * M_grid) hGrid
    have hFreeIff2 : ∀ u : R3, c2aInFreeFace K₁ v_r2_1 v_r3_1 t u ↔ u ∈ F₂ := by
      intro u
      dsimp [c2aInFreeFace, F₂]
      rw [h1]
      simp
    obtain ⟨i_r0, hEvX_r0, hEvV_r0, hp_r0_ne⟩ := hFacetPlane t ht r₀
    let p_r0 := planes_t[i_r0.val]'i_r0.isLt
    let W₂ : Submodule ℝ R3 := (ℝ ∙ p_r0.1)ᗮ
    have hMemW₂ : ∀ v : R3, v ∈ W₂ ↔ δBary v r₀ = 0 := by
      intro v
      dsimp only [W₂, p_r0, planes_t]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hEvV_r0 v]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hM_ne, fun h => by rw [h, mul_zero]⟩
    have hFinrankW₂ : Module.finrank ℝ ↥W₂ = 2 := by
      dsimp only [W₂]
      have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p_r0.1)
      have hspan : Module.finrank ℝ ↥(ℝ ∙ p_r0.1) = 1 := finrank_span_singleton hp_r0_ne
      rw [hspan, hFinrankR3] at horth
      omega

    have hCh2ClosedSub : ∀ τ₂ ∈ ch2,
        τ₂ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ₂ = 2 ∧
        arrClosedFace planes_t 2 τ₂ ⊆ F₂ := by
      intro τ₂ hτ₂
      rcases Finset.mem_filter.mp hτ₂ with ⟨hτ₂_real, hrk2, hfree⟩
      obtain ⟨hb_tet, hb_r0⟩ := (hFreeIff2 _).mp hfree
      have hsub_tet := (hC7 t ht τ₂ hτ₂_real).1.mp hb_tet
      have hsub_r0 := ((hC7 t ht τ₂ hτ₂_real).2 r₀).mp hb_r0
      exact ⟨hτ₂_real, hrk2, fun x hx => ⟨hsub_tet hx, hsub_r0 x hx⟩⟩

    have hPos2 : ∀ τ₂ ∈ ch2, ∀ s : Fin 4, s ≠ r₀ →
        0 < c2aStdBary (arrBary planes_t 2 τ₂) s := by
      intro τ₂ hτ₂ s hs_ne
      obtain ⟨hτ₂_real, hrk2, hcl_sub⟩ := hCh2ClosedSub τ₂ hτ₂
      let b := arrBary planes_t 2 τ₂
      have hb_rel : b ∈ arrRelInt planes_t 2 τ₂ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_real).2.2.1
      have hb_F2 : b ∈ F₂ := hcl_sub (hRelIntSubClosed planes_t hSpec τ₂ hτ₂_real hb_rel)
      have hb_s_nn : 0 ≤ c2aStdBary b s := (hStdTetIff b).mp hb_F2.1 s
      by_contra hnot_pos
      have hb_s_zero : c2aStdBary b s = 0 := le_antisymm (not_lt.mp hnot_pos) hb_s_nn
      have hτ₂_ir0 : τ₂ i_r0 = 1 := by
        rw [← hb_rel.2, hPtSignEq1Iff]
        have hSub0 := hEvX_r0 b
        rw [hb_F2.2, mul_zero] at hSub0
        exact sub_eq_zero.mp hSub0
      obtain ⟨i_s, hEvX_s, hEvV_s, _⟩ := hFacetPlane t ht s
      have hτ₂_is : τ₂ i_s = 1 := by
        rw [← hb_rel.2, hPtSignEq1Iff]
        have hSub0 := hEvX_s b
        rw [hb_s_zero, mul_zero] at hSub0
        exact sub_eq_zero.mp hSub0
      have hDirLeW₂ : arrDirSubmod planes_t τ₂ ≤ W₂ := by
        intro v hv
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hv i_r0 hτ₂_ir0
      obtain ⟨s', hs'_ne_r0, hs'_ne_s⟩ := hThirdFin4 r₀ s hs_ne.symm
      let w_star : R3 := c2aStdCorner s - c2aStdCorner s'
      have hw_in_W₂ : w_star ∈ W₂ := by
        rw [hMemW₂, ← hStdBarySub, hCornerBary s r₀, hCornerBary s' r₀,
            if_neg hs_ne.symm, if_neg hs'_ne_r0.symm, sub_self]
      have hw_not_dir : w_star ∉ arrDirSubmod planes_t τ₂ := by
        intro hw_dir
        have h0 := hw_dir i_s hτ₂_is
        rw [hEvV_s w_star, ← hStdBarySub, hCornerBary s s, hCornerBary s' s,
            if_pos rfl, if_neg hs'_ne_s.symm] at h0
        linarith [hM_pos]
      have hStrictSub : arrDirSubmod planes_t τ₂ < W₂ :=
        lt_of_le_of_ne hDirLeW₂ (fun hEq => hw_not_dir (hEq ▸ hw_in_W₂))
      have hLtRk : arrRank planes_t τ₂ < 2 := by
        dsimp [arrRank]
        rw [← hFinrankW₂]
        exact Submodule.finrank_lt_finrank_of_lt hStrictSub
      omega

    have hDense2 : ∀ u ∈ F₂, ∀ r : ℝ, 0 < r →
        ∃ τ₂ ∈ ch2, ∃ z ∈ arrClosedFace planes_t 2 τ₂, dist u z < r := by
      intro u ⟨hu_tet, hu_r0⟩ r hr
      let c_F2 : R3 := ∑ s : Fin 4, (if s = r₀ then (0 : ℝ) else 1 / 3) • c2aStdCorner s
      have hcF2_bary : ∀ s : Fin 4,
          c2aStdBary c_F2 s = if s = r₀ then 0 else 1 / 3 := by
        intro s
        fin_cases r₀ <;> fin_cases s <;>
          simp [c_F2, Fin.sum_univ_four, c2aStdCorner, c2aStdBary, BraidClosure.mkR3] <;> norm_num
      have hcF2_tet : c_F2 ∈ stdTetSet3 := by
        rw [hStdTetIff]; intro s; rw [hcF2_bary s]; split_ifs <;> norm_num
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le12 : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_ler8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • c_F2
      have hy₀_r0 : c2aStdBary y₀ r₀ = 0 := by
        rw [hStdBaryAffine (1 - θ) θ u c_F2 r₀ (by ring), hu_r0, hcF2_bary r₀, if_pos rfl]
        ring
      have hy₀_other : ∀ s : Fin 4, s ≠ r₀ → θ / 3 ≤ c2aStdBary y₀ s := by
        intro s hs_ne
        rw [hStdBaryAffine (1 - θ) θ u c_F2 s (by ring), hcF2_bary s, if_neg hs_ne]
        have hu_s : 0 ≤ c2aStdBary u s := (hStdTetIff u).mp hu_tet s
        nlinarith
      have hy₀_dist : ‖y₀ - u‖ ≤ r / 2 := by
        have hsub : y₀ - u = θ • (c_F2 - u) := by dsimp [y₀]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have htri : ‖c_F2 - u‖ ≤ 4 := by
          calc ‖c_F2 - u‖ ≤ ‖c_F2‖ + ‖u‖ := norm_sub_le _ _
            _ ≤ 2 + 2 := add_le_add (hStdTetNormLe2 c_F2 hcF2_tet) (hStdTetNormLe2 u hu_tet)
            _ = 4 := by norm_num
        nlinarith
      let ρ₀ : ℝ := min (θ / 12) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      obtain ⟨d, hd_W₂, hd_norm, hd_avoid⟩ := hAvoidSubspace W₂ planes_t y₀ ρ₀ hρ₀_pos
      let z : R3 := y₀ + d
      have hz_r0 : c2aStdBary z r₀ = 0 := by
        rw [hStdBaryAdd, hy₀_r0, (hMemW₂ d).mp hd_W₂, add_zero]
      have hz_other : ∀ s : Fin 4, s ≠ r₀ → 0 < c2aStdBary z s := by
        intro s hs_ne
        rw [hStdBaryAdd]
        have hdb := (abs_le.mp (hδBaryBound d s)).1
        have hd_lt12 : ‖d‖ < θ / 12 := lt_of_lt_of_le hd_norm (min_le_left _ _)
        linarith [hy₀_other s hs_ne]
      have hz_tet : z ∈ stdTetSet3 := by
        rw [hStdTetIff]; intro s
        by_cases hs : s = r₀
        · rw [hs, hz_r0]
        · exact le_of_lt (hz_other s hs)
      have hz_dist : dist u z < r := by
        rw [dist_comm, dist_eq_norm]
        have hsub_z : z - u = (y₀ - u) + d := by dsimp [z]; abel
        rw [hsub_z]
        have hd_ltr4 : ‖d‖ < r / 4 := lt_of_lt_of_le hd_norm (min_le_right _ _)
        calc ‖(y₀ - u) + d‖ ≤ ‖y₀ - u‖ + ‖d‖ := norm_add_le _ _
          _ < r / 2 + r / 4 := by linarith
          _ < r := by linarith
      let τ₂ := arrPtSign planes_t z
      obtain ⟨hτ₂_real, hz_rel⟩ := hSpec.2.2.2.1 z (hStdTetSubCube2 z hz_tet)
      have hτ₂_ir0 : τ₂ i_r0 = 1 := by
        dsimp [τ₂]
        rw [hPtSignEq1Iff]
        have hSub0 := hEvX_r0 z
        rw [hz_r0, mul_zero] at hSub0
        exact sub_eq_zero.mp hSub0
      have hDirEqW₂ : arrDirSubmod planes_t τ₂ = W₂ := by
        apply le_antisymm
        · intro v hv
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact hv i_r0 hτ₂_ir0
        · intro v hv i hi
          by_contra hne0
          let q := planes_t[i.val]'i.isLt
          have hq_mem : q ∈ planes_t := List.getElem_mem i.isLt
          have hz_ne_q : inner ℝ q.1 z ≠ q.2 := hd_avoid q hq_mem ⟨v, hv, hne0⟩
          exact hz_ne_q ((hPtSignEq1Iff planes_t z i).mp hi)
      have hrk2 : arrRank planes_t τ₂ = 2 := by
        dsimp [arrRank]; rw [hDirEqW₂, hFinrankW₂]
      have hb_rel : arrBary planes_t 2 τ₂ ∈ arrRelInt planes_t 2 τ₂ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_real).2.2.1
      have hSignEqB : arrPtSign planes_t z = arrPtSign planes_t (arrBary planes_t 2 τ₂) := by
        rw [hb_rel.2]
      have hb_F2 : arrBary planes_t 2 τ₂ ∈ F₂ := by
        refine ⟨(hStdTetIff _).mpr fun s => ?_,
          (hPtSignSameBary t ht z _ hSignEqB r₀).2 hz_r0⟩
        by_cases hs : s = r₀
        · rw [hs, (hPtSignSameBary t ht z _ hSignEqB r₀).2 hz_r0]
        · exact le_of_lt ((hPtSignSameBary t ht z _ hSignEqB s).1 (hz_other s hs))
      have hτ₂_ch2 : τ₂ ∈ ch2 :=
        Finset.mem_filter.mpr ⟨hτ₂_real, hrk2, (hFreeIff2 _).mpr hb_F2⟩
      exact ⟨τ₂, hτ₂_ch2, z, hRelIntSubClosed planes_t hSpec τ₂ hτ₂_real hz_rel, hz_dist⟩

    have hCh2Ne : ch2.Nonempty := by
      let c_F2 : R3 := ∑ s : Fin 4, (if s = r₀ then (0 : ℝ) else 1 / 3) • c2aStdCorner s
      have hcF2_bary : ∀ s : Fin 4, c2aStdBary c_F2 s = if s = r₀ then 0 else 1 / 3 := by
        intro s
        fin_cases r₀ <;> fin_cases s <;>
          simp [c_F2, Fin.sum_univ_four, c2aStdCorner, c2aStdBary, BraidClosure.mkR3] <;> norm_num
      have hcF2_in : c_F2 ∈ F₂ := by
        refine ⟨(hStdTetIff _).mpr fun s => ?_, by rw [hcF2_bary r₀, if_pos rfl]⟩
        rw [hcF2_bary s]; split_ifs <;> norm_num
      obtain ⟨τ₂, hτ₂, _⟩ := hDense2 c_F2 hcF2_in 1 (by norm_num)
      exact ⟨τ₂, hτ₂⟩

    have hUnion2 : (⋃ τ₂ ∈ ch2, arrClosedFace planes_t 2 τ₂) = F₂ := by
      refine hDenseUnionEq planes_t hSpec ch2 F₂
        (fun τ₂ hτ₂ => (hCh2ClosedSub τ₂ hτ₂).1) ?_ hDense2
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨τ₂, hτ₂, hx_cl⟩
      exact (hCh2ClosedSub τ₂ hτ₂).2.2 hx_cl

    have hFlags3Props : ∀ fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        u₀ ∈ F₂ ∧ u₁ ∈ F₂ ∧ u₂ ∈ F₂ ∧
        det3Vec (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) (u₂ - c2aStdCorner r₀) ≠ 0 := by
      intro fl hfl
      dsimp only
      rcases (Finset.mem_filter.mp hfl).2 with
        ⟨hfl0_real, hfl1_real, hfl2_ch2, hrk0, hrk1, hLe01, hLe12⟩
      obtain ⟨hfl2_real, hrk2, hcl2_sub⟩ := hCh2ClosedSub fl.2.2 hfl2_ch2
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2.1
      let u₂ := arrBary planes_t 2 fl.2.2
      have hu₀_rel : u₀ ∈ arrRelInt planes_t 2 fl.1 :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 fl.1 hfl0_real).2.2.1
      have hu₁_rel : u₁ ∈ arrRelInt planes_t 2 fl.2.1 :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 fl.2.1 hfl1_real).2.2.1
      have hu₂_rel : u₂ ∈ arrRelInt planes_t 2 fl.2.2 :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 fl.2.2 hfl2_real).2.2.1
      have hu₀_cl1 : u₀ ∈ arrClosedFace planes_t 2 fl.2.1 :=
        ((hSpec.2.2.2.2.2.1 fl.1 hfl0_real fl.2.1 hfl1_real).mpr hLe01)
          (hRelIntSubClosed planes_t hSpec fl.1 hfl0_real hu₀_rel)
      have hu₁_cl1 : u₁ ∈ arrClosedFace planes_t 2 fl.2.1 :=
        hRelIntSubClosed planes_t hSpec fl.2.1 hfl1_real hu₁_rel
      have hu₀_cl2 : u₀ ∈ arrClosedFace planes_t 2 fl.2.2 :=
        ((hSpec.2.2.2.2.2.1 fl.2.1 hfl1_real fl.2.2 hfl2_real).mpr hLe12) hu₀_cl1
      have hu₁_cl2 : u₁ ∈ arrClosedFace planes_t 2 fl.2.2 :=
        ((hSpec.2.2.2.2.2.1 fl.2.1 hfl1_real fl.2.2 hfl2_real).mpr hLe12) hu₁_cl1
      have hu₂_cl2 : u₂ ∈ arrClosedFace planes_t 2 fl.2.2 :=
        hRelIntSubClosed planes_t hSpec fl.2.2 hfl2_real hu₂_rel
      have hu₀_F2 : u₀ ∈ F₂ := hcl2_sub hu₀_cl2
      have hu₁_F2 : u₁ ∈ F₂ := hcl2_sub hu₁_cl2
      have hu₂_F2 : u₂ ∈ F₂ := hcl2_sub hu₂_cl2
      refine ⟨hu₀_F2, hu₁_F2, hu₂_F2, ?_⟩
      have hu10_ne : u₁ - u₀ ≠ 0 := by
        intro hsub0
        have hu_eq : u₁ = u₀ := sub_eq_zero.mp hsub0
        have hτ_eq : fl.2.1 = fl.1 := by rw [← hu₁_rel.2, hu_eq, hu₀_rel.2]
        rw [hτ_eq, hrk0] at hrk1
        omega
      have hex_i : ∃ i_star : Fin planes_t.length, fl.2.1 i_star = 1 ∧ fl.2.2 i_star ≠ 1 := by
        by_contra hall
        push_neg at hall
        have hτ_eq : fl.2.1 = fl.2.2 := by
          funext i
          rcases hLe12 i with hEq | h1_i
          · exact hEq
          · rw [h1_i, hall i h1_i]
        rw [hτ_eq, hrk2] at hrk1
        omega
      rcases hex_i with ⟨i_star, hi1_eq1, hi2_ne1⟩
      let q_star := planes_t[i_star.val]'i_star.isLt
      have hq_u0 : inner ℝ q_star.1 u₀ = q_star.2 := by
        have hle := (hu₀_cl1.2 i_star).1 (by rw [hi1_eq1]; decide)
        have hge := (hu₀_cl1.2 i_star).2 (by rw [hi1_eq1]; decide)
        linarith
      have hq_u1 : inner ℝ q_star.1 u₁ = q_star.2 := by
        have hle := (hu₁_cl1.2 i_star).1 (by rw [hi1_eq1]; decide)
        have hge := (hu₁_cl1.2 i_star).2 (by rw [hi1_eq1]; decide)
        linarith
      have hq_Y : inner ℝ q_star.1 (u₁ - u₀) = 0 := by
        rw [inner_sub_right, hq_u1, hq_u0, sub_self]
      have hq_Z_ne : inner ℝ q_star.1 (u₂ - u₀) ≠ 0 := by
        rw [inner_sub_right, hq_u0, sub_ne_zero]
        intro hEq2
        apply hi2_ne1
        rw [← hu₂_rel.2, hPtSignEq1Iff]
        exact hEq2
      let X := u₀ - c2aStdCorner r₀
      let Y := u₁ - u₀
      let Z := u₂ - u₀
      have hShiftEq : det3Vec (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀)
          (u₂ - c2aStdCorner r₀) = det3Vec X Y Z := by
        have hXY : u₁ - c2aStdCorner r₀ = X + Y := by dsimp [X, Y]; abel
        have hXZ : u₂ - c2aStdCorner r₀ = X + Z := by dsimp [X, Z]; abel
        rw [hXY, hXZ, hDetShift1]
      rw [hShiftEq]
      have hAX : inner ℝ p_r0.1 X = -(M_grid : ℝ) := by
        rw [hEvV_r0 X, ← hStdBarySub, hu₀_F2.2, hCornerBary r₀ r₀, if_pos rfl]
        ring
      have hAY : inner ℝ p_r0.1 Y = 0 := by
        rw [hEvV_r0 Y, ← hStdBarySub, hu₁_F2.2, hu₀_F2.2, sub_self, mul_zero]
      have hAZ : inner ℝ p_r0.1 Z = 0 := by
        rw [hEvV_r0 Z, ← hStdBarySub, hu₂_F2.2, hu₀_F2.2, sub_self, mul_zero]
      have hBY : inner ℝ Y Y ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu10_ne)
      have hProd := hGramDet p_r0.1 Y q_star.1 X Y Z
      rw [hAX, hAY, hAZ, hq_Y] at hProd
      have hRHS : -(M_grid : ℝ) * (inner ℝ Y Y * inner ℝ q_star.1 Z - inner ℝ Y Z * 0) -
          0 * (inner ℝ Y X * inner ℝ q_star.1 Z - inner ℝ Y Z * inner ℝ q_star.1 X) +
          0 * (inner ℝ Y X * 0 - inner ℝ Y Y * inner ℝ q_star.1 X) =
          (-(M_grid : ℝ)) * (inner ℝ Y Y * inner ℝ q_star.1 Z) := by ring
      rw [hRHS] at hProd
      have hRHS_ne : (-(M_grid : ℝ)) * (inner ℝ Y Y * inner ℝ q_star.1 Z) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hM_ne) (mul_ne_zero hBY hq_Z_ne)
      intro hDet0
      rw [hDet0, mul_zero] at hProd
      exact hRHS_ne hProd.symm

    exact ⟨hCh2Ne, hUnion2, hPos2, hFlags3Props⟩

  
  have hCompPairFin4 : ∀ a b : Fin 4, a ≠ b →
      ∃ s₀ s₁ : Fin 4, s₀ ≠ s₁ ∧ ∀ m : Fin 4, (m ≠ a ∧ m ≠ b) ↔ (m = s₀ ∨ m = s₁) := by decide

  have hC14 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (_ht : t ∈ K₁.tets)
      (r₀ r₁ : Fin 4),
      c2aSSlots K₁ v_r2_1 v_r3_1 t = [r₀, r₁] →
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let E₁ := {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0 ∧ c2aStdBary u r₁ = 0}
      (c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t).Nonempty ∧
      (⋃ τ₁ ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t, arrClosedFace planes_t 2 τ₁) = E₁ ∧
      (∀ τ₁ ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
        ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → 0 < c2aStdBary (arrBary planes_t 2 τ₁) s) ∧
      (∀ fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        u₀ ∈ E₁ ∧ u₁ ∈ E₁ ∧
        det3Vec (c2aStdCorner r₁ - c2aStdCorner r₀)
                (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) ≠ 0) := by
    intro t ht r₀ r₁ h2
    dsimp only
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let E₁ : Set R3 := {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0 ∧ c2aStdBary u r₁ = 0}
    let ch1 := c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t
    have hGrid := hC5 t ht (hCard4 t ht)
    have hSpec := hArr planes_t 2 (2 * M_grid) hGrid
    have hNodupSlots : (c2aSSlots K₁ v_r2_1 v_r3_1 t).Nodup :=
      (List.nodup_finRange 4).filter _
    rw [h2] at hNodupSlots
    have hr01_ne : r₀ ≠ r₁ := by
      have := (List.nodup_cons.mp hNodupSlots).1
      simpa using this
    obtain ⟨s₀, s₁, hs01_ne, hFreeChar⟩ := hCompPairFin4 r₀ r₁ hr01_ne
    have hs0_ne : s₀ ≠ r₀ ∧ s₀ ≠ r₁ := (hFreeChar s₀).mpr (Or.inl rfl)
    have hs1_ne : s₁ ≠ r₀ ∧ s₁ ≠ r₁ := (hFreeChar s₁).mpr (Or.inr rfl)
    have hFreeIff1 : ∀ u : R3, c2aInFreeFace K₁ v_r2_1 v_r3_1 t u ↔ u ∈ E₁ := by
      intro u
      dsimp [c2aInFreeFace, E₁]
      rw [h2]
      simp [and_assoc]

    obtain ⟨i_r0, hEvX_r0, hEvV_r0, _⟩ := hFacetPlane t ht r₀
    obtain ⟨i_r1, hEvX_r1, hEvV_r1, _⟩ := hFacetPlane t ht r₁
    let p_r0 := planes_t[i_r0.val]'i_r0.isLt
    let p_r1 := planes_t[i_r1.val]'i_r1.isLt

    let e₁₀ : R3 := c2aStdCorner s₁ - c2aStdCorner s₀
    have he10_bary : δBary e₁₀ r₀ = 0 ∧ δBary e₁₀ r₁ = 0 ∧
        δBary e₁₀ s₀ = -1 ∧ δBary e₁₀ s₁ = 1 := by
      dsimp only [e₁₀]
      rw [← hStdBarySub, ← hStdBarySub, ← hStdBarySub, ← hStdBarySub]
      simp [hCornerBary, hs1_ne.1.symm, hs0_ne.1.symm,
            hs1_ne.2.symm, hs0_ne.2.symm, hs01_ne, hs01_ne.symm]
    have he10_ne : e₁₀ ≠ 0 := by
      intro h0
      have h1 := he10_bary.2.2.2
      rw [h0, hδBaryZero s₁] at h1
      norm_num at h1
    let W₁ : Submodule ℝ R3 := ℝ ∙ e₁₀
    have hFinrankW₁ : Module.finrank ℝ ↥W₁ = 1 := finrank_span_singleton he10_ne

    have hFourSumZero : ∀ v : R3,
        δBary v r₀ + δBary v r₁ + δBary v s₀ + δBary v s₁ = 0 := by
      intro v
      have hUniv : ({r₀, r₁, s₀, s₁} : Finset (Fin 4)) = Finset.univ := by
        ext m
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        by_cases hm0 : m = r₀
        · exact Or.inl hm0
        · by_cases hm1 : m = r₁
          · exact Or.inr (Or.inl hm1)
          · exact Or.inr (Or.inr ((hFreeChar m).mp ⟨hm0, hm1⟩))
      have hSum := hδBarySum v
      rw [← hUniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_singleton] at hSum
      · linarith
      · simp [hs01_ne]
      · simp [hr01_ne.symm, hs0_ne.2.symm, hs1_ne.2.symm]
      · simp [hr01_ne, hs0_ne.1.symm, hs1_ne.1.symm]

    have hMemW₁ : ∀ v : R3, v ∈ W₁ ↔ (δBary v r₀ = 0 ∧ δBary v r₁ = 0) := by
      intro v
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        simp [hδBarySmul, he10_bary.1, he10_bary.2.1]
      · rintro ⟨hv0, hv1⟩
        let c : ℝ := δBary v s₁
        refine ⟨c, ?_⟩
        let w : R3 := v - c • e₁₀
        have hw_r0 : δBary w r₀ = 0 := by
          rw [hδBarySub, hδBarySmul, hv0, he10_bary.1]; ring
        have hw_r1 : δBary w r₁ = 0 := by
          rw [hδBarySub, hδBarySmul, hv1, he10_bary.2.1]; ring
        have hw_s1 : δBary w s₁ = 0 := by
          dsimp [w, c]; rw [hδBarySub, hδBarySmul, he10_bary.2.2.2]; ring
        have hw_s0 : δBary w s₀ = 0 := by
          have := hFourSumZero w
          linarith
        have hw_all : ∀ m : Fin 4, δBary w m = 0 := by
          intro m
          by_cases hm0 : m = r₀
          · rwa [hm0]
          · by_cases hm1 : m = r₁
            · rwa [hm1]
            · rcases (hFreeChar m).mp ⟨hm0, hm1⟩ with rfl | rfl
              · exact hw_s0
              · exact hw_s1
        have hw_zero : w = 0 := by
          have h1 := hw_all 1
          have h2 := hw_all 2
          have h3 := hw_all 3
          simp [δBary] at h1 h2 h3
          ext q; fin_cases q <;> [exact h1; exact h2; exact h3]
        exact (sub_eq_zero.mp hw_zero).symm

    have hCh1ClosedSub : ∀ τ₁ ∈ ch1,
        τ₁ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ₁ = 1 ∧
        arrClosedFace planes_t 2 τ₁ ⊆ E₁ := by
      intro τ₁ hτ₁
      rcases Finset.mem_filter.mp hτ₁ with ⟨hτ₁_real, hrk1, hfree⟩
      obtain ⟨hb_tet, hb_r0, hb_r1⟩ := (hFreeIff1 _).mp hfree
      have hsub_tet := (hC7 t ht τ₁ hτ₁_real).1.mp hb_tet
      have hsub_r0 := ((hC7 t ht τ₁ hτ₁_real).2 r₀).mp hb_r0
      have hsub_r1 := ((hC7 t ht τ₁ hτ₁_real).2 r₁).mp hb_r1
      exact ⟨hτ₁_real, hrk1, fun x hx => ⟨hsub_tet hx, hsub_r0 x hx, hsub_r1 x hx⟩⟩

    have hPos1 : ∀ τ₁ ∈ ch1, ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ →
        0 < c2aStdBary (arrBary planes_t 2 τ₁) s := by
      intro τ₁ hτ₁ s hs_r0 hs_r1
      obtain ⟨hτ₁_real, hrk1, hcl_sub⟩ := hCh1ClosedSub τ₁ hτ₁
      let b := arrBary planes_t 2 τ₁
      have hb_rel : b ∈ arrRelInt planes_t 2 τ₁ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_real).2.2.1
      have hb_E1 : b ∈ E₁ := hcl_sub (hRelIntSubClosed planes_t hSpec τ₁ hτ₁_real hb_rel)
      have hb_s_nn : 0 ≤ c2aStdBary b s := (hStdTetIff b).mp hb_E1.1 s
      by_contra hnot_pos
      have hb_s_zero : c2aStdBary b s = 0 := le_antisymm (not_lt.mp hnot_pos) hb_s_nn
      have hSign1OfZero : ∀ (m : Fin 4), c2aStdBary b m = 0 →
          ∀ v ∈ arrDirSubmod planes_t τ₁, δBary v m = 0 := by
        intro m hm0 v hv
        obtain ⟨i_m, hEvX_m, hEvV_m, _⟩ := hFacetPlane t ht m
        have hτ₁_im : τ₁ i_m = 1 := by
          rw [← hb_rel.2, hPtSignEq1Iff]
          have hSub0 := hEvX_m b
          rw [hm0, mul_zero] at hSub0
          exact sub_eq_zero.mp hSub0
        have h0 := hv i_m hτ₁_im
        rw [hEvV_m v] at h0
        exact (mul_eq_zero.mp h0).resolve_left hM_ne
      have hDirBot : arrDirSubmod planes_t τ₁ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hv_W1 : v ∈ W₁ :=
          (hMemW₁ v).mpr ⟨hSign1OfZero r₀ hb_E1.2.1 v hv, hSign1OfZero r₁ hb_E1.2.2 v hv⟩
        rcases Submodule.mem_span_singleton.mp hv_W1 with ⟨c, rfl⟩
        have hcs : δBary (c • e₁₀) s = 0 := hSign1OfZero s hb_s_zero (c • e₁₀) hv
        rw [hδBarySmul] at hcs
        have hc0 : c = 0 := by
          rcases (hFreeChar s).mp ⟨hs_r0, hs_r1⟩ with rfl | rfl
          · rw [he10_bary.2.2.1] at hcs; linarith
          · rw [he10_bary.2.2.2] at hcs; linarith
        rw [hc0, zero_smul]
      have hrk0 : arrRank planes_t τ₁ = 0 := by
        dsimp [arrRank]; rw [hDirBot]; exact finrank_bot ℝ R3
      omega

    have hDense1 : ∀ u ∈ E₁, ∀ r : ℝ, 0 < r →
        ∃ τ₁ ∈ ch1, ∃ z ∈ arrClosedFace planes_t 2 τ₁, dist u z < r := by
      intro u ⟨hu_tet, hu_r0, hu_r1⟩ r hr
      let c_E1 : R3 := (1 / 2 : ℝ) • c2aStdCorner s₀ + (1 / 2 : ℝ) • c2aStdCorner s₁
      have hcE1_bary : ∀ m : Fin 4,
          c2aStdBary c_E1 m =
            (1 / 2) * c2aStdBary (c2aStdCorner s₀) m +
            (1 / 2) * c2aStdBary (c2aStdCorner s₁) m :=
        fun m => hStdBaryAffine (1 / 2) (1 / 2) _ _ m (by norm_num)
      have hcE1_r0 : c2aStdBary c_E1 r₀ = 0 := by
        rw [hcE1_bary r₀, hCornerBary, hCornerBary,
            if_neg hs0_ne.1.symm, if_neg hs1_ne.1.symm]; ring
      have hcE1_r1 : c2aStdBary c_E1 r₁ = 0 := by
        rw [hcE1_bary r₁, hCornerBary, hCornerBary,
            if_neg hs0_ne.2.symm, if_neg hs1_ne.2.symm]; ring
      have hcE1_s0 : c2aStdBary c_E1 s₀ = 1 / 2 := by
        rw [hcE1_bary s₀, hCornerBary, hCornerBary, if_pos rfl, if_neg hs01_ne]; ring
      have hcE1_s1 : c2aStdBary c_E1 s₁ = 1 / 2 := by
        rw [hcE1_bary s₁, hCornerBary, hCornerBary, if_neg hs01_ne.symm, if_pos rfl]; ring
      have hcE1_tet : c_E1 ∈ stdTetSet3 := by
        rw [hStdTetIff]; intro m
        by_cases hm0 : m = r₀
        · rw [hm0, hcE1_r0]
        · by_cases hm1 : m = r₁
          · rw [hm1, hcE1_r1]
          · rcases (hFreeChar m).mp ⟨hm0, hm1⟩ with rfl | rfl
            · rw [hcE1_s0]; norm_num
            · rw [hcE1_s1]; norm_num
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_ler8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • c_E1
      have hy₀_r0 : c2aStdBary y₀ r₀ = 0 := by
        rw [hStdBaryAffine (1 - θ) θ u c_E1 r₀ (by ring), hu_r0, hcE1_r0]; ring
      have hy₀_r1 : c2aStdBary y₀ r₁ = 0 := by
        rw [hStdBaryAffine (1 - θ) θ u c_E1 r₁ (by ring), hu_r1, hcE1_r1]; ring
      have hy₀_free : ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → θ / 2 ≤ c2aStdBary y₀ s := by
        intro s hs0 hs1
        have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        have hu_s : 0 ≤ c2aStdBary u s := (hStdTetIff u).mp hu_tet s
        rw [hStdBaryAffine (1 - θ) θ u c_E1 s (by ring)]
        rcases (hFreeChar s).mp ⟨hs0, hs1⟩ with rfl | rfl
        · rw [hcE1_s0]; nlinarith
        · rw [hcE1_s1]; nlinarith
      have hy₀_dist : ‖y₀ - u‖ ≤ r / 2 := by
        have hsub : y₀ - u = θ • (c_E1 - u) := by dsimp [y₀]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have htri : ‖c_E1 - u‖ ≤ 4 := by
          calc ‖c_E1 - u‖ ≤ ‖c_E1‖ + ‖u‖ := norm_sub_le _ _
            _ ≤ 2 + 2 := add_le_add (hStdTetNormLe2 c_E1 hcE1_tet) (hStdTetNormLe2 u hu_tet)
            _ = 4 := by norm_num
        nlinarith
      let ρ₀ : ℝ := min (θ / 8) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      obtain ⟨d, hd_W₁, hd_norm, hd_avoid⟩ := hAvoidSubspace W₁ planes_t y₀ ρ₀ hρ₀_pos
      obtain ⟨hd_r0, hd_r1⟩ := (hMemW₁ d).mp hd_W₁
      let z : R3 := y₀ + d
      have hz_r0 : c2aStdBary z r₀ = 0 := by rw [hStdBaryAdd, hy₀_r0, hd_r0, add_zero]
      have hz_r1 : c2aStdBary z r₁ = 0 := by rw [hStdBaryAdd, hy₀_r1, hd_r1, add_zero]
      have hz_free : ∀ s : Fin 4, s ≠ r₀ → s ≠ r₁ → 0 < c2aStdBary z s := by
        intro s hs0 hs1
        rw [hStdBaryAdd]
        have hdb := (abs_le.mp (hδBaryBound d s)).1
        have hd_lt8 : ‖d‖ < θ / 8 := lt_of_lt_of_le hd_norm (min_le_left _ _)
        linarith [hy₀_free s hs0 hs1]
      have hz_tet : z ∈ stdTetSet3 := by
        rw [hStdTetIff]; intro m
        by_cases hm0 : m = r₀
        · rw [hm0, hz_r0]
        · by_cases hm1 : m = r₁
          · rw [hm1, hz_r1]
          · exact le_of_lt (hz_free m hm0 hm1)
      have hz_dist : dist u z < r := by
        rw [dist_comm, dist_eq_norm]
        have hsub_z : z - u = (y₀ - u) + d := by dsimp [z]; abel
        rw [hsub_z]
        have hd_ltr4 : ‖d‖ < r / 4 := lt_of_lt_of_le hd_norm (min_le_right _ _)
        calc ‖(y₀ - u) + d‖ ≤ ‖y₀ - u‖ + ‖d‖ := norm_add_le _ _
          _ < r / 2 + r / 4 := by linarith
          _ < r := by linarith
      let τ₁ := arrPtSign planes_t z
      obtain ⟨hτ₁_real, hz_rel⟩ := hSpec.2.2.2.1 z (hStdTetSubCube2 z hz_tet)
      have hτ₁_ir0 : τ₁ i_r0 = 1 := by
        dsimp [τ₁]
        rw [hPtSignEq1Iff]
        have hSub0 := hEvX_r0 z
        rw [hz_r0, mul_zero] at hSub0
        exact sub_eq_zero.mp hSub0
      have hτ₁_ir1 : τ₁ i_r1 = 1 := by
        dsimp [τ₁]
        rw [hPtSignEq1Iff]
        have hSub0 := hEvX_r1 z
        rw [hz_r1, mul_zero] at hSub0
        exact sub_eq_zero.mp hSub0
      have hDirEqW₁ : arrDirSubmod planes_t τ₁ = W₁ := by
        apply le_antisymm
        · intro v hv
          have hv0 : δBary v r₀ = 0 := by
            have h0 := hv i_r0 hτ₁_ir0; rw [hEvV_r0 v] at h0
            exact (mul_eq_zero.mp h0).resolve_left hM_ne
          have hv1 : δBary v r₁ = 0 := by
            have h1 := hv i_r1 hτ₁_ir1; rw [hEvV_r1 v] at h1
            exact (mul_eq_zero.mp h1).resolve_left hM_ne
          exact (hMemW₁ v).mpr ⟨hv0, hv1⟩
        · intro v hv i hi
          by_contra hne0
          let q := planes_t[i.val]'i.isLt
          have hq_mem : q ∈ planes_t := List.getElem_mem i.isLt
          have hz_ne_q : inner ℝ q.1 z ≠ q.2 := hd_avoid q hq_mem ⟨v, hv, hne0⟩
          exact hz_ne_q ((hPtSignEq1Iff planes_t z i).mp hi)
      have hrk1 : arrRank planes_t τ₁ = 1 := by
        dsimp [arrRank]; rw [hDirEqW₁, hFinrankW₁]
      have hb_rel : arrBary planes_t 2 τ₁ ∈ arrRelInt planes_t 2 τ₁ :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_real).2.2.1
      have hSignEqB : arrPtSign planes_t z = arrPtSign planes_t (arrBary planes_t 2 τ₁) := by
        rw [hb_rel.2]
      have hb_E1 : arrBary planes_t 2 τ₁ ∈ E₁ := by
        refine ⟨(hStdTetIff _).mpr fun m => ?_,
          (hPtSignSameBary t ht z _ hSignEqB r₀).2 hz_r0,
          (hPtSignSameBary t ht z _ hSignEqB r₁).2 hz_r1⟩
        by_cases hm0 : m = r₀
        · rw [hm0, (hPtSignSameBary t ht z _ hSignEqB r₀).2 hz_r0]
        · by_cases hm1 : m = r₁
          · rw [hm1, (hPtSignSameBary t ht z _ hSignEqB r₁).2 hz_r1]
          · exact le_of_lt ((hPtSignSameBary t ht z _ hSignEqB m).1 (hz_free m hm0 hm1))
      have hτ₁_ch1 : τ₁ ∈ ch1 :=
        Finset.mem_filter.mpr ⟨hτ₁_real, hrk1, (hFreeIff1 _).mpr hb_E1⟩
      exact ⟨τ₁, hτ₁_ch1, z, hRelIntSubClosed planes_t hSpec τ₁ hτ₁_real hz_rel, hz_dist⟩

    have hCh1Ne : ch1.Nonempty := by
      let c_E1 : R3 := (1 / 2 : ℝ) • c2aStdCorner s₀ + (1 / 2 : ℝ) • c2aStdCorner s₁
      have hcE1_bary : ∀ m : Fin 4,
          c2aStdBary c_E1 m =
            (1 / 2) * c2aStdBary (c2aStdCorner s₀) m +
            (1 / 2) * c2aStdBary (c2aStdCorner s₁) m :=
        fun m => hStdBaryAffine (1 / 2) (1 / 2) _ _ m (by norm_num)
      have hcE1_in : c_E1 ∈ E₁ := by
        refine ⟨(hStdTetIff _).mpr fun m => ?_, ?_, ?_⟩
        · rw [hcE1_bary m, hCornerBary, hCornerBary]; split_ifs <;> norm_num
        · rw [hcE1_bary r₀, hCornerBary, hCornerBary,
              if_neg hs0_ne.1.symm, if_neg hs1_ne.1.symm]; ring
        · rw [hcE1_bary r₁, hCornerBary, hCornerBary,
              if_neg hs0_ne.2.symm, if_neg hs1_ne.2.symm]; ring
      obtain ⟨τ₁, hτ₁, _⟩ := hDense1 c_E1 hcE1_in 1 (by norm_num)
      exact ⟨τ₁, hτ₁⟩

    have hUnion1 : (⋃ τ₁ ∈ ch1, arrClosedFace planes_t 2 τ₁) = E₁ := by
      refine hDenseUnionEq planes_t hSpec ch1 E₁
        (fun τ₁ hτ₁ => (hCh1ClosedSub τ₁ hτ₁).1) ?_ hDense1
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨τ₁, hτ₁, hx_cl⟩
      exact (hCh1ClosedSub τ₁ hτ₁).2.2 hx_cl

    have hFlags2Props : ∀ fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        u₀ ∈ E₁ ∧ u₁ ∈ E₁ ∧
        det3Vec (c2aStdCorner r₁ - c2aStdCorner r₀)
                (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) ≠ 0 := by
      intro fl hfl
      dsimp only
      rcases (Finset.mem_filter.mp hfl).2 with ⟨hfl0_real, hfl1_ch1, hrk0, hLe01⟩
      obtain ⟨hfl1_real, hrk1, hcl1_sub⟩ := hCh1ClosedSub fl.2 hfl1_ch1
      let u₀ := arrBary planes_t 2 fl.1
      let u₁ := arrBary planes_t 2 fl.2
      have hu₀_rel : u₀ ∈ arrRelInt planes_t 2 fl.1 :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 fl.1 hfl0_real).2.2.1
      have hu₁_rel : u₁ ∈ arrRelInt planes_t 2 fl.2 :=
        (hSpec.2.2.2.2.2.2.2.2.2.1 fl.2 hfl1_real).2.2.1
      have hu₀_cl1 : u₀ ∈ arrClosedFace planes_t 2 fl.2 :=
        ((hSpec.2.2.2.2.2.1 fl.1 hfl0_real fl.2 hfl1_real).mpr hLe01)
          (hRelIntSubClosed planes_t hSpec fl.1 hfl0_real hu₀_rel)
      have hu₁_cl1 : u₁ ∈ arrClosedFace planes_t 2 fl.2 :=
        hRelIntSubClosed planes_t hSpec fl.2 hfl1_real hu₁_rel
      have hu₀_E1 : u₀ ∈ E₁ := hcl1_sub hu₀_cl1
      have hu₁_E1 : u₁ ∈ E₁ := hcl1_sub hu₁_cl1
      refine ⟨hu₀_E1, hu₁_E1, ?_⟩
      have hu10_ne : u₁ - u₀ ≠ 0 := by
        intro hsub0
        have hu_eq : u₁ = u₀ := sub_eq_zero.mp hsub0
        have hτ_eq : fl.2 = fl.1 := by rw [← hu₁_rel.2, hu_eq, hu₀_rel.2]
        rw [hτ_eq, hrk0] at hrk1
        omega
      let X := c2aStdCorner r₁ - c2aStdCorner r₀
      let Y := u₀ - c2aStdCorner r₀
      let Z := u₁ - u₀
      have hShiftEq : det3Vec (c2aStdCorner r₁ - c2aStdCorner r₀)
          (u₀ - c2aStdCorner r₀) (u₁ - c2aStdCorner r₀) = det3Vec X Y Z := by
        have hYZ : u₁ - c2aStdCorner r₀ = Y + Z := by dsimp [Y, Z]; abel
        rw [hYZ, hDetShift2]
      rw [hShiftEq]
      let A := p_r1.1
      let B := p_r0.1 + p_r1.1
      have hAX : inner ℝ A X = (M_grid : ℝ) := by
        rw [hEvV_r1 X, ← hStdBarySub, hCornerBary r₁ r₁, hCornerBary r₀ r₁,
            if_pos rfl, if_neg hr01_ne.symm]
        ring
      have hAY : inner ℝ A Y = 0 := by
        rw [hEvV_r1 Y, ← hStdBarySub, hu₀_E1.2.2, hCornerBary r₀ r₁,
            if_neg hr01_ne.symm, sub_self, mul_zero]
      have hAZ : inner ℝ A Z = 0 := by
        rw [hEvV_r1 Z, ← hStdBarySub, hu₁_E1.2.2, hu₀_E1.2.2, sub_self, mul_zero]
      have hBY : inner ℝ B Y = -(M_grid : ℝ) := by
        dsimp [B]
        rw [inner_add_left, hEvV_r0 Y, hAY, ← hStdBarySub, hu₀_E1.2.1,
            hCornerBary r₀ r₀, if_pos rfl]
        ring
      have hBZ : inner ℝ B Z = 0 := by
        dsimp [B]
        rw [inner_add_left, hEvV_r0 Z, hAZ, ← hStdBarySub, hu₁_E1.2.1,
            hu₀_E1.2.1, sub_self, mul_zero, add_zero]
      have hZZ : inner ℝ Z Z ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu10_ne)
      have hProd := hGramDet A B Z X Y Z
      rw [hAX, hAY, hAZ, hBY, hBZ] at hProd
      have hRHS : (M_grid : ℝ) * (-(M_grid : ℝ) * inner ℝ Z Z - 0 * inner ℝ Z Y) -
          0 * (inner ℝ B X * inner ℝ Z Z - 0 * inner ℝ Z X) +
          0 * (inner ℝ B X * inner ℝ Z Y - -(M_grid : ℝ) * inner ℝ Z X) =
          -((M_grid : ℝ) * (M_grid : ℝ)) * inner ℝ Z Z := by ring
      rw [hRHS] at hProd
      have hRHS_ne : -((M_grid : ℝ) * (M_grid : ℝ)) * inner ℝ Z Z ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hM_ne hM_ne)) hZZ
      intro hDet0
      rw [hDet0, mul_zero] at hProd
      exact hRHS_ne hProd.symm

    exact ⟨hCh1Ne, hUnion1, hPos1, hFlags2Props⟩

  exact ⟨hδ_pos, hM_ge1, hMeshBound, hCoordSub,
    hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15⟩

