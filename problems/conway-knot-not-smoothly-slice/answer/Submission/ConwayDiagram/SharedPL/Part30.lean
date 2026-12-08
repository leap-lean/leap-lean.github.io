import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part28
import Submission.ConwayDiagram.SharedPL.Part29

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_vertex_link_hemisphere_separation_and_punctures : WindingEngineSpec →
    PuncturedCubeChartSpec →
    ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (dStarVerts : Fin K₁.n → List (Fin K₁.n)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHValidDiskStarFans K₁ DVerts qPos dTris dStarVerts →
      (∀ τ ∈ dTris, ∀ b : Bool, ∃! t₁, IsZHDiskSeedTet K₁ DVerts τ b t₁) →
      ∃ puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ,
        ∀ u ∈ DVerts,
          ∃ τ₀ ∈ dTris, u ∈ dTriFinset τ₀ ∧
            (∀ t_pos t_neg,
              IsZHDiskSeedTet K₁ DVerts τ₀ true t_pos →
              IsZHDiskSeedTet K₁ DVerts τ₀ false t_neg →
              ¬ Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_pos t_neg) ∧
            ∀ b : Bool,
              let pd := puncData u b
              let q_c := pd.1
              let i₀ := pd.2.1
              let σ₀ := pd.2.2.1
              let ρ := pd.2.2.2.1
              let η := pd.2.2.2.2
              0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
              (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
              (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
                Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
                  (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
              (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
                ¬ IsZHDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
                ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
                  let v := K₁.starGeom u w - K₁.starPos u u
                  0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) :=
by
  classical
  intro hWind hChart N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ dStarVerts hConf hFans hSeedExUniq
  have ⟨_, _, _, _, _, _, hNodupMap, hTetCard4, _, hStarProp, _, _, hSqTri, _, hDVertsIff, _⟩ :=
    hConf

  have hTetSetInj : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
      tetFinset t_a = tetFinset t_b → t_a = t_b := by
    intro t_a hta t_b htb heq_set
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hta
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htb
    have hi_map : i < (K₁.tets.map tetFinset).length := by simpa using hi
    have hj_map : j < (K₁.tets.map tetFinset).length := by simpa using hj
    have hget_eq : (K₁.tets.map tetFinset)[i]'hi_map = (K₁.tets.map tetFinset)[j]'hj_map := by
      simpa using heq_set
    have hij : i = j := (List.Nodup.getElem_inj_iff hNodupMap).mp hget_eq
    subst hij
    rfl

  have hMaxCases : ∀ u ∈ DVerts,
      max (|(qPos u).1|) (|(qPos u).2|) < 1 ∨ max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
    intro u hu
    obtain ⟨τ, hτ, hu_τ⟩ := (hDVertsIff u).mp hu
    let T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
    have hT_mem : T ∈ dTris.map (fun s => (qPos s.1, qPos s.2.1, qPos s.2.2)) :=
      List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hqu_vert : qPos u ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      rcases hu_τ with rfl | rfl | rfl <;> simp [T]
    have hqu_hull : qPos u ∈ triHull2D T := subset_convexHull ℝ _ hqu_vert
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨T, hT_mem, hqu_hull⟩
    exact lt_or_eq_of_le (max_le hqu_sq.1 hqu_sq.2)

  suffices hPerVert : ∀ u : Fin K₁.n, u ∈ DVerts →
      ∃ pd_fn : Bool → R3 × Fin 3 × ℝ × ℝ × ℝ,
        ∃ τ₀ ∈ dTris, u ∈ dTriFinset τ₀ ∧
          (∀ t_pos t_neg,
            IsZHDiskSeedTet K₁ DVerts τ₀ true t_pos →
            IsZHDiskSeedTet K₁ DVerts τ₀ false t_neg →
            ¬ Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_pos t_neg) ∧
          ∀ b : Bool,
            let pd := pd_fn b
            let q_c := pd.1
            let i₀ := pd.2.1
            let σ₀ := pd.2.2.1
            let ρ := pd.2.2.2.1
            let η := pd.2.2.2.2
            0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
            (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
            (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
              Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ}
                (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
            (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
              ¬ IsZHDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
              ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
                let v := K₁.starGeom u w - K₁.starPos u u
                0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) by
    let puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ := fun u b =>
      if hu : u ∈ DVerts then Classical.choose (hPerVert u hu) b
      else (0, 0, 1, 1, 1)
    refine ⟨puncData, fun u hu => ?_⟩
    simpa only [puncData, dif_pos hu] using Classical.choose_spec (hPerVert u hu)

  intro u hu
  obtain ⟨ρ, τ₀, L_loop, hρ_pos, hCubeDisj, hLinkNormBdry, hContTheta, hInjTheta,
    hLen3, hLoopNodup, hu_not_loop, hLoopSubLink, hTau0Gen, hLoopEdges,
    hDualStepNotLoop, hIntLoopD, hBdryPunc⟩ :=
    zh_vertex_link_radial_inj_and_loop N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
      dStarVerts hConf hFans u hu
  obtain ⟨hτ₀, hdTri_τ₀, hz₀_D, hz₁_D, hz₀₁_ne, hDetShift⟩ := hTau0Gen hLen3
  set z₀ : Fin K₁.n := L_loop[0]'(by omega)
  set z₁ : Fin K₁.n := L_loop[1]'(by omega)
  set P_u : R3 := K₁.starPos u u

  have hu_τ₀ : u ∈ dTriFinset τ₀ := by
    rw [hdTri_τ₀]; simp
  have hu_ne_z₀ : u ≠ z₀ := fun h => hu_not_loop (h ▸ List.getElem_mem (by omega))
  have hu_ne_z₁ : u ≠ z₁ := fun h => hu_not_loop (h ▸ List.getElem_mem (by omega))

  have hLinkPosNorm : ∀ w ∈ zhvlp_linkCarrier K₁ u,
      0 < cubeNorm3 (K₁.starGeom u w - P_u) :=
    fun w hw => lt_trans hρ_pos (hLinkNormBdry w hw).1

  obtain ⟨hLoopSphEq, hVLoopNe, hSegPull, hSegInj, hSegAdj, hSegDisj, hFace3⟩ :=
    zh_link_loop_r3_projection_props K₁ u ρ L_loop hLen3 hρ_pos (hStarProp u).2
      hLinkPosNorm hInjTheta hLoopNodup hu_not_loop hLoopEdges

  have hdTri_card : (dTriFinset τ₀).card = 3 := by
    rw [hdTri_τ₀]
    have hu_not : u ∉ ({z₀, z₁} : Finset (Fin K₁.n)) := by
      simp [hu_ne_z₀, hu_ne_z₁]
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hz₀₁_ne]

  have hSeedUnpack : ∀ (b_s : Bool) (t_s : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      IsZHDiskSeedTet K₁ DVerts τ₀ b_s t_s →
      ∃ w : Fin K₁.n,
        w ∉ DVerts ∧
        tetFinset t_s = {u, z₀, z₁, w} ∧
        tetFinset t_s \ {u} = {z₀, z₁, w} ∧
        (if b_s then
          0 < det3Vec (K₁.starPos u z₀ - P_u) (K₁.starPos u z₁ - P_u) (K₁.starPos u w - P_u)
         else
          det3Vec (K₁.starPos u z₀ - P_u) (K₁.starPos u z₁ - P_u) (K₁.starPos u w - P_u) < 0) := by
    rintro b_s t_s ⟨ht_mem, hsub_τ₀, hw_spec⟩
    have hc_sdiff : (tetFinset t_s \ dTriFinset τ₀).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub_τ₀
      have hc4 := hTetCard4 t_s ht_mem
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_sdiff
    have hw_mem : w ∈ tetFinset t_s \ dTriFinset τ₀ := by rw [hw_eq]; simp
    obtain ⟨hw_notD, _, hdet_all⟩ := hw_spec w hw_mem
    have hdet_u := hdet_all u (hsub_τ₀ hu_τ₀)
    have htet_eq : tetFinset t_s = {u, z₀, z₁, w} := by
      have hunion : (tetFinset t_s \ dTriFinset τ₀) ∪ dTriFinset τ₀ = tetFinset t_s :=
        Finset.sdiff_union_of_subset hsub_τ₀
      rw [← hunion, hw_eq, hdTri_τ₀]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    have hu_ne_w : u ≠ w := fun h => hw_notD (h ▸ hu)
    have hsdiff_u : tetFinset t_s \ {u} = {z₀, z₁, w} := by
      rw [htet_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hxu⟩
        · exact absurd rfl hxu
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hu_ne_z₀.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu_ne_z₁.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu_ne_w.symm⟩
    refine ⟨w, hw_notD, htet_eq, hsdiff_u, ?_⟩
    rw [hDetShift w]
    exact hdet_u

  have hBuildPunc :
      ∃ pd_fn : Bool → R3 × Fin 3 × ℝ × ℝ × ℝ,
        (∀ b : Bool, (pd_fn b).2.2.2.1 = ρ) ∧
        (∀ b : Bool,
          let pd := pd_fn b
          let q_c := pd.1
          let i₀ := pd.2.1
          let σ₀ := pd.2.2.1
          let ρ' := pd.2.2.2.1
          let η := pd.2.2.2.2
          0 < ρ' ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ' ∧ q_c i₀ = σ₀ * ρ' ∧ 0 < η ∧
          (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ') ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            Disjoint {y : R3 | y - K₁.starPos u u ∈ closedCube3 ρ'}
              (K₁.starGeom u '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            ¬ IsZHDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
            ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
              let v := K₁.starGeom u w - K₁.starPos u u
              0 < cubeNorm3 v ∧ cubeSphereProj ρ' v ∉ cubeFacePatchOpen ρ' i₀ σ₀ q_c η)) ∧
        ((max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∀ w ∈ zhvlp_linkCarrier K₁ u,
              zhvlp_theta K₁ u ρ w ∉
                cubeFacePatchOpen ρ (pd_fn true).2.1 (pd_fn true).2.2.1
                  (pd_fn true).1 (pd_fn true).2.2.2.2) ∧
         (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
            ∀ (t_neg : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (b_neg : Fin K₁.n),
              IsZHDiskSeedTet K₁ DVerts τ₀ false t_neg →
              b_neg ∉ DVerts →
              tetFinset t_neg = {u, z₀, z₁, b_neg} →
              ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
                (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
                zhvlp_theta K₁ u ρ
                  (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
                    α₂ • simpBarycenter K₁.n {b_neg}) ∉
                  cubeFacePatchOpen ρ (pd_fn true).2.1 (pd_fn true).2.2.1
                    (pd_fn true).1 (pd_fn true).2.2.2.2)) := by
    rcases hMaxCases u hu with hMaxLt | hMaxEq
    · have hEachB : ∀ b : Bool,
          ∃ (q_c : R3) (i₀ : Fin 3) (σ₀ η : ℝ),
            (σ₀ = 1 ∨ σ₀ = -1) ∧
            q_c ∈ plCubeBdry ρ ∧
            q_c i₀ = σ₀ * ρ ∧
            0 < η ∧
            (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
            (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
              ¬ IsZHDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
              ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
                let v := K₁.starGeom u w - K₁.starPos u u
                0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) ∧
            (∀ (t_opp : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (b_opp : Fin K₁.n),
              IsZHDiskSeedTet K₁ DVerts τ₀ (!b) t_opp →
              b_opp ∉ DVerts →
              tetFinset t_opp = {u, z₀, z₁, b_opp} →
              ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
                (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
                zhvlp_theta K₁ u ρ
                  (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
                    α₂ • simpBarycenter K₁.n {b_opp}) ∉
                  cubeFacePatchOpen ρ i₀ σ₀ q_c η) := by
        intro b
        obtain ⟨t_opp, ht_opp, ht_opp_uniq⟩ := hSeedExUniq τ₀ hτ₀ (!b)
        obtain ⟨b_opp, hb_opp_notD, htet_opp, hsdiff_opp, hdet_opp⟩ :=
          hSeedUnpack (!b) t_opp ht_opp
        have hz₀_opp : z₀ ∈ tetFinset t_opp \ {u} := by rw [hsdiff_opp]; simp
        have hz₁_opp : z₁ ∈ tetFinset t_opp \ {u} := by rw [hsdiff_opp]; simp
        have hb_opp_in : b_opp ∈ tetFinset t_opp \ {u} := by rw [hsdiff_opp]; simp
        have hz₀_ne_b : z₀ ≠ b_opp := fun h => hb_opp_notD (h ▸ hz₀_D)
        have hz₁_ne_b : z₁ ≠ b_opp := fun h => hb_opp_notD (h ▸ hz₁_D)
        let V₀ : R3 := K₁.starPos u z₀ - P_u
        let V₁ : R3 := K₁.starPos u z₁ - P_u
        let V₂ : R3 := K₁.starPos u b_opp - P_u
        have hdet_ne : det3Vec V₀ V₁ V₂ ≠ 0 := by
          cases hb_val : !b <;> simp only [hb_val, ↓reduceIte, Bool.false_eq_true] at hdet_opp
          · exact ne_of_lt hdet_opp
          · exact ne_of_gt hdet_opp
        have hNormGt : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
            ρ < cubeNorm3 (α₀ • V₀ + α₁ • V₁ + α₂ • V₂) := by
          intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
          have hf := hFace3 t_opp z₀ z₁ b_opp ht_opp.1 (ht_opp.2.1 hu_τ₀)
            hz₀_opp hz₁_opp hb_opp_in hz₀₁_ne hz₀_ne_b hz₁_ne_b
            α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
          have hw_lk : α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
              α₂ • simpBarycenter K₁.n {b_opp} ∈ zhvlp_linkCarrier K₁ u :=
            ⟨t_opp, ht_opp.1, ht_opp.2.1 hu_τ₀, hf.1⟩
          have hgt := (hLinkNormBdry _ hw_lk).1
          rwa [hf.2.1] at hgt
        obtain ⟨q_c, i₀, σ₀, η, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hPatchSurj, hCollarAvoid⟩ :=
          zh_tie_broken_seed_puncture_and_collar_3d ρ V₀ V₁ V₂ hρ_pos hdet_ne hNormGt
        refine ⟨q_c, i₀, σ₀, η, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, ?_, ?_⟩
        · intro t₁ ht₁ hu_t₁ hnot_seed w hw
          have hw_lk : w ∈ zhvlp_linkCarrier K₁ u := ⟨t₁, ht₁, hu_t₁, hw⟩
          refine ⟨hLinkPosNorm w hw_lk, ?_⟩
          intro hInPatch
          obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hProjEq⟩ := hPatchSurj _ hInPatch
          have hf_μ := hFace3 t_opp z₀ z₁ b_opp ht_opp.1 (ht_opp.2.1 hu_τ₀)
            hz₀_opp hz₁_opp hb_opp_in hz₀₁_ne hz₀_ne_b hz₁_ne_b
            μ₀ μ₁ μ₂ (by linarith) (by linarith) (by linarith) hμ_sum
          let w_μ : Fin K₁.n → ℝ := μ₀ • simpBarycenter K₁.n {z₀} +
            μ₁ • simpBarycenter K₁.n {z₁} + μ₂ • simpBarycenter K₁.n {b_opp}
          have hw_μ_lk : w_μ ∈ zhvlp_linkCarrier K₁ u :=
            ⟨t_opp, ht_opp.1, ht_opp.2.1 hu_τ₀, hf_μ.1⟩
          have hθ_eq : zhvlp_theta K₁ u ρ w_μ = zhvlp_theta K₁ u ρ w :=
            hf_μ.2.2.2.1.symm.trans hProjEq
          have hw_eq_μ : w_μ = w := hInjTheta hw_μ_lk hw_lk hθ_eq
          have hw_z₀ : 0 < w z₀ := by
            rw [← hw_eq_μ]
            simp only [w_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
              Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
              ↓reduceIte, hz₀₁_ne, hz₀_ne_b]
            linarith
          have hw_z₁ : 0 < w z₁ := by
            rw [← hw_eq_μ]
            simp only [w_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
              Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
              ↓reduceIte, hz₀₁_ne.symm, hz₁_ne_b]
            linarith
          have hw_b : 0 < w b_opp := by
            rw [← hw_eq_μ]
            simp only [w_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
              Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
              ↓reduceIte, hz₀_ne_b.symm, hz₁_ne_b.symm]
            linarith
          have hz₀_t1 : z₀ ∈ tetFinset t₁ := by
            have hz₀_sd : z₀ ∈ tetFinset t₁ \ {u} := by
              by_contra hni; linarith [hw.2.2 z₀ hni]
            exact (Finset.mem_sdiff.mp hz₀_sd).1
          have hz₁_t1 : z₁ ∈ tetFinset t₁ := by
            have hz₁_sd : z₁ ∈ tetFinset t₁ \ {u} := by
              by_contra hni; linarith [hw.2.2 z₁ hni]
            exact (Finset.mem_sdiff.mp hz₁_sd).1
          have hb_t1 : b_opp ∈ tetFinset t₁ := by
            have hb_sd : b_opp ∈ tetFinset t₁ \ {u} := by
              by_contra hni; linarith [hw.2.2 b_opp hni]
            exact (Finset.mem_sdiff.mp hb_sd).1
          have hsub_opp_t1 : tetFinset t_opp ⊆ tetFinset t₁ := by
            rw [htet_opp]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hset_eq : tetFinset t_opp = tetFinset t₁ :=
            Finset.eq_of_subset_of_card_le hsub_opp_t1
              (by rw [hTetCard4 t₁ ht₁, hTetCard4 t_opp ht_opp.1])
          have ht_eq : t₁ = t_opp := hTetSetInj t₁ ht₁ t_opp ht_opp.1 hset_eq.symm
          exact hnot_seed (ht_eq ▸ ht_opp)
        · intro t_opp' b_opp' ht_opp' hb_opp'_notD htet_opp' α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
          have ht_eq' : t_opp' = t_opp := ht_opp_uniq t_opp' ht_opp'
          have hb_eq' : b_opp' = b_opp := by
            have hmem' : b_opp' ∈ tetFinset t_opp := by
              rw [← ht_eq', htet_opp']; simp
            rw [htet_opp] at hmem'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
            rcases hmem' with rfl | rfl | rfl | rfl
            · exact absurd hu hb_opp'_notD
            · exact absurd hz₀_D hb_opp'_notD
            · exact absurd hz₁_D hb_opp'_notD
            · rfl
          rw [hb_eq']
          have hf := hFace3 t_opp z₀ z₁ b_opp ht_opp.1 (ht_opp.2.1 hu_τ₀)
            hz₀_opp hz₁_opp hb_opp_in hz₀₁_ne hz₀_ne_b hz₁_ne_b
            α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
          rw [← hf.2.2.2.1]
          exact hCollarAvoid α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
      choose q_c_fn i₀_fn σ₀_fn η_fn hSpecB using hEachB
      refine ⟨fun b => (q_c_fn b, i₀_fn b, σ₀_fn b, ρ, η_fn b), fun _ => rfl, ?_, ?_, ?_⟩
      · intro b
        obtain ⟨hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hAvoid, _⟩ := hSpecB b
        exact ⟨hρ_pos, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hCubeDisj, hAvoid⟩
      · intro hEq1
        linarith
      · intro _ t_neg b_neg ht_neg hb_neg_notD htet_neg α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
        exact (hSpecB true).2.2.2.2.2.2 t_neg b_neg ht_neg hb_neg_notD htet_neg
          α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
    · obtain ⟨q_c, i₀, σ₀, η, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hOutAll⟩ :=
        hBdryPunc hMaxEq
      refine ⟨fun _ => (q_c, i₀, σ₀, ρ, η), fun _ => rfl, ?_, ?_, ?_⟩
      · intro b
        refine ⟨hρ_pos, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hCubeDisj, ?_⟩
        intro t₁ ht₁ hu_t₁ _ w hw
        have hw_lk : w ∈ zhvlp_linkCarrier K₁ u := ⟨t₁, ht₁, hu_t₁, hw⟩
        exact ⟨hLinkPosNorm w hw_lk, hOutAll w hw_lk⟩
      · intro _ w hw_lk
        exact hOutAll w hw_lk
      · intro hLt1
        linarith

  obtain ⟨pd_fn, hRhoEq, hAllB, hBdryAvoidTrue, hIntCollarTrue⟩ := hBuildPunc
  refine ⟨pd_fn, τ₀, hτ₀, hu_τ₀, ?_, hAllB⟩
  intro t_pos t_neg ht_pos ht_neg hPath
  obtain ⟨b_pos, hb_pos_notD, htet_pos, hsdiff_pos, hdet_pos⟩ := hSeedUnpack true t_pos ht_pos
  obtain ⟨b_neg, hb_neg_notD, htet_neg, hsdiff_neg, hdet_neg⟩ := hSeedUnpack false t_neg ht_neg
  simp only [↓reduceIte, Bool.false_eq_true] at hdet_pos hdet_neg
  have hb_pos_ne_neg : b_pos ≠ b_neg := by
    intro heq; subst heq; linarith
  have ht_pos_ne_neg : t_pos ≠ t_neg := by
    intro heq
    have hmem : b_pos ∈ tetFinset t_neg := by rw [← heq, htet_pos]; simp
    rw [htet_neg] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | hbn
    · exact hb_pos_notD hu
    · exact hb_pos_notD hz₀_D
    · exact hb_pos_notD hz₁_D
    · exact hb_pos_ne_neg hbn

  set q_c : R3 := (pd_fn true).1
  set i₀ : Fin 3 := (pd_fn true).2.1
  set σ₀ : ℝ := (pd_fn true).2.2.1
  set η : ℝ := (pd_fn true).2.2.2.2
  have hAllTrue := hAllB true
  dsimp only at hAllTrue
  rw [hRhoEq true] at hAllTrue
  obtain ⟨_, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, _, hAvoidTrue⟩ := hAllTrue

  let S_dom : Set R3 := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
  let isInt : Bool := decide (max (|(qPos u).1|) (|(qPos u).2|) < 1)

  have hOtherTetsInSdom : ∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
      (isInt = false ∨ t₁ ≠ t_neg) →
      ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}), zhvlp_theta K₁ u ρ w ∈ S_dom := by
    intro t₁ ht₁ hu_t₁ hcond w hw
    have hw_lk : w ∈ zhvlp_linkCarrier K₁ u := ⟨t₁, ht₁, hu_t₁, hw⟩
    refine ⟨(hLinkNormBdry w hw_lk).2, ?_⟩
    rcases hcond with hFalse | hne
    · have hnot_lt : ¬ max (|(qPos u).1|) (|(qPos u).2|) < 1 :=
        decide_eq_false_iff_not.mp hFalse
      have hEq1 : max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
        rcases hMaxCases u hu with hlt | heq
        · exact absurd hlt hnot_lt
        · exact heq
      exact hBdryAvoidTrue hEq1 w hw_lk
    · have hnot_false_seed : ¬ IsZHDiskSeedTet K₁ DVerts τ₀ (!true) t₁ := by
        intro hseed
        obtain ⟨t_u, ht_u, ht_u_uniq⟩ := hSeedExUniq τ₀ hτ₀ false
        have h1 : t₁ = t_u := ht_u_uniq t₁ hseed
        have h2 : t_neg = t_u := ht_u_uniq t_neg ht_neg
        exact hne (h1.trans h2.symm)
      exact (hAvoidTrue t₁ ht₁ hu_t₁ hnot_false_seed w hw).2

  have hz₀_pos : z₀ ∈ tetFinset t_pos \ {u} := by rw [hsdiff_pos]; simp
  have hz₁_pos : z₁ ∈ tetFinset t_pos \ {u} := by rw [hsdiff_pos]; simp
  have hb_pos_in : b_pos ∈ tetFinset t_pos \ {u} := by rw [hsdiff_pos]; simp
  have hz₀_neg : z₀ ∈ tetFinset t_neg \ {u} := by rw [hsdiff_neg]; simp
  have hz₁_neg : z₁ ∈ tetFinset t_neg \ {u} := by rw [hsdiff_neg]; simp
  have hb_neg_in : b_neg ∈ tetFinset t_neg \ {u} := by rw [hsdiff_neg]; simp
  have hz₀_ne_bp : z₀ ≠ b_pos := fun h => hb_pos_notD (h ▸ hz₀_D)
  have hz₁_ne_bp : z₁ ≠ b_pos := fun h => hb_pos_notD (h ▸ hz₁_D)
  have hz₀_ne_bn : z₀ ≠ b_neg := fun h => hb_neg_notD (h ▸ hz₀_D)
  have hz₁_ne_bn : z₁ ≠ b_neg := fun h => hb_neg_notD (h ▸ hz₁_D)

  have hNegCollarInSdom : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
      zhvlp_theta K₁ u ρ
        (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
          α₂ • simpBarycenter K₁.n {b_neg}) ∈ S_dom := by
    intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
    have hf := hFace3 t_neg z₀ z₁ b_neg ht_neg.1 (ht_neg.2.1 hu_τ₀)
      hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
    have hw_lk : α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
        α₂ • simpBarycenter K₁.n {b_neg} ∈ zhvlp_linkCarrier K₁ u :=
      ⟨t_neg, ht_neg.1, ht_neg.2.1 hu_τ₀, hf.1⟩
    refine ⟨(hLinkNormBdry _ hw_lk).2, ?_⟩
    rcases hMaxCases u hu with hMaxLt | hMaxEq
    · exact hIntCollarTrue hMaxLt t_neg b_neg ht_neg hb_neg_notD htet_neg
        α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hle
    · exact hBdryAvoidTrue hMaxEq _ hw_lk

  have hLoopInSdom : ∀ w ∈ zhvlp_loopCarrier K₁.n L_loop, zhvlp_theta K₁ u ρ w ∈ S_dom := by
    rintro w ⟨k, hw_ek⟩
    set e_k : Finset (Fin K₁.n) :=
      {L_loop[k.val]'k.isLt,
        L_loop[(k.val + 1) % L_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}
    obtain ⟨t₁, ht₁, hu_t₁, hek_sub⟩ := hLoopEdges k
    by_cases hcond : isInt = false ∨ t₁ ≠ t_neg
    · have hw_t1 : w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}) :=
        ⟨hw_ek.1, hw_ek.2.1, fun i hi => hw_ek.2.2 i (fun he => hi (hek_sub he))⟩
      exact hOtherTetsInSdom t₁ ht₁ hu_t₁ hcond w hw_t1
    · push_neg at hcond
      rcases hcond with ⟨hisInt_ne_false, ht1_eq⟩
      rw [ht1_eq] at hek_sub
      have hisInt_true : isInt = true := Bool.eq_true_of_not_eq_false hisInt_ne_false
      have hMaxLt : max (|(qPos u).1|) (|(qPos u).2|) < 1 :=
        decide_eq_true_eq.mp hisInt_true
      have hek_D : ∀ x ∈ e_k, x ∈ DVerts := by
        intro x hx
        simp only [e_k, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hIntLoopD hMaxLt _ (List.getElem_mem _)
      have hek_z01 : e_k ⊆ ({z₀, z₁} : Finset (Fin K₁.n)) := by
        intro x hx
        have hx_sd : x ∈ tetFinset t_neg \ {u} := hek_sub hx
        rw [hsdiff_neg] at hx_sd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_sd ⊢
        rcases hx_sd with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (hek_D x hx) hb_neg_notD
      have hw_zero_out : ∀ i : Fin K₁.n, i ≠ z₀ → i ≠ z₁ → w i = 0 := by
        intro i hi0 hi1
        apply hw_ek.2.2 i
        intro hie
        rcases Finset.mem_insert.mp (hek_z01 hie) with rfl | h1
        · exact hi0 rfl
        · exact hi1 (Finset.mem_singleton.mp h1)
      have hw_sum : w z₀ + w z₁ + 0 = 1 := by
        have hsum_all := hw_ek.2.1
        have hsub_z : ({z₀, z₁} : Finset (Fin K₁.n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_eq : ∑ i : Fin K₁.n, w i = ∑ i ∈ ({z₀, z₁} : Finset (Fin K₁.n)), w i := by
          symm
          refine Finset.sum_subset hsub_z (fun x _ hx_not => ?_)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
          exact hw_zero_out x hx_not.1 hx_not.2
        rw [hsum_eq, Finset.sum_pair hz₀₁_ne] at hsum_all
        linarith
      have hw_decomp : w = w z₀ • simpBarycenter K₁.n {z₀} +
          w z₁ • simpBarycenter K₁.n {z₁} + (0 : ℝ) • simpBarycenter K₁.n {b_neg} := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero,
          simpBarycenter, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
        by_cases hi0 : i = z₀
        · subst hi0; simp [hz₀₁_ne]
        · by_cases hi1 : i = z₁
          · subst hi1; simp [hi0]
          · simp [hi0, hi1, hw_zero_out i hi0 hi1]
      rw [hw_decomp]
      exact hNegCollarInSdom (w z₀) (w z₁) 0 (hw_ek.1 z₀) (hw_ek.1 z₁) le_rfl hw_sum
        (Or.inr (Or.inr (by norm_num)))

  let V_loop : List R3 := L_loop.map (fun z => K₁.starPos u z - P_u)
  have hVLen3 : 3 ≤ V_loop.length := by simpa [V_loop] using hLen3
  let segAt := fun k : Fin V_loop.length =>
    segment ℝ (V_loop[k.val]'k.isLt)
      (V_loop[(k.val + 1) % V_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
  let A₀ : R3 := V_loop[0]'(by omega)
  let B₀ : R3 := V_loop[1]'(by omega)
  let V_pos : R3 := K₁.starPos u b_pos - P_u
  let V_neg : R3 := K₁.starPos u b_neg - P_u
  have hV0_eq : V_loop[0]'(by omega) = K₁.starPos u z₀ - P_u := by simp [V_loop, z₀]
  have hV1_eq : V_loop[1]'(by omega) = K₁.starPos u z₁ - P_u := by simp [V_loop, z₁]
  have hA₀_eq : A₀ = K₁.starPos u z₀ - P_u := hV0_eq
  have hB₀_eq : B₀ = K₁.starPos u z₁ - P_u := hV1_eq

  have hSegSdom : ∀ k : Fin V_loop.length, ∀ v ∈ segAt k,
      0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom := by
    intro k v hv
    obtain ⟨w, hw_loop, hw_geom, hw_proj⟩ := hSegPull k v hv
    refine ⟨?_, ?_⟩
    · rw [← hw_geom]
      exact hLinkPosNorm w (hLoopSubLink hw_loop)
    · rw [hw_proj]
      exact hLoopInSdom w hw_loop

  have hWedgeSdom : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 → α₂ ≤ 1 / 4 →
      (0 < cubeNorm3 (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∧
        cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∈ S_dom) ∧
      (0 < cubeNorm3 (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∧
        cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∈ S_dom) := by
    intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hα₂_le
    rw [hA₀_eq, hB₀_eq]
    have hfp := hFace3 t_pos z₀ z₁ b_pos ht_pos.1 (ht_pos.2.1 hu_τ₀)
      hz₀_pos hz₁_pos hb_pos_in hz₀₁_ne hz₀_ne_bp hz₁_ne_bp
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
    have hfn := hFace3 t_neg z₀ z₁ b_neg ht_neg.1 (ht_neg.2.1 hu_τ₀)
      hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
    refine ⟨⟨hfp.2.2.1, ?_⟩, ⟨hfn.2.2.1, ?_⟩⟩
    · rw [hfp.2.2.2.1]
      exact hOtherTetsInSdom t_pos ht_pos.1 (ht_pos.2.1 hu_τ₀) (Or.inr ht_pos_ne_neg) _ hfp.1
    · rw [hfn.2.2.2.1]
      exact hNegCollarInSdom α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum (Or.inr (Or.inr hα₂_le))

  have hWedgeNotLoop : ∀ α₀ α₁ α₂ : ℝ, 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 → α₂ ≤ 1 / 4 →
      cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_pos) ∉
        (⋃ k : Fin V_loop.length, cubeSphereProj ρ '' segAt k) ∧
      cubeSphereProj ρ (α₀ • A₀ + α₁ • B₀ + α₂ • V_neg) ∉
        (⋃ k : Fin V_loop.length, cubeSphereProj ρ '' segAt k) := by
    intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum _
    rw [hA₀_eq, hB₀_eq]
    have hfp := hFace3 t_pos z₀ z₁ b_pos ht_pos.1 (ht_pos.2.1 hu_τ₀)
      hz₀_pos hz₁_pos hb_pos_in hz₀₁_ne hz₀_ne_bp hz₁_ne_bp
      α₀ α₁ α₂ (le_of_lt hα₀) (le_of_lt hα₁) (le_of_lt hα₂) hsum
    have hfn := hFace3 t_neg z₀ z₁ b_neg ht_neg.1 (ht_neg.2.1 hu_τ₀)
      hz₀_neg hz₁_neg hb_neg_in hz₀₁_ne hz₀_ne_bn hz₁_ne_bn
      α₀ α₁ α₂ (le_of_lt hα₀) (le_of_lt hα₁) (le_of_lt hα₂) hsum
    exact ⟨hfp.2.2.2.2 hα₀ hα₁ hα₂, hfn.2.2.2.2 hα₀ hα₁ hα₂⟩

  obtain ⟨Φ_chart, Q, s_mid, ε, hContChart, hInjChart, hQLen3, _, hQEdges,
    hs0, hs1, hε0, hε_le, hJump⟩ :=
    zh_punctured_cube_loop_subdiv_and_wray_jump hWind hChart ρ i₀ σ₀ q_c η V_loop V_pos V_neg
      hVLen3 hρ_pos hσ₀ hqc_bdry hqc_i0 hη_pos hqc_eta hVLoopNe hSegSdom hSegInj hSegAdj hSegDisj
      (by simpa only [hV0_eq, hV1_eq] using hdet_pos)
      (by simpa only [hV0_eq, hV1_eq] using hdet_neg)
      hWedgeSdom hWedgeNotLoop

  have hQEdgesLoop : polyEdgeSet2D Q =
      Φ_chart '' (zhvlp_theta K₁ u ρ '' zhvlp_loopCarrier K₁.n L_loop) := by
    rw [hQEdges, hLoopSphEq]

  have hIntProps : isInt = true →
      (∀ v ∈ L_loop, v ∈ DVerts) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        (α₀ ≤ 1 / 4 ∨ α₁ ≤ 1 / 4 ∨ α₂ ≤ 1 / 4) →
        zhvlp_theta K₁ u ρ (α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
          α₂ • simpBarycenter K₁.n {b_neg}) ∈ S_dom) := by
    intro hisInt
    exact ⟨hIntLoopD (decide_eq_true_eq.mp hisInt), hNegCollarInSdom⟩

  have hConst := zh_link_collar_detour_and_dual_step_constancy hWind K₁ DVerts u ρ L_loop hLen3
    S_dom Φ_chart Q t_pos t_neg b_pos b_neg isInt s_mid ε
    hNodupMap hTetCard4 hu hz₀_D hz₁_D hb_pos_notD hb_neg_notD hz₀₁_ne hb_pos_ne_neg
    ht_pos.1 htet_pos ht_neg.1 htet_neg hρ_pos hContTheta hInjTheta hLoopSubLink hLoopInSdom
    hContChart hInjChart hQLen3 hQEdgesLoop hDualStepNotLoop hOtherTetsInSdom hIntProps
    hs0 hs1 hε0 hε_le hPath

  dsimp only at hJump
  rw [hV0_eq, hV1_eq] at hJump
  change wRay Q (Φ_chart (cubeSphereProj ρ
      ((1 - ε) • ((1 - s_mid) • (K₁.starPos u z₀ - P_u) + s_mid • (K₁.starPos u z₁ - P_u)) +
        ε • V_pos))) =
    wRay Q (Φ_chart (cubeSphereProj ρ
      ((1 - ε) • ((1 - s_mid) • (K₁.starPos u z₀ - P_u) + s_mid • (K₁.starPos u z₁ - P_u)) +
        ε • V_neg))) at hConst
  omega


theorem zh_conformed_disk_two_sided_link_hemispheres : WindingEngineSpec →
    PuncturedCubeChartSpec →
    ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ∃ (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
        (dStarVerts : Fin K₁.n → List (Fin K₁.n))
        (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
        ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData :=
by
  classical
  intro hWind hChart N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨hTriUniq, dStarVerts, hFans, hExhaust⟩ :=
    zh_conformed_disk_2d_conformity_and_vertex_fans
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨hSeedExUniq, _, hSpokeCoh, hSharedEdgeSync, hAllReachSeed⟩ :=
    zh_disk_seed_tets_and_edge_sector_coherence
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨puncData, hSepPunc⟩ :=
    zh_vertex_link_hemisphere_separation_and_punctures hWind hChart
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ dStarVerts hConf hFans hSeedExUniq
  obtain ⟨_, _, _, _, _, _, hNodupMap, hTetCard4, _, _, _, hEdgeLink, hSqTri, _, hDVertsIff, _⟩ :=
    hConf

  have hStepSymm : ∀ {u : Fin K₁.n}
      {x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      ZHNonDiskDualStep K₁ DVerts u x y → ZHNonDiskDualStep K₁ DVerts u y x := by
    rintro u x y ⟨hx, hy, hux, huy, hcard, hnotD⟩
    refine ⟨hy, hx, huy, hux, ?_, ?_⟩
    · rwa [Finset.inter_comm]
    · rwa [Finset.inter_comm]

  have hPathSymm : ∀ {u : Fin K₁.n}
      {x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) x y →
      Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) y x := by
    intro u x y hxy
    exact Relation.ReflTransGen.head_induction_on hxy Relation.ReflTransGen.refl
      (fun hstep _ ih => Relation.ReflTransGen.tail ih (hStepSymm hstep))

  have hMaxCases : ∀ u ∈ DVerts,
      max (|(qPos u).1|) (|(qPos u).2|) < 1 ∨ max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
    intro u hu
    obtain ⟨τ, hτ, hu_τ⟩ := (hDVertsIff u).mp hu
    let T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
    have hT_mem : T ∈ dTris.map (fun s => (qPos s.1, qPos s.2.1, qPos s.2.2)) :=
      List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hqu_vert : qPos u ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      rcases hu_τ with rfl | rfl | rfl <;> simp [T]
    have hqu_hull : qPos u ∈ triHull2D T := subset_convexHull ℝ _ hqu_vert
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨T, hT_mem, hqu_hull⟩
    exact lt_or_eq_of_le (max_le hqu_sq.1 hqu_sq.2)

  have hChainPred : ∀ (u : Fin K₁.n) (Q : ℕ → Prop)
      (P : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (∀ k : ℕ, Q (k + 1) → Q k) →
      (∀ k : ℕ, Q (k + 1) →
        Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) (P k) (P (k + 1))) →
      ∀ i j : ℕ, Q i → Q j →
        Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) (P i) (P j) := by
    intro u Q P hDown hAdj
    have hLe : ∀ j i : ℕ, i ≤ j → Q j →
        Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) (P i) (P j) := by
      intro j
      induction j with
      | zero =>
        intro i hi _
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro i hi hQm1
        by_cases heq : i = m + 1
        · subst heq
          exact Relation.ReflTransGen.refl
        · have him : i ≤ m := by omega
          exact (ih i him (hDown m hQm1)).trans (hAdj m hQm1)
    intro i j hQi hQj
    rcases le_total i j with hij | hji
    · exact hLe j i hij hQj
    · exact hPathSymm (hLe i j hji hQi)

  have hAllSeedsConn : ∀ u ∈ DVerts, ∀ (b : Bool),
      ∀ τ_a ∈ dTris, ∀ τ_b ∈ dTris,
      u ∈ dTriFinset τ_a → u ∈ dTriFinset τ_b →
      ∀ t_a t_b,
        IsZHDiskSeedTet K₁ DVerts τ_a b t_a →
        IsZHDiskSeedTet K₁ DVerts τ_b b t_b →
        Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_a t_b := by
    intro u hu b τ_a hτ_a τ_b hτ_b hu_a hu_b t_a t_b ht_a ht_b
    obtain ⟨_, hu_not_zs, hzs_in_D, hFanInt, hFanBdry⟩ := hFans u hu
    obtain ⟨hExInt, hExBdry⟩ := hExhaust u hu
    let zs := dStarVerts u
    rcases hMaxCases u hu with hlt | heq
    · obtain ⟨_, _, hConsec⟩ := hFanInt hlt
      let triAt : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n := fun k =>
        if hk : k < zs.length then Classical.choose (hConsec ⟨k, hk⟩).2 else τ_a
      have hTriAt_spec : ∀ (k : ℕ) (hk : k < zs.length),
          triAt k ∈ dTris ∧
          dTriFinset (triAt k) =
            {u, zs[k]'hk, zs[(k + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))} := by
        intro k hk
        simp only [triAt, hk, ↓reduceDIte]
        exact Classical.choose_spec (hConsec ⟨k, hk⟩).2
      let seedAt : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n := fun k =>
        if hk : k < zs.length then
          Classical.choose (hSeedExUniq (triAt k) (hTriAt_spec k hk).1 b)
        else t_a
      have hSeedAt_spec : ∀ (k : ℕ) (hk : k < zs.length),
          IsZHDiskSeedTet K₁ DVerts (triAt k) b (seedAt k) ∧
          ∀ y, IsZHDiskSeedTet K₁ DVerts (triAt k) b y → y = seedAt k := by
        intro k hk
        simp only [seedAt, hk, ↓reduceDIte]
        exact Classical.choose_spec (hSeedExUniq (triAt k) (hTriAt_spec k hk).1 b)
      have hStepAdj : ∀ k : ℕ, k + 1 < zs.length →
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) (seedAt k) (seedAt (k + 1)) := by
        intro k hk1
        have hk0 : k < zs.length := Nat.lt_of_succ_lt hk1
        let w_mid : Fin K₁.n := zs[k + 1]'hk1
        have hw_mem : w_mid ∈ zs := List.getElem_mem hk1
        have hw_D : w_mid ∈ DVerts := hzs_in_D w_mid hw_mem
        have huw_ne : u ≠ w_mid := by
          intro h
          have hu_mem : u ∈ zs := by simpa only [← h] using hw_mem
          exact hu_not_zs hu_mem
        have hmod_eq : (k + 1) % zs.length = k + 1 := Nat.mod_eq_of_lt hk1
        let i_mod : Fin zs.length := ⟨(k + 1) % zs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hk0)⟩
        let i_k1 : Fin zs.length := ⟨k + 1, hk1⟩
        have hij_fin : i_mod = i_k1 := Fin.ext hmod_eq
        have hget_eq : zs[(k + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk0)) = w_mid :=
          congrArg (fun idx : Fin zs.length => zs[idx.val]'idx.isLt) hij_fin
        have hsub0 : ({u, w_mid} : Finset (Fin K₁.n)) ⊆ dTriFinset (triAt k) := by
          rw [(hTriAt_spec k hk0).2, hget_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        have hsub1 : ({u, w_mid} : Finset (Fin K₁.n)) ⊆ dTriFinset (triAt (k + 1)) := by
          rw [(hTriAt_spec (k + 1) hk1).2]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        exact hSpokeCoh (triAt k) (hTriAt_spec k hk0).1
          (triAt (k + 1)) (hTriAt_spec (k + 1) hk1).1
          u hu w_mid hw_D huw_ne hsub0 hsub1 b
          (seedAt k) (seedAt (k + 1)) (hSeedAt_spec k hk0).1 (hSeedAt_spec (k + 1) hk1).1
      obtain ⟨k_a, hk_a_eq⟩ := hExInt hlt τ_a hτ_a hu_a
      obtain ⟨k_b, hk_b_eq⟩ := hExInt hlt τ_b hτ_b hu_b
      have hτa_eq : τ_a = triAt k_a.val :=
        hTriUniq τ_a hτ_a (triAt k_a.val) (hTriAt_spec k_a.val k_a.isLt).1
          (hk_a_eq.trans (hTriAt_spec k_a.val k_a.isLt).2.symm)
      have hτb_eq : τ_b = triAt k_b.val :=
        hTriUniq τ_b hτ_b (triAt k_b.val) (hTriAt_spec k_b.val k_b.isLt).1
          (hk_b_eq.trans (hTriAt_spec k_b.val k_b.isLt).2.symm)
      have hta_eq : t_a = seedAt k_a.val :=
        (hSeedAt_spec k_a.val k_a.isLt).2 t_a (hτa_eq ▸ ht_a)
      have htb_eq : t_b = seedAt k_b.val :=
        (hSeedAt_spec k_b.val k_b.isLt).2 t_b (hτb_eq ▸ ht_b)
      rw [hta_eq, htb_eq]
      exact hChainPred u (fun k => k < zs.length) seedAt
        (fun _ hk1 => Nat.lt_of_succ_lt hk1) hStepAdj k_a.val k_b.val k_a.isLt k_b.isLt
    · obtain ⟨_, _, hConsec, _⟩ := hFanBdry heq
      let triAt : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n := fun k =>
        if hk : k + 1 < zs.length then Classical.choose (hConsec k hk).2 else τ_a
      have hTriAt_spec : ∀ (k : ℕ) (hk : k + 1 < zs.length),
          triAt k ∈ dTris ∧
          dTriFinset (triAt k) = {u, zs[k]'(Nat.lt_of_succ_lt hk), zs[k + 1]'hk} := by
        intro k hk
        simp only [triAt, hk, ↓reduceDIte]
        exact Classical.choose_spec (hConsec k hk).2
      let seedAt : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n := fun k =>
        if hk : k + 1 < zs.length then
          Classical.choose (hSeedExUniq (triAt k) (hTriAt_spec k hk).1 b)
        else t_a
      have hSeedAt_spec : ∀ (k : ℕ) (hk : k + 1 < zs.length),
          IsZHDiskSeedTet K₁ DVerts (triAt k) b (seedAt k) ∧
          ∀ y, IsZHDiskSeedTet K₁ DVerts (triAt k) b y → y = seedAt k := by
        intro k hk
        simp only [seedAt, hk, ↓reduceDIte]
        exact Classical.choose_spec (hSeedExUniq (triAt k) (hTriAt_spec k hk).1 b)
      have hStepAdj : ∀ k : ℕ, (k + 1) + 1 < zs.length →
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) (seedAt k) (seedAt (k + 1)) := by
        intro k hk2
        have hk1 : k + 1 < zs.length := Nat.lt_of_succ_lt hk2
        let w_mid : Fin K₁.n := zs[k + 1]'hk1
        have hw_mem : w_mid ∈ zs := List.getElem_mem hk1
        have hw_D : w_mid ∈ DVerts := hzs_in_D w_mid hw_mem
        have huw_ne : u ≠ w_mid := by
          intro h
          have hu_mem : u ∈ zs := by simpa only [← h] using hw_mem
          exact hu_not_zs hu_mem
        have hsub0 : ({u, w_mid} : Finset (Fin K₁.n)) ⊆ dTriFinset (triAt k) := by
          rw [(hTriAt_spec k hk1).2]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        have hsub1 : ({u, w_mid} : Finset (Fin K₁.n)) ⊆ dTriFinset (triAt (k + 1)) := by
          rw [(hTriAt_spec (k + 1) hk2).2]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        exact hSpokeCoh (triAt k) (hTriAt_spec k hk1).1
          (triAt (k + 1)) (hTriAt_spec (k + 1) hk2).1
          u hu w_mid hw_D huw_ne hsub0 hsub1 b
          (seedAt k) (seedAt (k + 1)) (hSeedAt_spec k hk1).1 (hSeedAt_spec (k + 1) hk2).1
      obtain ⟨k_a, hk_a, hk_a_eq⟩ := hExBdry heq τ_a hτ_a hu_a
      obtain ⟨k_b, hk_b, hk_b_eq⟩ := hExBdry heq τ_b hτ_b hu_b
      have hτa_eq : τ_a = triAt k_a :=
        hTriUniq τ_a hτ_a (triAt k_a) (hTriAt_spec k_a hk_a).1
          (hk_a_eq.trans (hTriAt_spec k_a hk_a).2.symm)
      have hτb_eq : τ_b = triAt k_b :=
        hTriUniq τ_b hτ_b (triAt k_b) (hTriAt_spec k_b hk_b).1
          (hk_b_eq.trans (hTriAt_spec k_b hk_b).2.symm)
      have hta_eq : t_a = seedAt k_a :=
        (hSeedAt_spec k_a hk_a).2 t_a (hτa_eq ▸ ht_a)
      have htb_eq : t_b = seedAt k_b :=
        (hSeedAt_spec k_b hk_b).2 t_b (hτb_eq ▸ ht_b)
      rw [hta_eq, htb_eq]
      exact hChainPred u (fun k => k + 1 < zs.length) seedAt
        (fun _ hk2 => Nat.lt_of_succ_lt hk2) hStepAdj k_a k_b hk_a hk_b

  have hNoPlusMinus : ∀ u ∈ DVerts,
      ∀ τ_a ∈ dTris, ∀ τ_b ∈ dTris,
      u ∈ dTriFinset τ_a → u ∈ dTriFinset τ_b →
      ∀ t_pos t_neg,
        IsZHDiskSeedTet K₁ DVerts τ_a true t_pos →
        IsZHDiskSeedTet K₁ DVerts τ_b false t_neg →
        ¬ Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_pos t_neg := by
    intro u hu τ_a hτ_a τ_b hτ_b hu_a hu_b t_pos t_neg ht_pos ht_neg hconn
    obtain ⟨τ₀, hτ₀, huτ₀, hSep₀, _⟩ := hSepPunc u hu
    obtain ⟨t_pos0, ht_pos0, _⟩ := hSeedExUniq τ₀ hτ₀ true
    obtain ⟨t_neg0, ht_neg0, _⟩ := hSeedExUniq τ₀ hτ₀ false
    have h1 : Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_pos0 t_pos :=
      hAllSeedsConn u hu true τ₀ hτ₀ τ_a hτ_a huτ₀ hu_a t_pos0 t_pos ht_pos0 ht_pos
    have h2 : Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_neg t_neg0 :=
      hAllSeedsConn u hu false τ_b hτ_b τ₀ hτ₀ hu_b huτ₀ t_neg t_neg0 ht_neg ht_neg0
    exact hSep₀ t_pos0 t_neg0 ht_pos0 ht_neg0 ((h1.trans hconn).trans h2)

  let ZHReachSeed (b : Bool) (u : Fin K₁.n)
      (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) : Prop :=
    ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ t_seed,
      IsZHDiskSeedTet K₁ DVerts τ b t_seed ∧
      Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_seed t

  have hReachExcl : ∀ u ∈ DVerts, ∀ t,
      ZHReachSeed true u t → ZHReachSeed false u t → False := by
    rintro u hu t ⟨τ₁, hτ₁, hu₁, t_s1, hs1, hp1⟩ ⟨τ₂, hτ₂, hu₂, t_s2, hs2, hp2⟩
    exact hNoPlusMinus u hu τ₁ hτ₁ τ₂ hτ₂ hu₁ hu₂ t_s1 t_s2 hs1 hs2
      (hp1.trans (hPathSymm hp2))

  have hReachUniqueBool : ∀ u ∈ DVerts, ∀ t (b₁ b₂ : Bool),
      ZHReachSeed b₁ u t → ZHReachSeed b₂ u t → b₁ = b₂ := by
    intro u hu t b₁ b₂ h1 h2
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hReachExcl u hu t h2 h1)
    · exact False.elim (hReachExcl u hu t h1 h2)
    · rfl

  have hReachCrossVert : ∀ t ∈ K₁.tets, ∀ u ∈ DVerts, ∀ v ∈ DVerts,
      u ∈ tetFinset t → v ∈ tetFinset t →
      ∀ (b₁ b₂ : Bool), ZHReachSeed b₁ u t → ZHReachSeed b₂ v t → b₁ = b₂ := by
    intro t ht u hu v hv hut hvt b₁ b₂ h1 h2
    by_cases huv : u = v
    · subst huv
      exact hReachUniqueBool u hu t b₁ b₂ h1 h2
    · obtain ⟨τ, hτ, b₀, t_seed, huv_τ, hs0, hpu, hpv⟩ :=
        hSharedEdgeSync t ht u hu v hv huv hut hvt
      have hu_τ : u ∈ dTriFinset τ := huv_τ (by simp)
      have hv_τ : v ∈ dTriFinset τ := huv_τ (by simp)
      have h0u : ZHReachSeed b₀ u t := ⟨τ, hτ, hu_τ, t_seed, hs0, hpu⟩
      have h0v : ZHReachSeed b₀ v t := ⟨τ, hτ, hv_τ, t_seed, hs0, hpv⟩
      exact (hReachUniqueBool u hu t b₁ b₀ h1 h0u).trans
        (hReachUniqueBool v hv t b₀ b₂ h0v h2)

  let sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool :=
    fun t => decide (∃ v ∈ DVerts, v ∈ tetFinset t ∧ ZHReachSeed true v t)

  have hSideIff : ∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t →
      ∀ b : Bool, sideOfTet t = b ↔ ZHReachSeed b u t := by
    intro u hu t ht hut b
    obtain ⟨τ_u, hτ_u, hu_τu, b_u, t_su, hsu, hpu⟩ := hAllReachSeed u hu t ht hut
    have hRu : ZHReachSeed b_u u t := ⟨τ_u, hτ_u, hu_τu, t_su, hsu, hpu⟩
    have hSideEq : sideOfTet t = b_u := by
      cases b_u with
      | true =>
        exact decide_eq_true_eq.mpr ⟨u, hu, hut, hRu⟩
      | false =>
        apply decide_eq_false_iff_not.mpr
        rintro ⟨v, hv, hvt, hRv⟩
        have htf : true = false := hReachCrossVert t ht v hv u hu hvt hut true false hRv hRu
        exact Bool.noConfusion htf
    constructor
    · intro hsb
      have hbu : b_u = b := hSideEq.symm.trans hsb
      exact hbu ▸ hRu
    · intro hRb
      exact hSideEq.trans (hReachUniqueBool u hu t b_u b hRu hRb)

  have hTetSetInj : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets,
      tetFinset t_a = tetFinset t_b → t_a = t_b := by
    intro t_a hta t_b htb heq_set
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hta
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htb
    have hi_map : i < (K₁.tets.map tetFinset).length := by simpa using hi
    have hj_map : j < (K₁.tets.map tetFinset).length := by simpa using hj
    have hget_eq : (K₁.tets.map tetFinset)[i]'hi_map = (K₁.tets.map tetFinset)[j]'hj_map := by
      simpa using heq_set
    have hij : i = j := (List.Nodup.getElem_inj_iff hNodupMap).mp hget_eq
    subst hij
    rfl

  refine ⟨sideOfTet, dStarVerts, puncData, ?_, hFans, ?_⟩
  · intro τ hτ b
    have hτ1_mem : τ.1 ∈ dTriFinset τ := by simp [dTriFinset]
    have hτ1_D : τ.1 ∈ DVerts := (hDVertsIff τ.1).mpr ⟨τ, hτ, hτ1_mem⟩
    obtain ⟨t₁, ht₁_seed, ht₁_uniq⟩ := hSeedExUniq τ hτ b
    have ht₁_tets : t₁ ∈ K₁.tets := ht₁_seed.1
    have ht₁_sub : dTriFinset τ ⊆ tetFinset t₁ := ht₁_seed.2.1
    have hτ1_t1 : τ.1 ∈ tetFinset t₁ := ht₁_sub hτ1_mem
    have hside_t1 : sideOfTet t₁ = b :=
      (hSideIff τ.1 hτ1_D t₁ ht₁_tets hτ1_t1 b).mpr
        ⟨τ, hτ, hτ1_mem, t₁, ht₁_seed, Relation.ReflTransGen.refl⟩
    refine ⟨t₁, ⟨ht₁_tets, ht₁_sub, hside_t1, ht₁_seed.2.2⟩, ?_⟩
    rintro t₂ ⟨ht₂_tets, ht₂_sub, _, ht₂_w⟩
    exact ht₁_uniq t₂ ⟨ht₂_tets, ht₂_sub, ht₂_w⟩
  · intro u hu b
    dsimp only
    set lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    obtain ⟨τ₀, hτ₀, huτ₀, _, hPunc_all⟩ := hSepPunc u hu
    obtain ⟨hρ_pos, hσ₀, hqc_bdry, hqc_i0, hη_pos, hqc_eta, hCubeDisj, hAvoidPatch⟩ :=
      hPunc_all b
    have hMemLkB : ∀ t, t ∈ lkB ↔ (t ∈ K₁.tets ∧ u ∈ tetFinset t ∧ sideOfTet t = b) := by
      intro t
      simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hNonDiskInv : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
        (tetFinset t₁ ∩ tetFinset t₂).card = 3 →
        ¬ (tetFinset t₁ ∩ tetFinset t₂ ⊆ DVerts) →
        sideOfTet t₁ = sideOfTet t₂ := by
      intro t₁ ht₁ t₂ ht₂ hut₁ hut₂ hc3 hnotD
      obtain ⟨τ, hτ, huτ, t_s, hs, hp⟩ :=
        (hSideIff u hu t₁ ht₁ hut₁ (sideOfTet t₁)).mp rfl
      have hstep : ZHNonDiskDualStep K₁ DVerts u t₁ t₂ := ⟨ht₁, ht₂, hut₁, hut₂, hc3, hnotD⟩
      exact ((hSideIff u hu t₂ ht₂ hut₂ (sideOfTet t₁)).mpr
        ⟨τ, hτ, huτ, t_s, hs, hp.tail hstep⟩).symm
    refine ⟨?_, hNonDiskInv, ?_, ?_, hρ_pos, hσ₀, hqc_bdry, hqc_i0, hη_pos,
      hqc_eta, hCubeDisj, ?_⟩
    · obtain ⟨t_b0, ht_b0, _⟩ := hSeedExUniq τ₀ hτ₀ b
      have hu_tb0 : u ∈ tetFinset t_b0 := ht_b0.2.1 huτ₀
      have hside_tb0 : sideOfTet t_b0 = b :=
        (hSideIff u hu t_b0 ht_b0.1 hu_tb0 b).mpr
          ⟨τ₀, hτ₀, huτ₀, t_b0, ht_b0, Relation.ReflTransGen.refl⟩
      have hmem_tb0 : t_b0 ∈ lkB := (hMemLkB t_b0).mpr ⟨ht_b0.1, hu_tb0, hside_tb0⟩
      intro hnil
      rw [hnil] at hmem_tb0
      exact List.not_mem_nil hmem_tb0
    · intro t₁ ht₁ t₂ ht₂ hut₁ hut₂ w hw_notD hwt₁ hwt₂
      have huw : u ≠ w := fun h => hw_notD (h ▸ hu)
      let e : Finset (Fin K₁.n) := {u, w}
      have he_card : e.card = 2 := Finset.card_pair huw
      have he_sub1 : e ⊆ tetFinset t₁ := by
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_sub2 : e ⊆ tetFinset t₂ := by
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t₁, ht₁, he_sub1⟩
      have hShare3 : ∀ t_a ∈ K₁.tets, ∀ t_b ∈ K₁.tets, ∀ z : Fin K₁.n,
          z ∉ e → insert z e ⊆ tetFinset t_a → insert z e ⊆ tetFinset t_b →
          sideOfTet t_a = sideOfTet t_b := by
        intro t_a hta t_b htb z hze hfa hfb
        have hf_card : (insert z e).card = 3 := by
          rw [Finset.card_insert_of_notMem hze, he_card]
        have hf_inter : insert z e ⊆ tetFinset t_a ∩ tetFinset t_b :=
          Finset.subset_inter hfa hfb
        have hcard_ge : 3 ≤ (tetFinset t_a ∩ tetFinset t_b).card := by
          rw [← hf_card]
          exact Finset.card_le_card hf_inter
        have hcard_le : (tetFinset t_a ∩ tetFinset t_b).card ≤ 4 := by
          rw [← hTetCard4 t_a hta]
          exact Finset.card_le_card Finset.inter_subset_left
        have hcases : (tetFinset t_a ∩ tetFinset t_b).card = 3 ∨
            (tetFinset t_a ∩ tetFinset t_b).card = 4 := by omega
        rcases hcases with hc3 | hc4
        · have hu_ta : u ∈ tetFinset t_a := hfa (Finset.mem_insert_of_mem (by simp [e]))
          have hu_tb : u ∈ tetFinset t_b := hfb (Finset.mem_insert_of_mem (by simp [e]))
          have hw_inter : w ∈ tetFinset t_a ∩ tetFinset t_b :=
            hf_inter (Finset.mem_insert_of_mem (by simp [e]))
          have hnot_subD : ¬ (tetFinset t_a ∩ tetFinset t_b ⊆ DVerts) :=
            fun hsub => hw_notD (hsub hw_inter)
          exact hNonDiskInv t_a hta t_b htb hu_ta hu_tb hc3 hnot_subD
        · have heq_a : tetFinset t_a ∩ tetFinset t_b = tetFinset t_a :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hTetCard4 t_a hta, hc4])
          have heq_b : tetFinset t_a ∩ tetFinset t_b = tetFinset t_b :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hTetCard4 t_b htb, hc4])
          rw [hTetSetInj t_a hta t_b htb (heq_a.symm.trans heq_b)]
      let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map
        (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
      have hConn_e : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLink e he_card he_simp).1
      have hs1_ne : (tetFinset t₁ \ e).Nonempty := by
        apply Finset.card_pos.mp
        have hadd := Finset.card_sdiff_add_card_eq_card he_sub1
        have hc4 := hTetCard4 t₁ ht₁
        omega
      have hs2_ne : (tetFinset t₂ \ e).Nonempty := by
        apply Finset.card_pos.mp
        have hadd := Finset.card_sdiff_add_card_eq_card he_sub2
        have hc4 := hTetCard4 t₂ ht₂
        omega
      obtain ⟨z₁, hz₁⟩ := hs1_ne
      obtain ⟨z₂, hz₂⟩ := hs2_ne
      have hz₁_lk : z₁ ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tetFinset t₁ \ e, List.mem_map.mpr ⟨t₁, ?_, rfl⟩, hz₁⟩
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨ht₁, he_sub1⟩
      have hz₂_lk : z₂ ∈ lkVerts := by
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tetFinset t₂ \ e, List.mem_map.mpr ⟨t₂, ?_, rfl⟩, hz₂⟩
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨ht₂, he_sub2⟩
      have hWalk := hConn_e.2 z₁ hz₁_lk z₂ hz₂_lk
      have hInd : ∀ z : Fin K₁.n,
          Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) z z₂ →
          ∀ t_cur ∈ K₁.tets, e ⊆ tetFinset t_cur → z ∈ tetFinset t_cur \ e →
          sideOfTet t_cur = sideOfTet t₂ := by
        intro z hRel
        refine Relation.ReflTransGen.head_induction_on hRel ?_ ?_
        · intro t_cur ht_cur he_cur hz₂_cur
          have hz₂_not_e : z₂ ∉ e := (Finset.mem_sdiff.mp hz₂).2
          have hsub_cur : insert z₂ e ⊆ tetFinset t_cur :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hz₂_cur).1, he_cur⟩
          have hsub_2 : insert z₂ e ⊆ tetFinset t₂ :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hz₂).1, he_sub2⟩
          exact hShare3 t_cur ht_cur t₂ ht₂ z₂ hz₂_not_e hsub_cur hsub_2
        · rintro a c ⟨s, hs_mem, ha_s, hc_s⟩ _ ih t_cur ht_cur he_cur ha_cur
          rcases List.mem_map.mp hs_mem with ⟨t_mid, ht_mid_filt, rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq] at ht_mid_filt
          rcases ht_mid_filt with ⟨ht_mid, he_mid⟩
          have ha_not_e : a ∉ e := (Finset.mem_sdiff.mp ha_s).2
          have hsub_cur : insert a e ⊆ tetFinset t_cur :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_cur).1, he_cur⟩
          have hsub_mid : insert a e ⊆ tetFinset t_mid :=
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_s).1, he_mid⟩
          exact (hShare3 t_cur ht_cur t_mid ht_mid a ha_not_e hsub_cur hsub_mid).trans
            (ih t_mid ht_mid he_mid hc_s)
      exact hInd z₁ hWalk t₁ ht₁ he_sub1 hz₁
    · intro t_a hta_lk t_b htb_lk
      obtain ⟨hta_mem, huta, hside_a⟩ := (hMemLkB t_a).mp hta_lk
      obtain ⟨htb_mem, hutb, hside_b⟩ := (hMemLkB t_b).mp htb_lk
      obtain ⟨τ_a, hτ_a, hu_τa, t_sa, hsa, hpa⟩ :=
        (hSideIff u hu t_a hta_mem huta b).mp hside_a
      obtain ⟨τ_b, hτ_b, hu_τb, t_sb, hsb, hpb⟩ :=
        (hSideIff u hu t_b htb_mem hutb b).mp hside_b
      have hSeedMid : Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_sa t_sb :=
        hAllSeedsConn u hu b τ_a hτ_a τ_b hτ_b hu_τa hu_τb t_sa t_sb hsa hsb
      have hRaw : Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) t_a t_b :=
        ((hPathSymm hpa).trans hSeedMid).trans hpb
      have hLift : ∀ x,
          Relation.ReflTransGen (ZHNonDiskDualStep K₁ DVerts u) x t_b →
          x ∈ lkB →
          Relation.ReflTransGen
            (fun x y => x ∈ lkB ∧ y ∈ lkB ∧
              ((tetFinset x ∩ tetFinset y).card = 3 ∧
                ¬ (tetFinset x ∩ tetFinset y ⊆ DVerts))) x t_b := by
        intro x hRel
        refine Relation.ReflTransGen.head_induction_on hRel ?_ ?_
        · intro _
          exact Relation.ReflTransGen.refl
        · intro x₀ c₀ hstep _ ih hx₀_lk
          obtain ⟨_, _, hside_x0⟩ := (hMemLkB x₀).mp hx₀_lk
          have hside_eq := hNonDiskInv x₀ hstep.1 c₀ hstep.2.1
            hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2
          have hc₀_lk : c₀ ∈ lkB :=
            (hMemLkB c₀).mpr ⟨hstep.2.1, hstep.2.2.2.1, hside_eq.symm.trans hside_x0⟩
          exact Relation.ReflTransGen.head
            ⟨hx₀_lk, hc₀_lk, hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩ (ih hc₀_lk)
      exact hLift t_a hRaw hta_lk
    · intro t₁ ht₁_lk w hw
      obtain ⟨ht₁_mem, hut₁, hside₁⟩ := (hMemLkB t₁).mp ht₁_lk
      have hnot_opp : ¬ IsZHDiskSeedTet K₁ DVerts τ₀ (!b) t₁ := by
        intro hopp
        have hside_opp : sideOfTet t₁ = !b :=
          (hSideIff u hu t₁ ht₁_mem hut₁ (!b)).mpr
            ⟨τ₀, hτ₀, huτ₀, t₁, hopp, Relation.ReflTransGen.refl⟩
        rw [hside₁] at hside_opp
        cases b <;> exact Bool.noConfusion hside_opp
      exact hAvoidPatch t₁ ht₁_mem hut₁ hnot_opp w hw


theorem zhcps_single_plane_flag_mesh_split : ∀ (n : ℕ) (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3)
      (T_orig : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
      (V₀ : List (Fin n → ℝ))
      (prevPlanes : List R3) (n_pl : R3)
      (L : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
      (alphas : List (List ℝ)),
      ZHCPSMeshState Φ T_orig V₀ prevPlanes L alphas →
      ZHCPSMeshState Φ T_orig V₀ (n_pl :: prevPlanes)
        (L.flatMap (zhcpsSplitFlagSingle Φ n_pl))
        ((List.finRange V₀.length).map (fun j =>
          zhcpsRefineAux Φ n_pl (V₀[j.val]'j.isLt)
            (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
            (alphas.getD j.val [0]))) :=
by
  classical
  intro n Φ T_orig V₀ prevPlanes n_pl L alphas hState
  
  have hPhi_lin : ∀ z : Fin n → ℝ, Φ z = Φ.linear z + Φ 0 := by
    intro z
    have hz : z = z +ᵥ (0 : Fin n → ℝ) := by simp [vadd_eq_add]
    conv_lhs => rw [hz]
    rw [Φ.map_vadd]
    simp [vadd_eq_add]
  have hPhi_comb2 : ∀ (x y : Fin n → ℝ) (a b : ℝ), a + b = 1 →
      Φ (a • x + b • y) = a • Φ x + b • Φ y := by
    intro x y a b hab
    rw [hPhi_lin (a • x + b • y), hPhi_lin x, hPhi_lin y, map_add, map_smul, map_smul]
    calc a • Φ.linear x + b • Φ.linear y + Φ 0
        = a • Φ.linear x + b • Φ.linear y + (a + b) • Φ 0 := by rw [hab, one_smul]
      _ = a • (Φ.linear x + Φ 0) + b • (Φ.linear y + Φ 0) := by
          rw [add_smul, smul_add, smul_add]; abel
  have hEval_comb2 : ∀ (n_p : R3) (x y : Fin n → ℝ) (a b : ℝ), a + b = 1 →
      zhcpsPlaneEval Φ n_p (a • x + b • y) =
        a * zhcpsPlaneEval Φ n_p x + b * zhcpsPlaneEval Φ n_p y := by
    intro n_p x y a b hab
    dsimp only [zhcpsPlaneEval]
    rw [hPhi_comb2 x y a b hab, inner_add_right, inner_smul_right, inner_smul_right]
  have hPhi_comb3 : ∀ (w₁ w₂ w₃ : Fin n → ℝ) (α₁ α₂ α₃ : ℝ), α₁ + α₂ + α₃ = 1 →
      Φ (α₁ • w₁ + α₂ • w₂ + α₃ • w₃) = α₁ • Φ w₁ + α₂ • Φ w₂ + α₃ • Φ w₃ := by
    intro w₁ w₂ w₃ α₁ α₂ α₃ hsum
    rw [hPhi_lin (α₁ • w₁ + α₂ • w₂ + α₃ • w₃), hPhi_lin w₁, hPhi_lin w₂, hPhi_lin w₃,
      map_add, map_add, map_smul, map_smul, map_smul]
    calc α₁ • Φ.linear w₁ + α₂ • Φ.linear w₂ + α₃ • Φ.linear w₃ + Φ 0
        = α₁ • Φ.linear w₁ + α₂ • Φ.linear w₂ + α₃ • Φ.linear w₃ + (α₁ + α₂ + α₃) • Φ 0 := by
            rw [hsum, one_smul]
      _ = α₁ • (Φ.linear w₁ + Φ 0) + α₂ • (Φ.linear w₂ + Φ 0) + α₃ • (Φ.linear w₃ + Φ 0) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_add]; abel
  have hEval_comb3 : ∀ (n_p : R3) (w₁ w₂ w₃ : Fin n → ℝ) (α₁ α₂ α₃ : ℝ), α₁ + α₂ + α₃ = 1 →
      zhcpsPlaneEval Φ n_p (α₁ • w₁ + α₂ • w₂ + α₃ • w₃) =
        α₁ * zhcpsPlaneEval Φ n_p w₁ + α₂ * zhcpsPlaneEval Φ n_p w₂ +
          α₃ * zhcpsPlaneEval Φ n_p w₃ := by
    intro n_p w₁ w₂ w₃ α₁ α₂ α₃ hsum
    dsimp only [zhcpsPlaneEval]
    rw [hPhi_comb3 w₁ w₂ w₃ α₁ α₂ α₃ hsum, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
  have hZeroPt_symm : ∀ x y : Fin n → ℝ,
      zhcpsEdgeZeroPt Φ n_pl x y = zhcpsEdgeZeroPt Φ n_pl y x := by
    intro x y
    dsimp only [zhcpsEdgeZeroPt]
    set lx := zhcpsPlaneEval Φ n_pl x
    set ly := zhcpsPlaneEval Φ n_pl y
    have h1 : (-lx) / (ly - lx) = lx / (lx - ly) := by
      rw [show ly - lx = -(lx - ly) by ring, neg_div_neg_eq]
    have h2 : (-ly) / (lx - ly) = ly / (ly - lx) := by
      rw [show lx - ly = -(ly - lx) by ring, neg_div_neg_eq]
    rw [h1, h2, add_comm]
  have hOpp_param : ∀ {lx ly : ℝ},
      ((lx < 0 ∧ 0 < ly) ∨ (0 < lx ∧ ly < 0)) →
      lx - ly ≠ 0 ∧ 0 < lx / (lx - ly) ∧ lx / (lx - ly) < 1 ∧
      (-ly) / (lx - ly) = 1 - lx / (lx - ly) := by
    intro lx ly hOpp
    have hsub_ne : lx - ly ≠ 0 := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ht_pos : 0 < lx / (lx - ly) := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos_of_neg_of_neg h1 (by linarith)
      · exact div_pos h1 (by linarith)
    have h1t_eq : (-ly) / (lx - ly) = 1 - lx / (lx - ly) := by
      field_simp [hsub_ne]; ring
    have h1t_pos : 0 < (-ly) / (lx - ly) := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    exact ⟨hsub_ne, ht_pos, by linarith, h1t_eq⟩
  have hZeroPt_props : ∀ {x y : Fin n → ℝ},
      ((zhcpsPlaneEval Φ n_pl x < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl y) ∨
       (0 < zhcpsPlaneEval Φ n_pl x ∧ zhcpsPlaneEval Φ n_pl y < 0)) →
      let z := zhcpsEdgeZeroPt Φ n_pl x y
      zhcpsPlaneEval Φ n_pl z = 0 ∧
      z ∈ openSegment ℝ x y ∧
      z ≠ x ∧ z ≠ y ∧ x ≠ y := by
    intro x y hOpp
    dsimp only
    obtain ⟨hsub_ne, ht_pos, ht_lt1, h1t_eq⟩ := hOpp_param hOpp
    set lx := zhcpsPlaneEval Φ n_pl x
    set ly := zhcpsPlaneEval Φ n_pl y
    set t := lx / (lx - ly)
    have hz_eq : zhcpsEdgeZeroPt Φ n_pl x y = (1 - t) • x + t • y := by
      dsimp only [zhcpsEdgeZeroPt, lx, ly, t]
      rw [h1t_eq]
    have hz_eval : zhcpsPlaneEval Φ n_pl (zhcpsEdgeZeroPt Φ n_pl x y) = 0 := by
      rw [hz_eq, hEval_comb2 n_pl x y (1 - t) t (by ring)]
      change (1 - lx / (lx - ly)) * lx + (lx / (lx - ly)) * ly = 0
      field_simp [hsub_ne]; ring
    have hz_open : zhcpsEdgeZeroPt Φ n_pl x y ∈ openSegment ℝ x y := by
      rw [hz_eq]
      exact ⟨1 - t, t, by linarith, ht_pos, by ring, rfl⟩
    have hlx_ne : lx ≠ 0 := by rcases hOpp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hly_ne : ly ≠ 0 := by rcases hOpp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    refine ⟨hz_eval, hz_open, ?_, ?_, ?_⟩
    · intro hEq; rw [hEq] at hz_eval; exact hlx_ne hz_eval
    · intro hEq; rw [hEq] at hz_eval; exact hly_ne hz_eval
    · intro hEq; apply hsub_ne; dsimp only [lx, ly]; rw [hEq, sub_self]
  
  have hPairEqCases : ∀ {p q u v : Fin n → ℝ}, p ≠ q →
      ({p, q} : Set (Fin n → ℝ)) = {u, v} →
      (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
    intro p q u v hpq hEq
    have hp : p ∈ ({u, v} : Set (Fin n → ℝ)) := hEq ▸ by simp
    have hq : q ∈ ({u, v} : Set (Fin n → ℝ)) := hEq ▸ by simp
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hpq
  have hUndirEdge_iff_mem : ∀ (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
      {x y : Fin n → ℝ}, x ≠ y →
      (zhFlagHasUndirEdge S x y ↔ x ∈ zhFlagTriVerts S ∧ y ∈ zhFlagTriVerts S) := by
    intro S x y hxy
    constructor
    · intro hE
      rcases hE with h1 | h2 | h3
      · have hx : x ∈ ({S.1, S.2.1} : Set _) := h1 ▸ by simp
        have hy : y ∈ ({S.1, S.2.1} : Set _) := h1 ▸ by simp
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        tauto
      · have hx : x ∈ ({S.2.1, S.2.2} : Set _) := h2 ▸ by simp
        have hy : y ∈ ({S.2.1, S.2.2} : Set _) := h2 ▸ by simp
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        tauto
      · have hx : x ∈ ({S.2.2, S.1} : Set _) := h3 ▸ by simp
        have hy : y ∈ ({S.2.2, S.1} : Set _) := h3 ▸ by simp
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        tauto
    · rintro ⟨hx, hy⟩
      simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Set.pair_comm _ _))
      · exact Or.inl (Set.pair_comm _ _)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Set.pair_comm _ _))
      · exact absurd rfl hxy
  have hUndirEdge_congr : ∀ (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
      {x y u v : Fin n → ℝ},
      ({x, y} : Set (Fin n → ℝ)) = {u, v} →
      (zhFlagHasUndirEdge S x y ↔ zhFlagHasUndirEdge S u v) := by
    intro S x y u v hEq
    simp only [zhFlagHasUndirEdge, hEq]
  
  have hMemConvTwo : ∀ {W : Set (Fin n → ℝ)} {x y : Fin n → ℝ} {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (0 < a → x ∈ convexHull ℝ W) →
      (0 < b → y ∈ convexHull ℝ W) →
      a • x + b • y ∈ convexHull ℝ W := by
    intro W x y a b ha hb hab hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy zero_lt_one
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx zero_lt_one
      · exact (convex_convexHull ℝ W) (hx ha_pos) (hy hb_pos) ha hb hab
  have hSubTriConv : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
      {W : Set (Fin n → ℝ)}, W ⊆ zhFlagTriVerts T →
      ∀ z : Fin n → ℝ,
        z ∈ convexHull ℝ W ↔
          ∃ α₁ α₂ α₃ : ℝ,
            0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
            (0 < α₁ → T.1 ∈ W) ∧ (0 < α₂ → T.2.1 ∈ W) ∧ (0 < α₃ → T.2.2 ∈ W) ∧
            z = α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2 := by
    intro T W hW z
    let K : Set (Fin n → ℝ) :=
      {w | ∃ α₁ α₂ α₃ : ℝ,
        0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
        (0 < α₁ → T.1 ∈ W) ∧ (0 < α₂ → T.2.1 ∈ W) ∧ (0 < α₃ → T.2.2 ∈ W) ∧
        w = α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2}
    have hSubK : W ⊆ K := by
      intro w hw
      have hwT := hW hw
      simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
      rcases hwT with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
          fun _ => hw, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
          fun h => absurd h (lt_irrefl 0), fun _ => hw, fun h => absurd h (lt_irrefl 0), by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
          fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hw, by simp⟩
    have hConvK : Convex ℝ K := by
      rintro x ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, hwa₁, hwa₂, hwa₃, rfl⟩
        y ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, hwb₁, hwb₂, hwb₃, rfl⟩ s t hs ht hst
      refine ⟨s * a₁ + t * b₁, s * a₂ + t * b₂, s * a₃ + t * b₃,
        by positivity, by positivity, by positivity,
        by linear_combination s * hasum + t * hbsum + hst, ?_, ?_, ?_, ?_⟩
      · intro hpos
        by_cases ha_pos : 0 < a₁
        · exact hwa₁ ha_pos
        · have hb_pos : 0 < b₁ := by nlinarith
          exact hwb₁ hb_pos
      · intro hpos
        by_cases ha_pos : 0 < a₂
        · exact hwa₂ ha_pos
        · have hb_pos : 0 < b₂ := by nlinarith
          exact hwb₂ hb_pos
      · intro hpos
        by_cases ha_pos : 0 < a₃
        · exact hwa₃ ha_pos
        · have hb_pos : 0 < b₃ := by nlinarith
          exact hwb₃ hb_pos
      · ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    constructor
    · intro hz
      exact convexHull_min hSubK hConvK hz
    · rintro ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hsum, hw₁, hw₂, hw₃, rfl⟩
      rcases eq_or_lt_of_le (add_nonneg hα₂ hα₃) with h23_zero | h23_pos
      · have h2 : α₂ = 0 := by linarith
        have h3 : α₃ = 0 := by linarith
        have h1 : α₁ = 1 := by linarith
        have hα₁_pos : 0 < α₁ := by linarith
        rw [h1, h2, h3]; simp only [one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ W (hw₁ hα₁_pos)
      · let s₂₃ := α₂ + α₃
        have hs₂₃_pos : 0 < s₂₃ := h23_pos
        have hs₂₃_ne : s₂₃ ≠ 0 := ne_of_gt hs₂₃_pos
        let q := (α₂ / s₂₃) • T.2.1 + (α₃ / s₂₃) • T.2.2
        have hq_mem : q ∈ convexHull ℝ W := by
          refine hMemConvTwo (div_nonneg hα₂ (le_of_lt hs₂₃_pos))
            (div_nonneg hα₃ (le_of_lt hs₂₃_pos)) (by field_simp [hs₂₃_ne]; rfl) ?_ ?_
          · intro hpos
            exact subset_convexHull ℝ W (hw₂ ((div_pos_iff_of_pos_right hs₂₃_pos).mp hpos))
          · intro hpos
            exact subset_convexHull ℝ W (hw₃ ((div_pos_iff_of_pos_right hs₂₃_pos).mp hpos))
        have hEq : α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2 = α₁ • T.1 + s₂₃ • q := by
          dsimp only [q]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hs₂₃_ne]; ring
        rw [hEq]
        exact hMemConvTwo hα₁ (le_of_lt hs₂₃_pos) (by dsimp only [s₂₃]; linarith)
          (fun hp => subset_convexHull ℝ W (hw₁ hp)) (fun _ => hq_mem)
  have hTriHull_iff : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin n → ℝ),
      z ∈ zhFlagTriHull T ↔
        ∃ α₁ α₂ α₃ : ℝ,
          0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
          z = α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2 := by
    intro T z
    rw [zhFlagTriHull, hSubTriConv T Set.Subset.rfl z]
    constructor
    · rintro ⟨α₁, α₂, α₃, h1, h2, h3, hs, _, _, _, hz⟩
      exact ⟨α₁, α₂, α₃, h1, h2, h3, hs, hz⟩
    · rintro ⟨α₁, α₂, α₃, h1, h2, h3, hs, hz⟩
      exact ⟨α₁, α₂, α₃, h1, h2, h3, hs,
        fun _ => by simp [zhFlagTriVerts],
        fun _ => by simp [zhFlagTriVerts],
        fun _ => by simp [zhFlagTriVerts], hz⟩
  
  have hCramer : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      ∀ {α₁ α₂ α₃ β₁ β₂ β₃ : ℝ},
        α₁ + α₂ + α₃ = 1 → β₁ + β₂ + β₃ = 1 →
        α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2 = β₁ • T.1 + β₂ • T.2.1 + β₃ • T.2.2 →
        α₁ = β₁ ∧ α₂ = β₂ ∧ α₃ = β₃ := by
    intro T hDet α₁ α₂ α₃ β₁ β₂ β₃ hα hβ hEq
    have hPhiEq : α₁ • Φ T.1 + α₂ • Φ T.2.1 + α₃ • Φ T.2.2 =
        β₁ • Φ T.1 + β₂ • Φ T.2.1 + β₃ • Φ T.2.2 := by
      rw [← hPhi_comb3 T.1 T.2.1 T.2.2 α₁ α₂ α₃ hα,
          ← hPhi_comb3 T.1 T.2.1 T.2.2 β₁ β₂ β₃ hβ, hEq]
    set u₁ := Φ T.1; set u₂ := Φ T.2.1; set u₃ := Φ T.2.2
    have hD_ne : det3Vec u₁ u₂ u₃ ≠ 0 := ne_of_gt hDet
    have hd1 : det3Vec (α₁ • u₁ + α₂ • u₂ + α₃ • u₃) u₂ u₃ =
        det3Vec (β₁ • u₁ + β₂ • u₂ + β₃ • u₃) u₂ u₃ := by rw [hPhiEq]
    have hd2 : det3Vec u₁ (α₁ • u₁ + α₂ • u₂ + α₃ • u₃) u₃ =
        det3Vec u₁ (β₁ • u₁ + β₂ • u₂ + β₃ • u₃) u₃ := by rw [hPhiEq]
    have hd3 : det3Vec u₁ u₂ (α₁ • u₁ + α₂ • u₂ + α₃ • u₃) =
        det3Vec u₁ u₂ (β₁ • u₁ + β₂ • u₂ + β₃ • u₃) := by rw [hPhiEq]
    have hs1 : ∀ a b c : ℝ, det3Vec (a • u₁ + b • u₂ + c • u₃) u₂ u₃ = a * det3Vec u₁ u₂ u₃ := by
      intro a b c; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hs2 : ∀ a b c : ℝ, det3Vec u₁ (a • u₁ + b • u₂ + c • u₃) u₃ = b * det3Vec u₁ u₂ u₃ := by
      intro a b c; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hs3 : ∀ a b c : ℝ, det3Vec u₁ u₂ (a • u₁ + b • u₂ + c • u₃) = c * det3Vec u₁ u₂ u₃ := by
      intro a b c; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hs1, hs1] at hd1
    rw [hs2, hs2] at hd2
    rw [hs3, hs3] at hd3
    exact ⟨mul_right_cancel₀ hD_ne hd1, mul_right_cancel₀ hD_ne hd2, mul_right_cancel₀ hD_ne hd3⟩
  have hTriVerts_dist : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      T.1 ≠ T.2.1 ∧ T.2.1 ≠ T.2.2 ∧ T.2.2 ≠ T.1 := by
    intro T hDet
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have h := hCramer hDet (α₁ := 1) (α₂ := 0) (α₃ := 0) (β₁ := 0) (β₂ := 1) (β₃ := 0)
        (by norm_num) (by norm_num) (by simp [hEq])
      linarith [h.1]
    · intro hEq
      have h := hCramer hDet (α₁ := 0) (α₂ := 1) (α₃ := 0) (β₁ := 0) (β₂ := 0) (β₃ := 1)
        (by norm_num) (by norm_num) (by simp [hEq])
      linarith [h.2.1]
    · intro hEq
      have h := hCramer hDet (α₁ := 0) (α₂ := 0) (α₃ := 1) (β₁ := 1) (β₂ := 0) (β₃ := 0)
        (by norm_num) (by norm_num) (by simp [hEq])
      linarith [h.1]
  have hRot_det : ∀ T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      det3Vec (Φ (zhcpsRotFlagTri T).1) (Φ (zhcpsRotFlagTri T).2.1) (Φ (zhcpsRotFlagTri T).2.2) =
        det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) := by
    intro T; dsimp only [zhcpsRotFlagTri, det3Vec]; ring
  have hRot_verts : ∀ T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      zhFlagTriVerts (zhcpsRotFlagTri T) = zhFlagTriVerts T := by
    intro T; ext z
    simp only [zhFlagTriVerts, zhcpsRotFlagTri, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hRot_hull : ∀ T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ),
      zhFlagTriHull (zhcpsRotFlagTri T) = zhFlagTriHull T := by
    intro T; simp only [zhFlagTriHull, hRot_verts]
  have hExtreme_head : ∀ {T S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      zhFlagTriHull S ⊆ zhFlagTriHull T →
      T.1 ∈ zhFlagTriHull S →
      T.1 ∈ zhFlagTriVerts S := by
    intro T S hDet hSub hMem
    obtain ⟨γ₁, γ₂, γ₃, hγ₁, hγ₂, hγ₃, hγsum, hT1_eq⟩ := (hTriHull_iff S T.1).mp hMem
    have hS1 : S.1 ∈ zhFlagTriHull T := hSub (subset_convexHull ℝ _ (by simp [zhFlagTriVerts]))
    have hS2 : S.2.1 ∈ zhFlagTriHull T := hSub (subset_convexHull ℝ _ (by simp [zhFlagTriVerts]))
    have hS3 : S.2.2 ∈ zhFlagTriHull T := hSub (subset_convexHull ℝ _ (by simp [zhFlagTriVerts]))
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, hS1_eq⟩ := (hTriHull_iff T S.1).mp hS1
    obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, hS2_eq⟩ := (hTriHull_iff T S.2.1).mp hS2
    obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcsum, hS3_eq⟩ := (hTriHull_iff T S.2.2).mp hS3
    have hComb : (1 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2 =
        (γ₁ * a₁ + γ₂ * b₁ + γ₃ * c₁) • T.1 +
        (γ₁ * a₂ + γ₂ * b₂ + γ₃ * c₂) • T.2.1 +
        (γ₁ * a₃ + γ₂ * b₃ + γ₃ * c₃) • T.2.2 := by
      calc (1 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2
          = T.1 := by simp
        _ = γ₁ • S.1 + γ₂ • S.2.1 + γ₃ • S.2.2 := hT1_eq
        _ = _ := by
            rw [hS1_eq, hS2_eq, hS3_eq]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hC := hCramer hDet (by norm_num)
      (by linear_combination γ₁ * hasum + γ₂ * hbsum + γ₃ * hcsum + hγsum) hComb
    have h1 : γ₁ * a₁ + γ₂ * b₁ + γ₃ * c₁ = 1 := hC.1.symm
    have ha1_le : a₁ ≤ 1 := by linarith
    have hb1_le : b₁ ≤ 1 := by linarith
    have hc1_le : c₁ ≤ 1 := by linarith
    rcases lt_or_eq_of_le hγ₁ with hγ₁_pos | hγ₁_zero
    · have ha1_eq : a₁ = 1 := by nlinarith
      have ha2_eq : a₂ = 0 := by linarith
      have ha3_eq : a₃ = 0 := by linarith
      have : S.1 = T.1 := by rw [hS1_eq, ha1_eq, ha2_eq, ha3_eq]; simp
      simp [zhFlagTriVerts, this]
    · rcases lt_or_eq_of_le hγ₂ with hγ₂_pos | hγ₂_zero
      · have hb1_eq : b₁ = 1 := by nlinarith
        have hb2_eq : b₂ = 0 := by linarith
        have hb3_eq : b₃ = 0 := by linarith
        have : S.2.1 = T.1 := by rw [hS2_eq, hb1_eq, hb2_eq, hb3_eq]; simp
        simp [zhFlagTriVerts, this]
      · have hγ₃_pos : 0 < γ₃ := by linarith
        have hc1_eq : c₁ = 1 := by nlinarith
        have hc2_eq : c₂ = 0 := by linarith
        have hc3_eq : c₃ = 0 := by linarith
        have : S.2.2 = T.1 := by rw [hS3_eq, hc1_eq, hc2_eq, hc3_eq]; simp
        simp [zhFlagTriVerts, this]
  have hExtreme_mem : ∀ {T S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)} {p : Fin n → ℝ},
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      p ∈ zhFlagTriVerts T →
      zhFlagTriHull S ⊆ zhFlagTriHull T →
      p ∈ zhFlagTriHull S →
      p ∈ zhFlagTriVerts S := by
    intro T S p hDet hp hSub hpS
    simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hExtreme_head hDet hSub hpS
    · exact hExtreme_head (T := zhcpsRotFlagTri T)
        (by rwa [hRot_det]) (by rwa [hRot_hull]) hpS
    · exact hExtreme_head (T := zhcpsRotFlagTri (zhcpsRotFlagTri T))
        (by rwa [hRot_det, hRot_det]) (by rwa [hRot_hull, hRot_hull]) hpS
  have hHull_not_sub_seg : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      ∀ p q : Fin n → ℝ, ¬ (zhFlagTriHull T ⊆ segment ℝ p q) := by
    intro T hDet p q hSub
    have hm1 : T.1 ∈ segment ℝ p q := hSub (subset_convexHull ℝ _ (by simp [zhFlagTriVerts]))
    have hm2 : T.2.1 ∈ segment ℝ p q := hSub (subset_convexHull ℝ _ (by simp [zhFlagTriVerts]))
    have hm3 : T.2.2 ∈ segment ℝ p q := hSub (subset_convexHull ℝ _ (by simp [zhFlagTriVerts]))
    rcases hm1 with ⟨a₁, b₁, _, _, h1, hv₁⟩
    rcases hm2 with ⟨a₂, b₂, _, _, h2, hv₂⟩
    rcases hm3 with ⟨a₃, b₃, _, _, h3, hv₃⟩
    have hp₁ : Φ T.1 = a₁ • Φ p + (1 - a₁) • Φ q := by
      rw [← hv₁, show b₁ = 1 - a₁ by linarith, hPhi_comb2 p q a₁ (1 - a₁) (by ring)]
    have hp₂ : Φ T.2.1 = a₂ • Φ p + (1 - a₂) • Φ q := by
      rw [← hv₂, show b₂ = 1 - a₂ by linarith, hPhi_comb2 p q a₂ (1 - a₂) (by ring)]
    have hp₃ : Φ T.2.2 = a₃ • Φ p + (1 - a₃) • Φ q := by
      rw [← hv₃, show b₃ = 1 - a₃ by linarith, hPhi_comb2 p q a₃ (1 - a₃) (by ring)]
    have hZero : det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) = 0 := by
      rw [hp₁, hp₂, hp₃]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  have hSubTriInter : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      ∀ {U V : Set (Fin n → ℝ)}, U ⊆ zhFlagTriVerts T → V ⊆ zhFlagTriVerts T →
      convexHull ℝ U ∩ convexHull ℝ V = convexHull ℝ (U ∩ V) := by
    intro T hDet U V hU hV
    apply Set.Subset.antisymm
    · rintro z ⟨hzU, hzV⟩
      obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, hu₁, hu₂, hu₃, hz_a⟩ := (hSubTriConv T hU z).mp hzU
      obtain ⟨b₁, b₂, b₃, _, _, _, hbsum, hv₁, hv₂, hv₃, hz_b⟩ := (hSubTriConv T hV z).mp hzV
      obtain ⟨rfl, rfl, rfl⟩ := hCramer hDet hasum hbsum (hz_a.symm.trans hz_b)
      exact (hSubTriConv T (Set.inter_subset_left.trans hU) z).mpr
        ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum,
         fun hp => ⟨hu₁ hp, hv₁ hp⟩, fun hp => ⟨hu₂ hp, hv₂ hp⟩, fun hp => ⟨hu₃ hp, hv₃ hp⟩, hz_a⟩
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)
  
  have hNoThreeInPair : ∀ {v₁ v₂ v₃ p q : Fin n → ℝ},
      v₁ ≠ v₂ → v₂ ≠ v₃ → v₃ ≠ v₁ →
      v₁ ∈ ({p, q} : Set (Fin n → ℝ)) →
      v₂ ∈ ({p, q} : Set (Fin n → ℝ)) →
      v₃ ∈ ({p, q} : Set (Fin n → ℝ)) → False := by
    intro v₁ v₂ v₃ p q h12 h23 h31 hv₁ hv₂ hv₃
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₁ hv₂ hv₃
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> rcases hv₃ with rfl | rfl <;>
      tauto
  have hCrossFaceBound : ∀ {T₁ T₂ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T₁.1) (Φ T₁.2.1) (Φ T₁.2.2) →
      zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₂ →
      ∃ p q : Fin n → ℝ,
        p ≠ q ∧ zhFlagHasUndirEdge T₁ p q ∧
        zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂ ⊆ ({p, q} : Set (Fin n → ℝ)) := by
    intro T₁ T₂ hDet₁ hNe
    obtain ⟨h12, h23, h31⟩ := hTriVerts_dist hDet₁
    by_cases hv₁ : T₁.1 ∈ zhFlagTriVerts T₂
    · by_cases hv₂ : T₁.2.1 ∈ zhFlagTriVerts T₂
      · by_cases hv₃ : T₁.2.2 ∈ zhFlagTriVerts T₂
        · exfalso; apply hNe
          apply Set.Subset.antisymm
          · intro z hz
            simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · intro z hz
            by_contra hnz
            have hSub2 : zhFlagTriVerts T₁ ⊆ zhFlagTriVerts T₂ \ {z} := by
              intro w hw
              refine ⟨?_, fun hwz => hnz (hwz ▸ hw)⟩
              simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · have hPair : zhFlagTriVerts T₂ \ {T₂.1} ⊆ ({T₂.2.1, T₂.2.2} : Set _) := by
                rintro w ⟨hw, hwz⟩
                simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hwz ⊢
                rcases hw with rfl | rfl | rfl
                · exact absurd rfl hwz
                · exact Or.inl rfl
                · exact Or.inr rfl
              have hAll := hSub2.trans hPair
              exact hNoThreeInPair h12 h23 h31
                (hAll (by simp [zhFlagTriVerts]))
                (hAll (by simp [zhFlagTriVerts]))
                (hAll (by simp [zhFlagTriVerts]))
            · have hPair : zhFlagTriVerts T₂ \ {T₂.2.1} ⊆ ({T₂.1, T₂.2.2} : Set _) := by
                rintro w ⟨hw, hwz⟩
                simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hwz ⊢
                rcases hw with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd rfl hwz
                · exact Or.inr rfl
              have hAll := hSub2.trans hPair
              exact hNoThreeInPair h12 h23 h31
                (hAll (by simp [zhFlagTriVerts]))
                (hAll (by simp [zhFlagTriVerts]))
                (hAll (by simp [zhFlagTriVerts]))
            · have hPair : zhFlagTriVerts T₂ \ {T₂.2.2} ⊆ ({T₂.1, T₂.2.1} : Set _) := by
                rintro w ⟨hw, hwz⟩
                simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hwz ⊢
                rcases hw with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd rfl hwz
              have hAll := hSub2.trans hPair
              exact hNoThreeInPair h12 h23 h31
                (hAll (by simp [zhFlagTriVerts]))
                (hAll (by simp [zhFlagTriVerts]))
                (hAll (by simp [zhFlagTriVerts]))
        · refine ⟨T₁.1, T₁.2.1, h12, Or.inl rfl, ?_⟩
          rintro z ⟨hz1, hz2⟩
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz2 hv₃
      · refine ⟨T₁.2.2, T₁.1, h31, Or.inr (Or.inr rfl), ?_⟩
        rintro z ⟨hz1, hz2⟩
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact absurd hz2 hv₂
        · exact Or.inl rfl
    · refine ⟨T₁.2.1, T₁.2.2, h23, Or.inr (Or.inl rfl), ?_⟩
      rintro z ⟨hz1, hz2⟩
      simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
      rcases hz1 with rfl | rfl | rfl
      · exact absurd hz2 hv₁
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hIntPt_excl : ∀ {T₁ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
      (hDet₁ : 0 < det3Vec (Φ T₁.1) (Φ T₁.2.1) (Φ T₁.2.2))
      {m : Fin n → ℝ} {α₁ α₂ α₃ : ℝ},
      0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
      m = α₁ • T₁.1 + α₂ • T₁.2.1 + α₃ • T₁.2.2 →
      (∀ p q : Fin n → ℝ, zhFlagHasUndirEdge T₁ p q → m ∉ segment ℝ p q) ∧
      (∀ {T₂ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
        zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ =
          convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) →
        zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₂ →
        m ∉ zhFlagTriHull T₂) := by
    intro T₁ hDet₁ m α₁ α₂ α₃ hα₁ hα₂ hα₃ hsum hm
    obtain ⟨h12, h23, h31⟩ := hTriVerts_dist hDet₁
    have hNotSubPair : ∀ {W : Set (Fin n → ℝ)} {p q : Fin n → ℝ},
        W ⊆ zhFlagTriVerts T₁ → W ⊆ ({p, q} : Set (Fin n → ℝ)) →
        m ∉ convexHull ℝ W := by
      intro W p q hWT₁ hWpq hmW
      obtain ⟨b₁, b₂, b₃, _, _, _, hbsum, hw₁, hw₂, hw₃, hm_b⟩ := (hSubTriConv T₁ hWT₁ m).mp hmW
      obtain ⟨rfl, rfl, rfl⟩ := hCramer hDet₁ hsum hbsum (hm.symm.trans hm_b)
      exact hNoThreeInPair h12 h23 h31 (hWpq (hw₁ hα₁)) (hWpq (hw₂ hα₂)) (hWpq (hw₃ hα₃))
    refine ⟨?_, ?_⟩
    · intro p q hEdge hmSeg
      rw [← convexHull_pair] at hmSeg
      have hSub : ({p, q} : Set (Fin n → ℝ)) ⊆ zhFlagTriVerts T₁ := by
        rcases hEdge with h1 | h2 | h3
        · rw [h1]; intro z hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
        · rw [h2]; intro z hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
        · rw [h3]; intro z hz
          simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      exact hNotSubPair hSub Set.Subset.rfl hmSeg
    · intro T₂ hConf hNe hmT₂
      have hmT₁ : m ∈ zhFlagTriHull T₁ :=
        (hTriHull_iff T₁ m).mpr ⟨α₁, α₂, α₃, le_of_lt hα₁, le_of_lt hα₂, le_of_lt hα₃, hsum, hm⟩
      have hmI : m ∈ convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) := by
        rw [← hConf]; exact ⟨hmT₁, hmT₂⟩
      obtain ⟨p, q, _, _, hSub_pq⟩ := hCrossFaceBound hDet₁ hNe
      exact hNotSubPair Set.inter_subset_left hSub_pq hmI
  have hOpenSeg_parent_eq : ∀ {T₁ T₂ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)},
      0 < det3Vec (Φ T₁.1) (Φ T₁.2.1) (Φ T₁.2.2) →
      0 < det3Vec (Φ T₂.1) (Φ T₂.2.1) (Φ T₂.2.2) →
      zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ =
        convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) →
      ∀ {a b c d : Fin n → ℝ},
        a ≠ b → c ≠ d →
        zhFlagHasUndirEdge T₁ a b →
        zhFlagHasUndirEdge T₂ c d →
        (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty →
        ({a, b} : Set (Fin n → ℝ)) = {c, d} := by
    intro T₁ T₂ hDet₁ hDet₂ hConf a b c d hab hcd hE₁ hE₂ ⟨w, hw_ab, hw_cd⟩
    have hab_sub : ({a, b} : Set (Fin n → ℝ)) ⊆ zhFlagTriVerts T₁ := by
      obtain ⟨ha, hb⟩ := (hUndirEdge_iff_mem T₁ hab).mp hE₁
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hcd_sub : ({c, d} : Set (Fin n → ℝ)) ⊆ zhFlagTriVerts T₂ := by
      obtain ⟨hc, hd⟩ := (hUndirEdge_iff_mem T₂ hcd).mp hE₂
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hw_c_ab : w ∈ convexHull ℝ ({a, b} : Set (Fin n → ℝ)) := by
      rw [convexHull_pair]; exact openSegment_subset_segment ℝ a b hw_ab
    have hw_c_cd : w ∈ convexHull ℝ ({c, d} : Set (Fin n → ℝ)) := by
      rw [convexHull_pair]; exact openSegment_subset_segment ℝ c d hw_cd
    have hw_I : w ∈ convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) := by
      rw [← hConf]
      exact ⟨convexHull_mono hab_sub hw_c_ab, convexHull_mono hcd_sub hw_c_cd⟩
    have hw_Icd : w ∈ convexHull ℝ ((zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) ∩ {c, d}) := by
      rw [← hSubTriInter hDet₂ Set.inter_subset_right hcd_sub]
      exact ⟨hw_I, hw_c_cd⟩
    have hSub_T₁ : (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) ∩ ({c, d} : Set _) ⊆ zhFlagTriVerts T₁ :=
      fun _ hz => hz.1.1
    have hw_abcd : w ∈ convexHull ℝ (({a, b} : Set _) ∩ {c, d}) := by
      have hw' : w ∈ convexHull ℝ (({a, b} : Set _) ∩ ((zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) ∩ {c, d})) := by
        rw [← hSubTriInter hDet₁ hab_sub hSub_T₁]
        exact ⟨hw_c_ab, hw_Icd⟩
      refine convexHull_mono ?_ hw'
      rintro z ⟨hz1, ⟨_, hz2⟩⟩
      exact ⟨hz1, hz2⟩
    rcases hw_ab with ⟨r, s, hr, hs, hrs, hw_rs⟩
    have hw_ne_a : w ≠ a := by
      intro hEq
      have hdiff : s • (b - a) = 0 := by
        calc s • (b - a) = (r • a + s • b) - (r + s) • a := by
              rw [smul_sub, add_smul]; abel
          _ = a - a := by rw [hw_rs, hEq, hrs, one_smul]
          _ = 0 := sub_self a
      rcases smul_eq_zero.mp hdiff with hs0 | hba0
      · linarith
      · exact hab (sub_eq_zero.mp hba0).symm
    have hw_ne_b : w ≠ b := by
      intro hEq
      have hdiff : r • (a - b) = 0 := by
        calc r • (a - b) = (r • a + s • b) - (r + s) • b := by
              rw [smul_sub, add_smul]; abel
          _ = b - b := by rw [hw_rs, hEq, hrs, one_smul]
          _ = 0 := sub_self b
      rcases smul_eq_zero.mp hdiff with hr0 | hab0
      · linarith
      · exact hab (sub_eq_zero.mp hab0)
    have ha_cd : a ∈ ({c, d} : Set (Fin n → ℝ)) := by
      by_contra hna
      have hSub_b : ({a, b} : Set _) ∩ {c, d} ⊆ ({b} : Set _) := by
        rintro z ⟨hz1, hz2⟩
        rcases hz1 with rfl | rfl
        · exact absurd hz2 hna
        · rfl
      have hwb : w ∈ convexHull ℝ ({b} : Set _) := convexHull_mono hSub_b hw_abcd
      rw [convexHull_singleton] at hwb
      exact hw_ne_b hwb
    have hb_cd : b ∈ ({c, d} : Set (Fin n → ℝ)) := by
      by_contra hnb
      have hSub_a : ({a, b} : Set _) ∩ {c, d} ⊆ ({a} : Set _) := by
        rintro z ⟨hz1, hz2⟩
        rcases hz1 with rfl | rfl
        · rfl
        · exact absurd hz2 hnb
      have hwa : w ∈ convexHull ℝ ({a} : Set _) := convexHull_mono hSub_a hw_abcd
      rw [convexHull_singleton] at hwa
      exact hw_ne_a hwa
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_cd hb_cd ⊢
    rcases ha_cd with rfl | rfl <;> rcases hb_cd with rfl | rfl
    · exact absurd rfl hab
    · tauto
    · tauto
    · exact absurd rfl hab
  
  have hRefHead : ∀ (a b : Fin n → ℝ) (t₀ : ℝ) (tail : List ℝ),
      ∃ tail' : List ℝ, zhcpsRefineAux Φ n_pl a b (t₀ :: tail) = t₀ :: tail' := by
    intro a b t₀ tail
    cases tail with
    | nil =>
        dsimp only [zhcpsRefineAux]
        split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨[], rfl⟩
    | cons t₁ rest =>
        dsimp only [zhcpsRefineAux]
        split_ifs
        · exact ⟨_ :: zhcpsRefineAux Φ n_pl a b (t₁ :: rest), rfl⟩
        · exact ⟨zhcpsRefineAux Φ n_pl a b (t₁ :: rest), rfl⟩
  have hRefAlpha : ∀ (a b : Fin n → ℝ) (ts : List ℝ),
      ts ≠ [] →
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) →
      (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) →
      (∀ t ∈ ts, 0 ≤ t ∧ t < 1) →
      let ts' := zhcpsRefineAux Φ n_pl a b ts
      ts' ≠ [] ∧
      (∀ h0 : 0 < ts'.length, ts'[0]'h0 = 0) ∧
      (∀ m : ℕ, ∀ hm : m + 1 < ts'.length, ts'[m]'(Nat.lt_of_succ_lt hm) < ts'[m + 1]'hm) ∧
      (∀ t ∈ ts', 0 ≤ t ∧ t < 1) := by
    let StrictChain : List ℝ → Prop := fun xs =>
      ∀ m : ℕ, ∀ hm : m + 1 < xs.length, xs[m]'(Nat.lt_of_succ_lt hm) < xs[m + 1]'hm
    have hStrictCons : ∀ {x y : ℝ} {ys : List ℝ},
        x < y → StrictChain (y :: ys) → StrictChain (x :: y :: ys) := by
      intro x y ys hxy hys m hm
      cases m with
      | zero => exact hxy
      | succ k =>
          have hk : k + 1 < (y :: ys).length := by
            simp only [List.length_cons] at hm ⊢; omega
          exact hys k hk
    intro a b ts hne h0_eq hStrict hBounds
    have hMain : ∀ (xs : List ℝ), xs ≠ [] → StrictChain xs → (∀ t ∈ xs, 0 ≤ t ∧ t < 1) →
        StrictChain (zhcpsRefineAux Φ n_pl a b xs) ∧
        (∀ t ∈ zhcpsRefineAux Φ n_pl a b xs, 0 ≤ t ∧ t < 1) := by
      intro xs
      induction xs with
      | nil => intro h; exact absurd rfl h
      | cons t₀ tail ih =>
          intro _ hSt hBd
          have ht₀_bd : 0 ≤ t₀ ∧ t₀ < 1 := hBd t₀ List.mem_cons_self
          cases tail with
          | nil =>
              dsimp only [zhcpsRefineAux]
              split_ifs with hOpp
              · obtain ⟨_, hlam0, hlam1, _⟩ := hOpp_param hOpp
                set lam := zhcpsPlaneEval Φ n_pl ((1 - t₀) • a + t₀ • b) /
                  (zhcpsPlaneEval Φ n_pl ((1 - t₀) • a + t₀ • b) - zhcpsPlaneEval Φ n_pl b)
                set t_mid := (1 - lam) * t₀ + lam * 1
                have hlt1 : t₀ < t_mid := by dsimp only [t_mid]; nlinarith [ht₀_bd.2]
                have hlt2 : t_mid < 1 := by dsimp only [t_mid]; nlinarith [ht₀_bd.2]
                refine ⟨hStrictCons hlt1 (fun m hm => by simp at hm), ?_⟩
                intro t ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl
                · exact ht₀_bd
                · exact ⟨by linarith [ht₀_bd.1], hlt2⟩
              · refine ⟨fun m hm => by simp at hm, ?_⟩
                intro t ht
                rw [List.mem_singleton.mp ht]
                exact ht₀_bd
          | cons t₁ rest =>
              have ht₀_lt_t₁ : t₀ < t₁ := hSt 0 (by simp)
              have hSt_tail : StrictChain (t₁ :: rest) := fun m hm =>
                hSt (m + 1) (by simp only [List.length_cons] at hm ⊢; omega)
              have hBd_tail : ∀ t ∈ t₁ :: rest, 0 ≤ t ∧ t < 1 := fun t ht =>
                hBd t (List.mem_cons_of_mem t₀ ht)
              obtain ⟨hSt_rec, hBd_rec⟩ := ih (List.cons_ne_nil _ _) hSt_tail hBd_tail
              obtain ⟨tail', hRecEq⟩ := hRefHead a b t₁ rest
              rw [hRecEq] at hSt_rec hBd_rec
              have ht₁_bd : 0 ≤ t₁ ∧ t₁ < 1 := hBd_tail t₁ List.mem_cons_self
              dsimp only [zhcpsRefineAux]
              rw [hRecEq]
              split_ifs with hOpp
              · obtain ⟨_, hlam0, hlam1, _⟩ := hOpp_param hOpp
                set lam := zhcpsPlaneEval Φ n_pl ((1 - t₀) • a + t₀ • b) /
                  (zhcpsPlaneEval Φ n_pl ((1 - t₀) • a + t₀ • b) -
                   zhcpsPlaneEval Φ n_pl ((1 - t₁) • a + t₁ • b))
                set t_mid := (1 - lam) * t₀ + lam * t₁
                have hlt1 : t₀ < t_mid := by dsimp only [t_mid]; nlinarith
                have hlt2 : t_mid < t₁ := by dsimp only [t_mid]; nlinarith
                simp only [List.cons_append, List.nil_append]
                refine ⟨hStrictCons hlt1 (hStrictCons hlt2 hSt_rec), ?_⟩
                intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ht₀_bd
                · rcases List.mem_cons.mp ht' with rfl | ht''
                  · exact ⟨by linarith [ht₀_bd.1], by linarith [ht₁_bd.2]⟩
                  · exact hBd_rec t ht''
              · simp only [List.cons_append, List.nil_append]
                refine ⟨hStrictCons ht₀_lt_t₁ hSt_rec, ?_⟩
                intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ht₀_bd
                · exact hBd_rec t ht'
    obtain ⟨hSt', hBd'⟩ := hMain ts hne hStrict hBounds
    cases ts with
    | nil => exact absurd rfl hne
    | cons t₀ tail =>
        obtain ⟨tail', hEq'⟩ := hRefHead a b t₀ tail
        have ht₀_zero : t₀ = 0 := h0_eq (by simp)
        have hGet0 : ∀ (ys : List ℝ), ys = t₀ :: tail' →
            ∀ h0' : 0 < ys.length, ys[0]'h0' = 0 := by
          rintro _ rfl _; exact ht₀_zero
        dsimp only
        exact ⟨by rw [hEq']; exact List.cons_ne_nil _ _, hGet0 _ hEq', hSt', hBd'⟩
  have hSegZeroEq : ∀ (a b : Fin n → ℝ) (t₀ t₁ : ℝ),
      let w₀ := (1 - t₀) • a + t₀ • b
      let w₁ := (1 - t₁) • a + t₁ • b
      let l₀ := zhcpsPlaneEval Φ n_pl w₀
      let l₁ := zhcpsPlaneEval Φ n_pl w₁
      l₀ - l₁ ≠ 0 →
      let lam := l₀ / (l₀ - l₁)
      let t_mid := (1 - lam) * t₀ + lam * t₁
      (1 - t_mid) • a + t_mid • b = zhcpsEdgeZeroPt Φ n_pl w₀ w₁ := by
    intro a b t₀ t₁ w₀ w₁ l₀ l₁ hne lam t_mid
    dsimp only [zhcpsEdgeZeroPt, w₀, w₁, l₀, l₁, lam, t_mid]
    set x₀ := zhcpsPlaneEval Φ n_pl ((1 - t₀) • a + t₀ • b)
    set x₁ := zhcpsPlaneEval Φ n_pl ((1 - t₁) • a + t₁ • b)
    have hne' : x₀ - x₁ ≠ 0 := hne
    ext coord
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hne']; ring
  have hSegPairs_comm : ∀ (a b : Fin n → ℝ) (ts : List ℝ),
      zhcpsSegPairs a b (zhcpsRefineAux Φ n_pl a b ts) =
        (zhcpsSegPairs a b ts).flatMap (zhcpsSplitSegPair Φ n_pl) := by
    intro a b ts
    induction ts with
    | nil => rfl
    | cons t₀ tail ih =>
        cases tail with
        | nil =>
            dsimp only [zhcpsRefineAux]
            have hRHS : (zhcpsSegPairs a b [t₀]).flatMap (zhcpsSplitSegPair Φ n_pl) =
                zhcpsSplitSegPair Φ n_pl ((1 - t₀) • a + t₀ • b, b) := by
              simp [zhcpsSegPairs]
            rw [hRHS]
            dsimp only [zhcpsSplitSegPair]
            split_ifs with hOpp
            · obtain ⟨hne, _, _, _⟩ := hOpp_param hOpp
              have hb_eq : ((1 - (1 : ℝ)) • a + (1 : ℝ) • b) = b := by simp
              have hMid := hSegZeroEq a b t₀ 1 (by simpa [hb_eq] using hne)
              simp only [hb_eq] at hMid
              simp only [zhcpsSegPairs, hMid, List.cons_append, List.nil_append]
            · rfl
        | cons t₁ rest =>
            obtain ⟨tail', hRecEq⟩ := hRefHead a b t₁ rest
            dsimp only [zhcpsRefineAux]
            rw [hRecEq]
            dsimp only [zhcpsSegPairs]
            rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [← hRecEq, ← ih]
            dsimp only [zhcpsSplitSegPair]
            split_ifs with hOpp
            · obtain ⟨hne, _, _, _⟩ := hOpp_param hOpp
              have hMid := hSegZeroEq a b t₀ t₁ hne
              rw [hRecEq]
              simp only [List.cons_append, List.nil_append, zhcpsSegPairs, hMid]
            · rw [hRecEq]
              simp only [List.cons_append, List.nil_append, zhcpsSegPairs]
  have hFlatBdry_comm : ∀ (V₀ : List (Fin n → ℝ)) (alphas : List (List ℝ)),
      let alphas' := (List.finRange V₀.length).map (fun j =>
        zhcpsRefineAux Φ n_pl (V₀[j.val]'j.isLt)
          (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
          (alphas.getD j.val [0]))
      zhcpsFlatBdryPairs V₀ alphas' =
        (zhcpsFlatBdryPairs V₀ alphas).flatMap (zhcpsSplitSegPair Φ n_pl) := by
    intro V₀ alphas alphas'
    dsimp only [zhcpsFlatBdryPairs]
    rw [List.flatMap_assoc]
    refine List.flatMap_congr (fun j _ => ?_)
    have hj_len : j.val < alphas'.length := by simp [alphas', j.isLt]
    rw [List.getD_eq_getElem _ _ hj_len]
    simp only [alphas', List.getElem_map, List.getElem_finRange]
    exact hSegPairs_comm _ _ _
  have hSplitSeg_props : ∀ {p q : Fin n → ℝ}, p ≠ q →
      let parts := zhcpsSplitSegPair Φ n_pl (p, q)
      (∀ s ∈ parts, s.1 ≠ s.2 ∧ (1 / 2 : ℝ) • s.1 + (1 / 2 : ℝ) • s.2 ∈ openSegment ℝ p q) ∧
      (∀ d₁ d₂ : Fin parts.length, d₁ ≠ d₂ →
        ({(parts[d₁.val]'d₁.isLt).1, (parts[d₁.val]'d₁.isLt).2} : Set (Fin n → ℝ)) ≠
          {(parts[d₂.val]'d₂.isLt).1, (parts[d₂.val]'d₂.isLt).2}) ∧
      (∀ {u v x y : Fin n → ℝ}, ({u, v} : Set (Fin n → ℝ)) = {p, q} →
        ((∃ s ∈ zhcpsSplitSegPair Φ n_pl (u, v), ({x, y} : Set (Fin n → ℝ)) = {s.1, s.2}) ↔
         (∃ s ∈ parts, ({x, y} : Set (Fin n → ℝ)) = {s.1, s.2}))) := by
    intro p q hpq parts
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      dsimp only [parts, zhcpsSplitSegPair] at hs
      split_ifs at hs with hOpp
      · obtain ⟨_, ⟨r, hr_t, hr0, ht0, hrt1, hz_eq⟩, hzp, hzq, _⟩ := hZeroPt_props hOpp
        set z := zhcpsEdgeZeroPt Φ n_pl p q
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · refine ⟨hzp.symm, (1 + r) / 2, hr_t / 2, by linarith, by linarith, by linarith, ?_⟩
          rw [← hz_eq]
          ext coord; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · refine ⟨hzq, r / 2, (1 + hr_t) / 2, by linarith, by linarith, by linarith, ?_⟩
          rw [← hz_eq]
          ext coord; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · rw [List.mem_singleton.mp hs]
        exact ⟨hpq, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    · intro d₁ d₂ hd_ne hSetEq
      by_cases hOpp : (zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
          (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)
      · obtain ⟨_, _, hzp, hzq, _⟩ := hZeroPt_props hOpp
        let z := zhcpsEdgeZeroPt Φ n_pl p q
        have hparts_eq : parts = [(p, z), (z, q)] := by
          dsimp only [parts, zhcpsSplitSegPair, z]
          simp only [hOpp, ↓reduceIte]
        have hNeSet : ({p, z} : Set (Fin n → ℝ)) ≠ {z, q} := by
          intro hEq
          have hp_mem : p ∈ ({z, q} : Set (Fin n → ℝ)) := hEq ▸ by simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem
          rcases hp_mem with h1 | h2
          · exact hzp h1.symm
          · exact hpq h2
        have hlen2 : parts.length = 2 := by rw [hparts_eq]; rfl
        have hd₁_lt : d₁.val < 2 := lt_of_lt_of_eq d₁.isLt hlen2
        have hd₂_lt : d₂.val < 2 := lt_of_lt_of_eq d₂.isLt hlen2
        have hElem : ∀ (k : ℕ) (hk : k < parts.length),
            parts[k]'hk = if k = 0 then (p, z) else (z, q) := by
          intro k hk
          have hk2 : k < 2 := lt_of_lt_of_eq hk hlen2
          simp only [hparts_eq]
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
        rw [hElem d₁.val d₁.isLt, hElem d₂.val d₂.isLt] at hSetEq
        rcases (by omega : d₁.val = 0 ∨ d₁.val = 1) with h1 | h1 <;>
          rcases (by omega : d₂.val = 0 ∨ d₂.val = 1) with h2 | h2
        · exact hd_ne (Fin.ext (h1.trans h2.symm))
        · simp only [h1, h2, one_ne_zero, ↓reduceIte] at hSetEq
          exact hNeSet hSetEq
        · simp only [h1, h2, one_ne_zero, ↓reduceIte] at hSetEq
          exact hNeSet hSetEq.symm
        · exact hd_ne (Fin.ext (h1.trans h2.symm))
      · have hparts_eq : parts = [(p, q)] := by
          dsimp only [parts, zhcpsSplitSegPair]
          simp only [hOpp, ↓reduceIte]
        have hlen1 : parts.length = 1 := by rw [hparts_eq]; rfl
        have hd₁_lt : d₁.val < 1 := lt_of_lt_of_eq d₁.isLt hlen1
        have hd₂_lt : d₂.val < 1 := lt_of_lt_of_eq d₂.isLt hlen1
        exact hd_ne (Fin.ext (by omega))
    · intro u v x y huv
      rcases hPairEqCases hpq huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · dsimp only [parts, zhcpsSplitSegPair]
        have hOpp_iff : ((zhcpsPlaneEval Φ n_pl q < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl p) ∨
            (0 < zhcpsPlaneEval Φ n_pl q ∧ zhcpsPlaneEval Φ n_pl p < 0)) ↔
          ((zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
            (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)) := by tauto
        by_cases hOpp : (zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
            (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)
        · have hOpp' := hOpp_iff.mpr hOpp
          simp only [hOpp, hOpp', ↓reduceIte, hZeroPt_symm q p, List.mem_cons, List.not_mem_nil,
            or_false]
          constructor
          · rintro ⟨s, rfl | rfl, hs⟩
            · exact ⟨(zhcpsEdgeZeroPt Φ n_pl p q, q), Or.inr rfl, hs.trans (Set.pair_comm _ _)⟩
            · exact ⟨(p, zhcpsEdgeZeroPt Φ n_pl p q), Or.inl rfl, hs.trans (Set.pair_comm _ _)⟩
          · rintro ⟨s, rfl | rfl, hs⟩
            · exact ⟨(zhcpsEdgeZeroPt Φ n_pl p q, p), Or.inr rfl, hs.trans (Set.pair_comm _ _)⟩
            · exact ⟨(q, zhcpsEdgeZeroPt Φ n_pl p q), Or.inl rfl, hs.trans (Set.pair_comm _ _)⟩
        · have hOpp' : ¬ ((zhcpsPlaneEval Φ n_pl q < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl p) ∨
              (0 < zhcpsPlaneEval Φ n_pl q ∧ zhcpsPlaneEval Φ n_pl p < 0)) :=
            fun h => hOpp (hOpp_iff.mp h)
          simp only [hOpp, hOpp', ↓reduceIte, List.mem_singleton, exists_eq_left,
            Set.pair_comm q p]
  
  have hNotMemImpEq : ∀ {a b w : Fin n → ℝ} {W : Set (Fin n → ℝ)},
      W ⊆ ({a, b} : Set (Fin n → ℝ)) → a ∉ W → w ∈ convexHull ℝ W → w = b ∧ b ∈ W := by
    intro a b w W hW ha hw
    have hSub_b : W ⊆ ({b} : Set (Fin n → ℝ)) := by
      intro z hz
      rcases hW hz with rfl | rfl
      · exact absurd hz ha
      · rfl
    have hwb : w ∈ convexHull ℝ ({b} : Set (Fin n → ℝ)) := convexHull_mono hSub_b hw
    rw [convexHull_singleton] at hwb
    refine ⟨hwb, ?_⟩
    by_contra hb
    have hEmpty : W = ∅ := by
      ext z; constructor
      · intro hz
        have hzb : z = b := Set.mem_singleton_iff.mp (hSub_b hz)
        exact hb (hzb ▸ hz)
      · exact False.elim
    rw [hEmpty, convexHull_empty] at hw
    exact hw
  have hSubPairInter : ∀ {u v : Fin n → ℝ}, u ≠ v →
      ∀ {W₁ W₂ : Set (Fin n → ℝ)},
        W₁ ⊆ ({u, v} : Set (Fin n → ℝ)) →
        W₂ ⊆ ({u, v} : Set (Fin n → ℝ)) →
        convexHull ℝ W₁ ∩ convexHull ℝ W₂ = convexHull ℝ (W₁ ∩ W₂) := by
    intro u v huv W₁ W₂ hW₁ hW₂
    apply Set.Subset.antisymm
    · rintro w ⟨hw₁, hw₂⟩
      by_cases hu₁ : u ∈ W₁
      · by_cases hv₁ : v ∈ W₁
        · by_cases hu₂ : u ∈ W₂
          · by_cases hv₂ : v ∈ W₂
            · have hEq : W₁ ∩ W₂ = W₁ := by
                ext z; constructor
                · exact fun h => h.1
                · intro hz
                  rcases hW₁ hz with rfl | rfl
                  · exact ⟨hz, hu₂⟩
                  · exact ⟨hz, hv₂⟩
              rwa [hEq]
            · have hW₂' : W₂ ⊆ ({v, u} : Set (Fin n → ℝ)) := by rwa [Set.pair_comm]
              obtain ⟨hw_eq, _⟩ := hNotMemImpEq hW₂' hv₂ hw₂
              rw [hw_eq]
              exact subset_convexHull ℝ _ ⟨hu₁, hu₂⟩
          · obtain ⟨hw_eq, hv₂⟩ := hNotMemImpEq hW₂ hu₂ hw₂
            rw [hw_eq]
            exact subset_convexHull ℝ _ ⟨hv₁, hv₂⟩
        · have hW₁' : W₁ ⊆ ({v, u} : Set (Fin n → ℝ)) := by rwa [Set.pair_comm]
          obtain ⟨hw_eq, _⟩ := hNotMemImpEq hW₁' hv₁ hw₁
          by_cases hu₂ : u ∈ W₂
          · rw [hw_eq]; exact subset_convexHull ℝ _ ⟨hu₁, hu₂⟩
          · obtain ⟨heq, _⟩ := hNotMemImpEq hW₂ hu₂ hw₂
            exact absurd (hw_eq.symm.trans heq) huv
      · obtain ⟨hw_eq, hv₁⟩ := hNotMemImpEq hW₁ hu₁ hw₁
        by_cases hv₂ : v ∈ W₂
        · rw [hw_eq]; exact subset_convexHull ℝ _ ⟨hv₁, hv₂⟩
        · have hW₂' : W₂ ⊆ ({v, u} : Set (Fin n → ℝ)) := by rwa [Set.pair_comm]
          obtain ⟨heq, _⟩ := hNotMemImpEq hW₂' hv₂ hw₂
          exact absurd (heq.symm.trans hw_eq) huv
    · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)
  have hSubSplitInter : ∀ {p q : Fin n → ℝ},
      ((zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
       (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)) →
      let m := zhcpsEdgeZeroPt Φ n_pl p q
      ∀ {W₁ W₂ : Set (Fin n → ℝ)},
        (W₁ ⊆ ({p, m} : Set (Fin n → ℝ)) ∨ W₁ ⊆ ({m, q} : Set (Fin n → ℝ))) →
        (W₂ ⊆ ({p, m} : Set (Fin n → ℝ)) ∨ W₂ ⊆ ({m, q} : Set (Fin n → ℝ))) →
        convexHull ℝ W₁ ∩ convexHull ℝ W₂ = convexHull ℝ (W₁ ∩ W₂) := by
    intro p q hOpp m W₁ W₂ hW₁ hW₂
    obtain ⟨hm_eval, _, hmp, hmq, _⟩ := hZeroPt_props hOpp
    have hCross : ∀ {A B : Set (Fin n → ℝ)},
        A ⊆ ({p, m} : Set (Fin n → ℝ)) →
        B ⊆ ({m, q} : Set (Fin n → ℝ)) →
        convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
      rintro A B hA hB w ⟨hwA, hwB⟩
      have hw_pm : w ∈ segment ℝ p m := by
        rw [← convexHull_pair]; exact convexHull_mono hA hwA
      have hw_mq : w ∈ segment ℝ m q := by
        rw [← convexHull_pair]; exact convexHull_mono hB hwB
      rcases hw_pm with ⟨a₁, b₁, ha₁, hb₁, hab₁, hw₁_eq⟩
      rcases hw_mq with ⟨a₂, b₂, ha₂, hb₂, hab₂, hw₂_eq⟩
      have heval₁ : zhcpsPlaneEval Φ n_pl w = a₁ * zhcpsPlaneEval Φ n_pl p := by
        rw [← hw₁_eq, hEval_comb2 n_pl p m a₁ b₁ hab₁, hm_eval]; ring
      have heval₂ : zhcpsPlaneEval Φ n_pl w = b₂ * zhcpsPlaneEval Φ n_pl q := by
        rw [← hw₂_eq, hEval_comb2 n_pl m q a₂ b₂ hab₂, hm_eval]; ring
      have ha₁_zero : a₁ = 0 := by
        rcases hOpp with ⟨hlp, hlq⟩ | ⟨hlp, hlq⟩ <;> nlinarith [heval₁, heval₂]
      have hb₁_one : b₁ = 1 := by linarith
      have hwm : w = m := by rw [← hw₁_eq, ha₁_zero, hb₁_one]; simp
      rw [hwm] at hwA hwB ⊢
      have hmA : m ∈ A := by
        by_contra hnm
        have hA' : A ⊆ ({m, p} : Set (Fin n → ℝ)) := by rwa [Set.pair_comm]
        obtain ⟨heq, _⟩ := hNotMemImpEq hA' hnm hwA
        exact hmp heq
      have hmB : m ∈ B := by
        by_contra hnm
        obtain ⟨heq, _⟩ := hNotMemImpEq hB hnm hwB
        exact hmq heq
      exact subset_convexHull ℝ _ ⟨hmA, hmB⟩
    rcases hW₁ with h1 | h1 <;> rcases hW₂ with h2 | h2
    · exact hSubPairInter hmp.symm h1 h2
    · apply Set.Subset.antisymm (hCross h1 h2)
      exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right)
    · apply Set.Subset.antisymm
      · intro w ⟨hw1, hw2⟩
        rw [Set.inter_comm]
        exact hCross h2 h1 ⟨hw2, hw1⟩
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)
    · exact hSubPairInter hmq h1 h2
  
  have hLocal : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      let children := zhcpsSplitFlagSingle Φ n_pl T
      children ≠ [] ∧
      (⋃ S ∈ children, zhFlagTriHull S) = zhFlagTriHull T ∧
      (∀ S ∈ children, 0 < det3Vec (Φ S.1) (Φ S.2.1) (Φ S.2.2)) ∧
      (∀ S ∈ children,
        (∀ z ∈ zhFlagTriHull S, zhcpsPlaneEval Φ n_pl z ≤ 0) ∨
        (∀ z ∈ zhFlagTriHull S, 0 ≤ zhcpsPlaneEval Φ n_pl z)) ∧
      (∀ c₁ c₂ : Fin children.length,
        let S₁ := children[c₁.val]'c₁.isLt
        let S₂ := children[c₂.val]'c₂.isLt
        zhFlagTriHull S₁ ∩ zhFlagTriHull S₂ =
          convexHull ℝ (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) ∧
        (c₁ ≠ c₂ → zhFlagTriVerts S₁ ≠ zhFlagTriVerts S₂)) ∧
      (∀ p q : Fin n → ℝ,
        p ≠ q →
        zhFlagHasUndirEdge T p q →
        (∀ S ∈ children,
          let lp := zhcpsPlaneEval Φ n_pl p
          let lq := zhcpsPlaneEval Φ n_pl q
          let m := zhcpsEdgeZeroPt Φ n_pl p q
          (((lp < 0 ∧ 0 < lq) ∨ (0 < lp ∧ lq < 0)) →
            zhFlagTriHull S ∩ segment ℝ p q =
              convexHull ℝ (zhFlagTriVerts S ∩ ({p, m, q} : Set (Fin n → ℝ))) ∧
            (zhFlagTriVerts S ∩ ({p, m, q} : Set (Fin n → ℝ)) ⊆ ({p, m} : Set (Fin n → ℝ)) ∨
             zhFlagTriVerts S ∩ ({p, m, q} : Set (Fin n → ℝ)) ⊆ ({m, q} : Set (Fin n → ℝ)))) ∧
          (¬ ((lp < 0 ∧ 0 < lq) ∨ (0 < lp ∧ lq < 0)) →
            zhFlagTriHull S ∩ segment ℝ p q =
              convexHull ℝ (zhFlagTriVerts S ∩ ({p, q} : Set (Fin n → ℝ))))) ∧
        (∀ s ∈ zhcpsSplitSegPair Φ n_pl (p, q),
          ∃! c : Fin children.length,
            zhFlagHasUndirEdge (children[c.val]'c.isLt) s.1 s.2)) ∧
      (∀ c : Fin children.length, ∀ x y : Fin n → ℝ,
        x ≠ y →
        zhFlagHasUndirEdge (children[c.val]'c.isLt) x y →
        ((∃ α₁ α₂ α₃ : ℝ,
            0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
            (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2) ∧
          ∃! c₂ : Fin children.length,
            c₂ ≠ c ∧ zhFlagHasUndirEdge (children[c₂.val]'c₂.isLt) x y) ∨
        (∃ p q : Fin n → ℝ,
          p ≠ q ∧ zhFlagHasUndirEdge T p q ∧
          ∃ s ∈ zhcpsSplitSegPair Φ n_pl (p, q),
            ({x, y} : Set (Fin n → ℝ)) = {s.1, s.2})) := by
    clear hState
    clear T_orig V₀ prevPlanes L alphas
    clear hPhi_lin hEval_comb2 hPhi_comb3 hMemConvTwo hSubTriConv hRot_verts hExtreme_head
      hExtreme_mem hHull_not_sub_seg hSubTriInter hNoThreeInPair hCrossFaceBound hIntPt_excl
      hOpenSeg_parent_eq hRefHead hRefAlpha hSegZeroEq hSegPairs_comm hFlatBdry_comm
      hSplitSeg_props hNotMemImpEq hSubPairInter hSubSplitInter
    let EdgeSpec (children : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)))
        (p q : Fin n → ℝ) : Prop :=
      (∀ S ∈ children,
        let lp := zhcpsPlaneEval Φ n_pl p
        let lq := zhcpsPlaneEval Φ n_pl q
        let m := zhcpsEdgeZeroPt Φ n_pl p q
        (((lp < 0 ∧ 0 < lq) ∨ (0 < lp ∧ lq < 0)) →
          zhFlagTriHull S ∩ segment ℝ p q =
            convexHull ℝ (zhFlagTriVerts S ∩ ({p, m, q} : Set (Fin n → ℝ))) ∧
          (zhFlagTriVerts S ∩ ({p, m, q} : Set (Fin n → ℝ)) ⊆ ({p, m} : Set (Fin n → ℝ)) ∨
           zhFlagTriVerts S ∩ ({p, m, q} : Set (Fin n → ℝ)) ⊆ ({m, q} : Set (Fin n → ℝ)))) ∧
        (¬ ((lp < 0 ∧ 0 < lq) ∨ (0 < lp ∧ lq < 0)) →
          zhFlagTriHull S ∩ segment ℝ p q =
            convexHull ℝ (zhFlagTriVerts S ∩ ({p, q} : Set (Fin n → ℝ))))) ∧
      (∀ s ∈ zhcpsSplitSegPair Φ n_pl (p, q),
        ∃! c : Fin children.length,
          zhFlagHasUndirEdge (children[c.val]'c.isLt) s.1 s.2)
    let LocalSpec (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
        (children : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
      children ≠ [] ∧
      (⋃ S ∈ children, zhFlagTriHull S) = zhFlagTriHull T ∧
      (∀ S ∈ children, 0 < det3Vec (Φ S.1) (Φ S.2.1) (Φ S.2.2)) ∧
      (∀ S ∈ children,
        (∀ z ∈ zhFlagTriHull S, zhcpsPlaneEval Φ n_pl z ≤ 0) ∨
        (∀ z ∈ zhFlagTriHull S, 0 ≤ zhcpsPlaneEval Φ n_pl z)) ∧
      (∀ c₁ c₂ : Fin children.length,
        let S₁ := children[c₁.val]'c₁.isLt
        let S₂ := children[c₂.val]'c₂.isLt
        zhFlagTriHull S₁ ∩ zhFlagTriHull S₂ =
          convexHull ℝ (zhFlagTriVerts S₁ ∩ zhFlagTriVerts S₂) ∧
        (c₁ ≠ c₂ → zhFlagTriVerts S₁ ≠ zhFlagTriVerts S₂)) ∧
      (∀ p q : Fin n → ℝ, p ≠ q → zhFlagHasUndirEdge T p q → EdgeSpec children p q) ∧
      (∀ c : Fin children.length, ∀ x y : Fin n → ℝ,
        x ≠ y →
        zhFlagHasUndirEdge (children[c.val]'c.isLt) x y →
        ((∃ α₁ α₂ α₃ : ℝ,
            0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
            (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = α₁ • T.1 + α₂ • T.2.1 + α₃ • T.2.2) ∧
          ∃! c₂ : Fin children.length,
            c₂ ≠ c ∧ zhFlagHasUndirEdge (children[c₂.val]'c₂.isLt) x y) ∨
        (∃ p q : Fin n → ℝ,
          p ≠ q ∧ zhFlagHasUndirEdge T p q ∧
          ∃ s ∈ zhcpsSplitSegPair Φ n_pl (p, q),
            ({x, y} : Set (Fin n → ℝ)) = {s.1, s.2}))
    
    have hHullSignLe : ∀ (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
        zhcpsPlaneEval Φ n_pl S.1 ≤ 0 →
        zhcpsPlaneEval Φ n_pl S.2.1 ≤ 0 →
        zhcpsPlaneEval Φ n_pl S.2.2 ≤ 0 →
        ∀ z ∈ zhFlagTriHull S, zhcpsPlaneEval Φ n_pl z ≤ 0 := by
      intro S h1 h2 h3 z hz
      obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, rfl⟩ := (hTriHull_iff S z).mp hz
      rw [hEval_comb3 n_pl S.1 S.2.1 S.2.2 a₁ a₂ a₃ hsum]
      nlinarith
    have hHullSignGe : ∀ (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
        0 ≤ zhcpsPlaneEval Φ n_pl S.1 →
        0 ≤ zhcpsPlaneEval Φ n_pl S.2.1 →
        0 ≤ zhcpsPlaneEval Φ n_pl S.2.2 →
        ∀ z ∈ zhFlagTriHull S, 0 ≤ zhcpsPlaneEval Φ n_pl z := by
      intro S h1 h2 h3 z hz
      obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, rfl⟩ := (hTriHull_iff S z).mp hz
      rw [hEval_comb3 n_pl S.1 S.2.1 S.2.2 a₁ a₂ a₃ hsum]
      nlinarith
    have hMid_congr : ∀ {x y u v : Fin n → ℝ}, x ≠ y →
        ({x, y} : Set (Fin n → ℝ)) = {u, v} →
        (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
      intro x y u v hxy hEq
      rcases hPairEqCases hxy hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    have hSegInter_ge : ∀ (S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))
        {p q : Fin n → ℝ} {W : Set (Fin n → ℝ)},
        W ⊆ segment ℝ p q →
        convexHull ℝ (zhFlagTriVerts S ∩ W) ⊆ zhFlagTriHull S ∩ segment ℝ p q := by
      intro S p q W hW
      exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_min (Set.inter_subset_right.trans hW) (convex_segment p q))
    have hPairSubSeg : ∀ p q : Fin n → ℝ,
        ({p, q} : Set (Fin n → ℝ)) ⊆ segment ℝ p q := by
      intro p q z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have hTripleSubSeg : ∀ {p q m : Fin n → ℝ}, m ∈ segment ℝ p q →
        ({p, m, q} : Set (Fin n → ℝ)) ⊆ segment ℝ p q := by
      intro p q m hm z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact hm
      · exact right_mem_segment ℝ _ _
    have hSegInter_full : ∀ {S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)} {p q : Fin n → ℝ},
        p ∈ zhFlagTriVerts S → q ∈ zhFlagTriVerts S →
        zhFlagTriHull S ∩ segment ℝ p q =
          convexHull ℝ (zhFlagTriVerts S ∩ ({p, q} : Set (Fin n → ℝ))) := by
      intro S p q hp hq
      apply Set.Subset.antisymm _ (hSegInter_ge S (hPairSubSeg p q))
      intro z ⟨_, hzSeg⟩
      rw [← convexHull_pair] at hzSeg
      refine convexHull_mono ?_ hzSeg
      intro w hw
      rcases hw with rfl | rfl
      · exact ⟨hp, by simp⟩
      · exact ⟨hq, by simp⟩
    have hUniqueFin2_0 : ∀ {P : Fin 2 → Prop}, P 0 → ¬ P 1 → ∃! c : Fin 2, P c := by
      intro P h0 h1; refine ⟨0, h0, fun c hc => ?_⟩; fin_cases c <;> tauto
    have hUniqueFin2_1 : ∀ {P : Fin 2 → Prop}, ¬ P 0 → P 1 → ∃! c : Fin 2, P c := by
      intro P h0 h1; refine ⟨1, h1, fun c hc => ?_⟩; fin_cases c <;> tauto
    have hUniqueFin3_0 : ∀ {P : Fin 3 → Prop}, P 0 → ¬ P 1 → ¬ P 2 → ∃! c : Fin 3, P c := by
      intro P h0 h1 h2; refine ⟨0, h0, fun c hc => ?_⟩; fin_cases c <;> tauto
    have hUniqueFin3_1 : ∀ {P : Fin 3 → Prop}, ¬ P 0 → P 1 → ¬ P 2 → ∃! c : Fin 3, P c := by
      intro P h0 h1 h2; refine ⟨1, h1, fun c hc => ?_⟩; fin_cases c <;> tauto
    have hUniqueFin3_2 : ∀ {P : Fin 3 → Prop}, ¬ P 0 → ¬ P 1 → P 2 → ∃! c : Fin 3, P c := by
      intro P h0 h1 h2; refine ⟨2, h2, fun c hc => ?_⟩; fin_cases c <;> tauto
    have hEdgeSpec_swap : ∀ {children : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))}
        {p q : Fin n → ℝ},
        EdgeSpec children p q → EdgeSpec children q p := by
      intro children p q ⟨hInter, hOwn⟩
      have hOpp_iff : ((zhcpsPlaneEval Φ n_pl q < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl p) ∨
          (0 < zhcpsPlaneEval Φ n_pl q ∧ zhcpsPlaneEval Φ n_pl p < 0)) ↔
        ((zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
          (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)) := by tauto
      refine ⟨?_, ?_⟩
      · intro S hS
        obtain ⟨hSp, hUnsp⟩ := hInter S hS
        dsimp only
        rw [hZeroPt_symm q p, segment_symm ℝ q p]
        have hSet3 : ({q, zhcpsEdgeZeroPt Φ n_pl p q, p} : Set (Fin n → ℝ)) =
            {p, zhcpsEdgeZeroPt Φ n_pl p q, q} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hSet3, Set.pair_comm q (zhcpsEdgeZeroPt Φ n_pl p q),
            Set.pair_comm (zhcpsEdgeZeroPt Φ n_pl p q) p, Set.pair_comm q p]
        refine ⟨fun h => ?_, fun h => hUnsp (fun hp => h (hOpp_iff.mpr hp))⟩
        obtain ⟨heq, hsub⟩ := hSp (hOpp_iff.mp h)
        exact ⟨heq, hsub.symm⟩
      · intro s hs
        dsimp only [zhcpsSplitSegPair] at hs
        by_cases hOpp : (zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
            (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)
        · have hOpp' := hOpp_iff.mpr hOpp
          simp only [hOpp', ↓reduceIte, hZeroPt_symm q p, List.mem_cons, List.not_mem_nil,
            or_false] at hs
          rcases hs with rfl | rfl
          · have hs' : (zhcpsEdgeZeroPt Φ n_pl p q, q) ∈ zhcpsSplitSegPair Φ n_pl (p, q) := by
              simp [zhcpsSplitSegPair, hOpp]
            obtain ⟨c, hc, huniq⟩ := hOwn _ hs'
            exact ⟨c, (hUndirEdge_congr _ (Set.pair_comm _ _)).mpr hc,
              fun c' hc' => huniq c' ((hUndirEdge_congr _ (Set.pair_comm _ _)).mp hc')⟩
          · have hs' : (p, zhcpsEdgeZeroPt Φ n_pl p q) ∈ zhcpsSplitSegPair Φ n_pl (p, q) := by
              simp [zhcpsSplitSegPair, hOpp]
            obtain ⟨c, hc, huniq⟩ := hOwn _ hs'
            exact ⟨c, (hUndirEdge_congr _ (Set.pair_comm _ _)).mpr hc,
              fun c' hc' => huniq c' ((hUndirEdge_congr _ (Set.pair_comm _ _)).mp hc')⟩
        · have hOpp' : ¬ ((zhcpsPlaneEval Φ n_pl q < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl p) ∨
              (0 < zhcpsPlaneEval Φ n_pl q ∧ zhcpsPlaneEval Φ n_pl p < 0)) :=
            fun h => hOpp (hOpp_iff.mp h)
          simp only [hOpp', ↓reduceIte, List.mem_singleton] at hs
          subst hs
          have hs' : (p, q) ∈ zhcpsSplitSegPair Φ n_pl (p, q) := by
            simp [zhcpsSplitSegPair, hOpp]
          obtain ⟨c, hc, huniq⟩ := hOwn _ hs'
          exact ⟨c, (hUndirEdge_congr _ (Set.pair_comm _ _)).mpr hc,
            fun c' hc' => huniq c' ((hUndirEdge_congr _ (Set.pair_comm _ _)).mp hc')⟩
    have hEdgeSpec_of_three : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
        {children : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))},
        EdgeSpec children T.1 T.2.1 →
        EdgeSpec children T.2.1 T.2.2 →
        EdgeSpec children T.2.2 T.1 →
        ∀ p q : Fin n → ℝ, p ≠ q → zhFlagHasUndirEdge T p q → EdgeSpec children p q := by
      intro T children h12 h23 h31 p q hpq hEdge
      rcases hEdge with h1 | h2 | h3
      · rcases hPairEqCases hpq h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h12
        · exact hEdgeSpec_swap h12
      · rcases hPairEqCases hpq h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h23
        · exact hEdgeSpec_swap h23
      · rcases hPairEqCases hpq h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h31
        · exact hEdgeSpec_swap h31
    
    have hRot_edge : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) (p q : Fin n → ℝ),
        zhFlagHasUndirEdge (zhcpsRotFlagTri T) p q ↔ zhFlagHasUndirEdge T p q := by
      intro T p q
      simp only [zhFlagHasUndirEdge, zhcpsRotFlagTri]
      tauto
    have hRot_spec : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)}
        {children : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))},
        LocalSpec (zhcpsRotFlagTri T) children → LocalSpec T children := by
      intro T children ⟨hne, hUnion, hDetC, hSignC, hConfC, hEdgeC, hDichC⟩
      refine ⟨hne, by rwa [hRot_hull] at hUnion, hDetC, hSignC, hConfC, ?_, ?_⟩
      · intro p q hpq hE
        exact hEdgeC p q hpq ((hRot_edge T p q).mpr hE)
      · intro c x y hxy hE
        rcases hDichC c x y hxy hE with ⟨⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, hmid⟩, huniq⟩ |
          ⟨p, q, hpq, hEpq, hs⟩
        · left
          refine ⟨⟨a₃, a₁, a₂, ha₃, ha₁, ha₂, by linarith, ?_⟩, huniq⟩
          rw [hmid]; dsimp only [zhcpsRotFlagTri]; abel
        · exact Or.inr ⟨p, q, hpq, (hRot_edge T p q).mp hEpq, hs⟩
    
    have hBranch0 : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
        0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
        ((zhcpsPlaneEval Φ n_pl T.1 ≤ 0 ∧ zhcpsPlaneEval Φ n_pl T.2.1 ≤ 0 ∧
            zhcpsPlaneEval Φ n_pl T.2.2 ≤ 0) ∨
         (0 ≤ zhcpsPlaneEval Φ n_pl T.1 ∧ 0 ≤ zhcpsPlaneEval Φ n_pl T.2.1 ∧
            0 ≤ zhcpsPlaneEval Φ n_pl T.2.2)) →
        LocalSpec T [T] := by
      intro T hDet hSign
      have hNoOpp : ∀ {p q : Fin n → ℝ},
          p ∈ zhFlagTriVerts T → q ∈ zhFlagTriVerts T →
          ¬ ((zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
             (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)) := by
        intro p q hp hq hOpp
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hSign with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ <;>
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      refine ⟨List.cons_ne_nil _ _, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro S hS; rw [List.mem_singleton.mp hS]; exact hDet
      · intro S hS; rw [List.mem_singleton.mp hS]
        rcases hSign with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
        · exact Or.inl (hHullSignLe T hA hB hC)
        · exact Or.inr (hHullSignGe T hA hB hC)
      · intro c₁ c₂
        fin_cases c₁; fin_cases c₂
        exact ⟨by simp [zhFlagTriHull], fun h => absurd rfl h⟩
      · intro p q hpq hEdge
        obtain ⟨hp, hq⟩ := (hUndirEdge_iff_mem T hpq).mp hEdge
        have hNO := hNoOpp hp hq
        refine ⟨?_, ?_⟩
        · intro S hS; rw [List.mem_singleton.mp hS]
          exact ⟨fun h => absurd h hNO, fun _ => hSegInter_full hp hq⟩
        · intro s hs
          simp only [zhcpsSplitSegPair, hNO, ↓reduceIte, List.mem_singleton] at hs
          subst hs
          exact ⟨0, hEdge, fun c _ => by fin_cases c; rfl⟩
      · intro c x y hxy hEdge
        fin_cases c
        dsimp only [List.getElem_cons_zero] at hEdge
        obtain ⟨hx, hy⟩ := (hUndirEdge_iff_mem T hxy).mp hEdge
        have hNO := hNoOpp hx hy
        exact Or.inr ⟨x, y, hxy, hEdge, (x, y), by simp [zhcpsSplitSegPair, hNO], rfl⟩
    
    have hCase1 : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
        0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
        zhcpsPlaneEval Φ n_pl T.1 = 0 →
        ((zhcpsPlaneEval Φ n_pl T.2.1 < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl T.2.2) ∨
         (0 < zhcpsPlaneEval Φ n_pl T.2.1 ∧ zhcpsPlaneEval Φ n_pl T.2.2 < 0)) →
        LocalSpec T (zhcpsCutCase1Head Φ n_pl T) := by
      rintro ⟨A, B, C⟩ hDet hlA hOppBC
      dsimp only at hDet hlA hOppBC ⊢
      obtain ⟨hBC_sub_ne, ht_pos, ht_lt1, h1t_eq⟩ := hOpp_param hOppBC
      set P := zhcpsEdgeZeroPt Φ n_pl B C
      have hP_eq : P =
          (1 - zhcpsPlaneEval Φ n_pl B / (zhcpsPlaneEval Φ n_pl B - zhcpsPlaneEval Φ n_pl C)) • B +
          (zhcpsPlaneEval Φ n_pl B / (zhcpsPlaneEval Φ n_pl B - zhcpsPlaneEval Φ n_pl C)) • C := by
        dsimp only [P, zhcpsEdgeZeroPt]; rw [h1t_eq]
      generalize zhcpsPlaneEval Φ n_pl B / (zhcpsPlaneEval Φ n_pl B - zhcpsPlaneEval Φ n_pl C) = t
        at ht_pos ht_lt1 hP_eq
      have h1t_pos : 0 < 1 - t := by linarith
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
      obtain ⟨hP_eval, hP_open, hPB, hPC, hBC_ne⟩ := hZeroPt_props hOppBC
      have hP_seg : P ∈ segment ℝ B C := openSegment_subset_segment ℝ B C hP_open
      have hBaryNe : ∀ {u v : Fin n → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ},
          a₁ + a₂ + a₃ = 1 → b₁ + b₂ + b₃ = 1 →
          u = a₁ • A + a₂ • B + a₃ • C →
          v = b₁ • A + b₂ • B + b₃ • C →
          (a₁ ≠ b₁ ∨ a₂ ≠ b₂ ∨ a₃ ≠ b₃) → u ≠ v := by
        intro u v a₁ a₂ a₃ b₁ b₂ b₃ ha hb hu hv hne hEq
        obtain ⟨e1, e2, e3⟩ := hCramer (T := (A, B, C)) hDet ha hb (hu ▸ hv ▸ hEq)
        rcases hne with h | h | h <;> exact h ‹_›
      have hAB : A ≠ B := (hTriVerts_dist (T := (A, B, C)) hDet).1
      have hCA : C ≠ A := (hTriVerts_dist (T := (A, B, C)) hDet).2.2
      have hAC : A ≠ C := hCA.symm
      have hAP : A ≠ P := hBaryNe (a₁ := 1) (a₂ := 0) (a₃ := 0) (b₁ := 0) (b₂ := 1 - t) (b₃ := t)
        (by ring) (by ring) (by simp) (by rw [hP_eq]; simp) (Or.inl one_ne_zero)
      set T₁ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (A, B, P)
      set T₂ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (A, P, C)
      have hChildren_eq : zhcpsCutCase1Head Φ n_pl (A, B, C) = [T₁, T₂] := rfl
      have hPhiP : Φ P = (1 - t) • Φ B + t • Φ C := by
        rw [hP_eq]; exact hPhi_comb2 B C (1 - t) t (by ring)
      have hDet₁ : 0 < det3Vec (Φ T₁.1) (Φ T₁.2.1) (Φ T₁.2.2) := by
        have hEq : det3Vec (Φ A) (Φ B) (Φ P) = t * det3Vec (Φ A) (Φ B) (Φ C) := by
          rw [hPhiP]; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        dsimp only [T₁]; rw [hEq]; exact mul_pos ht_pos hDet
      have hDet₂ : 0 < det3Vec (Φ T₂.1) (Φ T₂.2.1) (Φ T₂.2.2) := by
        have hEq : det3Vec (Φ A) (Φ P) (Φ C) = (1 - t) * det3Vec (Φ A) (Φ B) (Φ C) := by
          rw [hPhiP]; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        dsimp only [T₂]; rw [hEq]; exact mul_pos h1t_pos hDet
      
      have hHull₁ : ∀ z : Fin n → ℝ, z ∈ zhFlagTriHull T₁ ↔
          ∃ αA αB αC : ℝ, 0 ≤ αA ∧ 0 ≤ αB ∧ 0 ≤ αC ∧ αA + αB + αC = 1 ∧
            (1 - t) * αC ≤ t * αB ∧ z = αA • A + αB • B + αC • C := by
        intro z; rw [hTriHull_iff T₁ z]; dsimp only [T₁]
        constructor
        · rintro ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, husum, rfl⟩
          refine ⟨u₁, u₂ + (1 - t) * u₃, t * u₃, hu₁, by positivity, by positivity,
            by linear_combination husum, by nlinarith, ?_⟩
          rw [hP_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · rintro ⟨αA, αB, αC, hαA, hαB, hαC, hsum, hineq, rfl⟩
          refine ⟨αA, (t * αB - (1 - t) * αC) / t, αC / t, hαA,
            div_nonneg (by linarith) (le_of_lt ht_pos), div_nonneg hαC (le_of_lt ht_pos),
            by field_simp [ht_ne]; linear_combination t * hsum, ?_⟩
          rw [hP_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ht_ne]; ring
      have hHull₂ : ∀ z : Fin n → ℝ, z ∈ zhFlagTriHull T₂ ↔
          ∃ αA αB αC : ℝ, 0 ≤ αA ∧ 0 ≤ αB ∧ 0 ≤ αC ∧ αA + αB + αC = 1 ∧
            t * αB ≤ (1 - t) * αC ∧ z = αA • A + αB • B + αC • C := by
        intro z; rw [hTriHull_iff T₂ z]; dsimp only [T₂]
        constructor
        · rintro ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hvsum, rfl⟩
          refine ⟨v₁, (1 - t) * v₂, t * v₂ + v₃, hv₁, by positivity, by positivity,
            by linear_combination hvsum, by nlinarith, ?_⟩
          rw [hP_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · rintro ⟨αA, αB, αC, hαA, hαB, hαC, hsum, hineq, rfl⟩
          refine ⟨αA, αB / (1 - t), ((1 - t) * αC - t * αB) / (1 - t), hαA,
            div_nonneg hαB (le_of_lt h1t_pos), div_nonneg (by linarith) (le_of_lt h1t_pos),
            by field_simp [h1t_ne]; linear_combination (1 - t) * hsum, ?_⟩
          rw [hP_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [h1t_ne]; ring
      rw [hChildren_eq]
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      
      · apply Set.Subset.antisymm
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_or_left,
            Set.iUnion_iUnion_eq_left]
          refine Set.union_subset (fun z hz => ?_) (fun z hz => ?_)
          · obtain ⟨αA, αB, αC, h1, h2, h3, hs, _, hz_eq⟩ := (hHull₁ z).mp hz
            exact (hTriHull_iff (A, B, C) z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hz_eq⟩
          · obtain ⟨αA, αB, αC, h1, h2, h3, hs, _, hz_eq⟩ := (hHull₂ z).mp hz
            exact (hTriHull_iff (A, B, C) z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hz_eq⟩
        · intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_or_left,
            Set.iUnion_iUnion_eq_left, Set.mem_union]
          obtain ⟨αA, αB, αC, h1, h2, h3, hs, hz_eq⟩ := (hTriHull_iff (A, B, C) z).mp hz
          rcases le_total ((1 - t) * αC) (t * αB) with hle | hge
          · exact Or.inl ((hHull₁ z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hle, hz_eq⟩)
          · exact Or.inr ((hHull₂ z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hge, hz_eq⟩)
      
      · intro S hS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact hDet₁
        · exact hDet₂
      
      · intro S hS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · rcases hOppBC with ⟨hlB_neg, _⟩ | ⟨hlB_pos, _⟩
          · exact Or.inl (hHullSignLe T₁ (le_of_eq hlA) (le_of_lt hlB_neg) (le_of_eq hP_eval))
          · exact Or.inr (hHullSignGe T₁ (le_of_eq hlA.symm) (le_of_lt hlB_pos) (le_of_eq hP_eval.symm))
        · rcases hOppBC with ⟨_, hlC_pos⟩ | ⟨_, hlC_neg⟩
          · exact Or.inr (hHullSignGe T₂ (le_of_eq hlA.symm) (le_of_eq hP_eval.symm) (le_of_lt hlC_pos))
          · exact Or.inl (hHullSignLe T₂ (le_of_eq hlA) (le_of_eq hP_eval) (le_of_lt hlC_neg))
      
      · have hInter12 : zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂ = ({A, P} : Set (Fin n → ℝ)) := by
          ext z
          simp only [T₁, T₂, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · exact Or.inl rfl
            · rcases h2 with h | h | h
              · exact absurd h.symm hAB
              · exact absurd h hPB.symm
              · exact absurd h hBC_ne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        have hHullInter12 : zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ =
            convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) := by
          apply Set.Subset.antisymm
          · rw [hInter12, convexHull_pair]
            rintro z ⟨hz₁, hz₂⟩
            obtain ⟨aA, aB, aC, haA, haB, haC, hasum, hle1, hza⟩ := (hHull₁ z).mp hz₁
            obtain ⟨bA, bB, bC, _, _, _, hbsum, hle2, hzb⟩ := (hHull₂ z).mp hz₂
            obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet hasum hbsum (hza.symm.trans hzb)
            have hEq : (1 - t) * aC = t * aB := le_antisymm hle1 hle2
            refine ⟨aA, 1 - aA, haA, by linarith, by ring, ?_⟩
            have haB_eq : aB = (1 - t) * (1 - aA) := by linear_combination (1 - t) * hasum - hEq
            have haC_eq : aC = t * (1 - aA) := by linear_combination t * hasum + hEq
            rw [hza, hP_eq, haB_eq, haC_eq]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
              (convexHull_mono Set.inter_subset_right)
        have hNe12 : zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₂ := by
          intro hEq
          have hB_mem : B ∈ zhFlagTriVerts T₂ := hEq ▸ by simp [T₁, zhFlagTriVerts]
          simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB_mem
          rcases hB_mem with h | h | h
          · exact hAB h.symm
          · exact hPB h.symm
          · exact hBC_ne h
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
        match i₁, i₂ with
        | 0, 0 => exact ⟨by simp [zhFlagTriHull], fun h => absurd rfl h⟩
        | 0, 1 => exact ⟨hHullInter12, fun _ => hNe12⟩
        | 1, 0 =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨by rw [Set.inter_comm, Set.inter_comm (zhFlagTriVerts T₂)]; exact hHullInter12,
              fun _ => hNe12.symm⟩
        | 1, 1 => exact ⟨by simp [zhFlagTriHull], fun h => absurd rfl h⟩
        | k + 2, _ => simp at hi₁
        | _, k + 2 => simp at hi₂
      
      · refine hEdgeSpec_of_three (T := (A, B, C)) ?_ ?_ ?_
        
        · have hNoOppAB : ¬ ((zhcpsPlaneEval Φ n_pl A < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl B) ∨
              (0 < zhcpsPlaneEval Φ n_pl A ∧ zhcpsPlaneEval Φ n_pl B < 0)) := by
            rw [hlA]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl 0 h
          refine ⟨?_, ?_⟩
          · intro S hS
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
            refine ⟨fun h => absurd h hNoOppAB, fun _ => ?_⟩
            rcases hS with rfl | rfl
            · exact hSegInter_full (by simp [T₁, zhFlagTriVerts]) (by simp [T₁, zhFlagTriVerts])
            · apply Set.Subset.antisymm _ (hSegInter_ge T₂ (hPairSubSeg A B))
              rintro z ⟨hz₂, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨bA, bB, bC, _, _, _, hbsum, hle, hzb⟩ := (hHull₂ _).mp hz₂
              have hEq := hCramer (T := (A, B, C)) hDet (α₁ := r) (α₂ := s) (α₃ := 0)
                (by linarith) hbsum (by simpa using hzb)
              have hs0 : s = 0 := by
                have : t * s ≤ 0 := by rw [← hEq.2.1, ← hEq.2.2] at hle; linarith
                nlinarith
              have hr1 : r = 1 := by linarith
              rw [hr1, hs0]; simp only [one_smul, zero_smul, add_zero]
              exact subset_convexHull ℝ _ ⟨by simp [T₂, zhFlagTriVerts], by simp⟩
          · intro s hs
            dsimp only [zhcpsSplitSegPair] at hs
            simp only [hNoOppAB, ↓reduceIte, List.mem_singleton] at hs
            subst hs
            refine hUniqueFin2_0 (Or.inl rfl) ?_
            intro hE
            obtain ⟨_, hB⟩ := (hUndirEdge_iff_mem T₂ hAB).mp hE
            simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
            rcases hB with h | h | h
            · exact hAB h.symm
            · exact hPB h.symm
            · exact hBC_ne h
        
        · refine ⟨?_, ?_⟩
          · intro S hS
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
            refine ⟨fun _ => ?_, fun h => absurd hOppBC h⟩
            rcases hS with rfl | rfl
            · have hSub1 : zhFlagTriVerts T₁ ∩ ({B, P, C} : Set _) = ({B, P} : Set _) := by
                ext z
                simp only [T₁, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · rcases h2 with h | h | h
                    · exact absurd h hAB
                    · exact absurd h hAP
                    · exact absurd h hAC
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
                  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
              refine ⟨?_, Or.inl (by rw [hSub1])⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₁ (hTripleSubSeg hP_seg))
              rw [hSub1, convexHull_pair]
              rintro z ⟨hz₁, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨aA, aB, aC, _, _, _, hasum, hle, hza⟩ := (hHull₁ _).mp hz₁
              obtain ⟨_, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := 0) (α₂ := r) (α₃ := s)
                (by linarith) hasum (by simpa using hza)
              have hs_le_t : s ≤ t := by linear_combination hle + t * hrs
              refine ⟨1 - s / t, s / t, by rw [sub_nonneg, div_le_one ht_pos]; exact hs_le_t,
                div_nonneg hs (le_of_lt ht_pos), by ring, ?_⟩
              rw [hP_eq, show r = 1 - s by linarith]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ht_ne]; ring
            · have hSub2 : zhFlagTriVerts T₂ ∩ ({B, P, C} : Set _) = ({P, C} : Set _) := by
                ext z
                simp only [T₂, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · rcases h2 with h | h | h
                    · exact absurd h hAB
                    · exact absurd h hAP
                    · exact absurd h hAC
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
                  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
              refine ⟨?_, Or.inr (by rw [hSub2])⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₂ (hTripleSubSeg hP_seg))
              rw [hSub2, convexHull_pair]
              rintro z ⟨hz₂, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨bA, bB, bC, _, _, _, hbsum, hle, hzb⟩ := (hHull₂ _).mp hz₂
              obtain ⟨_, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := 0) (α₂ := r) (α₃ := s)
                (by linarith) hbsum (by simpa using hzb)
              have ht_le_s : t ≤ s := by
                rw [show r = 1 - s by linarith] at hle; linarith
              refine ⟨(1 - s) / (1 - t), (s - t) / (1 - t),
                div_nonneg (by linarith) (le_of_lt h1t_pos),
                div_nonneg (by linarith) (le_of_lt h1t_pos),
                by field_simp [h1t_ne]; ring, ?_⟩
              rw [hP_eq, show r = 1 - s by linarith]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [h1t_ne]; ring
          · intro s hs
            dsimp only [zhcpsSplitSegPair] at hs
            simp only [hOppBC, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · refine hUniqueFin2_0 (Or.inr (Or.inl rfl)) ?_
              intro hE
              obtain ⟨hB, _⟩ := (hUndirEdge_iff_mem T₂ hPB.symm).mp hE
              simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
              rcases hB with h | h | h
              · exact hAB h.symm
              · exact hPB h.symm
              · exact hBC_ne h
            · refine hUniqueFin2_1 ?_ (Or.inr (Or.inl rfl))
              intro hE
              obtain ⟨_, hC⟩ := (hUndirEdge_iff_mem T₁ hPC).mp hE
              simp only [T₁, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
              rcases hC with h | h | h
              · exact hAC h.symm
              · exact hBC_ne h.symm
              · exact hPC h.symm
        
        · have hNoOppCA : ¬ ((zhcpsPlaneEval Φ n_pl C < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl A) ∨
              (0 < zhcpsPlaneEval Φ n_pl C ∧ zhcpsPlaneEval Φ n_pl A < 0)) := by
            rw [hlA]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact lt_irrefl 0 h
          refine ⟨?_, ?_⟩
          · intro S hS
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
            refine ⟨fun h => absurd h hNoOppCA, fun _ => ?_⟩
            rcases hS with rfl | rfl
            · apply Set.Subset.antisymm _ (hSegInter_ge T₁ (hPairSubSeg C A))
              rintro z ⟨hz₁, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨aA, aB, aC, _, _, _, hasum, hle, hza⟩ := (hHull₁ _).mp hz₁
              have hEq := hCramer (T := (A, B, C)) hDet (α₁ := s) (α₂ := 0) (α₃ := r)
                (by linarith) hasum (by rw [← hza]; simp only [zero_smul, add_zero]; abel)
              have hr0 : r = 0 := by
                have : (1 - t) * r ≤ 0 := by rw [← hEq.2.1, ← hEq.2.2] at hle; linarith
                nlinarith
              have hs1 : s = 1 := by linarith
              rw [hr0, hs1]; simp only [zero_smul, one_smul, zero_add]
              exact subset_convexHull ℝ _ ⟨by simp [T₁, zhFlagTriVerts], by simp⟩
            · exact hSegInter_full (by simp [T₂, zhFlagTriVerts]) (by simp [T₂, zhFlagTriVerts])
          · intro s hs
            dsimp only [zhcpsSplitSegPair] at hs
            simp only [hNoOppCA, ↓reduceIte, List.mem_singleton] at hs
            subst hs
            refine hUniqueFin2_1 ?_ (Or.inr (Or.inr rfl))
            intro hE
            obtain ⟨hC, _⟩ := (hUndirEdge_iff_mem T₁ hCA).mp hE
            simp only [T₁, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
            rcases hC with h | h | h
            · exact hAC h.symm
            · exact hBC_ne h.symm
            · exact hPC h.symm
      
      · have hNoOppAB : ¬ ((zhcpsPlaneEval Φ n_pl A < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl B) ∨
            (0 < zhcpsPlaneEval Φ n_pl A ∧ zhcpsPlaneEval Φ n_pl B < 0)) := by
          rw [hlA]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl 0 h
        have hNoOppCA : ¬ ((zhcpsPlaneEval Φ n_pl C < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl A) ∨
            (0 < zhcpsPlaneEval Φ n_pl C ∧ zhcpsPlaneEval Φ n_pl A < 0)) := by
          rw [hlA]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact lt_irrefl 0 h
        have hMidAP : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • P =
            (1 / 2 : ℝ) • A + ((1 - t) / 2) • B + (t / 2) • C := by
          rw [hP_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rintro ⟨c_val, hc_lt⟩ x y hxy hEdge
        match c_val with
        | 0 =>
            dsimp only [List.getElem_cons_zero] at hEdge
            rcases hEdge with hEq | hEq | hEq
            · exact Or.inr ⟨A, B, hAB, Or.inl rfl, (A, B),
                by dsimp [zhcpsSplitSegPair]; simp [hNoOppAB], hEq⟩
            · exact Or.inr ⟨B, C, hBC_ne, Or.inr (Or.inl rfl), (B, P),
                by dsimp [zhcpsSplitSegPair, P]; simp [hOppBC], hEq⟩
            · left
              have hEqAP : ({x, y} : Set _) = {A, P} := hEq.trans (Set.pair_comm P A)
              refine ⟨⟨1 / 2, (1 - t) / 2, t / 2, by norm_num, by linarith, by linarith, by ring,
                (hMid_congr hxy hEqAP).trans hMidAP⟩, ?_⟩
              refine hUniqueFin2_1 (fun h => h.1 rfl) ⟨fun h => by have := congrArg Fin.val h; simp at this, ?_⟩
              exact (hUndirEdge_congr T₂ hEqAP).mpr (Or.inl rfl)
        | 1 =>
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEdge
            rcases hEdge with hEq | hEq | hEq
            · left
              refine ⟨⟨1 / 2, (1 - t) / 2, t / 2, by norm_num, by linarith, by linarith, by ring,
                (hMid_congr hxy hEq).trans hMidAP⟩, ?_⟩
              refine hUniqueFin2_0 ⟨fun h => by have := congrArg Fin.val h; simp at this, ?_⟩ (fun h => h.1 rfl)
              exact (hUndirEdge_congr T₁ hEq).mpr (Or.inr (Or.inr (Set.pair_comm A P)))
            · exact Or.inr ⟨B, C, hBC_ne, Or.inr (Or.inl rfl), (P, C),
                by dsimp [zhcpsSplitSegPair, P]; simp [hOppBC], hEq⟩
            · exact Or.inr ⟨C, A, hCA, Or.inr (Or.inr rfl), (C, A),
                by dsimp [zhcpsSplitSegPair]; simp [hNoOppCA], hEq⟩
        | k + 2 => simp at hc_lt
    
    have hCase2 : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
        0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
        ((zhcpsPlaneEval Φ n_pl T.1 < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl T.2.1 ∧
            0 < zhcpsPlaneEval Φ n_pl T.2.2) ∨
         (0 < zhcpsPlaneEval Φ n_pl T.1 ∧ zhcpsPlaneEval Φ n_pl T.2.1 < 0 ∧
            zhcpsPlaneEval Φ n_pl T.2.2 < 0)) →
        LocalSpec T (zhcpsCutCase2Head Φ n_pl T) := by
      rintro ⟨A, B, C⟩ hDet hSoloA
      dsimp only at hDet hSoloA ⊢
      have hOppAB : (zhcpsPlaneEval Φ n_pl A < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl B) ∨
          (0 < zhcpsPlaneEval Φ n_pl A ∧ zhcpsPlaneEval Φ n_pl B < 0) := by
        rcases hSoloA with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      have hOppAC : (zhcpsPlaneEval Φ n_pl A < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl C) ∨
          (0 < zhcpsPlaneEval Φ n_pl A ∧ zhcpsPlaneEval Φ n_pl C < 0) := by
        rcases hSoloA with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      have hOppCA : (zhcpsPlaneEval Φ n_pl C < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl A) ∨
          (0 < zhcpsPlaneEval Φ n_pl C ∧ zhcpsPlaneEval Φ n_pl A < 0) := by
        rcases hSoloA with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
        · exact Or.inr ⟨h3, h1⟩
        · exact Or.inl ⟨h3, h1⟩
      have hNoOppBC : ¬ ((zhcpsPlaneEval Φ n_pl B < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl C) ∨
          (0 < zhcpsPlaneEval Φ n_pl B ∧ zhcpsPlaneEval Φ n_pl C < 0)) := by
        rcases hSoloA with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ <;>
          rintro (⟨hb1, hc1⟩ | ⟨hb1, hc1⟩) <;> linarith
      obtain ⟨_, ha_pos, ha_lt1, h1a_eq⟩ := hOpp_param hOppAB
      obtain ⟨_, hb_pos, hb_lt1, h1b_eq⟩ := hOpp_param hOppAC
      set P_AB := zhcpsEdgeZeroPt Φ n_pl A B
      set P_AC := zhcpsEdgeZeroPt Φ n_pl A C
      have hPAB_eq : P_AB =
          (1 - zhcpsPlaneEval Φ n_pl A / (zhcpsPlaneEval Φ n_pl A - zhcpsPlaneEval Φ n_pl B)) • A +
          (zhcpsPlaneEval Φ n_pl A / (zhcpsPlaneEval Φ n_pl A - zhcpsPlaneEval Φ n_pl B)) • B := by
        dsimp only [P_AB, zhcpsEdgeZeroPt]; rw [h1a_eq]
      have hPAC_eq : P_AC =
          (1 - zhcpsPlaneEval Φ n_pl A / (zhcpsPlaneEval Φ n_pl A - zhcpsPlaneEval Φ n_pl C)) • A +
          (zhcpsPlaneEval Φ n_pl A / (zhcpsPlaneEval Φ n_pl A - zhcpsPlaneEval Φ n_pl C)) • C := by
        dsimp only [P_AC, zhcpsEdgeZeroPt]; rw [h1b_eq]
      generalize zhcpsPlaneEval Φ n_pl A / (zhcpsPlaneEval Φ n_pl A - zhcpsPlaneEval Φ n_pl B) = a
        at ha_pos ha_lt1 hPAB_eq
      generalize zhcpsPlaneEval Φ n_pl A / (zhcpsPlaneEval Φ n_pl A - zhcpsPlaneEval Φ n_pl C) = b
        at hb_pos hb_lt1 hPAC_eq
      have h1a_pos : 0 < 1 - a := by linarith
      have h1b_pos : 0 < 1 - b := by linarith
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have h1a_ne : 1 - a ≠ 0 := ne_of_gt h1a_pos
      have h1b_ne : 1 - b ≠ 0 := ne_of_gt h1b_pos
      obtain ⟨hPAB_eval, hPAB_open, _, _, _⟩ := hZeroPt_props hOppAB
      obtain ⟨hPAC_eval, hPAC_open, _, _, _⟩ := hZeroPt_props hOppAC
      have hPAB_seg : P_AB ∈ segment ℝ A B := openSegment_subset_segment ℝ A B hPAB_open
      have hPAC_seg : P_AC ∈ segment ℝ C A := by
        rw [segment_symm]; exact openSegment_subset_segment ℝ A C hPAC_open
      have hBaryNe : ∀ {u v : Fin n → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ},
          a₁ + a₂ + a₃ = 1 → b₁ + b₂ + b₃ = 1 →
          u = a₁ • A + a₂ • B + a₃ • C →
          v = b₁ • A + b₂ • B + b₃ • C →
          (a₁ ≠ b₁ ∨ a₂ ≠ b₂ ∨ a₃ ≠ b₃) → u ≠ v := by
        intro u v a₁ a₂ a₃ b₁ b₂ b₃ ha hb hu hv hne hEq
        obtain ⟨e1, e2, e3⟩ := hCramer (T := (A, B, C)) hDet ha hb (hu ▸ hv ▸ hEq)
        rcases hne with h | h | h <;> exact h ‹_›
      obtain ⟨hAB, hBC, hCA⟩ := hTriVerts_dist (T := (A, B, C)) hDet
      have hAC : A ≠ C := hCA.symm
      have hA_PAB : A ≠ P_AB := hBaryNe (a₁ := 1) (a₂ := 0) (a₃ := 0) (b₁ := 1 - a) (b₂ := a) (b₃ := 0)
        (by ring) (by ring) (by simp) (by rw [hPAB_eq]; simp) (Or.inr (Or.inl ha_ne.symm))
      have hA_PAC : A ≠ P_AC := hBaryNe (a₁ := 1) (a₂ := 0) (a₃ := 0) (b₁ := 1 - b) (b₂ := 0) (b₃ := b)
        (by ring) (by ring) (by simp) (by rw [hPAC_eq]; simp) (Or.inr (Or.inr hb_ne.symm))
      have hB_PAB : B ≠ P_AB := hBaryNe (a₁ := 0) (a₂ := 1) (a₃ := 0) (b₁ := 1 - a) (b₂ := a) (b₃ := 0)
        (by ring) (by ring) (by simp) (by rw [hPAB_eq]; simp) (Or.inl h1a_ne.symm)
      have hB_PAC : B ≠ P_AC := hBaryNe (a₁ := 0) (a₂ := 1) (a₃ := 0) (b₁ := 1 - b) (b₂ := 0) (b₃ := b)
        (by ring) (by ring) (by simp) (by rw [hPAC_eq]; simp) (Or.inr (Or.inl one_ne_zero))
      have hC_PAB : C ≠ P_AB := hBaryNe (a₁ := 0) (a₂ := 0) (a₃ := 1) (b₁ := 1 - a) (b₂ := a) (b₃ := 0)
        (by ring) (by ring) (by simp) (by rw [hPAB_eq]; simp) (Or.inr (Or.inr one_ne_zero))
      have hC_PAC : C ≠ P_AC := hBaryNe (a₁ := 0) (a₂ := 0) (a₃ := 1) (b₁ := 1 - b) (b₂ := 0) (b₃ := b)
        (by ring) (by ring) (by simp) (by rw [hPAC_eq]; simp) (Or.inl h1b_ne.symm)
      have hPAB_PAC : P_AB ≠ P_AC := hBaryNe (a₁ := 1 - a) (a₂ := a) (a₃ := 0) (b₁ := 1 - b) (b₂ := 0) (b₃ := b)
        (by ring) (by ring) (by rw [hPAB_eq]; simp) (by rw [hPAC_eq]; simp) (Or.inr (Or.inl ha_ne))
      set T₁ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (A, P_AB, P_AC)
      set T₂ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (P_AB, B, C)
      set T₃ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (P_AB, C, P_AC)
      have hChildren_eq : zhcpsCutCase2Head Φ n_pl (A, B, C) = [T₁, T₂, T₃] := rfl
      have hPhiPAB : Φ P_AB = (1 - a) • Φ A + a • Φ B := by
        rw [hPAB_eq]; exact hPhi_comb2 A B (1 - a) a (by ring)
      have hPhiPAC : Φ P_AC = (1 - b) • Φ A + b • Φ C := by
        rw [hPAC_eq]; exact hPhi_comb2 A C (1 - b) b (by ring)
      have hDet₁ : 0 < det3Vec (Φ T₁.1) (Φ T₁.2.1) (Φ T₁.2.2) := by
        have hEq : det3Vec (Φ A) (Φ P_AB) (Φ P_AC) = a * b * det3Vec (Φ A) (Φ B) (Φ C) := by
          rw [hPhiPAB, hPhiPAC]; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        dsimp only [T₁]; rw [hEq]; positivity
      have hDet₂ : 0 < det3Vec (Φ T₂.1) (Φ T₂.2.1) (Φ T₂.2.2) := by
        have hEq : det3Vec (Φ P_AB) (Φ B) (Φ C) = (1 - a) * det3Vec (Φ A) (Φ B) (Φ C) := by
          rw [hPhiPAB]; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        dsimp only [T₂]; rw [hEq]; positivity
      have hDet₃ : 0 < det3Vec (Φ T₃.1) (Φ T₃.2.1) (Φ T₃.2.2) := by
        have hEq : det3Vec (Φ P_AB) (Φ C) (Φ P_AC) = a * (1 - b) * det3Vec (Φ A) (Φ B) (Φ C) := by
          rw [hPhiPAB, hPhiPAC]; simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        dsimp only [T₃]; rw [hEq]; positivity
      
      have hHull₁ : ∀ z : Fin n → ℝ, z ∈ zhFlagTriHull T₁ ↔
          ∃ αA αB αC : ℝ, 0 ≤ αA ∧ 0 ≤ αB ∧ 0 ≤ αC ∧ αA + αB + αC = 1 ∧
            b * αB + a * αC ≤ a * b ∧ z = αA • A + αB • B + αC • C := by
        intro z; rw [hTriHull_iff T₁ z]; dsimp only [T₁]
        constructor
        · rintro ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, husum, rfl⟩
          refine ⟨u₁ + (1 - a) * u₂ + (1 - b) * u₃, a * u₂, b * u₃,
            by positivity, by positivity, by positivity, by linear_combination husum, ?_, ?_⟩
          · calc b * (a * u₂) + a * (b * u₃)
                = (a * b) * (u₂ + u₃) := by ring
              _ ≤ (a * b) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = a * b := mul_one _
          · rw [hPAB_eq, hPAC_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · rintro ⟨αA, αB, αC, hαA, hαB, hαC, hsum, hineq, rfl⟩
          refine ⟨(a * b - b * αB - a * αC) / (a * b), αB / a, αC / b,
            div_nonneg (by linarith) (by positivity),
            div_nonneg hαB (le_of_lt ha_pos), div_nonneg hαC (le_of_lt hb_pos),
            by field_simp [ha_ne, hb_ne]; ring, ?_⟩
          rw [hPAB_eq, hPAC_eq, show αA = 1 - αB - αC by linarith]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ha_ne, hb_ne]; ring
      have hHull₂ : ∀ z : Fin n → ℝ, z ∈ zhFlagTriHull T₂ ↔
          ∃ αA αB αC : ℝ, 0 ≤ αA ∧ 0 ≤ αB ∧ 0 ≤ αC ∧ αA + αB + αC = 1 ∧
            a * αA ≤ (1 - a) * αB ∧ z = αA • A + αB • B + αC • C := by
        intro z; rw [hTriHull_iff T₂ z]; dsimp only [T₂]
        constructor
        · rintro ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hvsum, rfl⟩
          refine ⟨(1 - a) * v₁, a * v₁ + v₂, v₃,
            by positivity, by positivity, hv₃, by linear_combination hvsum,
            by nlinarith, ?_⟩
          rw [hPAB_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · rintro ⟨αA, αB, αC, hαA, hαB, hαC, hsum, hineq, rfl⟩
          refine ⟨αA / (1 - a), ((1 - a) * αB - a * αA) / (1 - a), αC,
            div_nonneg hαA (le_of_lt h1a_pos), div_nonneg (by linarith) (le_of_lt h1a_pos), hαC,
            by field_simp [h1a_ne]; linear_combination (1 - a) * hsum, ?_⟩
          rw [hPAB_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [h1a_ne]; ring
      have hHull₃ : ∀ z : Fin n → ℝ, z ∈ zhFlagTriHull T₃ ↔
          ∃ αA αB αC : ℝ, 0 ≤ αA ∧ 0 ≤ αB ∧ 0 ≤ αC ∧ αA + αB + αC = 1 ∧
            a * b ≤ b * αB + a * αC ∧ (1 - a) * αB ≤ a * αA ∧
            z = αA • A + αB • B + αC • C := by
        intro z; rw [hTriHull_iff T₃ z]; dsimp only [T₃]
        constructor
        · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, rfl⟩
          refine ⟨(1 - a) * w₁ + (1 - b) * w₃, a * w₁, w₂ + b * w₃,
            by positivity, by positivity, by positivity, by linear_combination hwsum, ?_, ?_, ?_⟩
          · have hid : b * (a * w₁) + a * (w₂ + b * w₃) - a * b = a * (1 - b) * w₂ := by
              linear_combination (a * b) * hwsum
            have hpos : 0 ≤ a * (1 - b) * w₂ := by positivity
            linarith
          · have hid : a * ((1 - a) * w₁ + (1 - b) * w₃) - (1 - a) * (a * w₁) =
                a * (1 - b) * w₃ := by ring
            have hpos : 0 ≤ a * (1 - b) * w₃ := by positivity
            linarith
          · rw [hPAB_eq, hPAC_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · rintro ⟨αA, αB, αC, hαA, hαB, hαC, hsum, hineq1, hineq2, rfl⟩
          refine ⟨αB / a, (b * αB + a * αC - a * b) / (a * (1 - b)),
            (a * αA - (1 - a) * αB) / (a * (1 - b)),
            div_nonneg hαB (le_of_lt ha_pos),
            div_nonneg (by linarith) (by positivity),
            div_nonneg (by linarith) (by positivity),
            by field_simp [ha_ne, h1b_ne]; linear_combination a * hsum, ?_⟩
          rw [hPAB_eq, hPAC_eq, show αA = 1 - αB - αC by linarith]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ha_ne, h1b_ne]; ring
      rw [hChildren_eq]
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      
      · apply Set.Subset.antisymm
        · intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨S, rfl | rfl | rfl, hzS⟩
          · obtain ⟨αA, αB, αC, h1, h2, h3, hs, _, hze⟩ := (hHull₁ z).mp hzS
            exact (hTriHull_iff (A, B, C) z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hze⟩
          · obtain ⟨αA, αB, αC, h1, h2, h3, hs, _, hze⟩ := (hHull₂ z).mp hzS
            exact (hTriHull_iff (A, B, C) z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hze⟩
          · obtain ⟨αA, αB, αC, h1, h2, h3, hs, _, _, hze⟩ := (hHull₃ z).mp hzS
            exact (hTriHull_iff (A, B, C) z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hze⟩
        · intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion, exists_prop]
          obtain ⟨αA, αB, αC, h1, h2, h3, hs, hze⟩ := (hTriHull_iff (A, B, C) z).mp hz
          rcases le_total (b * αB + a * αC) (a * b) with hle1 | hge1
          · exact ⟨T₁, Or.inl rfl, (hHull₁ z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hle1, hze⟩⟩
          · rcases le_total (a * αA) ((1 - a) * αB) with hle2 | hge2
            · exact ⟨T₂, Or.inr (Or.inl rfl), (hHull₂ z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hle2, hze⟩⟩
            · exact ⟨T₃, Or.inr (Or.inr rfl), (hHull₃ z).mpr ⟨αA, αB, αC, h1, h2, h3, hs, hge1, hge2, hze⟩⟩
      
      · intro S hS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl
        · exact hDet₁
        · exact hDet₂
        · exact hDet₃
      
      · intro S hS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl | rfl
        · rcases hSoloA with ⟨hlA_neg, _, _⟩ | ⟨hlA_pos, _, _⟩
          · exact Or.inl (hHullSignLe T₁ (le_of_lt hlA_neg) (le_of_eq hPAB_eval) (le_of_eq hPAC_eval))
          · exact Or.inr (hHullSignGe T₁ (le_of_lt hlA_pos) (le_of_eq hPAB_eval.symm) (le_of_eq hPAC_eval.symm))
        · rcases hSoloA with ⟨_, hlB_pos, hlC_pos⟩ | ⟨_, hlB_neg, hlC_neg⟩
          · exact Or.inr (hHullSignGe T₂ (le_of_eq hPAB_eval.symm) (le_of_lt hlB_pos) (le_of_lt hlC_pos))
          · exact Or.inl (hHullSignLe T₂ (le_of_eq hPAB_eval) (le_of_lt hlB_neg) (le_of_lt hlC_neg))
        · rcases hSoloA with ⟨_, _, hlC_pos⟩ | ⟨_, _, hlC_neg⟩
          · exact Or.inr (hHullSignGe T₃ (le_of_eq hPAB_eval.symm) (le_of_lt hlC_pos) (le_of_eq hPAC_eval.symm))
          · exact Or.inl (hHullSignLe T₃ (le_of_eq hPAB_eval) (le_of_lt hlC_neg) (le_of_eq hPAC_eval))
      
      · have hV12 : zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂ = ({P_AB} : Set _) := by
          ext z
          simp only [T₁, T₂, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · rcases h2 with h | h | h
              · exact absurd h hA_PAB
              · exact absurd h hAB
              · exact absurd h hAC
            · rfl
            · rcases h2 with h | h | h
              · exact absurd h.symm hPAB_PAC
              · exact absurd h.symm hB_PAC
              · exact absurd h.symm hC_PAC
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        have hV13 : zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₃ = ({P_AB, P_AC} : Set _) := by
          ext z
          simp only [T₁, T₃, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · rcases h2 with h | h | h
              · exact absurd h hA_PAB
              · exact absurd h hAC
              · exact absurd h hA_PAC
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
        have hV23 : zhFlagTriVerts T₂ ∩ zhFlagTriVerts T₃ = ({P_AB, C} : Set _) := by
          ext z
          simp only [T₂, T₃, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · exact Or.inl rfl
            · rcases h2 with h | h | h
              · exact absurd h hB_PAB
              · exact absurd h hBC
              · exact absurd h hB_PAC
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        have hH12 : zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ = convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂) := by
          apply Set.Subset.antisymm
          · rw [hV12, convexHull_singleton]
            rintro z ⟨hz₁, hz₂⟩
            obtain ⟨aA, aB, aC, haA, haB, haC, hasum, hle1, hza⟩ := (hHull₁ z).mp hz₁
            obtain ⟨bA, bB, bC, _, _, _, hbsum, hle2, hzb⟩ := (hHull₂ z).mp hz₂
            obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet hasum hbsum (hza.symm.trans hzb)
            have hge_b : a - a * aC ≤ aB := by
              rw [show aA = 1 - aB - aC by linarith] at hle2; linarith
            have hmul_b := mul_le_mul_of_nonneg_left hge_b (le_of_lt hb_pos)
            have haC_le : a * (1 - b) * aC ≤ 0 := by linarith
            have haC_zero : aC = 0 := by nlinarith [mul_pos ha_pos h1b_pos]
            have haB_eq : aB = a := by
              rw [haC_zero] at hge_b hle1; nlinarith
            have haA_eq : aA = 1 - a := by linarith
            rw [hza, hPAB_eq, haA_eq, haB_eq, haC_zero]; simp
          · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
              (convexHull_mono Set.inter_subset_right)
        have hH13 : zhFlagTriHull T₁ ∩ zhFlagTriHull T₃ = convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₃) := by
          apply Set.Subset.antisymm
          · rw [hV13, convexHull_pair]
            rintro z ⟨hz₁, hz₃⟩
            obtain ⟨aA, aB, aC, haA, haB, haC, hasum, hle1, hza⟩ := (hHull₁ z).mp hz₁
            obtain ⟨cA, cB, cC, _, _, _, hcsum, hge1, _, hzc⟩ := (hHull₃ z).mp hz₃
            obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet hasum hcsum (hza.symm.trans hzc)
            have hEq : b * aB + a * aC = a * b := le_antisymm hle1 hge1
            refine ⟨aB / a, aC / b, div_nonneg haB (le_of_lt ha_pos),
              div_nonneg haC (le_of_lt hb_pos),
              by field_simp [ha_ne, hb_ne]; linarith, ?_⟩
            rw [hza, hPAB_eq, hPAC_eq, show aA = 1 - aB - aC by linarith]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [ha_ne, hb_ne]; linear_combination (A i) * hEq
          · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
              (convexHull_mono Set.inter_subset_right)
        have hH23 : zhFlagTriHull T₂ ∩ zhFlagTriHull T₃ = convexHull ℝ (zhFlagTriVerts T₂ ∩ zhFlagTriVerts T₃) := by
          apply Set.Subset.antisymm
          · rw [hV23, convexHull_pair]
            rintro z ⟨hz₂, hz₃⟩
            obtain ⟨bA, bB, bC, hbA, hbB, hbC, hbsum, hle2, hzb⟩ := (hHull₂ z).mp hz₂
            obtain ⟨cA, cB, cC, _, _, _, hcsum, _, hge2, hzc⟩ := (hHull₃ z).mp hz₃
            obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet hbsum hcsum (hzb.symm.trans hzc)
            have hEq : a * bA = (1 - a) * bB := le_antisymm hle2 hge2
            refine ⟨1 - bC, bC, by linarith, hbC, by ring, ?_⟩
            have hbA_eq : bA = (1 - a) * (1 - bC) := by linear_combination (1 - a) * hbsum + hEq
            have hbB_eq : bB = a * (1 - bC) := by linear_combination a * hbsum - hEq
            rw [hzb, hPAB_eq, hbA_eq, hbB_eq]
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
              (convexHull_mono Set.inter_subset_right)
        have hNe12 : zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₂ := by
          intro hEq
          have hA_mem : A ∈ zhFlagTriVerts T₂ := hEq ▸ by simp [T₁, zhFlagTriVerts]
          simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hA_mem
          rcases hA_mem with h | h | h
          · exact hA_PAB h
          · exact hAB h
          · exact hAC h
        have hNe13 : zhFlagTriVerts T₁ ≠ zhFlagTriVerts T₃ := by
          intro hEq
          have hA_mem : A ∈ zhFlagTriVerts T₃ := hEq ▸ by simp [T₁, zhFlagTriVerts]
          simp only [T₃, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hA_mem
          rcases hA_mem with h | h | h
          · exact hA_PAB h
          · exact hAC h
          · exact hA_PAC h
        have hNe23 : zhFlagTriVerts T₂ ≠ zhFlagTriVerts T₃ := by
          intro hEq
          have hB_mem : B ∈ zhFlagTriVerts T₃ := hEq ▸ by simp [T₂, zhFlagTriVerts]
          simp only [T₃, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB_mem
          rcases hB_mem with h | h | h
          · exact hB_PAB h
          · exact hBC h
          · exact hB_PAC h
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
        match i₁, i₂ with
        | 0, 0 => exact ⟨by simp [zhFlagTriHull], fun h => absurd rfl h⟩
        | 0, 1 => exact ⟨hH12, fun _ => hNe12⟩
        | 0, 2 => exact ⟨hH13, fun _ => hNe13⟩
        | 1, 0 =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨by rw [Set.inter_comm, Set.inter_comm (zhFlagTriVerts T₂)]; exact hH12,
              fun _ => hNe12.symm⟩
        | 1, 1 => exact ⟨by simp [zhFlagTriHull], fun h => absurd rfl h⟩
        | 1, 2 => exact ⟨hH23, fun _ => hNe23⟩
        | 2, 0 =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨by rw [Set.inter_comm, Set.inter_comm (zhFlagTriVerts T₃)]; exact hH13,
              fun _ => hNe13.symm⟩
        | 2, 1 =>
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨by rw [Set.inter_comm, Set.inter_comm (zhFlagTriVerts T₃)]; exact hH23,
              fun _ => hNe23.symm⟩
        | 2, 2 => exact ⟨by simp [zhFlagTriHull], fun h => absurd rfl h⟩
        | k + 3, _ => simp at hi₁
        | _, k + 3 => simp at hi₂
      
      · refine hEdgeSpec_of_three (T := (A, B, C)) ?_ ?_ ?_
        
        · refine ⟨?_, ?_⟩
          · intro S hS
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
            refine ⟨fun _ => ?_, fun h => absurd hOppAB h⟩
            rcases hS with rfl | rfl | rfl
            · have hSub1 : zhFlagTriVerts T₁ ∩ ({A, P_AB, B} : Set _) = ({A, P_AB} : Set _) := by
                ext z
                simp only [T₁, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · rcases h2 with h | h | h
                    · exact absurd h.symm hA_PAC
                    · exact absurd h.symm hPAB_PAC
                    · exact absurd h.symm hB_PAC
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, Or.inl rfl⟩
                  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
              refine ⟨?_, Or.inl (by rw [hSub1])⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₁ (hTripleSubSeg hPAB_seg))
              rw [hSub1, convexHull_pair]
              rintro z ⟨hz₁, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨aA, aB, aC, _, _, _, hasum, hle, hza⟩ := (hHull₁ _).mp hz₁
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := r) (α₂ := s) (α₃ := 0)
                (by linarith) hasum (by simpa using hza)
              have hs_le_a : s ≤ a := by nlinarith
              refine ⟨1 - s / a, s / a, by rw [sub_nonneg, div_le_one ha_pos]; exact hs_le_a,
                div_nonneg hs (le_of_lt ha_pos), by ring, ?_⟩
              rw [hPAB_eq, show r = 1 - s by linarith]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ha_ne]; ring
            · have hSub2 : zhFlagTriVerts T₂ ∩ ({A, P_AB, B} : Set _) = ({P_AB, B} : Set _) := by
                ext z
                simp only [T₂, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · rcases h2 with h | h | h
                    · exact absurd h hCA
                    · exact absurd h hC_PAB
                    · exact absurd h.symm hBC
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
                  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
              refine ⟨?_, Or.inr (by rw [hSub2])⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₂ (hTripleSubSeg hPAB_seg))
              rw [hSub2, convexHull_pair]
              rintro z ⟨hz₂, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨bA, bB, bC, _, _, _, hbsum, hle, hzb⟩ := (hHull₂ _).mp hz₂
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := r) (α₂ := s) (α₃ := 0)
                (by linarith) hbsum (by simpa using hzb)
              have ha_le_s : a ≤ s := by
                rw [show r = 1 - s by linarith] at hle; linarith
              refine ⟨(1 - s) / (1 - a), (s - a) / (1 - a),
                div_nonneg (by linarith) (le_of_lt h1a_pos),
                div_nonneg (by linarith) (le_of_lt h1a_pos),
                by field_simp [h1a_ne]; ring, ?_⟩
              rw [hPAB_eq, show r = 1 - s by linarith]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [h1a_ne]; ring
            · have hSub3 : zhFlagTriVerts T₃ ∩ ({A, P_AB, B} : Set _) = ({P_AB} : Set _) := by
                ext z
                simp only [T₃, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · rfl
                  · rcases h2 with h | h | h
                    · exact absurd h hCA
                    · exact absurd h hC_PAB
                    · exact absurd h.symm hBC
                  · rcases h2 with h | h | h
                    · exact absurd h.symm hA_PAC
                    · exact absurd h.symm hPAB_PAC
                    · exact absurd h.symm hB_PAC
                · rintro rfl; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
              refine ⟨?_, Or.inl (by rw [hSub3]; intro _ hz; exact Or.inr hz)⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₃ (hTripleSubSeg hPAB_seg))
              rw [hSub3, convexHull_singleton]
              rintro z ⟨hz₃, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨cA, cB, cC, _, _, _, hcsum, hge1, hge2, hzc⟩ := (hHull₃ _).mp hz₃
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := r) (α₂ := s) (α₃ := 0)
                (by linarith) hcsum (by simpa using hzc)
              have hs_eq_a : s = a := by
                have h1 : a ≤ s := by nlinarith
                have h2 : s ≤ a := by linear_combination hge2 + a * hrs
                linarith
              have hr_eq : r = 1 - a := by linarith
              rw [hPAB_eq, hr_eq, hs_eq_a]; rfl
          · intro s hs
            dsimp only [zhcpsSplitSegPair] at hs
            simp only [hOppAB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · refine hUniqueFin3_0 (Or.inl rfl) ?_ ?_
              · intro hE
                obtain ⟨hA, _⟩ := (hUndirEdge_iff_mem T₂ hA_PAB).mp hE
                simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
                rcases hA with h | h | h <;> [exact hA_PAB h; exact hAB h; exact hAC h]
              · intro hE
                obtain ⟨hA, _⟩ := (hUndirEdge_iff_mem T₃ hA_PAB).mp hE
                simp only [T₃, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
                rcases hA with h | h | h <;> [exact hA_PAB h; exact hAC h; exact hA_PAC h]
            · refine hUniqueFin3_1 ?_ (Or.inl rfl) ?_
              · intro hE
                obtain ⟨_, hB⟩ := (hUndirEdge_iff_mem T₁ hB_PAB.symm).mp hE
                simp only [T₁, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
                rcases hB with h | h | h <;> [exact hAB h.symm; exact hB_PAB h; exact hB_PAC h]
              · intro hE
                obtain ⟨_, hB⟩ := (hUndirEdge_iff_mem T₃ hB_PAB.symm).mp hE
                simp only [T₃, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
                rcases hB with h | h | h <;> [exact hB_PAB h; exact hBC h; exact hB_PAC h]
        
        · refine ⟨?_, ?_⟩
          · intro S hS
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
            refine ⟨fun h => absurd h hNoOppBC, fun _ => ?_⟩
            rcases hS with rfl | rfl | rfl
            · apply Set.Subset.antisymm _ (hSegInter_ge T₁ (hPairSubSeg B C))
              rintro z ⟨hz₁, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              exfalso
              obtain ⟨aA, aB, aC, _, _, _, hasum, hle, hza⟩ := (hHull₁ _).mp hz₁
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := 0) (α₂ := r) (α₃ := s)
                (by linarith) hasum (by simpa using hza)
              have hpos : a * b < b * r + a * s := by
                have hid : b * r + a * s - a * b = b * (1 - a) * r + a * (1 - b) * s := by
                  rw [show r = 1 - s by linarith]; ring
                have h1 : 0 ≤ b * (1 - a) * r := by positivity
                have h2 : 0 ≤ a * (1 - b) * s := by positivity
                rcases le_or_gt (1 / 2 : ℝ) r with hr_big | hr_small
                · have : 0 < b * (1 - a) * r := mul_pos (mul_pos hb_pos h1a_pos) (by linarith)
                  linarith
                · have hs_big : (1 / 2 : ℝ) < s := by linarith
                  have : 0 < a * (1 - b) * s := mul_pos (mul_pos ha_pos h1b_pos) (by linarith)
                  linarith
              linarith
            · exact hSegInter_full (by simp [T₂, zhFlagTriVerts]) (by simp [T₂, zhFlagTriVerts])
            · apply Set.Subset.antisymm _ (hSegInter_ge T₃ (hPairSubSeg B C))
              rintro z ⟨hz₃, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨cA, cB, cC, _, _, _, hcsum, _, hge2, hzc⟩ := (hHull₃ _).mp hz₃
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := 0) (α₂ := r) (α₃ := s)
                (by linarith) hcsum (by simpa using hzc)
              have hr0 : r = 0 := by nlinarith
              have hs1 : s = 1 := by linarith
              rw [hr0, hs1]; simp only [zero_smul, one_smul, zero_add]
              exact subset_convexHull ℝ _ ⟨by simp [T₃, zhFlagTriVerts], by simp⟩
          · intro s hs
            dsimp only [zhcpsSplitSegPair] at hs
            simp only [hNoOppBC, ↓reduceIte, List.mem_singleton] at hs
            subst hs
            refine hUniqueFin3_1 ?_ (Or.inr (Or.inl rfl)) ?_
            · intro hE
              obtain ⟨hB, _⟩ := (hUndirEdge_iff_mem T₁ hBC).mp hE
              simp only [T₁, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
              rcases hB with h | h | h <;> [exact hAB h.symm; exact hB_PAB h; exact hB_PAC h]
            · intro hE
              obtain ⟨hB, _⟩ := (hUndirEdge_iff_mem T₃ hBC).mp hE
              simp only [T₃, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
              rcases hB with h | h | h <;> [exact hB_PAB h; exact hBC h; exact hB_PAC h]
        
        · have hZeroCA : zhcpsEdgeZeroPt Φ n_pl C A = P_AC := hZeroPt_symm C A
          refine ⟨?_, ?_⟩
          · intro S hS
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
            dsimp only
            rw [hZeroCA]
            refine ⟨fun _ => ?_, fun h => absurd hOppCA h⟩
            rcases hS with rfl | rfl | rfl
            · have hSub1 : zhFlagTriVerts T₁ ∩ ({C, P_AC, A} : Set _) = ({P_AC, A} : Set _) := by
                ext z
                simp only [T₁, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · exact Or.inr rfl
                  · rcases h2 with h | h | h
                    · exact absurd h.symm hC_PAB
                    · exact absurd h hPAB_PAC
                    · exact absurd h.symm hA_PAB
                  · exact Or.inl rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
                  · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
              refine ⟨?_, Or.inr (by rw [hSub1])⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₁ (hTripleSubSeg hPAC_seg))
              rw [hSub1, convexHull_pair]
              rintro z ⟨hz₁, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨aA, aB, aC, _, _, _, hasum, hle, hza⟩ := (hHull₁ _).mp hz₁
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := s) (α₂ := 0) (α₃ := r)
                (by linarith) hasum (by rw [← hza]; simp only [zero_smul, add_zero]; abel)
              have hr_le_b : r ≤ b := by nlinarith
              refine ⟨r / b, 1 - r / b, div_nonneg hr (le_of_lt hb_pos),
                by rw [sub_nonneg, div_le_one hb_pos]; exact hr_le_b, by ring, ?_⟩
              rw [hPAC_eq, show s = 1 - r by linarith]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [hb_ne]; ring
            · have hSub2 : zhFlagTriVerts T₂ ∩ ({C, P_AC, A} : Set _) = ({C} : Set _) := by
                ext z
                simp only [T₂, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · rcases h2 with h | h | h
                    · exact absurd h.symm hC_PAB
                    · exact absurd h hPAB_PAC
                    · exact absurd h.symm hA_PAB
                  · rcases h2 with h | h | h
                    · exact absurd h hBC
                    · exact absurd h hB_PAC
                    · exact absurd h.symm hAB
                  · rfl
                · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
              refine ⟨?_, Or.inl (by rw [hSub2]; intro _ hz; exact Or.inl hz)⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₂ (hTripleSubSeg hPAC_seg))
              rw [hSub2, convexHull_singleton]
              rintro z ⟨hz₂, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨bA, bB, bC, _, _, _, hbsum, hle, hzb⟩ := (hHull₂ _).mp hz₂
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := s) (α₂ := 0) (α₃ := r)
                (by linarith) hbsum (by rw [← hzb]; simp only [zero_smul, add_zero]; abel)
              have hs0 : s = 0 := by nlinarith
              have hr1 : r = 1 := by linarith
              rw [hr1, hs0]; simp only [one_smul, zero_smul, add_zero]; rfl
            · have hSub3 : zhFlagTriVerts T₃ ∩ ({C, P_AC, A} : Set _) = ({C, P_AC} : Set _) := by
                ext z
                simp only [T₃, zhFlagTriVerts, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · rintro ⟨rfl | rfl | rfl, h2⟩
                  · rcases h2 with h | h | h
                    · exact absurd h.symm hC_PAB
                    · exact absurd h hPAB_PAC
                    · exact absurd h.symm hA_PAB
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
                  · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
              refine ⟨?_, Or.inl (by rw [hSub3])⟩
              apply Set.Subset.antisymm _ (hSegInter_ge T₃ (hTripleSubSeg hPAC_seg))
              rw [hSub3, convexHull_pair]
              rintro z ⟨hz₃, ⟨r, s, hr, hs, hrs, rfl⟩⟩
              obtain ⟨cA, cB, cC, _, _, _, hcsum, hge1, _, hzc⟩ := (hHull₃ _).mp hz₃
              obtain ⟨rfl, rfl, rfl⟩ := hCramer (T := (A, B, C)) hDet (α₁ := s) (α₂ := 0) (α₃ := r)
                (by linarith) hcsum (by rw [← hzc]; simp only [zero_smul, add_zero]; abel)
              have hb_le_r : b ≤ r := by nlinarith
              refine ⟨(r - b) / (1 - b), (1 - r) / (1 - b),
                div_nonneg (by linarith) (le_of_lt h1b_pos),
                div_nonneg (by linarith) (le_of_lt h1b_pos),
                by field_simp [h1b_ne]; ring, ?_⟩
              rw [hPAC_eq, show s = 1 - r by linarith]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [h1b_ne]; ring
          · intro s hs
            dsimp only [zhcpsSplitSegPair] at hs
            simp only [hOppCA, ↓reduceIte, hZeroCA, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · refine hUniqueFin3_2 ?_ ?_ (Or.inr (Or.inl rfl))
              · intro hE
                obtain ⟨hC, _⟩ := (hUndirEdge_iff_mem T₁ hC_PAC).mp hE
                simp only [T₁, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
                rcases hC with h | h | h <;> [exact hAC h.symm; exact hC_PAB h; exact hC_PAC h]
              · intro hE
                obtain ⟨_, hP⟩ := (hUndirEdge_iff_mem T₂ hC_PAC).mp hE
                simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
                rcases hP with h | h | h <;> [exact hPAB_PAC h.symm; exact hB_PAC h.symm; exact hC_PAC h.symm]
            · refine hUniqueFin3_0 (Or.inr (Or.inr rfl)) ?_ ?_
              · intro hE
                obtain ⟨_, hA⟩ := (hUndirEdge_iff_mem T₂ hA_PAC.symm).mp hE
                simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
                rcases hA with h | h | h <;> [exact hA_PAB h; exact hAB h; exact hAC h]
              · intro hE
                obtain ⟨_, hA⟩ := (hUndirEdge_iff_mem T₃ hA_PAC.symm).mp hE
                simp only [T₃, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
                rcases hA with h | h | h <;> [exact hA_PAB h; exact hAC h; exact hA_PAC h]
      
      · have hZeroCA : zhcpsEdgeZeroPt Φ n_pl C A = P_AC := hZeroPt_symm C A
        have hMid1 : (1 / 2 : ℝ) • P_AB + (1 / 2 : ℝ) • P_AC =
            ((2 - a - b) / 2) • A + (a / 2) • B + (b / 2) • C := by
          rw [hPAB_eq, hPAC_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hMid2 : (1 / 2 : ℝ) • P_AB + (1 / 2 : ℝ) • C =
            ((1 - a) / 2) • A + (a / 2) • B + (1 / 2 : ℝ) • C := by
          rw [hPAB_eq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hNotT2_chord1 : ¬ zhFlagHasUndirEdge T₂ P_AB P_AC := by
          intro hE
          obtain ⟨_, hP⟩ := (hUndirEdge_iff_mem T₂ hPAB_PAC).mp hE
          simp only [T₂, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
          rcases hP with h | h | h <;> [exact hPAB_PAC h.symm; exact hB_PAC h.symm; exact hC_PAC h.symm]
        have hNotT1_chord2 : ¬ zhFlagHasUndirEdge T₁ P_AB C := by
          intro hE
          obtain ⟨_, hC⟩ := (hUndirEdge_iff_mem T₁ hC_PAB.symm).mp hE
          simp only [T₁, zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
          rcases hC with h | h | h <;> [exact hAC h.symm; exact hC_PAB h; exact hC_PAC h]
        rintro ⟨c_val, hc_lt⟩ x y hxy hEdge
        match c_val with
        | 0 =>
            dsimp only [List.getElem_cons_zero] at hEdge
            rcases hEdge with hEq | hEq | hEq
            · exact Or.inr ⟨A, B, hAB, Or.inl rfl, (A, P_AB),
                by dsimp [zhcpsSplitSegPair, P_AB]; simp [hOppAB], hEq⟩
            · left
              refine ⟨⟨(2 - a - b) / 2, a / 2, b / 2, by linarith, by linarith, by linarith, by ring,
                (hMid_congr hxy hEq).trans hMid1⟩, ?_⟩
              refine hUniqueFin3_2 (fun h => h.1 rfl) ?_ ⟨fun h => by have := congrArg Fin.val h; simp at this, ?_⟩
              · intro ⟨_, hE⟩; exact hNotT2_chord1 ((hUndirEdge_congr T₂ hEq).mp hE)
              · exact (hUndirEdge_congr T₃ hEq).mpr (Or.inr (Or.inr (Set.pair_comm P_AB P_AC)))
            · exact Or.inr ⟨C, A, hCA, Or.inr (Or.inr rfl), (P_AC, A),
                by dsimp [zhcpsSplitSegPair]; simp [hOppCA, hZeroCA], hEq⟩
        | 1 =>
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEdge
            rcases hEdge with hEq | hEq | hEq
            · exact Or.inr ⟨A, B, hAB, Or.inl rfl, (P_AB, B),
                by dsimp [zhcpsSplitSegPair, P_AB]; simp [hOppAB], hEq⟩
            · exact Or.inr ⟨B, C, hBC, Or.inr (Or.inl rfl), (B, C),
                by dsimp [zhcpsSplitSegPair]; simp [hNoOppBC], hEq⟩
            · left
              have hEq2 : ({x, y} : Set _) = {P_AB, C} := hEq.trans (Set.pair_comm C P_AB)
              refine ⟨⟨(1 - a) / 2, a / 2, 1 / 2, by linarith, by linarith, by norm_num, by ring,
                (hMid_congr hxy hEq2).trans hMid2⟩, ?_⟩
              refine hUniqueFin3_2 ?_ (fun h => h.1 rfl) ⟨fun h => by have := congrArg Fin.val h; simp at this, ?_⟩
              · intro ⟨_, hE⟩; exact hNotT1_chord2 ((hUndirEdge_congr T₁ hEq2).mp hE)
              · exact (hUndirEdge_congr T₃ hEq2).mpr (Or.inl rfl)
        | 2 =>
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEdge
            rcases hEdge with hEq | hEq | hEq
            · left
              refine ⟨⟨(1 - a) / 2, a / 2, 1 / 2, by linarith, by linarith, by norm_num, by ring,
                (hMid_congr hxy hEq).trans hMid2⟩, ?_⟩
              refine hUniqueFin3_1 ?_ ⟨fun h => by have := congrArg Fin.val h; simp at this, ?_⟩ (fun h => h.1 rfl)
              · intro ⟨_, hE⟩; exact hNotT1_chord2 ((hUndirEdge_congr T₁ hEq).mp hE)
              · exact (hUndirEdge_congr T₂ hEq).mpr (Or.inr (Or.inr (Set.pair_comm P_AB C)))
            · exact Or.inr ⟨C, A, hCA, Or.inr (Or.inr rfl), (C, P_AC),
                by dsimp [zhcpsSplitSegPair]; simp [hOppCA, hZeroCA], hEq⟩
            · left
              have hEq1 : ({x, y} : Set _) = {P_AB, P_AC} := hEq.trans (Set.pair_comm P_AC P_AB)
              refine ⟨⟨(2 - a - b) / 2, a / 2, b / 2, by linarith, by linarith, by linarith, by ring,
                (hMid_congr hxy hEq1).trans hMid1⟩, ?_⟩
              refine hUniqueFin3_0 ⟨fun h => by have := congrArg Fin.val h; simp at this, ?_⟩ ?_ (fun h => h.1 rfl)
              · exact (hUndirEdge_congr T₁ hEq1).mpr (Or.inr (Or.inl rfl))
              · intro ⟨_, hE⟩; exact hNotT2_chord1 ((hUndirEdge_congr T₂ hEq1).mp hE)
        | k + 3 => simp at hc_lt
    
    intro T hDet
    change LocalSpec T (zhcpsSplitFlagSingle Φ n_pl T)
    dsimp only [zhcpsSplitFlagSingle]
    set lA := zhcpsPlaneEval Φ n_pl T.1
    set lB := zhcpsPlaneEval Φ n_pl T.2.1
    set lC := zhcpsPlaneEval Φ n_pl T.2.2
    split_ifs with h0 hA0 hB0 hC0 hBC_same hCA_same
    · exact hBranch0 T hDet h0
    · refine hCase1 T hDet hA0 ?_
      rcases le_or_gt lB 0 with hB_le | hB_gt <;> rcases le_or_gt lC 0 with hC_le | hC_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_eq hA0, hB_le, hC_le⟩)
      · rcases eq_or_lt_of_le hB_le with hB_eq | hB_lt
        · exfalso; exact h0 (Or.inr ⟨le_of_eq hA0.symm, le_of_eq hB_eq.symm, le_of_lt hC_gt⟩)
        · exact Or.inl ⟨hB_lt, hC_gt⟩
      · rcases eq_or_lt_of_le hC_le with hC_eq | hC_lt
        · exfalso; exact h0 (Or.inr ⟨le_of_eq hA0.symm, le_of_lt hB_gt, le_of_eq hC_eq.symm⟩)
        · exact Or.inr ⟨hB_gt, hC_lt⟩
      · exfalso; exact h0 (Or.inr ⟨le_of_eq hA0.symm, le_of_lt hB_gt, le_of_lt hC_gt⟩)
    · refine hRot_spec (hCase1 (zhcpsRotFlagTri T) (by rwa [hRot_det]) hB0 ?_)
      dsimp only [zhcpsRotFlagTri]
      rcases lt_or_gt_of_ne hA0 with hA_lt | hA_gt <;> rcases le_or_gt lC 0 with hC_le | hC_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_lt hA_lt, le_of_eq hB0, hC_le⟩)
      · exact Or.inr ⟨hC_gt, hA_lt⟩
      · rcases eq_or_lt_of_le hC_le with hC_eq | hC_lt
        · exfalso; exact h0 (Or.inr ⟨le_of_lt hA_gt, le_of_eq hB0.symm, le_of_eq hC_eq.symm⟩)
        · exact Or.inl ⟨hC_lt, hA_gt⟩
      · exfalso; exact h0 (Or.inr ⟨le_of_lt hA_gt, le_of_eq hB0.symm, le_of_lt hC_gt⟩)
    · refine hRot_spec (hRot_spec (hCase1 (zhcpsRotFlagTri (zhcpsRotFlagTri T))
        (by rwa [hRot_det, hRot_det]) hC0 ?_))
      dsimp only [zhcpsRotFlagTri]
      rcases lt_or_gt_of_ne hA0 with hA_lt | hA_gt <;> rcases lt_or_gt_of_ne hB0 with hB_lt | hB_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_lt hA_lt, le_of_lt hB_lt, le_of_eq hC0⟩)
      · exact Or.inl ⟨hA_lt, hB_gt⟩
      · exact Or.inr ⟨hA_gt, hB_lt⟩
      · exfalso; exact h0 (Or.inr ⟨le_of_lt hA_gt, le_of_lt hB_gt, le_of_eq hC0.symm⟩)
    · refine hCase2 T hDet ?_
      rcases hBC_same with ⟨hB_gt, hC_gt⟩ | ⟨hB_lt, hC_lt⟩
      · rcases lt_or_gt_of_ne hA0 with hA_lt | hA_gt
        · exact Or.inl ⟨hA_lt, hB_gt, hC_gt⟩
        · exfalso; exact h0 (Or.inr ⟨le_of_lt hA_gt, le_of_lt hB_gt, le_of_lt hC_gt⟩)
      · rcases lt_or_gt_of_ne hA0 with hA_lt | hA_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt hA_lt, le_of_lt hB_lt, le_of_lt hC_lt⟩)
        · exact Or.inr ⟨hA_gt, hB_lt, hC_lt⟩
    · refine hRot_spec (hCase2 (zhcpsRotFlagTri T) (by rwa [hRot_det]) ?_)
      dsimp only [zhcpsRotFlagTri]
      rcases hCA_same with ⟨hC_gt, hA_gt⟩ | ⟨hC_lt, hA_lt⟩
      · rcases lt_or_gt_of_ne hB0 with hB_lt | hB_gt
        · exact Or.inl ⟨hB_lt, hC_gt, hA_gt⟩
        · exfalso; exact h0 (Or.inr ⟨le_of_lt hA_gt, le_of_lt hB_gt, le_of_lt hC_gt⟩)
      · rcases lt_or_gt_of_ne hB0 with hB_lt | hB_gt
        · exfalso; exact h0 (Or.inl ⟨le_of_lt hA_lt, le_of_lt hB_lt, le_of_lt hC_lt⟩)
        · exact Or.inr ⟨hB_gt, hC_lt, hA_lt⟩
    · refine hRot_spec (hRot_spec (hCase2 (zhcpsRotFlagTri (zhcpsRotFlagTri T))
        (by rwa [hRot_det, hRot_det]) ?_))
      dsimp only [zhcpsRotFlagTri]
      rcases lt_or_gt_of_ne hA0 with hA_lt | hA_gt <;>
        rcases lt_or_gt_of_ne hB0 with hB_lt | hB_gt <;>
        rcases lt_or_gt_of_ne hC0 with hC_lt | hC_gt
      · exfalso; exact h0 (Or.inl ⟨le_of_lt hA_lt, le_of_lt hB_lt, le_of_lt hC_lt⟩)
      · exact Or.inr ⟨hC_gt, hA_lt, hB_lt⟩
      · exfalso; exact hCA_same (Or.inr ⟨hC_lt, hA_lt⟩)
      · exfalso; exact hBC_same (Or.inl ⟨hB_gt, hC_gt⟩)
      · exfalso; exact hBC_same (Or.inr ⟨hB_lt, hC_lt⟩)
      · exfalso; exact hCA_same (Or.inl ⟨hC_gt, hA_gt⟩)
      · exact Or.inl ⟨hC_lt, hA_gt, hB_gt⟩
      · exfalso; exact h0 (Or.inr ⟨le_of_lt hA_gt, le_of_lt hB_gt, le_of_lt hC_gt⟩)
  clear hPhi_lin hPhi_comb2 hEval_comb2 hPhi_comb3 hEval_comb3 hZeroPt_symm hOpp_param
    hZeroPt_props hMemConvTwo hSubTriConv hTriHull_iff hCramer hTriVerts_dist hRot_det
    hRot_verts hRot_hull hExtreme_head hSubTriInter hNoThreeInPair hRefHead hSegZeroEq
    hSegPairs_comm hNotMemImpEq
  
  let flatIdxVal : ∀ {α β : Type} (g : α → List β) (xs : List α), ℕ → ℕ → ℕ :=
    fun g xs i c => ((xs.take i).map (fun x => (g x).length)).sum + c
  have hFlatIdx_lt : ∀ {α β : Type} (g : α → List β) (xs : List α) (i : ℕ)
      (hi : i < xs.length) (c : ℕ) (hc : c < (g (xs[i]'hi)).length),
      flatIdxVal g xs i c < (xs.flatMap g).length := by
    intro α β g xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x tl ih =>
        intro i hi c hc
        cases i with
        | zero =>
            simp only [flatIdxVal, List.take_zero, List.map_nil, List.sum_nil, zero_add,
              List.flatMap_cons, List.length_append]
            simp only [List.getElem_cons_zero] at hc
            omega
        | succ k =>
            have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
            simp only [List.getElem_cons_succ] at hc
            have hrec := ih k hk c hc
            simp only [flatIdxVal, List.take_succ_cons, List.map_cons, List.sum_cons,
              List.flatMap_cons, List.length_append] at hrec ⊢
            omega
  have hFlatIdx_get : ∀ {α β : Type} (g : α → List β) (xs : List α) (i : ℕ)
      (hi : i < xs.length) (c : ℕ) (hc : c < (g (xs[i]'hi)).length)
      (hr : flatIdxVal g xs i c < (xs.flatMap g).length),
      (xs.flatMap g)[flatIdxVal g xs i c]'hr = (g (xs[i]'hi))[c]'hc := by
    intro α β g xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x tl ih =>
        intro i hi c hc hr
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero] at hc ⊢
            simp only [flatIdxVal, List.take_zero, List.map_nil, List.sum_nil, zero_add,
              List.flatMap_cons] at hr ⊢
            exact List.getElem_append_left hc
        | succ k =>
            have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
            simp only [List.getElem_cons_succ] at hc ⊢
            have hEqIdx : flatIdxVal g (x :: tl) (k + 1) c =
                (g x).length + flatIdxVal g tl k c := by
              simp [flatIdxVal, Nat.add_assoc]
            have hge : (g x).length ≤ flatIdxVal g (x :: tl) (k + 1) c := by omega
            have hsub : flatIdxVal g (x :: tl) (k + 1) c - (g x).length =
                flatIdxVal g tl k c := by omega
            simp only [List.flatMap_cons] at hr ⊢
            rw [List.getElem_append_right hge]
            have hr_tl : flatIdxVal g tl k c < (tl.flatMap g).length :=
              hFlatIdx_lt g tl k hk c hc
            have hCongr : ∀ (m : ℕ) (hm : m < (tl.flatMap g).length),
                m = flatIdxVal g tl k c →
                (tl.flatMap g)[m]'hm = (tl.flatMap g)[flatIdxVal g tl k c]'hr_tl := by
              rintro _ hm rfl; rfl
            rw [hCongr _ _ hsub]
            exact ih k hk c hc hr_tl
  have hFlatIdx_inj : ∀ {α β : Type} (g : α → List β) (xs : List α)
      (i₁ : ℕ) (hi₁ : i₁ < xs.length) (c₁ : ℕ) (hc₁ : c₁ < (g (xs[i₁]'hi₁)).length)
      (i₂ : ℕ) (hi₂ : i₂ < xs.length) (c₂ : ℕ) (hc₂ : c₂ < (g (xs[i₂]'hi₂)).length),
      flatIdxVal g xs i₁ c₁ = flatIdxVal g xs i₂ c₂ → i₁ = i₂ ∧ c₁ = c₂ := by
    intro α β g xs
    induction xs with
    | nil => intro i₁ hi₁; simp at hi₁
    | cons x tl ih =>
        intro i₁ hi₁ c₁ hc₁ i₂ hi₂ c₂ hc₂ hEq
        cases i₁ with
        | zero =>
            cases i₂ with
            | zero =>
                simp only [flatIdxVal, List.take_zero, List.map_nil, List.sum_nil, zero_add] at hEq
                exact ⟨rfl, hEq⟩
            | succ k₂ =>
                simp only [List.getElem_cons_zero] at hc₁
                simp only [flatIdxVal, List.take_zero, List.map_nil, List.sum_nil, zero_add,
                  List.take_succ_cons, List.map_cons, List.sum_cons] at hEq
                omega
        | succ k₁ =>
            cases i₂ with
            | zero =>
                simp only [List.getElem_cons_zero] at hc₂
                simp only [flatIdxVal, List.take_zero, List.map_nil, List.sum_nil, zero_add,
                  List.take_succ_cons, List.map_cons, List.sum_cons] at hEq
                omega
            | succ k₂ =>
                have hk₁ : k₁ < tl.length := Nat.lt_of_succ_lt_succ hi₁
                have hk₂ : k₂ < tl.length := Nat.lt_of_succ_lt_succ hi₂
                simp only [List.getElem_cons_succ] at hc₁ hc₂
                have hEq' : flatIdxVal g tl k₁ c₁ = flatIdxVal g tl k₂ c₂ := by
                  simp only [flatIdxVal, List.take_succ_cons, List.map_cons, List.sum_cons,
                    Nat.add_assoc] at hEq
                  exact Nat.add_left_cancel hEq
                obtain ⟨rfl, rfl⟩ := ih k₁ hk₁ c₁ hc₁ k₂ hk₂ c₂ hc₂ hEq'
                exact ⟨rfl, rfl⟩
  have hFlatIdx_surj : ∀ {α β : Type} (g : α → List β) (xs : List α)
      (r : ℕ) (hr : r < (xs.flatMap g).length),
      ∃ (i : ℕ) (hi : i < xs.length) (c : ℕ) (hc : c < (g (xs[i]'hi)).length),
        r = flatIdxVal g xs i c := by
    intro α β g xs
    induction xs with
    | nil => intro r hr; simp at hr
    | cons x tl ih =>
        intro r hr
        simp only [List.flatMap_cons, List.length_append] at hr
        by_cases hlt : r < (g x).length
        · exact ⟨0, by simp, r, by simpa using hlt, by simp [flatIdxVal]⟩
        · obtain ⟨k, hk, c, hc, heq⟩ := ih (r - (g x).length) (by omega)
          refine ⟨k + 1, Nat.succ_lt_succ hk, c, by simpa using hc, ?_⟩
          simp only [flatIdxVal, List.take_succ_cons, List.map_cons, List.sum_cons] at heq ⊢
          omega
  
  rcases hState with ⟨hL_ne, hAlphas_len, hAlphas_valid, hUnion_orig, hPerTri,
    hConf_L, hDist_B, hBdry1_L, hInt2_L⟩
  set B := zhcpsFlatBdryPairs V₀ alphas
  let f := zhcpsSplitFlagSingle Φ n_pl
  let L' := L.flatMap f
  let alphas' := (List.finRange V₀.length).map (fun j =>
    zhcpsRefineAux Φ n_pl (V₀[j.val]'j.isLt)
      (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      (alphas.getD j.val [0]))
  have hDet_L : ∀ i : Fin L.length,
      0 < det3Vec (Φ (L[i.val]'i.isLt).1) (Φ (L[i.val]'i.isLt).2.1) (Φ (L[i.val]'i.isLt).2.2) :=
    fun i => (hPerTri _ (List.getElem_mem i.isLt)).2.1
  have hChildHullSub : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      ∀ S ∈ f T, zhFlagTriHull S ⊆ zhFlagTriHull T := by
    intro T hDet S hS z hz
    rw [← (hLocal T hDet).2.1]
    exact Set.mem_biUnion hS hz
  have hMidInTri : ∀ {S : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)} {x y : Fin n → ℝ},
      x ≠ y → zhFlagHasUndirEdge S x y →
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ zhFlagTriHull S := by
    intro S x y hxy hEdge
    obtain ⟨hx, hy⟩ := (hUndirEdge_iff_mem S hxy).mp hEdge
    exact (convex_convexHull ℝ (zhFlagTriVerts S))
      (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
      (by norm_num) (by norm_num) (by norm_num)
  have hSegSubTri : ∀ {T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)} {p q : Fin n → ℝ},
      p ≠ q → zhFlagHasUndirEdge T p q →
      segment ℝ p q ⊆ zhFlagTriHull T := by
    intro T p q hpq hEdge
    obtain ⟨hp, hq⟩ := (hUndirEdge_iff_mem T hpq).mp hEdge
    rw [← convexHull_pair]
    refine convexHull_mono ?_
    intro z hz; rcases hz with rfl | rfl <;> assumption
  
  have hMeshTail : ∀ (B_new : List ((Fin n → ℝ) × (Fin n → ℝ))),
      B_new = B.flatMap (zhcpsSplitSegPair Φ n_pl) →
      (∀ r₁ r₂ : Fin B_new.length, r₁ ≠ r₂ →
        ({(B_new[r₁.val]'r₁.isLt).1, (B_new[r₁.val]'r₁.isLt).2} : Set (Fin n → ℝ)) ≠
          {(B_new[r₂.val]'r₂.isLt).1, (B_new[r₂.val]'r₂.isLt).2}) ∧
      (∀ r : Fin B_new.length,
        let e' := B_new[r.val]'r.isLt
        e'.1 ≠ e'.2 ∧
        ∃! idx' : Fin L'.length, zhFlagHasUndirEdge (L'[idx'.val]'idx'.isLt) e'.1 e'.2) ∧
      (∀ idx' : Fin L'.length, ∀ x y : Fin n → ℝ,
        x ≠ y →
        zhFlagHasUndirEdge (L'[idx'.val]'idx'.isLt) x y →
        (¬ ∃ r : Fin B_new.length,
          ({x, y} : Set (Fin n → ℝ)) = {(B_new[r.val]'r.isLt).1, (B_new[r.val]'r.isLt).2}) →
        ∃! idx₂' : Fin L'.length,
          idx₂' ≠ idx' ∧ zhFlagHasUndirEdge (L'[idx₂'.val]'idx₂'.isLt) x y) := by
    rintro _ rfl
    let g_seg := zhcpsSplitSegPair Φ n_pl
    refine ⟨?_, ?_, ?_⟩
    
    · intro r₁ r₂ hr_ne hSetEq
      obtain ⟨k₁, hk₁, d₁, hd₁, hr₁_eq⟩ := hFlatIdx_surj g_seg B r₁.val r₁.isLt
      obtain ⟨k₂, hk₂, d₂, hd₂, hr₂_eq⟩ := hFlatIdx_surj g_seg B r₂.val r₂.isLt
      have hGet₁ : (B.flatMap g_seg)[r₁.val]'r₁.isLt = (g_seg (B[k₁]'hk₁))[d₁]'hd₁ := by
        have hCong : (B.flatMap g_seg)[r₁.val]'r₁.isLt =
            (B.flatMap g_seg)[flatIdxVal g_seg B k₁ d₁]'(hr₁_eq ▸ r₁.isLt) := by
          congr 1
        exact hCong.trans (hFlatIdx_get g_seg B k₁ hk₁ d₁ hd₁ _)
      have hGet₂ : (B.flatMap g_seg)[r₂.val]'r₂.isLt = (g_seg (B[k₂]'hk₂))[d₂]'hd₂ := by
        have hCong : (B.flatMap g_seg)[r₂.val]'r₂.isLt =
            (B.flatMap g_seg)[flatIdxVal g_seg B k₂ d₂]'(hr₂_eq ▸ r₂.isLt) := by
          congr 1
        exact hCong.trans (hFlatIdx_get g_seg B k₂ hk₂ d₂ hd₂ _)
      rw [hGet₁, hGet₂] at hSetEq
      set e₁ := B[k₁]'hk₁
      set e₂ := B[k₂]'hk₂
      set s₁ := (g_seg e₁)[d₁]'hd₁
      set s₂ := (g_seg e₂)[d₂]'hd₂
      obtain ⟨he₁_ne, ⟨idx₁, hEdge₁, _⟩⟩ := hBdry1_L ⟨k₁, hk₁⟩
      obtain ⟨he₂_ne, ⟨idx₂, hEdge₂, _⟩⟩ := hBdry1_L ⟨k₂, hk₂⟩
      obtain ⟨hs₁_ne, hm₁_open⟩ := (hSplitSeg_props he₁_ne).1 s₁ (List.getElem_mem hd₁)
      obtain ⟨_, hm₂_open⟩ := (hSplitSeg_props he₂_ne).1 s₂ (List.getElem_mem hd₂)
      have hMidEq : (1 / 2 : ℝ) • s₁.1 + (1 / 2 : ℝ) • s₁.2 =
          (1 / 2 : ℝ) • s₂.1 + (1 / 2 : ℝ) • s₂.2 := by
        rcases hPairEqCases hs₁_ne hSetEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, add_comm]
      have hm_inter : (openSegment ℝ e₁.1 e₁.2 ∩ openSegment ℝ e₂.1 e₂.2).Nonempty :=
        ⟨_, hm₁_open, hMidEq ▸ hm₂_open⟩
      have he_set_eq : ({e₁.1, e₁.2} : Set (Fin n → ℝ)) = {e₂.1, e₂.2} :=
        hOpenSeg_parent_eq (hDet_L idx₁) (hDet_L idx₂) (hConf_L idx₁ idx₂).1
          he₁_ne he₂_ne hEdge₁ hEdge₂ hm_inter
      have hk_eq : (⟨k₁, hk₁⟩ : Fin B.length) = ⟨k₂, hk₂⟩ := by
        by_contra hkne
        exact hDist_B ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hkne he_set_eq
      have hk_val : k₁ = k₂ := congrArg Fin.val hk_eq
      subst hk_val
      have hd_ne : (⟨d₁, hd₁⟩ : Fin (g_seg e₁).length) ≠ ⟨d₂, hd₂⟩ := by
        intro hd_eq
        have hd_val : d₁ = d₂ := congrArg Fin.val hd_eq
        apply hr_ne; apply Fin.ext
        rw [hr₁_eq, hr₂_eq, hd_val]
      exact (hSplitSeg_props he₁_ne).2.1 ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hd_ne hSetEq
    
    · intro r
      obtain ⟨k, hk, d, hd, hr_eq⟩ := hFlatIdx_surj g_seg B r.val r.isLt
      have hGet_r : (B.flatMap g_seg)[r.val]'r.isLt = (g_seg (B[k]'hk))[d]'hd := by
        have hCong : (B.flatMap g_seg)[r.val]'r.isLt =
            (B.flatMap g_seg)[flatIdxVal g_seg B k d]'(hr_eq ▸ r.isLt) := by
          congr 1
        exact hCong.trans (hFlatIdx_get g_seg B k hk d hd _)
      dsimp only
      rw [hGet_r]
      set e := B[k]'hk
      set s := (g_seg e)[d]'hd
      obtain ⟨he_ne, ⟨idx₀, hEdge₀, hUniq₀⟩⟩ := hBdry1_L ⟨k, hk⟩
      obtain ⟨hs_ne, hm_open⟩ := (hSplitSeg_props he_ne).1 s (List.getElem_mem hd)
      refine ⟨hs_ne, ?_⟩
      have hLoc₀ := hLocal (L[idx₀.val]'idx₀.isLt) (hDet_L idx₀)
      obtain ⟨c₀, hc₀_edge, hc₀_uniq⟩ :=
        (hLoc₀.2.2.2.2.2.1 e.1 e.2 he_ne hEdge₀).2 s (List.getElem_mem hd)
      let r₀_val := flatIdxVal f L idx₀.val c₀.val
      have hr₀_lt : r₀_val < L'.length := hFlatIdx_lt f L idx₀.val idx₀.isLt c₀.val c₀.isLt
      refine ⟨⟨r₀_val, hr₀_lt⟩, ?_, ?_⟩
      · dsimp only [L', r₀_val]
        rw [hFlatIdx_get f L idx₀.val idx₀.isLt c₀.val c₀.isLt hr₀_lt]
        exact hc₀_edge
      · intro idx' hEdge'
        obtain ⟨i₁, hi₁, c₁, hc₁, hidx'_eq⟩ := hFlatIdx_surj f L idx'.val idx'.isLt
        have hGet_L' : L'[idx'.val]'idx'.isLt = (f (L[i₁]'hi₁))[c₁]'hc₁ := by
          have hCong : L'[idx'.val]'idx'.isLt =
              L'[flatIdxVal f L i₁ c₁]'(hidx'_eq ▸ idx'.isLt) := by
            congr 1
          exact hCong.trans (hFlatIdx_get f L i₁ hi₁ c₁ hc₁ _)
        rw [hGet_L'] at hEdge'
        let idx₁ : Fin L.length := ⟨i₁, hi₁⟩
        have hLoc₁ := hLocal (L[idx₁.val]'idx₁.isLt) (hDet_L idx₁)
        rcases hLoc₁.2.2.2.2.2.2 ⟨c₁, hc₁⟩ s.1 s.2 hs_ne hEdge' with
          ⟨⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hsum, hmid⟩, _⟩ | ⟨p, q, hpq, hEpq, s', hs', hSet_s⟩
        · exfalso
          have hm_seg : (1 / 2 : ℝ) • s.1 + (1 / 2 : ℝ) • s.2 ∈ segment ℝ e.1 e.2 :=
            openSegment_subset_segment ℝ e.1 e.2 hm_open
          have hExcl := hIntPt_excl (hDet_L idx₁) hα₁ hα₂ hα₃ hsum hmid
          by_cases hEqIdx : idx₁ = idx₀
          · subst hEqIdx
            exact hExcl.1 e.1 e.2 hEdge₀ hm_seg
          · exact hExcl.2 (hConf_L idx₁ idx₀).1 ((hConf_L idx₁ idx₀).2 hEqIdx)
              (hSegSubTri he_ne hEdge₀ hm_seg)
        · obtain ⟨_, hm'_open⟩ := (hSplitSeg_props hpq).1 s' hs'
          have hMidEq : (1 / 2 : ℝ) • s.1 + (1 / 2 : ℝ) • s.2 =
              (1 / 2 : ℝ) • s'.1 + (1 / 2 : ℝ) • s'.2 := by
            rcases hPairEqCases hs_ne hSet_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, add_comm]
          have hSetPQ : ({e.1, e.2} : Set (Fin n → ℝ)) = {p, q} :=
            hOpenSeg_parent_eq (hDet_L idx₀) (hDet_L idx₁) (hConf_L idx₀ idx₁).1
              he_ne hpq hEdge₀ hEpq ⟨_, hm_open, hMidEq ▸ hm'_open⟩
          have hEdge₁_e : zhFlagHasUndirEdge (L[idx₁.val]'idx₁.isLt) e.1 e.2 :=
            (hUndirEdge_congr _ hSetPQ).mpr hEpq
          have hIdxEq : idx₁ = idx₀ := hUniq₀ idx₁ hEdge₁_e
          have hi₁_eq : i₁ = idx₀.val := congrArg Fin.val hIdxEq
          subst hi₁_eq
          have hc₁_eq : (⟨c₁, hc₁⟩ : Fin (f (L[idx₀.val]'idx₀.isLt)).length) = c₀ :=
            hc₀_uniq ⟨c₁, hc₁⟩ hEdge'
          have hc₁_val : c₁ = c₀.val := congrArg Fin.val hc₁_eq
          apply Fin.ext
          rw [hidx'_eq, hc₁_val]
    
    · intro idx' x y hxy hEdge' hNotB'
      obtain ⟨i₁, hi₁, c₁, hc₁, hidx'_eq⟩ := hFlatIdx_surj f L idx'.val idx'.isLt
      have hGet_L' : L'[idx'.val]'idx'.isLt = (f (L[i₁]'hi₁))[c₁]'hc₁ := by
        have hCong : L'[idx'.val]'idx'.isLt =
            L'[flatIdxVal f L i₁ c₁]'(hidx'_eq ▸ idx'.isLt) := by
          congr 1
        exact hCong.trans (hFlatIdx_get f L i₁ hi₁ c₁ hc₁ _)
      rw [hGet_L'] at hEdge'
      let idx₁ : Fin L.length := ⟨i₁, hi₁⟩
      have hLoc₁ := hLocal (L[idx₁.val]'idx₁.isLt) (hDet_L idx₁)
      rcases hLoc₁.2.2.2.2.2.2 ⟨c₁, hc₁⟩ x y hxy hEdge' with
        ⟨⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hsum, hmid⟩, ⟨c₂, ⟨hc₂_ne, hc₂_edge⟩, hc₂_uniq⟩⟩ |
        ⟨p, q, hpq, hEpq, s, hs, hSet_xy⟩
      
      · let r₂_val := flatIdxVal f L i₁ c₂.val
        have hr₂_lt : r₂_val < L'.length := hFlatIdx_lt f L i₁ hi₁ c₂.val c₂.isLt
        refine ⟨⟨r₂_val, hr₂_lt⟩, ⟨?_, ?_⟩, ?_⟩
        · intro hEq
          have hval : r₂_val = idx'.val := congrArg Fin.val hEq
          rw [hidx'_eq] at hval
          obtain ⟨_, hc_eq⟩ := hFlatIdx_inj f L i₁ hi₁ c₂.val c₂.isLt i₁ hi₁ c₁ hc₁ hval
          exact hc₂_ne (Fin.ext hc_eq)
        · dsimp only [L', r₂_val]
          rw [hFlatIdx_get f L i₁ hi₁ c₂.val c₂.isLt hr₂_lt]
          exact hc₂_edge
        · rintro idx₃' ⟨hne₃', hEdge₃'⟩
          obtain ⟨i₃, hi₃, c₃, hc₃, hidx₃'_eq⟩ := hFlatIdx_surj f L idx₃'.val idx₃'.isLt
          have hGet₃ : L'[idx₃'.val]'idx₃'.isLt = (f (L[i₃]'hi₃))[c₃]'hc₃ := by
            have hCong : L'[idx₃'.val]'idx₃'.isLt =
                L'[flatIdxVal f L i₃ c₃]'(hidx₃'_eq ▸ idx₃'.isLt) := by
              congr 1
            exact hCong.trans (hFlatIdx_get f L i₃ hi₃ c₃ hc₃ _)
          rw [hGet₃] at hEdge₃'
          let idx₃ : Fin L.length := ⟨i₃, hi₃⟩
          have hm_in_S₃ : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ zhFlagTriHull ((f (L[i₃]'hi₃))[c₃]'hc₃) :=
            hMidInTri hxy hEdge₃'
          have hm_in_T₃ : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ zhFlagTriHull (L[idx₃.val]'idx₃.isLt) :=
            hChildHullSub _ (hDet_L idx₃) _ (List.getElem_mem hc₃) hm_in_S₃
          have hIdxEq : idx₃ = idx₁ := by
            by_contra hNeIdx
            exact (hIntPt_excl (hDet_L idx₁) hα₁ hα₂ hα₃ hsum hmid).2
              (hConf_L idx₁ idx₃).1 ((hConf_L idx₁ idx₃).2 (Ne.symm hNeIdx)) hm_in_T₃
          have hi₃_eq : i₃ = i₁ := congrArg Fin.val hIdxEq
          subst hi₃_eq
          have hc₃_ne_c₁ : (⟨c₃, hc₃⟩ : Fin (f (L[i₃]'hi₁)).length) ≠ ⟨c₁, hc₁⟩ := by
            intro hc_eq
            have hc_val : c₃ = c₁ := congrArg Fin.val hc_eq
            apply hne₃'; apply Fin.ext
            rw [hidx₃'_eq, hidx'_eq, hc_val]
          have hc₃_eq : (⟨c₃, hc₃⟩ : Fin (f (L[i₃]'hi₁)).length) = c₂ :=
            hc₂_uniq ⟨c₃, hc₃⟩ ⟨hc₃_ne_c₁, hEdge₃'⟩
          have hc₃_val : c₃ = c₂.val := congrArg Fin.val hc₃_eq
          apply Fin.ext
          dsimp only [r₂_val]
          rw [hidx₃'_eq, hc₃_val]
      
      · have hNotB_pq : ¬ ∃ k : Fin B.length,
            ({p, q} : Set (Fin n → ℝ)) = {(B[k.val]'k.isLt).1, (B[k.val]'k.isLt).2} := by
          rintro ⟨k, hk_eq⟩
          set e := B[k.val]'k.isLt
          obtain ⟨he_ne, _⟩ := hBdry1_L k
          obtain ⟨s_b, hs_b, hSet_sb⟩ := ((hSplitSeg_props he_ne).2.2 hk_eq).mp ⟨s, hs, hSet_xy⟩
          rcases List.mem_iff_getElem.mp hs_b with ⟨d, hd, rfl⟩
          let r_b := flatIdxVal g_seg B k.val d
          have hr_b : r_b < (B.flatMap g_seg).length := hFlatIdx_lt g_seg B k.val k.isLt d hd
          apply hNotB'
          refine ⟨⟨r_b, hr_b⟩, ?_⟩
          dsimp only
          rw [hFlatIdx_get g_seg B k.val k.isLt d hd hr_b]
          exact hSet_sb
        obtain ⟨idx₂, ⟨hIdx₂_ne, hEdge_idx₂⟩, hIdx₂_uniq⟩ := hInt2_L idx₁ p q hpq hEpq hNotB_pq
        obtain ⟨c₁_u, _, hc₁_uniq⟩ := (hLoc₁.2.2.2.2.2.1 p q hpq hEpq).2 s hs
        have hc₁_eq_u : (⟨c₁, hc₁⟩ : Fin (f (L[i₁]'hi₁)).length) = c₁_u :=
          hc₁_uniq ⟨c₁, hc₁⟩ ((hUndirEdge_congr _ hSet_xy).mp hEdge')
        have hLoc₂ := hLocal (L[idx₂.val]'idx₂.isLt) (hDet_L idx₂)
        obtain ⟨c₂, hc₂_edge_s, hc₂_uniq⟩ := (hLoc₂.2.2.2.2.2.1 p q hpq hEdge_idx₂).2 s hs
        let r₂_val := flatIdxVal f L idx₂.val c₂.val
        have hr₂_lt : r₂_val < L'.length := hFlatIdx_lt f L idx₂.val idx₂.isLt c₂.val c₂.isLt
        refine ⟨⟨r₂_val, hr₂_lt⟩, ⟨?_, ?_⟩, ?_⟩
        · intro hEq
          have hval : r₂_val = idx'.val := congrArg Fin.val hEq
          rw [hidx'_eq] at hval
          obtain ⟨hi_eq, _⟩ := hFlatIdx_inj f L idx₂.val idx₂.isLt c₂.val c₂.isLt i₁ hi₁ c₁ hc₁ hval
          exact hIdx₂_ne (Fin.ext hi_eq)
        · dsimp only [L', r₂_val]
          rw [hFlatIdx_get f L idx₂.val idx₂.isLt c₂.val c₂.isLt hr₂_lt]
          exact (hUndirEdge_congr _ hSet_xy).mpr hc₂_edge_s
        · rintro idx₃' ⟨hne₃', hEdge₃'⟩
          obtain ⟨i₃, hi₃, c₃, hc₃, hidx₃'_eq⟩ := hFlatIdx_surj f L idx₃'.val idx₃'.isLt
          have hGet₃ : L'[idx₃'.val]'idx₃'.isLt = (f (L[i₃]'hi₃))[c₃]'hc₃ := by
            have hCong : L'[idx₃'.val]'idx₃'.isLt =
                L'[flatIdxVal f L i₃ c₃]'(hidx₃'_eq ▸ idx₃'.isLt) := by
              congr 1
            exact hCong.trans (hFlatIdx_get f L i₃ hi₃ c₃ hc₃ _)
          rw [hGet₃] at hEdge₃'
          let idx₃ : Fin L.length := ⟨i₃, hi₃⟩
          obtain ⟨_, hm_open_pq⟩ := (hSplitSeg_props hpq).1 s hs
          have hMid_xy_s : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y =
              (1 / 2 : ℝ) • s.1 + (1 / 2 : ℝ) • s.2 := by
            rcases hPairEqCases hxy hSet_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, add_comm]
          have hm_open_xy : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openSegment ℝ p q :=
            hMid_xy_s.symm ▸ hm_open_pq
          have hLoc₃ := hLocal (L[idx₃.val]'idx₃.isLt) (hDet_L idx₃)
          rcases hLoc₃.2.2.2.2.2.2 ⟨c₃, hc₃⟩ x y hxy hEdge₃' with
            ⟨⟨β₁, β₂, β₃, hβ₁, hβ₂, hβ₃, hβsum, hmid₃⟩, _⟩ |
            ⟨p₃, q₃, hpq₃, hEpq₃, s₃, hs₃, hSet_s₃⟩
          · exfalso
            have hm_seg_pq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ segment ℝ p q :=
              openSegment_subset_segment ℝ p q hm_open_xy
            have hExcl := hIntPt_excl (hDet_L idx₃) hβ₁ hβ₂ hβ₃ hβsum hmid₃
            by_cases hEqIdx : idx₃ = idx₁
            · have hExcl₁ := hEqIdx ▸ hExcl.1
              exact hExcl₁ p q hEpq hm_seg_pq
            · exact hExcl.2 (hConf_L idx₃ idx₁).1 ((hConf_L idx₃ idx₁).2 hEqIdx)
                (hSegSubTri hpq hEpq hm_seg_pq)
          · obtain ⟨_, hm_open_3⟩ := (hSplitSeg_props hpq₃).1 s₃ hs₃
            have hMid_xy_s₃ : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y =
                (1 / 2 : ℝ) • s₃.1 + (1 / 2 : ℝ) • s₃.2 := by
              rcases hPairEqCases hxy hSet_s₃ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
              · rw [h1, h2, add_comm]
            have hSetPQ₃ : ({p, q} : Set (Fin n → ℝ)) = {p₃, q₃} :=
              hOpenSeg_parent_eq (hDet_L idx₁) (hDet_L idx₃) (hConf_L idx₁ idx₃).1
                hpq hpq₃ hEpq hEpq₃ ⟨_, hm_open_xy, hMid_xy_s₃ ▸ hm_open_3⟩
            have hEdge₃_pq : zhFlagHasUndirEdge (L[idx₃.val]'idx₃.isLt) p q :=
              (hUndirEdge_congr _ hSetPQ₃).mpr hEpq₃
            by_cases hEqIdx₁ : idx₃ = idx₁
            · exfalso
              have hi₃_eq : i₃ = i₁ := congrArg Fin.val hEqIdx₁
              subst hi₃_eq
              have hc₃_eq_u : (⟨c₃, hc₃⟩ : Fin (f (L[i₃]'hi₁)).length) = c₁_u :=
                hc₁_uniq ⟨c₃, hc₃⟩ ((hUndirEdge_congr _ hSet_xy).mp hEdge₃')
              have hc₃_val : c₃ = c₁ := congrArg Fin.val (hc₃_eq_u.trans hc₁_eq_u.symm)
              apply hne₃'; apply Fin.ext
              rw [hidx₃'_eq, hidx'_eq, hc₃_val]
            · have hIdx₃_eq : idx₃ = idx₂ := hIdx₂_uniq idx₃ ⟨hEqIdx₁, hEdge₃_pq⟩
              have hi₃_eq : i₃ = idx₂.val := congrArg Fin.val hIdx₃_eq
              subst hi₃_eq
              have hc₃_eq : (⟨c₃, hc₃⟩ : Fin (f (L[idx₂.val]'idx₂.isLt)).length) = c₂ :=
                hc₂_uniq ⟨c₃, hc₃⟩ ((hUndirEdge_congr _ hSet_xy).mp hEdge₃')
              have hc₃_val : c₃ = c₂.val := congrArg Fin.val hc₃_eq
              apply Fin.ext
              dsimp only [r₂_val]
              rw [hidx₃'_eq, hc₃_val]
  obtain ⟨hTail7, hTail8, hTail9⟩ := hMeshTail (zhcpsFlatBdryPairs V₀ alphas') (hFlatBdry_comm V₀ alphas)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hTail7, hTail8, hTail9⟩
  
  · have hL_pos : 0 < L.length := List.length_pos_iff.mpr hL_ne
    have hCh_ne : f (L[0]'hL_pos) ≠ [] := (hLocal _ (hDet_L ⟨0, hL_pos⟩)).1
    have hCh_pos : 0 < (f (L[0]'hL_pos)).length := List.length_pos_iff.mpr hCh_ne
    exact List.length_pos_iff.mp (Nat.zero_lt_of_lt (hFlatIdx_lt f L 0 hL_pos 0 hCh_pos))
  
  · simp only [List.length_map, List.length_finRange]
  
  · intro ts' hts'
    rcases List.mem_map.mp hts' with ⟨j, _, rfl⟩
    have hj_a : j.val < alphas.length := by rw [hAlphas_len]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj_a]
    obtain ⟨h1, h2, h3, h4⟩ := hAlphas_valid _ (List.getElem_mem hj_a)
    exact hRefAlpha _ _ _ h1 h2 h3 h4
  
  · rw [← hUnion_orig]
    ext z
    simp only [List.mem_flatMap, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨S', ⟨T, hT, hS'⟩, hz⟩
      refine ⟨T, hT, ?_⟩
      exact hChildHullSub T (hPerTri T hT).2.1 S' hS' hz
    · rintro ⟨T, hT, hz⟩
      rw [← (hLocal T (hPerTri T hT).2.1).2.1] at hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨S', hS', hzS'⟩
      exact ⟨S', ⟨T, hT, hS'⟩, hzS'⟩
  
  · intro S' hS'
    rcases List.mem_flatMap.mp hS' with ⟨T, hT, hS'_in_T⟩
    obtain ⟨⟨T₀, hT₀, hT_sub⟩, hDetT, hPrevT⟩ := hPerTri T hT
    have hLocT := hLocal T hDetT
    have hSub_ST : zhFlagTriHull S' ⊆ zhFlagTriHull T := hChildHullSub T hDetT S' hS'_in_T
    refine ⟨⟨T₀, hT₀, hSub_ST.trans hT_sub⟩, hLocT.2.2.1 S' hS'_in_T, ?_⟩
    intro n_p hn_p
    rcases List.mem_cons.mp hn_p with rfl | hprev
    · exact hLocT.2.2.2.1 S' hS'_in_T
    · rcases hPrevT n_p hprev with hle | hge
      · exact Or.inl (fun z hz => hle z (hSub_ST hz))
      · exact Or.inr (fun z hz => hge z (hSub_ST hz))
  
  · intro r₁ r₂
    obtain ⟨i₁, hi₁, c₁, hc₁, hr₁_eq⟩ := hFlatIdx_surj f L r₁.val r₁.isLt
    obtain ⟨i₂, hi₂, c₂, hc₂, hr₂_eq⟩ := hFlatIdx_surj f L r₂.val r₂.isLt
    have hGet₁ : L'[r₁.val]'r₁.isLt = (f (L[i₁]'hi₁))[c₁]'hc₁ := by
      have hCong : L'[r₁.val]'r₁.isLt =
          L'[flatIdxVal f L i₁ c₁]'(hr₁_eq ▸ r₁.isLt) := by
        congr 1
      exact hCong.trans (hFlatIdx_get f L i₁ hi₁ c₁ hc₁ _)
    have hGet₂ : L'[r₂.val]'r₂.isLt = (f (L[i₂]'hi₂))[c₂]'hc₂ := by
      have hCong : L'[r₂.val]'r₂.isLt =
          L'[flatIdxVal f L i₂ c₂]'(hr₂_eq ▸ r₂.isLt) := by
        congr 1
      exact hCong.trans (hFlatIdx_get f L i₂ hi₂ c₂ hc₂ _)
    dsimp only
    rw [hGet₁, hGet₂]
    by_cases hi_eq : i₁ = i₂
    
    · subst hi_eq
      have hLoc₁ := hLocal (L[i₁]'hi₁) (hDet_L ⟨i₁, hi₁⟩)
      obtain ⟨hInter_c, hDist_c⟩ := hLoc₁.2.2.2.2.1 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      refine ⟨hInter_c, fun hr_ne => hDist_c ?_⟩
      intro hc_eq
      have hc_val : c₁ = c₂ := congrArg Fin.val hc_eq
      apply hr_ne; apply Fin.ext
      rw [hr₁_eq, hr₂_eq, hc_val]
    
    · let idx₁ : Fin L.length := ⟨i₁, hi₁⟩
      let idx₂ : Fin L.length := ⟨i₂, hi₂⟩
      have hIdx_ne : idx₁ ≠ idx₂ := fun h => hi_eq (congrArg Fin.val h)
      set T₁ := L[i₁]'hi₁
      set T₂ := L[i₂]'hi₂
      set S₁ := (f T₁)[c₁]'hc₁
      set S₂ := (f T₂)[c₂]'hc₂
      have hLoc₁ := hLocal T₁ (hDet_L idx₁)
      have hLoc₂ := hLocal T₂ (hDet_L idx₂)
      have hSub₁ : zhFlagTriHull S₁ ⊆ zhFlagTriHull T₁ :=
        hChildHullSub T₁ (hDet_L idx₁) S₁ (List.getElem_mem hc₁)
      have hSub₂ : zhFlagTriHull S₂ ⊆ zhFlagTriHull T₂ :=
        hChildHullSub T₂ (hDet_L idx₂) S₂ (List.getElem_mem hc₂)
      have hDetS₁ : 0 < det3Vec (Φ S₁.1) (Φ S₁.2.1) (Φ S₁.2.2) :=
        hLoc₁.2.2.1 S₁ (List.getElem_mem hc₁)
      obtain ⟨hConf12, hNeT12⟩ := hConf_L idx₁ idx₂
      obtain ⟨p, q, hpq, hEpq₁, hI_sub⟩ := hCrossFaceBound (hDet_L idx₁) (hNeT12 hIdx_ne)
      set I := zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂
      refine ⟨?_, ?_⟩
      · apply Set.Subset.antisymm
        · rintro z ⟨hz₁, hz₂⟩
          have hzI : z ∈ convexHull ℝ I := by
            rw [← hConf12]; exact ⟨hSub₁ hz₁, hSub₂ hz₂⟩
          by_cases hp : p ∈ I <;> by_cases hq : q ∈ I
          · have hEq_pq : ({p, q} : Set (Fin n → ℝ)) ⊆ I := by
              intro w hw; rcases hw with rfl | rfl <;> assumption
            have hEpq₂ : zhFlagHasUndirEdge T₂ p q :=
              (hUndirEdge_iff_mem T₂ hpq).mpr ⟨hp.2, hq.2⟩
            have hz_seg : z ∈ segment ℝ p q := by
              rw [← convexHull_pair]; exact convexHull_mono hI_sub hzI
            have hE₁ := (hLoc₁.2.2.2.2.2.1 p q hpq hEpq₁).1 S₁ (List.getElem_mem hc₁)
            have hE₂ := (hLoc₂.2.2.2.2.2.1 p q hpq hEpq₂).1 S₂ (List.getElem_mem hc₂)
            by_cases hOpp : (zhcpsPlaneEval Φ n_pl p < 0 ∧ 0 < zhcpsPlaneEval Φ n_pl q) ∨
                (0 < zhcpsPlaneEval Φ n_pl p ∧ zhcpsPlaneEval Φ n_pl q < 0)
            · obtain ⟨hEq1, hSubW1⟩ := hE₁.1 hOpp
              obtain ⟨hEq2, hSubW2⟩ := hE₂.1 hOpp
              have hzW1 : z ∈ convexHull ℝ (zhFlagTriVerts S₁ ∩ {p, zhcpsEdgeZeroPt Φ n_pl p q, q}) := by
                rw [← hEq1]; exact ⟨hz₁, hz_seg⟩
              have hzW2 : z ∈ convexHull ℝ (zhFlagTriVerts S₂ ∩ {p, zhcpsEdgeZeroPt Φ n_pl p q, q}) := by
                rw [← hEq2]; exact ⟨hz₂, hz_seg⟩
              have hzInter : z ∈ convexHull ℝ
                  ((zhFlagTriVerts S₁ ∩ {p, zhcpsEdgeZeroPt Φ n_pl p q, q}) ∩
                   (zhFlagTriVerts S₂ ∩ {p, zhcpsEdgeZeroPt Φ n_pl p q, q})) := by
                rw [← hSubSplitInter hOpp hSubW1 hSubW2]
                exact ⟨hzW1, hzW2⟩
              refine convexHull_mono ?_ hzInter
              rintro w ⟨⟨hw1, _⟩, ⟨hw2, _⟩⟩
              exact ⟨hw1, hw2⟩
            · have hEq1 := hE₁.2 hOpp
              have hEq2 := hE₂.2 hOpp
              have hzW1 : z ∈ convexHull ℝ (zhFlagTriVerts S₁ ∩ {p, q}) := by
                rw [← hEq1]; exact ⟨hz₁, hz_seg⟩
              have hzW2 : z ∈ convexHull ℝ (zhFlagTriVerts S₂ ∩ {p, q}) := by
                rw [← hEq2]; exact ⟨hz₂, hz_seg⟩
              have hzInter : z ∈ convexHull ℝ
                  ((zhFlagTriVerts S₁ ∩ {p, q}) ∩ (zhFlagTriVerts S₂ ∩ {p, q})) := by
                rw [← hSubPairInter hpq Set.inter_subset_right Set.inter_subset_right]
                exact ⟨hzW1, hzW2⟩
              refine convexHull_mono ?_ hzInter
              rintro w ⟨⟨hw1, _⟩, ⟨hw2, _⟩⟩
              exact ⟨hw1, hw2⟩
          · have hI_p : I ⊆ ({p} : Set (Fin n → ℝ)) := by
              intro w hw
              rcases hI_sub hw with rfl | rfl
              · rfl
              · exact absurd hw hq
            have hzp : z = p := by
              have := convexHull_mono hI_p hzI
              rwa [convexHull_singleton] at this
            subst hzp
            exact subset_convexHull ℝ _
              ⟨hExtreme_mem (hDet_L idx₁) hp.1 hSub₁ hz₁,
               hExtreme_mem (hDet_L idx₂) hp.2 hSub₂ hz₂⟩
          · have hI_q : I ⊆ ({q} : Set (Fin n → ℝ)) := by
              intro w hw
              rcases hI_sub hw with rfl | rfl
              · exact absurd hw hp
              · rfl
            have hzq : z = q := by
              have := convexHull_mono hI_q hzI
              rwa [convexHull_singleton] at this
            subst hzq
            exact subset_convexHull ℝ _
              ⟨hExtreme_mem (hDet_L idx₁) hq.1 hSub₁ hz₁,
               hExtreme_mem (hDet_L idx₂) hq.2 hSub₂ hz₂⟩
          · exfalso
            have hI_emp : I = ∅ := by
              ext w; constructor
              · intro hw
                rcases hI_sub hw with rfl | rfl
                · exact hp hw
                · exact hq hw
              · exact False.elim
            rw [hI_emp, convexHull_empty] at hzI
            exact hzI
        · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
            (convexHull_mono Set.inter_subset_right)
      · intro _ hVertsEq
        have hHullEq : zhFlagTriHull S₁ = zhFlagTriHull S₂ := by
          simp only [zhFlagTriHull, hVertsEq]
        have hSubSeg : zhFlagTriHull S₁ ⊆ segment ℝ p q := by
          intro z hz
          have hzI : z ∈ convexHull ℝ I := by
            rw [← hConf12]; exact ⟨hSub₁ hz, hSub₂ (hHullEq ▸ hz)⟩
          rw [← convexHull_pair]
          exact convexHull_mono hI_sub hzI
        exact hHull_not_sub_seg hDetS₁ p q hSubSeg


theorem zhcps_prefix_sum_subdiv_poly_simple : ∀ (n : ℕ) (V₀ : List (Fin n → ℝ)) (alphas : List (List ℝ)),
      3 ≤ V₀.length →
      V₀.Nodup →
      (∃ (Φ : (Fin n → ℝ) →ᵃ[ℝ] R3)
         (L₀ : List ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ))),
        (∀ T ∈ L₀, 0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2)) ∧
        (∀ T₁ ∈ L₀, ∀ T₂ ∈ L₀,
          zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ =
            convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂)) ∧
        (∀ k : Fin V₀.length,
          ∃ T ∈ L₀,
            zhFlagHasUndirEdge T (V₀[k.val]'k.isLt)
              (V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))) →
      alphas.length = V₀.length →
      (∀ ts ∈ alphas,
        ts ≠ [] ∧
        (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
        (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) →
      let V_sub := zhcpsFlatBdryVerts V₀ alphas
      let B := zhcpsFlatBdryPairs V₀ alphas
      V_sub.length = (alphas.map List.length).sum ∧
      3 ≤ V_sub.length ∧
      B.length = V_sub.length ∧
      (∀ i : Fin V_sub.length, ∀ hiB : i.val < B.length,
        B[i.val]'hiB =
          (V_sub[i.val]'i.isLt,
           V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ j : Fin V₀.length, ∀ hj : j.val < alphas.length,
        let ts := alphas[j.val]'hj
        let off := ((alphas.take j.val).map List.length).sum
        ∀ m : Fin ts.length,
          let t_lo := ts[m.val]'m.isLt
          let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
          ∃ h_idx : off + m.val < V_sub.length,
            V_sub[off + m.val]'h_idx =
              (1 - t_lo) • (V₀[j.val]'j.isLt) +
                t_lo • (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∧
            V_sub[(off + m.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
              (1 - t_hi) • (V₀[j.val]'j.isLt) +
                t_hi • (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
      (∀ Ψ : (Fin n → ℝ) → (ℝ × ℝ),
        Set.InjOn Ψ
          (⋃ i : Fin V_sub.length,
            segment ℝ (V_sub[i.val]'i.isLt)
              (V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
        (∀ i : Fin V_sub.length,
          Ψ '' (segment ℝ (V_sub[i.val]'i.isLt)
                  (V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            segment ℝ (Ψ (V_sub[i.val]'i.isLt))
              (Ψ (V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) →
        IsSimplePoly2D (V_sub.map Ψ)) :=
by
  have hGetEq : ∀ {γ : Type} (L : List γ) (p q : ℕ) (hp : p < L.length) (hq : q < L.length),
      p = q → L[p]'hp = L[q]'hq := by
    rintro γ L p _ hp hq rfl; rfl
  have hListGetEq : ∀ {γ : Type} {L₁ L₂ : List γ} (hL : L₁ = L₂)
      (p : ℕ) (hp₁ : p < L₁.length) (hp₂ : p < L₂.length),
      L₁[p]'hp₁ = L₂[p]'hp₂ := by
    rintro γ L₁ _ rfl p hp₁ hp₂; rfl
  have hMod2 : ∀ (k K : ℕ), ((k + 1) % K + 1) % K = (k + 2) % K := by
    intro k K
    rw [Nat.mod_add_mod]

  
  have hSegPairs : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (a b : E) (ts : List ℝ),
      (zhcpsSegPairs a b ts).length = ts.length ∧
      ∀ (m : ℕ) (hm : m < ts.length) (hmP : m < (zhcpsSegPairs a b ts).length),
        let t_lo := ts[m]'hm
        let t_hi := if h1 : m + 1 < ts.length then ts[m + 1]'h1 else 1
        (zhcpsSegPairs a b ts)[m]'hmP =
          ((1 - t_lo) • a + t_lo • b, (1 - t_hi) • a + t_hi • b) := by
    intro E _ _ a b ts
    induction ts with
    | nil =>
      refine ⟨rfl, fun m hm _ => False.elim (Nat.not_lt_zero m hm)⟩
    | cons t₀ rest ih =>
      cases rest with
      | nil =>
        refine ⟨rfl, fun m hm hmP => ?_⟩
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0
        simp [zhcpsSegPairs]
      | cons t₁ rest' =>
        have hlen : (zhcpsSegPairs a b (t₀ :: t₁ :: rest')).length = (t₀ :: t₁ :: rest').length := by
          simp only [zhcpsSegPairs, List.length_append, List.length_cons, List.length_nil, ih.1]
          omega
        refine ⟨hlen, fun m hm hmP => ?_⟩
        cases m with
        | zero =>
          have h1 : 0 + 1 < (t₀ :: t₁ :: rest').length := by simp
          dsimp only
          simp only [h1, ↓reduceDIte]
          simp [zhcpsSegPairs]
        | succ m' =>
          have hm'_lt : m' < (t₁ :: rest').length := by
            simp only [List.length_cons] at hm ⊢
            omega
          have hm'_ltP : m' < (zhcpsSegPairs a b (t₁ :: rest')).length := by rw [ih.1]; exact hm'_lt
          have hget : (zhcpsSegPairs a b (t₀ :: t₁ :: rest'))[m' + 1]'hmP =
              (zhcpsSegPairs a b (t₁ :: rest'))[m']'hm'_ltP := by
            simp [zhcpsSegPairs]
          rw [hget, ih.2 m' hm'_lt hm'_ltP]
          dsimp only
          have hlo : (t₁ :: rest')[m']'hm'_lt = (t₀ :: t₁ :: rest')[m' + 1]'hm := rfl
          have hhi : (if h1 : m' + 1 < (t₁ :: rest').length then (t₁ :: rest')[m' + 1]'h1 else 1) =
              (if h2 : (m' + 1) + 1 < (t₀ :: t₁ :: rest').length then
                (t₀ :: t₁ :: rest')[(m' + 1) + 1]'h2 else 1) := by
            by_cases h1 : m' + 1 < (t₁ :: rest').length
            · have h2 : (m' + 1) + 1 < (t₀ :: t₁ :: rest').length := Nat.succ_lt_succ h1
              simp only [h1, h2, ↓reduceDIte]
              rfl
            · have h2 : ¬ ((m' + 1) + 1 < (t₀ :: t₁ :: rest').length) :=
                fun hc => h1 (Nat.lt_of_succ_lt_succ hc)
              simp only [h1, h2, ↓reduceDIte]
          rw [hlo, hhi]

  have hFlatMap_get : ∀ {α β : Type} (g : α → List β) (l : List α)
      (k : ℕ) (hk : k < l.length) (m : ℕ) (hm : m < (g (l[k]'hk)).length),
      let off := ((l.take k).map (fun x => (g x).length)).sum
      ∃ h_idx : off + m < (l.flatMap g).length,
        (l.flatMap g)[off + m]'h_idx = (g (l[k]'hk))[m]'hm := by
    intro α β g l
    induction l with
    | nil =>
      intro k hk
      exact False.elim (Nat.not_lt_zero k hk)
    | cons x xs ih =>
      intro k hk m hm
      cases k with
      | zero =>
        dsimp only
        have hm' : m < (g x).length := hm
        have hoff0 : (((x :: xs).take 0).map (fun a => (g a).length)).sum + m = m := by simp
        have hm_app : m < ((x :: xs).flatMap g).length := by
          simp only [List.flatMap_cons, List.length_append]
          omega
        have h_idx : (((x :: xs).take 0).map (fun a => (g a).length)).sum + m <
            ((x :: xs).flatMap g).length := by
          rw [hoff0]; exact hm_app
        refine ⟨h_idx, ?_⟩
        rw [hGetEq ((x :: xs).flatMap g) _ m h_idx hm_app hoff0]
        simp only [List.flatMap_cons, List.getElem_append_left hm']
        rfl
      | succ k' =>
        have hk' : k' < xs.length := by simp at hk; omega
        have hm' : m < (g (xs[k']'hk')).length := hm
        obtain ⟨h_idx', h_eq'⟩ := ih k' hk' m hm'
        dsimp only at h_idx' h_eq' ⊢
        let off' := ((xs.take k').map (fun a => (g a).length)).sum
        have hoff : (((x :: xs).take (k' + 1)).map (fun a => (g a).length)).sum =
            (g x).length + off' := by
          simp [off']
        have h_idx : (((x :: xs).take (k' + 1)).map (fun a => (g a).length)).sum + m <
            ((x :: xs).flatMap g).length := by
          rw [hoff]
          simp only [List.flatMap_cons, List.length_append]
          omega
        refine ⟨h_idx, ?_⟩
        have hge : (g x).length ≤
            (((x :: xs).take (k' + 1)).map (fun a => (g a).length)).sum + m := by
          rw [hoff]; omega
        simp only [List.flatMap_cons, List.getElem_append_right hge]
        have hsub : (((x :: xs).take (k' + 1)).map (fun a => (g a).length)).sum + m - (g x).length =
            off' + m := by
          rw [hoff]; omega
        rw [hGetEq (xs.flatMap g) _ (off' + m) _ h_idx' hsub]
        exact h_eq'

  have hFlatMap_inv : ∀ {α β : Type} (g : α → List β) (l : List α)
      (i : ℕ) (hi : i < (l.flatMap g).length),
      ∃ (k : ℕ) (hk : k < l.length) (m : ℕ) (hm : m < (g (l[k]'hk)).length),
        i = ((l.take k).map (fun x => (g x).length)).sum + m := by
    intro α β g l
    induction l with
    | nil =>
      intro i hi
      simp at hi
    | cons x xs ih =>
      intro i hi
      simp only [List.flatMap_cons, List.length_append] at hi
      by_cases hlt : i < (g x).length
      · refine ⟨0, by simp, i, hlt, ?_⟩
        simp
      · have hge : (g x).length ≤ i := Nat.le_of_not_lt hlt
        obtain ⟨k', hk', m, hm, hi'⟩ := ih (i - (g x).length) (by omega)
        refine ⟨k' + 1, by simp; omega, m, hm, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

  have hTakeSucc : ∀ (L : List (List ℝ)) (k : ℕ) (hk : k < L.length),
      ((L.take (k + 1)).map List.length).sum =
        ((L.take k).map List.length).sum + (L[k]'hk).length := by
    intro L
    induction L with
    | nil =>
      intro k hk
      exact False.elim (Nat.not_lt_zero k hk)
    | cons ts rest ih =>
      intro k hk
      cases k with
      | zero => simp
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, ih k' hk']
        have hget : (ts :: rest)[k' + 1]'hk = rest[k']'hk' := rfl
        rw [hget]
        omega

  have hSumGeLen : ∀ (L : List (List ℝ)), (∀ ts ∈ L, ts ≠ []) →
      L.length ≤ (L.map List.length).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons ts rest ih =>
      intro hne
      have hts_ne : ts ≠ [] := hne ts (by simp)
      have hts_pos : 0 < ts.length := List.length_pos_iff_ne_nil.mpr hts_ne
      have hrest : rest.length ≤ (rest.map List.length).sum :=
        ih (fun u hu => hne u (by simp [hu]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

  
  intro n V₀ alphas hM₀_ge3 hV₀_nodup hWit hAlphasLen hAlphasProps
  dsimp only
  set V_sub := zhcpsFlatBdryVerts V₀ alphas
  set B := zhcpsFlatBdryPairs V₀ alphas
  set M₀ := V₀.length
  have hM₀_pos : 0 < M₀ := by omega

  let gV : Fin M₀ → List (Fin n → ℝ) := fun j =>
    zhSubdivSegPts (V₀[j.val]'j.isLt)
      (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      (alphas.getD j.val [0])
  let gB : Fin M₀ → List ((Fin n → ℝ) × (Fin n → ℝ)) := fun j =>
    zhcpsSegPairs (V₀[j.val]'j.isLt)
      (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      (alphas.getD j.val [0])

  have hVsub_def : V_sub = (List.finRange M₀).flatMap gV := rfl
  have hB_def : B = (List.finRange M₀).flatMap gB := rfl

  have hFinGet : ∀ (j : Fin M₀) (h : j.val < (List.finRange M₀).length),
      (List.finRange M₀)[j.val]'h = j := by
    intro j h
    ext
    simp [List.getElem_finRange]

  have hAlphasGetD : ∀ (j : Fin M₀),
      alphas.getD j.val [0] = alphas[j.val]'(by omega) := by
    intro j
    exact List.getD_eq_getElem alphas [0] (by omega)

  have hgV_len : ∀ (j : Fin M₀), (gV j).length = (alphas[j.val]'(by omega)).length := by
    intro j
    dsimp only [gV, zhSubdivSegPts]
    rw [List.length_map, hAlphasGetD j]

  have hgB_len : ∀ (j : Fin M₀), (gB j).length = (alphas[j.val]'(by omega)).length := by
    intro j
    dsimp only [gB]
    rw [(hSegPairs _ _ _).1, hAlphasGetD j]

  have hMapV : (List.finRange M₀).map (fun j => (gV j).length) = alphas.map List.length := by
    refine List.ext_getElem ?_ (fun k hk₁ hk₂ => ?_)
    · simp [M₀, hAlphasLen]
    · simp only [List.getElem_map]
      have hk_m0 : k < M₀ := by simp at hk₁; exact hk₁
      let jk : Fin M₀ := ⟨k, hk_m0⟩
      have hfin : (List.finRange M₀)[k]'(by simp [hk_m0]) = jk :=
        hFinGet jk (by simp)
      rw [hfin, hgV_len jk]

  have hMapB : (List.finRange M₀).map (fun j => (gB j).length) = alphas.map List.length := by
    refine List.ext_getElem ?_ (fun k hk₁ hk₂ => ?_)
    · simp [M₀, hAlphasLen]
    · simp only [List.getElem_map]
      have hk_m0 : k < M₀ := by simp at hk₁; exact hk₁
      let jk : Fin M₀ := ⟨k, hk_m0⟩
      have hfin : (List.finRange M₀)[k]'(by simp [hk_m0]) = jk :=
        hFinGet jk (by simp)
      rw [hfin, hgB_len jk]

  have hV_len : V_sub.length = (alphas.map List.length).sum := by
    rw [hVsub_def, List.length_flatMap, hMapV]

  have hB_len : B.length = V_sub.length := by
    rw [hB_def, List.length_flatMap, hMapB, hV_len]

  have hV_ge3 : 3 ≤ V_sub.length := by
    rw [hV_len]
    have hle := hSumGeLen alphas (fun ts hts => (hAlphasProps ts hts).1)
    omega

  have hV_pos : 0 < V_sub.length := by omega

  have hOffV : ∀ k : ℕ,
      (((List.finRange M₀).take k).map (fun j => (gV j).length)).sum =
        ((alphas.take k).map List.length).sum := by
    intro k
    rw [List.map_take, hMapV, ← List.map_take]

  have hOffB : ∀ k : ℕ,
      (((List.finRange M₀).take k).map (fun j => (gB j).length)).sum =
        ((alphas.take k).map List.length).sum := by
    intro k
    rw [List.map_take, hMapB, ← List.map_take]

  have hGetV_raw : ∀ (j : Fin M₀) (hj : j.val < alphas.length)
      (m : Fin (alphas[j.val]'hj).length),
      let off := ((alphas.take j.val).map List.length).sum
      let ts := alphas[j.val]'hj
      let t_lo := ts[m.val]'m.isLt
      ∃ h_idx : off + m.val < V_sub.length,
        V_sub[off + m.val]'h_idx =
          (1 - t_lo) • (V₀[j.val]'j.isLt) +
            t_lo • (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro j hj m
    dsimp only
    have hj_fr : j.val < (List.finRange M₀).length := by simp [j.isLt]
    have hgV_eq : gV ((List.finRange M₀)[j.val]'hj_fr) = gV j :=
      congrArg gV (hFinGet j hj_fr)
    have hm_gV : m.val < (gV ((List.finRange M₀)[j.val]'hj_fr)).length := by
      rw [hgV_eq, hgV_len j]
      exact m.isLt
    obtain ⟨h_idx0, h_eq0⟩ := hFlatMap_get gV (List.finRange M₀) j.val hj_fr m.val hm_gV
    have h_idx : ((alphas.take j.val).map List.length).sum + m.val < V_sub.length := by
      rw [← hOffV j.val, hVsub_def]
      exact h_idx0
    refine ⟨h_idx, ?_⟩
    have h1 : V_sub[((alphas.take j.val).map List.length).sum + m.val]'h_idx =
        ((List.finRange M₀).flatMap gV)[(((List.finRange M₀).take j.val).map (fun x => (gV x).length)).sum + m.val]'h_idx0 := by
      exact hGetEq V_sub _ _ h_idx h_idx0 (by rw [hOffV j.val])
    rw [h1, h_eq0]
    have hm_gVj : m.val < (gV j).length := by rw [hgV_len j]; exact m.isLt
    rw [hListGetEq hgV_eq m.val hm_gV hm_gVj]
    simp only [gV, zhSubdivSegPts, List.getElem_map]
    have hm_d : m.val < (alphas.getD j.val [0]).length := by
      rw [hAlphasGetD j]; exact m.isLt
    have ht_eq : (alphas.getD j.val [0])[m.val]'hm_d = (alphas[j.val]'hj)[m.val]'m.isLt :=
      hListGetEq (hAlphasGetD j) m.val hm_d m.isLt
    rw [ht_eq]

  
  have hLookupSucc : ∀ (j : Fin M₀) (hj : j.val < alphas.length)
      (m : Fin (alphas[j.val]'hj).length),
      let ts := alphas[j.val]'hj
      let off := ((alphas.take j.val).map List.length).sum
      let t_lo := ts[m.val]'m.isLt
      let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
      let a_j := V₀[j.val]'j.isLt
      let b_j := V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      ∃ h_idx : off + m.val < V_sub.length,
        V_sub[off + m.val]'h_idx = (1 - t_lo) • a_j + t_lo • b_j ∧
        V_sub[(off + m.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
          (1 - t_hi) • a_j + t_hi • b_j ∧
        (∀ hm : m.val + 1 < ts.length,
          (off + m.val + 1) % V_sub.length = off + (m.val + 1)) ∧
        (m.val + 1 = ts.length →
          (off + m.val + 1) % V_sub.length =
            ((alphas.take ((j.val + 1) % M₀)).map List.length).sum) := by
    intro j hj m
    dsimp only
    obtain ⟨h_idx, h_lo⟩ := hGetV_raw j hj m
    refine ⟨h_idx, h_lo, ?_⟩
    by_cases hm : m.val + 1 < (alphas[j.val]'hj).length
    · 
      simp only [hm, ↓reduceDIte]
      obtain ⟨h_idx1, h_lo1⟩ := hGetV_raw j hj ⟨m.val + 1, hm⟩
      dsimp only at h_idx1 h_lo1
      have h_assoc : ((alphas.take j.val).map List.length).sum + m.val + 1 =
          ((alphas.take j.val).map List.length).sum + (m.val + 1) := by omega
      have h_mod : (((alphas.take j.val).map List.length).sum + m.val + 1) % V_sub.length =
          ((alphas.take j.val).map List.length).sum + (m.val + 1) := by
        rw [h_assoc]
        exact Nat.mod_eq_of_lt h_idx1
      refine ⟨?_, fun _ => h_mod, fun hm_eq => by omega⟩
      rw [hGetEq V_sub _ _ _ h_idx1 h_mod]
      exact h_lo1
    · 
      simp only [hm, ↓reduceDIte, sub_self, zero_smul, one_smul, zero_add]
      have hm_eq : m.val + 1 = (alphas[j.val]'hj).length := by omega
      have h_sum_step : ((alphas.take j.val).map List.length).sum + m.val + 1 =
          ((alphas.take (j.val + 1)).map List.length).sum := by
        rw [hTakeSucc alphas j.val hj]
        omega
      by_cases hj1 : j.val + 1 < M₀
      · 
        have hj1_mod : (j.val + 1) % M₀ = j.val + 1 := Nat.mod_eq_of_lt hj1
        have hj1_a : j.val + 1 < alphas.length := by omega
        let j' : Fin M₀ := ⟨j.val + 1, hj1⟩
        have hts'_props := hAlphasProps (alphas[j'.val]'hj1_a) (List.getElem_mem _)
        have h0' : 0 < (alphas[j'.val]'hj1_a).length :=
          List.length_pos_iff_ne_nil.mpr hts'_props.1
        obtain ⟨h_idx', h_lo'⟩ := hGetV_raw j' hj1_a ⟨0, h0'⟩
        dsimp only [j'] at h_idx' h_lo'
        have ht0' : (alphas[j.val + 1]'hj1_a)[0]'h0' = 0 := hts'_props.2.1 h0'
        have h_lt_V : ((alphas.take (j.val + 1)).map List.length).sum < V_sub.length := by
          omega
        have h_mod : (((alphas.take j.val).map List.length).sum + m.val + 1) % V_sub.length =
            ((alphas.take (j.val + 1)).map List.length).sum := by
          rw [h_sum_step]
          exact Nat.mod_eq_of_lt h_lt_V
        refine ⟨?_, False.elim, fun _ => ?_⟩
        · rw [hGetEq V_sub _ _ _ h_idx' (by omega), h_lo', ht0', sub_zero, one_smul, zero_smul, add_zero]
          exact hGetEq V₀ _ _ hj1 _ hj1_mod.symm
        · rw [hj1_mod]
          exact h_mod
      · 
        have hj_eq : j.val + 1 = M₀ := by omega
        have hj1_mod : (j.val + 1) % M₀ = 0 := by rw [hj_eq, Nat.mod_self]
        have h_tot : ((alphas.take (j.val + 1)).map List.length).sum = V_sub.length := by
          rw [hj_eq, ← hAlphasLen, List.take_of_length_le le_rfl, hV_len]
        have h_mod : (((alphas.take j.val).map List.length).sum + m.val + 1) % V_sub.length = 0 := by
          rw [h_sum_step, h_tot, Nat.mod_self]
        have h0_a : 0 < alphas.length := by omega
        let j0 : Fin M₀ := ⟨0, hM₀_pos⟩
        have hts0_props := hAlphasProps (alphas[0]'h0_a) (List.getElem_mem _)
        have h0_ts0 : 0 < (alphas[0]'h0_a).length :=
          List.length_pos_iff_ne_nil.mpr hts0_props.1
        obtain ⟨h_idx0, h_lo0⟩ := hGetV_raw j0 h0_a ⟨0, h0_ts0⟩
        dsimp only [j0] at h_idx0 h_lo0
        have ht0_0 : (alphas[0]'h0_a)[0]'h0_ts0 = 0 := hts0_props.2.1 h0_ts0
        have h_zero_sum : ((alphas.take 0).map List.length).sum + 0 = 0 := by simp
        refine ⟨?_, False.elim, fun _ => ?_⟩
        · rw [hGetEq V_sub _ _ _ h_idx0 (h_mod.trans h_zero_sum.symm),
            h_lo0, ht0_0, sub_zero, one_smul, zero_smul, add_zero]
          exact hGetEq V₀ _ _ hM₀_pos _ hj1_mod.symm
        · rw [hj1_mod]
          simp only [List.take_zero, List.map_nil, List.sum_nil]
          exact h_mod

  have hConj5 : ∀ j : Fin V₀.length, ∀ hj : j.val < alphas.length,
      let ts := alphas[j.val]'hj
      let off := ((alphas.take j.val).map List.length).sum
      ∀ m : Fin ts.length,
        let t_lo := ts[m.val]'m.isLt
        let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
        ∃ h_idx : off + m.val < V_sub.length,
          V_sub[off + m.val]'h_idx =
            (1 - t_lo) • (V₀[j.val]'j.isLt) +
              t_lo • (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∧
          V_sub[(off + m.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
            (1 - t_hi) • (V₀[j.val]'j.isLt) +
              t_hi • (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro j hj ts off m
    obtain ⟨h_idx, h_lo, h_hi, _, _⟩ := hLookupSucc j hj m
    exact ⟨h_idx, h_lo, h_hi⟩

  have hConj4 : ∀ i : Fin V_sub.length, ∀ hiB : i.val < B.length,
      B[i.val]'hiB =
        (V_sub[i.val]'i.isLt,
         V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    intro i hiB
    have hi_fm : i.val < ((List.finRange M₀).flatMap gV).length := i.isLt
    obtain ⟨k, hk_fr, m_raw, hm_raw, hi_eq⟩ := hFlatMap_inv gV (List.finRange M₀) i.val hi_fm
    have hk_m0 : k < M₀ := by simpa using hk_fr
    let j : Fin M₀ := ⟨k, hk_m0⟩
    have hj_a : j.val < alphas.length := by omega
    have hgV_eq : gV ((List.finRange M₀)[k]'hk_fr) = gV j :=
      congrArg gV (hFinGet j hk_fr)
    have hm_lt : m_raw < (alphas[j.val]'hj_a).length := by
      rw [hgV_eq, hgV_len j] at hm_raw
      exact hm_raw
    let m : Fin (alphas[j.val]'hj_a).length := ⟨m_raw, hm_lt⟩
    have hi_off : i.val = ((alphas.take j.val).map List.length).sum + m.val := by
      rw [hi_eq, hOffV k]
    obtain ⟨h_idxV, h_loV, h_hiV, _, _⟩ := hLookupSucc j hj_a m
    have hgB_eq : gB ((List.finRange M₀)[k]'hk_fr) = gB j :=
      congrArg gB (hFinGet j hk_fr)
    have hm_gB : m.val < (gB ((List.finRange M₀)[k]'hk_fr)).length := by
      rw [hgB_eq, hgB_len j]; exact m.isLt
    obtain ⟨h_idxB, h_eqB⟩ := hFlatMap_get gB (List.finRange M₀) k hk_fr m.val hm_gB
    have hB_get1 : B[i.val]'hiB =
        ((List.finRange M₀).flatMap gB)[(((List.finRange M₀).take k).map (fun x => (gB x).length)).sum + m.val]'h_idxB :=
      hGetEq B _ _ hiB h_idxB (by rw [hi_off, hOffB k])
    rw [hB_get1, h_eqB]
    have hm_gBj : m.val < (gB j).length := by rw [hgB_len j]; exact m.isLt
    rw [hListGetEq hgB_eq m.val hm_gB hm_gBj]
    dsimp only [gB]
    have hm_d : m.val < (alphas.getD j.val [0]).length := by
      rw [hAlphasGetD j]; exact m.isLt
    have hPair := (hSegPairs (V₀[j.val]'j.isLt)
      (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
      (alphas.getD j.val [0])).2 m.val hm_d hm_gBj
    dsimp only at hPair
    rw [hPair]
    have ht_lo_eq : (alphas.getD j.val [0])[m.val]'hm_d = (alphas[j.val]'hj_a)[m.val]'m.isLt :=
      hListGetEq (hAlphasGetD j) m.val hm_d m.isLt
    have ht_hi_eq : (if h1 : m.val + 1 < (alphas.getD j.val [0]).length then
        (alphas.getD j.val [0])[m.val + 1]'h1 else 1) =
        (if h2 : m.val + 1 < (alphas[j.val]'hj_a).length then
          (alphas[j.val]'hj_a)[m.val + 1]'h2 else 1) := by
      by_cases h2 : m.val + 1 < (alphas[j.val]'hj_a).length
      · have h1 : m.val + 1 < (alphas.getD j.val [0]).length := by
          rw [hAlphasGetD j]; exact h2
        simp only [h1, h2, ↓reduceDIte]
        exact hListGetEq (hAlphasGetD j) (m.val + 1) h1 h2
      · have h1 : ¬ (m.val + 1 < (alphas.getD j.val [0]).length) := by
          rw [hAlphasGetD j]; exact h2
        simp only [h1, h2, ↓reduceDIte]
    rw [ht_lo_eq, ht_hi_eq]
    have hV_get0 : V_sub[i.val]'i.isLt =
        V_sub[((alphas.take j.val).map List.length).sum + m.val]'h_idxV :=
      hGetEq V_sub _ _ i.isLt h_idxV hi_off
    have hV_get1 : V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        V_sub[(((alphas.take j.val).map List.length).sum + m.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idxV)) :=
      hGetEq V_sub _ _ _ _ (by rw [hi_off])
    rw [hV_get0, hV_get1, h_loV, h_hiV]

  
  obtain ⟨Φ, L₀, hDet₀, hConf₀, hEdge₀⟩ := hWit

  have hTwoCombMem : ∀ (u₁ u₂ : Fin n → ℝ) (S : Set (Fin n → ℝ)) (β₁ β₂ : ℝ),
      0 ≤ β₁ → 0 ≤ β₂ → β₁ + β₂ = 1 →
      (0 < β₁ → u₁ ∈ convexHull ℝ S) →
      (0 < β₂ → u₂ ∈ convexHull ℝ S) →
      β₁ • u₁ + β₂ • u₂ ∈ convexHull ℝ S := by
    intro u₁ u₂ S β₁ β₂ hβ₁ hβ₂ hsum hu₁ hu₂
    rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
    · have hβ₂_eq : β₂ = 1 := by linarith
      subst hβ₂_eq
      simp only [zero_smul, one_smul, zero_add]
      exact hu₂ zero_lt_one
    · rcases eq_or_lt_of_le hβ₂ with rfl | hβ₂_pos
      · have hβ₁_eq : β₁ = 1 := by linarith
        subst hβ₁_eq
        simp only [one_smul, zero_smul, add_zero]
        exact hu₁ zero_lt_one
      · exact (convex_convexHull ℝ S) (hu₁ hβ₁_pos) (hu₂ hβ₂_pos) hβ₁ hβ₂ hsum

  have hThreeCombMem : ∀ (w₁ w₂ w₃ : Fin n → ℝ) (S : Set (Fin n → ℝ)) (α₁ α₂ α₃ : ℝ),
      0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
      (0 < α₁ → w₁ ∈ S) → (0 < α₂ → w₂ ∈ S) → (0 < α₃ → w₃ ∈ S) →
      α₁ • w₁ + α₂ • w₂ + α₃ • w₃ ∈ convexHull ℝ S := by
    intro w₁ w₂ w₃ S α₁ α₂ α₃ hα₁ hα₂ hα₃ hsum hw₁ hw₂ hw₃
    let s := α₂ + α₃
    have hs_nn : 0 ≤ s := by dsimp [s]; linarith
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hα₂0 : α₂ = 0 := by dsimp [s] at hs0; linarith
      have hα₃0 : α₃ = 0 := by dsimp [s] at hs0; linarith
      have hα₁1 : α₁ = 1 := by linarith
      rw [hα₁1, hα₂0, hα₃0]
      simp only [one_smul, zero_smul, add_zero]
      exact subset_convexHull ℝ S (hw₁ (by linarith))
    · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let q := (α₂ / s) • w₂ + (α₃ / s) • w₃
      have hq_mem : q ∈ convexHull ℝ S := by
        refine hTwoCombMem w₂ w₃ S (α₂ / s) (α₃ / s)
          (div_nonneg hα₂ (le_of_lt hs_pos))
          (div_nonneg hα₃ (le_of_lt hs_pos))
          (by rw [← add_div]; exact div_self hs_ne)
          (fun h => subset_convexHull ℝ S (hw₂ ((div_pos_iff_of_pos_right hs_pos).mp h)))
          (fun h => subset_convexHull ℝ S (hw₃ ((div_pos_iff_of_pos_right hs_pos).mp h)))
      have hcomb : α₁ • w₁ + s • q = α₁ • w₁ + α₂ • w₂ + α₃ • w₃ := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
          ← add_assoc]
      rw [← hcomb]
      exact hTwoCombMem w₁ q S α₁ s hα₁ (le_of_lt hs_pos) (by dsimp [s]; linarith)
        (fun h => subset_convexHull ℝ S (hw₁ h))
        (fun _ => hq_mem)

  have hPhiAff2 : ∀ (x y : Fin n → ℝ) (a b : ℝ), a + b = 1 →
      Φ (a • x + b • y) = a • Φ x + b • Φ y := by
    intro x y a b hab
    have ha : a = 1 - b := by linarith
    calc Φ (a • x + b • y)
        = Φ ((1 - b) • x + b • y) := by rw [ha]
      _ = Φ (AffineMap.lineMap x y b) := by rw [AffineMap.lineMap_apply_module]
      _ = AffineMap.lineMap (Φ x) (Φ y) b := Φ.apply_lineMap x y b
      _ = (1 - b) • Φ x + b • Φ y := AffineMap.lineMap_apply_module (Φ x) (Φ y) b
      _ = a • Φ x + b • Φ y := by rw [← ha]

  have hTriSubInter : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
      0 < det3Vec (Φ T.1) (Φ T.2.1) (Φ T.2.2) →
      ∀ (U V : Set (Fin n → ℝ)),
        U ⊆ zhFlagTriVerts T → V ⊆ zhFlagTriVerts T →
        convexHull ℝ U ∩ convexHull ℝ V = convexHull ℝ (U ∩ V) := by
    intro T hD U V hU hV
    set w₁ := T.1
    set w₂ := T.2.1
    set w₃ := T.2.2
    let D := det3Vec (Φ w₁) (Φ w₂) (Φ w₃)
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let lam1 : (Fin n → ℝ) → ℝ := fun z => det3Vec (Φ z) (Φ w₂) (Φ w₃) / D
    let lam2 : (Fin n → ℝ) → ℝ := fun z => det3Vec (Φ w₁) (Φ z) (Φ w₃) / D
    let lam3 : (Fin n → ℝ) → ℝ := fun z => det3Vec (Φ w₁) (Φ w₂) (Φ z) / D
    have hlam1_aff : ∀ x y : Fin n → ℝ, ∀ a b : ℝ, a + b = 1 →
        lam1 (a • x + b • y) = a * lam1 x + b * lam1 y := by
      intro x y a b hab
      dsimp only [lam1]
      rw [hPhiAff2 x y a b hab]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have hlam2_aff : ∀ x y : Fin n → ℝ, ∀ a b : ℝ, a + b = 1 →
        lam2 (a • x + b • y) = a * lam2 x + b * lam2 y := by
      intro x y a b hab
      dsimp only [lam2]
      rw [hPhiAff2 x y a b hab]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have hlam3_aff : ∀ x y : Fin n → ℝ, ∀ a b : ℝ, a + b = 1 →
        lam3 (a • x + b • y) = a * lam3 x + b * lam3 y := by
      intro x y a b hab
      dsimp only [lam3]
      rw [hPhiAff2 x y a b hab]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have h11 : lam1 w₁ = 1 := div_self hD_ne
    have h12 : lam1 w₂ = 0 := by dsimp [lam1, det3Vec]; ring
    have h13 : lam1 w₃ = 0 := by dsimp [lam1, det3Vec]; ring
    have h21 : lam2 w₁ = 0 := by dsimp [lam2, det3Vec]; ring
    have h22 : lam2 w₂ = 1 := div_self hD_ne
    have h23 : lam2 w₃ = 0 := by dsimp [lam2, det3Vec]; ring
    have h31 : lam3 w₁ = 0 := by dsimp [lam3, det3Vec]; ring
    have h32 : lam3 w₂ = 0 := by dsimp [lam3, det3Vec]; ring
    have h33 : lam3 w₃ = 1 := div_self hD_ne
    let C_T : Set (Fin n → ℝ) :=
      {z | 0 ≤ lam1 z ∧ 0 ≤ lam2 z ∧ 0 ≤ lam3 z ∧
        lam1 z + lam2 z + lam3 z = 1 ∧
        z = lam1 z • w₁ + lam2 z • w₂ + lam3 z • w₃}
    have hSubCT : zhFlagTriVerts T ⊆ C_T := by
      intro z hz
      change z = w₁ ∨ z = w₂ ∨ z = w₃ at hz
      change 0 ≤ lam1 z ∧ 0 ≤ lam2 z ∧ 0 ≤ lam3 z ∧
        lam1 z + lam2 z + lam3 z = 1 ∧
        z = lam1 z • w₁ + lam2 z • w₂ + lam3 z • w₃
      rcases hz with rfl | rfl | rfl
      · refine ⟨by rw [h11]; norm_num, by rw [h21], by rw [h31],
          by rw [h11, h21, h31]; norm_num, ?_⟩
        rw [h11, h21, h31]; simp
      · refine ⟨by rw [h12], by rw [h22]; norm_num, by rw [h32],
          by rw [h12, h22, h32]; norm_num, ?_⟩
        rw [h12, h22, h32]; simp
      · refine ⟨by rw [h13], by rw [h23], by rw [h33]; norm_num,
          by rw [h13, h23, h33]; norm_num, ?_⟩
        rw [h13, h23, h33]; simp
    have hConvCT : Convex ℝ C_T := by
      rintro x ⟨hx1, hx2, hx3, hxs, hxeq⟩ y ⟨hy1, hy2, hy3, hys, hyeq⟩ a b ha hb hab
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hlam1_aff x y a b hab]; nlinarith
      · rw [hlam2_aff x y a b hab]; nlinarith
      · rw [hlam3_aff x y a b hab]; nlinarith
      · rw [hlam1_aff x y a b hab, hlam2_aff x y a b hab, hlam3_aff x y a b hab]
        calc a * lam1 x + b * lam1 y + (a * lam2 x + b * lam2 y) + (a * lam3 x + b * lam3 y)
            = a * (lam1 x + lam2 x + lam3 x) + b * (lam1 y + lam2 y + lam3 y) := by ring
          _ = a * 1 + b * 1 := by rw [hxs, hys]
          _ = 1 := by linarith
      · rw [hlam1_aff x y a b hab, hlam2_aff x y a b hab, hlam3_aff x y a b hab]
        conv_lhs => rw [hxeq, hyeq]
        ext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hHullCT : zhFlagTriHull T ⊆ C_T := convexHull_min hSubCT hConvCT
    have hZero1 : ∀ S : Set (Fin n → ℝ), S ⊆ zhFlagTriVerts T → w₁ ∉ S →
        ∀ z ∈ convexHull ℝ S, lam1 z = 0 := by
      intro S hS hw₁
      refine convexHull_min (fun u hu => ?_) (fun x hx y hy a b _ _ hab => ?_)
      · have huT := hS hu
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at huT
        rcases huT with rfl | rfl | rfl
        · exact False.elim (hw₁ hu)
        · exact h12
        · exact h13
      · change lam1 x = 0 at hx
        change lam1 y = 0 at hy
        change lam1 (a • x + b • y) = 0
        rw [hlam1_aff x y a b hab, hx, hy]; ring
    have hZero2 : ∀ S : Set (Fin n → ℝ), S ⊆ zhFlagTriVerts T → w₂ ∉ S →
        ∀ z ∈ convexHull ℝ S, lam2 z = 0 := by
      intro S hS hw₂
      refine convexHull_min (fun u hu => ?_) (fun x hx y hy a b _ _ hab => ?_)
      · have huT := hS hu
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at huT
        rcases huT with rfl | rfl | rfl
        · exact h21
        · exact False.elim (hw₂ hu)
        · exact h23
      · change lam2 x = 0 at hx
        change lam2 y = 0 at hy
        change lam2 (a • x + b • y) = 0
        rw [hlam2_aff x y a b hab, hx, hy]; ring
    have hZero3 : ∀ S : Set (Fin n → ℝ), S ⊆ zhFlagTriVerts T → w₃ ∉ S →
        ∀ z ∈ convexHull ℝ S, lam3 z = 0 := by
      intro S hS hw₃
      refine convexHull_min (fun u hu => ?_) (fun x hx y hy a b _ _ hab => ?_)
      · have huT := hS hu
        simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at huT
        rcases huT with rfl | rfl | rfl
        · exact h31
        · exact h32
        · exact False.elim (hw₃ hu)
      · change lam3 x = 0 at hx
        change lam3 y = 0 at hy
        change lam3 (a • x + b • y) = 0
        rw [hlam3_aff x y a b hab, hx, hy]; ring
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro z ⟨hzU, hzV⟩
    obtain ⟨hl1, hl2, hl3, hlsum, hzeq⟩ := hHullCT (convexHull_mono hU hzU)
    rw [hzeq]
    refine hThreeCombMem w₁ w₂ w₃ (U ∩ V) (lam1 z) (lam2 z) (lam3 z)
      hl1 hl2 hl3 hlsum (fun hp => ⟨?_, ?_⟩) (fun hp => ⟨?_, ?_⟩) (fun hp => ⟨?_, ?_⟩)
    · by_contra hnot; linarith [hZero1 U hU hnot z hzU]
    · by_contra hnot; linarith [hZero1 V hV hnot z hzV]
    · by_contra hnot; linarith [hZero2 U hU hnot z hzU]
    · by_contra hnot; linarith [hZero2 V hV hnot z hzV]
    · by_contra hnot; linarith [hZero3 U hU hnot z hzU]
    · by_contra hnot; linarith [hZero3 V hV hnot z hzV]

  have hMeshSubInter : ∀ (T₁ T₂ : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)),
      T₁ ∈ L₀ → T₂ ∈ L₀ →
      ∀ (E₁ E₂ : Set (Fin n → ℝ)),
        E₁ ⊆ zhFlagTriVerts T₁ → E₂ ⊆ zhFlagTriVerts T₂ →
        convexHull ℝ E₁ ∩ convexHull ℝ E₂ = convexHull ℝ (E₁ ∩ E₂) := by
    intro T₁ T₂ hT₁ hT₂ E₁ E₂ hE₁ hE₂
    let I := zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro z ⟨hz₁, hz₂⟩
    have hzI : z ∈ convexHull ℝ I := by
      have hmem : z ∈ zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ :=
        ⟨convexHull_mono hE₁ hz₁, convexHull_mono hE₂ hz₂⟩
      rwa [hConf₀ T₁ hT₁ T₂ hT₂] at hmem
    have hz_E₁I : z ∈ convexHull ℝ (E₁ ∩ I) := by
      rw [← hTriSubInter T₁ (hDet₀ T₁ hT₁) E₁ I hE₁ Set.inter_subset_left]
      exact ⟨hz₁, hzI⟩
    have hz_E₁IE₂ : z ∈ convexHull ℝ ((E₁ ∩ I) ∩ E₂) := by
      have hSubI₂ : E₁ ∩ I ⊆ zhFlagTriVerts T₂ :=
        Set.inter_subset_right.trans Set.inter_subset_right
      rw [← hTriSubInter T₂ (hDet₀ T₂ hT₂) (E₁ ∩ I) E₂ hSubI₂ hE₂]
      exact ⟨hz_E₁I, hz₂⟩
    have hSetEq : (E₁ ∩ I) ∩ E₂ = E₁ ∩ E₂ := by
      ext u
      simp only [I, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hE₁ h.1, hE₂ h.2⟩, h.2⟩⟩
    rwa [hSetEq] at hz_E₁IE₂

  have hEdgeSubVerts : ∀ (T : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) (x y : Fin n → ℝ),
      zhFlagHasUndirEdge T x y → ({x, y} : Set (Fin n → ℝ)) ⊆ zhFlagTriVerts T := by
    intro T x y hEdge u hu
    rcases hEdge with h | h | h <;>
      (rw [h] at hu;
       simp only [zhFlagTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢;
       tauto)

  have hModSuccNe : ∀ k : Fin M₀, k.val ≠ (k.val + 1) % M₀ := by
    intro k
    by_cases hc : k.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt hc]; omega
    · have hlast : k.val + 1 = M₀ := by omega
      rw [hlast, Nat.mod_self]; omega

  have hModSucc2Ne : ∀ k : Fin M₀, k.val ≠ (k.val + 2) % M₀ := by
    intro k
    by_cases hc2 : k.val + 2 < M₀
    · rw [Nat.mod_eq_of_lt hc2]; omega
    · by_cases hc1 : k.val + 2 = M₀
      · rw [hc1, Nat.mod_self]; omega
      · have h1 : k.val + 2 = 1 + M₀ := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

  have hModInj : ∀ j₁ j₂ : Fin M₀,
      (j₁.val + 1) % M₀ = (j₂.val + 1) % M₀ → j₁.val = j₂.val := by
    intro j₁ j₂ hEq
    by_cases hc₁ : j₁.val + 1 < M₀ <;> by_cases hc₂ : j₂.val + 1 < M₀
    · rw [Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hEq; omega
    · have hl₂ : j₂.val + 1 = M₀ := by omega
      rw [Nat.mod_eq_of_lt hc₁, hl₂, Nat.mod_self] at hEq; omega
    · have hl₁ : j₁.val + 1 = M₀ := by omega
      rw [hl₁, Nat.mod_self, Nat.mod_eq_of_lt hc₂] at hEq; omega
    · omega

  have hBaseNe : ∀ j : Fin M₀,
      V₀[j.val]'j.isLt ≠ V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos) := by
    intro j hEq
    exact hModSuccNe j ((List.Nodup.getElem_inj_iff hV₀_nodup).mp hEq)

  have hBaseAdj : ∀ j : Fin M₀,
      segment ℝ (V₀[j.val]'j.isLt) (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)) ∩
        segment ℝ (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos))
          (V₀[(j.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos)) =
        {V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)} := by
    intro j
    let j₁ : Fin M₀ := ⟨(j.val + 1) % M₀, Nat.mod_lt _ hM₀_pos⟩
    obtain ⟨T₁, hT₁, hE₁⟩ := hEdge₀ j
    obtain ⟨T₂, hT₂, hE₂⟩ := hEdge₀ j₁
    have hv₂_eq : V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt)) =
        V₀[(j.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos) :=
      hGetEq V₀ _ _ _ _ (hMod2 j.val M₀)
    rw [hv₂_eq] at hE₂
    rw [← convexHull_pair, ← convexHull_pair,
      hMeshSubInter T₁ T₂ hT₁ hT₂ _ _ (hEdgeSubVerts T₁ _ _ hE₁) (hEdgeSubVerts T₂ _ _ hE₂)]
    have hPairInter :
        ({V₀[j.val]'j.isLt, V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)} : Set (Fin n → ℝ)) ∩
          {V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos),
           V₀[(j.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos)} =
        {V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)} := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hright⟩
        · rcases hright with hEq1 | hEq2
          · exact hEq1
          · exfalso
            exact hModSucc2Ne j ((List.Nodup.getElem_inj_iff hV₀_nodup).mp hEq2)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, Or.inl rfl⟩
    rw [hPairInter, convexHull_singleton]

  have hBaseDisj : ∀ j₁ j₂ : Fin M₀,
      j₁.val ≠ j₂.val →
      (j₁.val + 1) % M₀ ≠ j₂.val →
      (j₂.val + 1) % M₀ ≠ j₁.val →
      Disjoint
        (segment ℝ (V₀[j₁.val]'j₁.isLt) (V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)))
        (segment ℝ (V₀[j₂.val]'j₂.isLt) (V₀[(j₂.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos))) := by
    intro j₁ j₂ hj_ne hj12 hj21
    rw [Set.disjoint_iff_inter_eq_empty]
    obtain ⟨T₁, hT₁, hE₁⟩ := hEdge₀ j₁
    obtain ⟨T₂, hT₂, hE₂⟩ := hEdge₀ j₂
    rw [← convexHull_pair, ← convexHull_pair,
      hMeshSubInter T₁ T₂ hT₁ hT₂ _ _ (hEdgeSubVerts T₁ _ _ hE₁) (hEdgeSubVerts T₂ _ _ hE₂)]
    have hPairEmpty :
        ({V₀[j₁.val]'j₁.isLt, V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)} : Set (Fin n → ℝ)) ∩
          {V₀[j₂.val]'j₂.isLt, V₀[(j₂.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)} = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2⟩
      rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
      · exact hj_ne ((List.Nodup.getElem_inj_iff hV₀_nodup).mp hEq)
      · exact hj21 ((List.Nodup.getElem_inj_iff hV₀_nodup).mp hEq).symm
      · exact hj12 ((List.Nodup.getElem_inj_iff hV₀_nodup).mp hEq)
      · exact hj_ne (hModInj j₁ j₂ ((List.Nodup.getElem_inj_iff hV₀_nodup).mp hEq))
    rw [hPairEmpty, convexHull_empty]

  
  have hTsMono : ∀ ts ∈ alphas, ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ < m₂) (h₂ : m₂ < ts.length),
      ts[m₁]'(Nat.lt_trans hm₁₂ h₂) < ts[m₂]'h₂ := by
    intro ts hts m₁ m₂
    induction m₂ with
    | zero =>
      intro hm₁₂
      exact False.elim (Nat.not_lt_zero m₁ hm₁₂)
    | succ k ih =>
      intro hm₁₂ h₂
      have hstep := (hAlphasProps ts hts).2.2.1 k h₂
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm₁₂ with hlt | rfl
      · exact lt_trans (ih hlt (Nat.lt_of_succ_lt h₂)) hstep
      · exact hstep

  have hLineInj : ∀ {a b : Fin n → ℝ}, a ≠ b →
      Function.Injective (fun t : ℝ => (1 - t) • a + t • b) := by
    intro a b hab t₁ t₂ hEq
    dsimp only at hEq
    have hsub : (t₁ - t₂) • (b - a) = 0 := by
      calc (t₁ - t₂) • (b - a)
          = ((1 - t₁) • a + t₁ • b) - ((1 - t₂) • a + t₂ • b) := by
              ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        _ = 0 := sub_eq_zero.mpr hEq
    rcases smul_eq_zero.mp hsub with ht0 | hba0
    · linarith
    · exact False.elim (hab (sub_eq_zero.mp hba0).symm)

  have hSubSegEq : ∀ (a b : Fin n → ℝ) (t_lo t_hi : ℝ), t_lo ≤ t_hi →
      segment ℝ ((1 - t_lo) • a + t_lo • b) ((1 - t_hi) • a + t_hi • b) =
        (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc t_lo t_hi := by
    intro a b t_lo t_hi hle
    ext z
    rw [segment_eq_image ℝ]
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨(1 - θ) * t_lo + θ * t_hi, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rintro ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have ht_eq : t = t_lo := by linarith
        subst ht_eq
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp
      · have hpos : 0 < t_hi - t_lo := by linarith
        have hne : t_hi - t_lo ≠ 0 := ne_of_gt hpos
        let θ := (t - t_lo) / (t_hi - t_lo)
        refine ⟨θ, ⟨div_nonneg (by linarith) (le_of_lt hpos),
          (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        have ht_comb : (1 - θ) * t_lo + θ * t_hi = t := by
          dsimp only [θ]
          field_simp [hne]
          ring
        ext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc (1 - θ) * ((1 - t_lo) * a r + t_lo * b r) +
              θ * ((1 - t_hi) * a r + t_hi * b r)
            = (1 - ((1 - θ) * t_lo + θ * t_hi)) * a r +
              ((1 - θ) * t_lo + θ * t_hi) * b r := by ring
          _ = (1 - t) * a r + t * b r := by rw [ht_comb]

  have hSubSegSubBase : ∀ (a b : Fin n → ℝ) (t_lo t_hi : ℝ),
      0 ≤ t_lo → t_lo ≤ t_hi → t_hi ≤ 1 →
      segment ℝ ((1 - t_lo) • a + t_lo • b) ((1 - t_hi) • a + t_hi • b) ⊆ segment ℝ a b := by
    intro a b t_lo t_hi h0 hle h1
    rw [hSubSegEq a b t_lo t_hi hle, segment_eq_image ℝ a b]
    exact Set.image_mono (fun t ht => ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩)

  
  have hDecompIdx : ∀ (i : Fin V_sub.length),
      ∃ (j : Fin M₀) (hj : j.val < alphas.length)
        (m : Fin (alphas[j.val]'hj).length),
        i.val = ((alphas.take j.val).map List.length).sum + m.val := by
    intro i
    obtain ⟨k, hk_fr, m_raw, hm_raw, hi_eq⟩ :=
      hFlatMap_inv gV (List.finRange M₀) i.val i.isLt
    have hk_m0 : k < M₀ := by simpa using hk_fr
    let j : Fin M₀ := ⟨k, hk_m0⟩
    have hj : j.val < alphas.length := by omega
    have hgV_eq : gV ((List.finRange M₀)[k]'hk_fr) = gV j :=
      congrArg gV (hFinGet j hk_fr)
    have hm_lt : m_raw < (alphas[j.val]'hj).length := by
      rw [hgV_eq, hgV_len j] at hm_raw
      exact hm_raw
    exact ⟨j, hj, ⟨m_raw, hm_lt⟩, by rw [hi_eq, hOffV k]⟩

  have hParamBounds : ∀ (j : Fin M₀) (hj : j.val < alphas.length)
      (m : Fin (alphas[j.val]'hj).length),
      let ts := alphas[j.val]'hj
      let t_lo := ts[m.val]'m.isLt
      let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
      0 ≤ t_lo ∧ t_lo < t_hi ∧ t_hi ≤ 1 ∧
      (t_lo = 0 → m.val = 0) ∧
      (t_hi = 1 → m.val + 1 = ts.length) := by
    intro j hj m
    dsimp only
    have hts_p := hAlphasProps (alphas[j.val]'hj) (List.getElem_mem _)
    have hlo_mem := hts_p.2.2.2 ((alphas[j.val]'hj)[m.val]'m.isLt) (List.getElem_mem _)
    have hlo_0 : 0 ≤ (alphas[j.val]'hj)[m.val]'m.isLt := hlo_mem.1
    have hlo_eq0 : (alphas[j.val]'hj)[m.val]'m.isLt = 0 → m.val = 0 := by
      intro h0eq
      by_contra hne0
      have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hne0
      have h0_lt : 0 < (alphas[j.val]'hj).length := Nat.lt_trans hm_pos m.isLt
      have ht0 : (alphas[j.val]'hj)[0]'h0_lt = 0 := hts_p.2.1 h0_lt
      have hlt := hTsMono (alphas[j.val]'hj) (List.getElem_mem _) 0 m.val hm_pos m.isLt
      linarith
    by_cases hm : m.val + 1 < (alphas[j.val]'hj).length
    · simp only [hm, ↓reduceDIte]
      have hhi_mem := hts_p.2.2.2 ((alphas[j.val]'hj)[m.val + 1]'hm) (List.getElem_mem _)
      refine ⟨hlo_0, hts_p.2.2.1 m.val hm, le_of_lt hhi_mem.2, hlo_eq0, fun h1 => ?_⟩
      linarith [hhi_mem.2]
    · simp only [hm, ↓reduceDIte]
      exact ⟨hlo_0, hlo_mem.2, le_rfl, hlo_eq0, fun _ => by omega⟩

  let M := V_sub.length
  let subSeg : Fin M → Set (Fin n → ℝ) := fun i =>
    segment ℝ (V_sub[i.val]'i.isLt)
      (V_sub[(i.val + 1) % M]'(Nat.mod_lt _ hV_pos))

  have hSubSegForm : ∀ (i : Fin M) (j : Fin M₀) (hj : j.val < alphas.length)
      (m : Fin (alphas[j.val]'hj).length),
      i.val = ((alphas.take j.val).map List.length).sum + m.val →
      let ts := alphas[j.val]'hj
      let t_lo := ts[m.val]'m.isLt
      let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
      let a_j := V₀[j.val]'j.isLt
      let b_j := V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)
      V_sub[i.val]'i.isLt = (1 - t_lo) • a_j + t_lo • b_j ∧
      V_sub[(i.val + 1) % M]'(Nat.mod_lt _ hV_pos) = (1 - t_hi) • a_j + t_hi • b_j ∧
      subSeg i = (fun t : ℝ => (1 - t) • a_j + t • b_j) '' Set.Icc t_lo t_hi ∧
      subSeg i ⊆ segment ℝ a_j b_j := by
    intro i j hj m hi_eq
    dsimp only
    obtain ⟨h_idx, h_lo, h_hi, _, _⟩ := hLookupSucc j hj m
    obtain ⟨hb0, hblt, hb1, _, _⟩ := hParamBounds j hj m
    have h0_eq : V_sub[i.val]'i.isLt = _ :=
      (hGetEq V_sub _ _ i.isLt h_idx hi_eq).trans h_lo
    have h1_eq : V_sub[(i.val + 1) % M]'(Nat.mod_lt _ hV_pos) = _ :=
      (hGetEq V_sub _ _ _ _ (by dsimp [M]; rw [hi_eq])).trans h_hi
    refine ⟨h0_eq, h1_eq, ?_, ?_⟩
    · dsimp only [subSeg]
      rw [h0_eq, h1_eq]
      exact hSubSegEq _ _ _ _ (le_of_lt hblt)
    · dsimp only [subSeg]
      rw [h0_eq, h1_eq]
      exact hSubSegSubBase _ _ _ _ hb0 (le_of_lt hblt) hb1

  have hSubNe : ∀ i : Fin M,
      V_sub[i.val]'i.isLt ≠ V_sub[(i.val + 1) % M]'(Nat.mod_lt _ hV_pos) := by
    intro i hEq
    obtain ⟨j, hj, m, hi_eq⟩ := hDecompIdx i
    obtain ⟨h0_eq, h1_eq, _, _⟩ := hSubSegForm i j hj m hi_eq
    obtain ⟨_, hblt, _, _, _⟩ := hParamBounds j hj m
    rw [h0_eq, h1_eq] at hEq
    have ht_eq := hLineInj (hBaseNe j) hEq
    linarith

  have hSubAdj : ∀ i : Fin M,
      subSeg i ∩ subSeg ⟨(i.val + 1) % M, Nat.mod_lt _ hV_pos⟩ ⊆
        {V_sub[(i.val + 1) % M]'(Nat.mod_lt _ hV_pos)} := by
    intro i
    let i₁ : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hV_pos⟩
    obtain ⟨j, hj, m, hi_eq⟩ := hDecompIdx i
    obtain ⟨h0_eq, h1_eq, hSeg_i, hSub_i⟩ := hSubSegForm i j hj m hi_eq
    obtain ⟨_, _, _, hStepA, hStepB⟩ := hLookupSucc j hj m
    by_cases hm : m.val + 1 < (alphas[j.val]'hj).length
    · have hi₁_eq : i₁.val = ((alphas.take j.val).map List.length).sum + (m.val + 1) := by
        dsimp only [i₁, M]
        rw [hi_eq]
        exact hStepA hm
      obtain ⟨h0_eq1, _, hSeg_i1, _⟩ := hSubSegForm i₁ j hj ⟨m.val + 1, hm⟩ hi₁_eq
      intro z hz
      rw [hSeg_i, hSeg_i1, ← Set.image_inter (hLineInj (hBaseNe j))] at hz
      rcases hz with ⟨t, ⟨⟨_, ht_hi0⟩, ⟨ht_lo1, _⟩⟩, rfl⟩
      simp only [hm, ↓reduceDIte] at ht_hi0
      have ht_eq : t = (alphas[j.val]'hj)[m.val + 1]'hm := le_antisymm ht_hi0 ht_lo1
      rw [Set.mem_singleton_iff]
      change _ = V_sub[i₁.val]'i₁.isLt
      rw [h0_eq1, ht_eq]
    · have hm_eq : m.val + 1 = (alphas[j.val]'hj).length := by omega
      let j₁ : Fin M₀ := ⟨(j.val + 1) % M₀, Nat.mod_lt _ hM₀_pos⟩
      have hj₁_a : j₁.val < alphas.length := by omega
      have hts₁_p := hAlphasProps (alphas[j₁.val]'hj₁_a) (List.getElem_mem _)
      have h0_j₁ : 0 < (alphas[j₁.val]'hj₁_a).length :=
        List.length_pos_iff_ne_nil.mpr hts₁_p.1
      have hi₁_eq : i₁.val = ((alphas.take j₁.val).map List.length).sum + 0 := by
        dsimp only [i₁, j₁, M]
        rw [Nat.add_zero, hi_eq]
        exact hStepB hm_eq
      obtain ⟨h0_eq1, _, _, hSub_i1⟩ := hSubSegForm i₁ j₁ hj₁_a ⟨0, h0_j₁⟩ hi₁_eq
      have ht0_j₁ : (alphas[j₁.val]'hj₁_a)[0]'h0_j₁ = 0 := hts₁_p.2.1 h0_j₁
      have hv_i1 : V_sub[(i.val + 1) % M]'(Nat.mod_lt _ hV_pos) =
          V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos) := by
        change V_sub[i₁.val]'i₁.isLt = _
        rw [h0_eq1, ht0_j₁, sub_zero, one_smul, zero_smul, add_zero]
      have hb_j₁ : V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos) =
          V₀[(j.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos) :=
        hGetEq V₀ _ _ _ _ (hMod2 j.val M₀)
      rw [hb_j₁] at hSub_i1
      intro z ⟨hz0, hz1⟩
      have hz_base : z ∈ segment ℝ (V₀[j.val]'j.isLt) (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)) ∩
          segment ℝ (V₀[(j.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos))
            (V₀[(j.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos)) :=
        ⟨hSub_i hz0, hSub_i1 hz1⟩
      rw [hBaseAdj j, ← hv_i1] at hz_base
      exact hz_base

  have hAdjBaseExclude : ∀ (i₁ i₂ : Fin M)
      (j₁ : Fin M₀) (hj₁ : j₁.val < alphas.length) (m₁ : Fin (alphas[j₁.val]'hj₁).length)
      (j₂ : Fin M₀) (hj₂ : j₂.val < alphas.length) (m₂ : Fin (alphas[j₂.val]'hj₂).length),
      (i₁.val + 1) % M ≠ i₂.val →
      i₁.val = ((alphas.take j₁.val).map List.length).sum + m₁.val →
      i₂.val = ((alphas.take j₂.val).map List.length).sum + m₂.val →
      (j₁.val + 1) % M₀ = j₂.val →
      subSeg i₁ ∩ subSeg i₂ = ∅ := by
    intro i₁ i₂ j₁ hj₁ m₁ j₂ hj₂ m₂ hne_next hi₁ hi₂ hj12
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hz₁, hz₂⟩
    obtain ⟨_, _, hSeg₁, hSub₁⟩ := hSubSegForm i₁ j₁ hj₁ m₁ hi₁
    obtain ⟨_, _, hSeg₂, hSub₂⟩ := hSubSegForm i₂ j₂ hj₂ m₂ hi₂
    have hv_a2 : V₀[j₂.val]'j₂.isLt = V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos) :=
      hGetEq V₀ _ _ _ _ hj12.symm
    have hv_b2 : V₀[(j₂.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos) =
        V₀[(j₁.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos) :=
      hGetEq V₀ _ _ _ _ (by rw [← hj12, hMod2])
    have hz_base : z ∈ segment ℝ (V₀[j₁.val]'j₁.isLt) (V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos)) ∩
        segment ℝ (V₀[(j₁.val + 1) % M₀]'(Nat.mod_lt _ hM₀_pos))
          (V₀[(j₁.val + 2) % M₀]'(Nat.mod_lt _ hM₀_pos)) := by
      refine ⟨hSub₁ hz₁, ?_⟩
      rw [← hv_a2, ← hv_b2]
      exact hSub₂ hz₂
    rw [hBaseAdj j₁, Set.mem_singleton_iff] at hz_base
    obtain ⟨_, _, hhi₁_le, _, hhi₁_eq1⟩ := hParamBounds j₁ hj₁ m₁
    obtain ⟨hlo₂_0, _, _, hlo₂_eq0, _⟩ := hParamBounds j₂ hj₂ m₂
    rw [hSeg₁] at hz₁
    rcases hz₁ with ⟨t₁, ⟨_, ht₁_hi⟩, ht₁_z⟩
    dsimp only at ht₁_z
    have ht₁_one : t₁ = 1 := by
      refine hLineInj (hBaseNe j₁) ?_
      dsimp only
      rw [ht₁_z, hz_base, sub_self, zero_smul, one_smul, zero_add]
    have hm₁_end : m₁.val + 1 = (alphas[j₁.val]'hj₁).length :=
      hhi₁_eq1 (le_antisymm hhi₁_le (by linarith))
    rw [hSeg₂] at hz₂
    rcases hz₂ with ⟨t₂, ⟨ht₂_lo, _⟩, ht₂_z⟩
    dsimp only at ht₂_z
    have ht₂_zero : t₂ = 0 := by
      refine hLineInj (hBaseNe j₂) ?_
      dsimp only
      rw [ht₂_z, hz_base, ← hv_a2, sub_zero, one_smul, zero_smul, add_zero]
    have hm₂_zero : m₂.val = 0 :=
      hlo₂_eq0 (le_antisymm (by linarith) hlo₂_0)
    obtain ⟨_, _, _, _, hStepB₁⟩ := hLookupSucc j₁ hj₁ m₁
    have hnext_eq : (i₁.val + 1) % M = i₂.val := by
      dsimp only [M]
      rw [hi₁, hStepB₁ hm₁_end, hj12, hi₂, hm₂_zero, Nat.add_zero]
    exact hne_next hnext_eq

  have hSubDisj : ∀ i₁ i₂ : Fin M,
      i₁.val ≠ i₂.val →
      (i₁.val + 1) % M ≠ i₂.val →
      (i₂.val + 1) % M ≠ i₁.val →
      Disjoint (subSeg i₁) (subSeg i₂) := by
    intro i₁ i₂ hi_ne hi12 hi21
    rw [Set.disjoint_iff_inter_eq_empty]
    obtain ⟨j₁, hj₁, m₁, hi₁_eq⟩ := hDecompIdx i₁
    obtain ⟨j₂, hj₂, m₂, hi₂_eq⟩ := hDecompIdx i₂
    by_cases hj_eq : j₁ = j₂
    · subst hj_eq
      obtain ⟨_, _, hSeg₁, _⟩ := hSubSegForm i₁ j₁ hj₁ m₁ hi₁_eq
      obtain ⟨_, _, hSeg₂, _⟩ := hSubSegForm i₂ j₁ hj₁ m₂ hi₂_eq
      obtain ⟨_, _, _, hStepA₁, _⟩ := hLookupSucc j₁ hj₁ m₁
      obtain ⟨_, _, _, hStepA₂, _⟩ := hLookupSucc j₁ hj₁ m₂
      have hm_ne : m₁.val ≠ m₂.val := by omega
      have hm12_ne : m₁.val + 1 ≠ m₂.val := by
        intro hEq
        have hm₁_lt : m₁.val + 1 < (alphas[j₁.val]'hj₁).length := by
          rw [hEq]; exact m₂.isLt
        apply hi12
        dsimp only [M]
        rw [hi₁_eq, hStepA₁ hm₁_lt, hEq, hi₂_eq]
      have hm21_ne : m₂.val + 1 ≠ m₁.val := by
        intro hEq
        have hm₂_lt : m₂.val + 1 < (alphas[j₁.val]'hj₁).length := by
          rw [hEq]; exact m₁.isLt
        apply hi21
        dsimp only [M]
        rw [hi₂_eq, hStepA₂ hm₂_lt, hEq, hi₁_eq]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz₁, hz₂⟩
      rw [hSeg₁] at hz₁
      rw [hSeg₂] at hz₂
      rcases hz₁ with ⟨t, ⟨ht_lo1, ht_hi1⟩, ht₁_eq⟩
      rcases hz₂ with ⟨t₂, ⟨ht_lo2, ht_hi2⟩, ht₂_eq⟩
      have ht_eq : t = t₂ := hLineInj (hBaseNe j₁) (ht₁_eq.trans ht₂_eq.symm)
      subst ht_eq
      have hsep : m₁.val + 1 < m₂.val ∨ m₂.val + 1 < m₁.val := by omega
      rcases hsep with hlt12 | hlt21
      · have hm₁_lt : m₁.val + 1 < (alphas[j₁.val]'hj₁).length := Nat.lt_trans hlt12 m₂.isLt
        simp only [hm₁_lt, ↓reduceDIte] at ht_hi1
        have hts_lt := hTsMono (alphas[j₁.val]'hj₁) (List.getElem_mem _)
          (m₁.val + 1) m₂.val hlt12 m₂.isLt
        linarith
      · have hm₂_lt : m₂.val + 1 < (alphas[j₁.val]'hj₁).length := Nat.lt_trans hlt21 m₁.isLt
        simp only [hm₂_lt, ↓reduceDIte] at ht_hi2
        have hts_lt := hTsMono (alphas[j₁.val]'hj₁) (List.getElem_mem _)
          (m₂.val + 1) m₁.val hlt21 m₁.isLt
        linarith
    · have hj_val_ne : j₁.val ≠ j₂.val := fun h => hj_eq (Fin.ext h)
      by_cases hj12 : (j₁.val + 1) % M₀ = j₂.val
      · exact hAdjBaseExclude i₁ i₂ j₁ hj₁ m₁ j₂ hj₂ m₂ hi12 hi₁_eq hi₂_eq hj12
      · by_cases hj21 : (j₂.val + 1) % M₀ = j₁.val
        · rw [Set.inter_comm]
          exact hAdjBaseExclude i₂ i₁ j₂ hj₂ m₂ j₁ hj₁ m₁ hi21 hi₂_eq hi₁_eq hj21
        · obtain ⟨_, _, _, hSub₁⟩ := hSubSegForm i₁ j₁ hj₁ m₁ hi₁_eq
          obtain ⟨_, _, _, hSub₂⟩ := hSubSegForm i₂ j₂ hj₂ m₂ hi₂_eq
          have hDisjB := Set.disjoint_iff_inter_eq_empty.mp
            (hBaseDisj j₁ j₂ hj_val_ne hj12 hj21)
          exact Set.subset_eq_empty (Set.inter_subset_inter hSub₁ hSub₂) hDisjB

  
  have hConj6 : ∀ Ψ : (Fin n → ℝ) → (ℝ × ℝ),
      Set.InjOn Ψ
        (⋃ i : Fin V_sub.length,
          segment ℝ (V_sub[i.val]'i.isLt)
            (V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      (∀ i : Fin V_sub.length,
        Ψ '' (segment ℝ (V_sub[i.val]'i.isLt)
                (V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
          segment ℝ (Ψ (V_sub[i.val]'i.isLt))
            (Ψ (V_sub[(i.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) →
      IsSimplePoly2D (V_sub.map Ψ) := by
    intro Ψ hInjΨ hSegΨ
    set Q := V_sub.map Ψ
    have hQ_len : Q.length = M := List.length_map _
    have hModQ : ∀ k : ℕ, (k + 1) % Q.length = (k + 1) % M := fun k => by rw [hQ_len]
    have hModMap : ∀ k : ℕ, (k + 1) % (V_sub.map Ψ).length = (k + 1) % M := fun k => by
      rw [List.length_map]
    let U_dom : Set (Fin n → ℝ) := ⋃ i : Fin M, subSeg i
    have hSubDom : ∀ i : Fin M, subSeg i ⊆ U_dom := fun i => Set.subset_iUnion subSeg i
    have hQ_get1 : ∀ i : Fin Q.length,
        let i' : Fin M := ⟨i.val, hQ_len ▸ i.isLt⟩
        Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Ψ (V_sub[(i'.val + 1) % M]'(Nat.mod_lt _ hV_pos)) := by
      intro i
      dsimp only [Q]
      rw [List.getElem_map]
      exact congrArg Ψ (hGetEq V_sub _ _ _ _ (hModMap i.val))
    have hQ_seg : ∀ i : Fin Q.length,
        let i' : Fin M := ⟨i.val, hQ_len ▸ i.isLt⟩
        segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          Ψ '' subSeg i' := by
      intro i
      let i' : Fin M := ⟨i.val, hQ_len ▸ i.isLt⟩
      have hq0 : Q[i.val]'i.isLt = Ψ (V_sub[i'.val]'i'.isLt) := List.getElem_map _
      rw [hq0, hQ_get1 i]
      exact (hSegΨ i').symm
    refine ⟨by rw [hQ_len]; exact hV_ge3, ?_, ?_, ?_⟩
    · intro i hEqQ
      let i' : Fin M := ⟨i.val, hQ_len ▸ i.isLt⟩
      have hq0 : Q[i.val]'i.isLt = Ψ (V_sub[i'.val]'i'.isLt) := List.getElem_map _
      rw [hq0, hQ_get1 i] at hEqQ
      have hv0_mem : V_sub[i'.val]'i'.isLt ∈ U_dom :=
        hSubDom i' (left_mem_segment ℝ _ _)
      have hv1_mem : V_sub[(i'.val + 1) % M]'(Nat.mod_lt _ hV_pos) ∈ U_dom :=
        hSubDom i' (right_mem_segment ℝ _ _)
      exact hSubNe i' (hInjΨ hv0_mem hv1_mem hEqQ)
    · intro i
      let i' : Fin M := ⟨i.val, hQ_len ▸ i.isLt⟩
      let i₁ : Fin Q.length := ⟨(i.val + 1) % Q.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let i'₁ : Fin M := ⟨(i'.val + 1) % M, Nat.mod_lt _ hV_pos⟩
      have hi₁_val : i₁.val = i'₁.val := hModQ i.val
      have hseg2_eq :
          segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            Ψ '' subSeg i'₁ := by
        have hq2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[(i₁.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) :=
          hGetEq Q _ _ _ _ (hMod2 i.val Q.length).symm
        rw [hq2]
        have hs1 := hQ_seg i₁
        dsimp only at hs1
        have hi'₁_eq : (⟨i₁.val, hQ_len ▸ i₁.isLt⟩ : Fin M) = i'₁ := Fin.ext hi₁_val
        rwa [hi'₁_eq] at hs1
      rw [hQ_seg i, hseg2_eq, ← hInjΨ.image_inter (hSubDom i') (hSubDom i'₁)]
      refine (Set.image_mono (hSubAdj i')).trans ?_
      rw [Set.image_singleton, hQ_get1 i]
    · intro i j hij hi1j hj1i
      let i' : Fin M := ⟨i.val, hQ_len ▸ i.isLt⟩
      let j' : Fin M := ⟨j.val, hQ_len ▸ j.isLt⟩
      have hi1j' : (i'.val + 1) % M ≠ j'.val := by
        dsimp only [i', j']
        rwa [← hModQ i.val]
      have hj1i' : (j'.val + 1) % M ≠ i'.val := by
        dsimp only [i', j']
        rwa [← hModQ j.val]
      rw [Set.disjoint_iff_inter_eq_empty, hQ_seg i, hQ_seg j,
        ← hInjΨ.image_inter (hSubDom i') (hSubDom j'),
        Set.disjoint_iff_inter_eq_empty.mp (hSubDisj i' j' hij hi1j' hj1i'),
        Set.image_empty]

  exact ⟨hV_len, hV_ge3, hB_len, hConj4, hConj5, hConj6⟩

