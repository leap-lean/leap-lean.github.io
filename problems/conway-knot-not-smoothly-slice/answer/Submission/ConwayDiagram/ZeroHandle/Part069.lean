import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part068

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1s_direct_split_facets_geom_and_base_links : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      let M_split := fc1s1BuildSplitMan K₁ X₀₁ σ₁
      let π_split := fc1s1SplitPi K₁ X₀₁
      let emb_neg := fc1s1EmbNeg K₁ X₀₁
      let emb_pos := fc1s1EmbPos K₁ X₀₁
      (∀ x ∈ X₀₁,
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (emb_neg x)) ∧
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (emb_pos x))) →
      FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos :=
by
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ hState₁ M_split π_split emb_neg emb_pos hDisks
  let M_sp : ZHCombMan3 :=
    { n := K₁.n + X₀₁.card, tets := K₁.tets.map (fc1s1SplitTet K₁ X₀₁ σ₁) }
  change (∀ x ∈ X₀₁,
    IsCombDisk2 M_sp.n (fc1s1LkTris M_sp (emb_neg x)) ∧
    IsCombDisk2 M_sp.n (fc1s1LkTris M_sp (emb_pos x))) at hDisks
  change FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_sp π_split emb_neg emb_pos
  clear M_split
  let M_split : ZHCombMan3 := M_sp
  rcases hState₁ with ⟨hK1_man, _, _, _, _, _, _, _, _, hSurfClosed, hSurfVerts,
    hTetNotSubX, hFullEdge, hTetNoBdry0, _hSigmaZero, hSigmaVals, hSigmaConsistent,
    hTwoSided, _, _, _⟩
  rcases hK1_man with ⟨hK1_M1, hK1_M2, hK1_M3, hK1_M4, hK1_M5, hK1_M6, hK1_M7⟩
  have hTetNoBdry : ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
      ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin K₁.n), K₁.isBdryFace f → v ∉ f :=
    fun t ht hne => (hTetNoBdry0 t ht hne).2
  have hK1_tets_nd : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hK1_M2
  let proj_v : Fin M_split.n → Fin K₁.n := fc1s1ProjVert K₁ X₀₁
  let X_neg : Finset (Fin M_split.n) := X₀₁.image emb_neg
  let X_pos : Finset (Fin M_split.n) := X₀₁.image emb_pos
  let tris_neg : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_neg)
  let tris_pos : List (Finset (Fin M_split.n)) :=
    (fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_pos)
  let S_neg_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_neg
  let S_pos_all : Set (Fin M_split.n → ℝ) := surf2Carrier M_split.n tris_pos
  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)

  
  
  
  have hProjNeg : ∀ w : Fin K₁.n, proj_v (emb_neg w) = w := by
    intro w
    change Fin.addCases id (fun j => (X₀₁.equivFin.symm j).1) (Fin.castAdd X₀₁.card w) = w
    rw [Fin.addCases_left]
    rfl

  have hEmbPos_notMem : ∀ {w : Fin K₁.n}, w ∉ X₀₁ → emb_pos w = emb_neg w := by
    intro w hw
    change (if h : w ∈ X₀₁ then Fin.natAdd K₁.n (X₀₁.equivFin ⟨w, h⟩)
      else Fin.castAdd X₀₁.card w) = Fin.castAdd X₀₁.card w
    exact dif_neg hw

  have hEmbPos_mem : ∀ (w : Fin K₁.n) (hw : w ∈ X₀₁),
      emb_pos w = Fin.natAdd K₁.n (X₀₁.equivFin ⟨w, hw⟩) := by
    intro w hw
    change (if h : w ∈ X₀₁ then Fin.natAdd K₁.n (X₀₁.equivFin ⟨w, h⟩)
      else Fin.castAdd X₀₁.card w) = _
    exact dif_pos hw

  have hProjPos : ∀ w : Fin K₁.n, proj_v (emb_pos w) = w := by
    intro w
    by_cases hw : w ∈ X₀₁
    · rw [hEmbPos_mem w hw]
      change Fin.addCases id (fun j => (X₀₁.equivFin.symm j).1)
        (Fin.natAdd K₁.n (X₀₁.equivFin ⟨w, hw⟩)) = w
      rw [Fin.addCases_right, Equiv.symm_apply_apply]
    · rw [hEmbPos_notMem hw, hProjNeg]

  have hInjNeg : Function.Injective emb_neg := Function.LeftInverse.injective hProjNeg
  have hInjPos : Function.Injective emb_pos := Function.LeftInverse.injective hProjPos

  have hDisjX : Disjoint X_neg X_pos := by
    rw [Finset.disjoint_left]
    intro u hu_neg hu_pos
    rcases Finset.mem_image.mp hu_neg with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hu_pos with ⟨x₂, hx₂, hEq⟩
    rw [hEmbPos_mem x₂ hx₂] at hEq
    have hv1 : (emb_neg x₁).val < K₁.n := by
      change (Fin.castAdd X₀₁.card x₁).val < K₁.n
      rw [Fin.val_castAdd]
      exact x₁.isLt
    have hv2 : K₁.n ≤ (Fin.natAdd K₁.n (X₀₁.equivFin ⟨x₂, hx₂⟩)).val := by
      rw [Fin.val_natAdd]
      omega
    rw [← hEq] at hv1
    omega

  have hVertCases : ∀ u : Fin M_split.n,
      (u = emb_neg (proj_v u) ∧ u ∉ X_pos) ∨
      (u = emb_pos (proj_v u) ∧ proj_v u ∈ X₀₁ ∧ u ∈ X_pos) := by
    intro u
    refine Fin.addCases (m := K₁.n) (n := X₀₁.card)
      (motive := fun u : Fin (K₁.n + X₀₁.card) =>
        (u = emb_neg (proj_v u) ∧ u ∉ X_pos) ∨
        (u = emb_pos (proj_v u) ∧ proj_v u ∈ X₀₁ ∧ u ∈ X_pos))
      (fun i => ?_) (fun j => ?_) u
    · left
      have hpi : proj_v (Fin.castAdd X₀₁.card i) = i := hProjNeg i
      refine ⟨by rw [hpi]; rfl, ?_⟩
      intro hpos
      rcases Finset.mem_image.mp hpos with ⟨x, hx, hEq⟩
      rw [hEmbPos_mem x hx] at hEq
      have h1 : (Fin.castAdd X₀₁.card i).val < K₁.n := by rw [Fin.val_castAdd]; exact i.isLt
      have h2 : K₁.n ≤ (Fin.natAdd K₁.n (X₀₁.equivFin ⟨x, hx⟩)).val := by
        rw [Fin.val_natAdd]; omega
      have hval := congrArg Fin.val hEq
      omega
    · right
      let xSub := X₀₁.equivFin.symm j
      have hpj : proj_v (Fin.natAdd K₁.n j) = xSub.1 := by
        change Fin.addCases id (fun j' => (X₀₁.equivFin.symm j').1) (Fin.natAdd K₁.n j) = xSub.1
        rw [Fin.addCases_right]
      have emb_eq : emb_pos xSub.1 = Fin.natAdd K₁.n j := by
        rw [hEmbPos_mem xSub.1 xSub.2]
        simp [xSub]
      rw [hpj]
      exact ⟨emb_eq.symm, xSub.2, emb_eq ▸ Finset.mem_image_of_mem emb_pos xSub.2⟩

  have hImgNeg_iff : ∀ u : Fin M_split.n, u ∈ Finset.univ.image emb_neg ↔ u ∉ X_pos := by
    intro u
    constructor
    · intro hmem hpos
      rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
      rcases hVertCases (emb_neg w) with ⟨_, hnp⟩ | ⟨_, hproj, _⟩
      · exact hnp hpos
      · rw [hProjNeg] at hproj
        exact Finset.disjoint_left.mp hDisjX (Finset.mem_image_of_mem emb_neg hproj) hpos
    · intro hnp
      rcases hVertCases u with ⟨hu, _⟩ | ⟨_, _, hp⟩
      · rw [hu]; exact Finset.mem_image_of_mem emb_neg (Finset.mem_univ _)
      · exact False.elim (hnp hp)

  have hImgPos_iff : ∀ u : Fin M_split.n, u ∈ Finset.univ.image emb_pos ↔ u ∉ X_neg := by
    intro u
    constructor
    · intro hmem hneg
      rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
      rcases Finset.mem_image.mp hneg with ⟨x, hx, hEq⟩
      have hxw : x = w := by
        have := congrArg proj_v hEq
        rwa [hProjNeg, hProjPos] at this
      subst hxw
      exact Finset.disjoint_left.mp hDisjX hneg (Finset.mem_image_of_mem emb_pos hx)
    · intro hnn
      rcases hVertCases u with ⟨hu, _⟩ | ⟨hu, _, _⟩
      · by_cases hp : proj_v u ∈ X₀₁
        · exact False.elim (hnn (hu ▸ Finset.mem_image_of_mem emb_neg hp))
        · rw [hu, ← hEmbPos_notMem hp]
          exact Finset.mem_image_of_mem emb_pos (Finset.mem_univ _)
      · rw [hu]; exact Finset.mem_image_of_mem emb_pos (Finset.mem_univ _)

  have hOffSurf_eq : ∀ {u : Fin M_split.n}, proj_v u ∉ X₀₁ →
      u = emb_neg (proj_v u) ∧ u = emb_pos (proj_v u) ∧ u ∉ X_neg ∧ u ∉ X_pos := by
    intro u hnot
    rcases hVertCases u with ⟨hu, hnp⟩ | ⟨_, hp, _⟩
    · refine ⟨hu, ?_, ?_, hnp⟩
      · rw [hEmbPos_notMem hnot]; exact hu
      · intro hneg
        rcases Finset.mem_image.mp hneg with ⟨x, hx, hEq⟩
        have hpx : proj_v u = x := by rw [← hEq, hProjNeg]
        exact hnot (hpx ▸ hx)
    · exact False.elim (hnot hp)

  have hMemSurfTris : ∀ {f : Finset (Fin K₁.n)},
      f ∈ fc1SurfTris K₁ X₀₁ ↔
        f ⊆ X₀₁ ∧ f.card = 3 ∧ ∃ t ∈ K₁.tets, f ⊆ zhTetFinset t := by
    intro f
    simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
      Finset.mem_powersetCard, decide_eq_true_eq]
    tauto

  have hTrisSubNeg : ∀ {f' : Finset (Fin M_split.n)}, f' ∈ tris_neg → f' ⊆ X_neg := by
    intro f' hf'
    rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
    exact Finset.image_subset_image (hMemSurfTris.mp hf).1

  have hTrisSubPos : ∀ {f' : Finset (Fin M_split.n)}, f' ∈ tris_pos → f' ⊆ X_pos := by
    intro f' hf'
    rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
    exact Finset.image_subset_image (hMemSurfTris.mp hf).1

  have hTetMap : ∀ (g : Fin K₁.n → Fin M_split.n)
      (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro g t
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]

  let PosCond : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop :=
    fun t => (zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1

  have hSplitTet_pos : ∀ {t}, PosCond t →
      fc1s1SplitTet K₁ X₀₁ σ₁ t = fc1iMapTet4 emb_pos t := by
    intro t hP
    unfold fc1s1SplitTet
    rw [@decide_eq_true (PosCond t) (Classical.propDecidable _) hP]
    rfl

  have hSplitTet_neg : ∀ {t}, ¬ PosCond t →
      fc1s1SplitTet K₁ X₀₁ σ₁ t = fc1iMapTet4 emb_neg t := by
    intro t hNP
    unfold fc1s1SplitTet
    rw [@decide_eq_false (PosCond t) (Classical.propDecidable _) hNP]
    rfl

  have hSplitTet_dich : ∀ t,
      (PosCond t ∧ fc1s1SplitTet K₁ X₀₁ σ₁ t = fc1iMapTet4 emb_pos t) ∨
      (¬ PosCond t ∧ fc1s1SplitTet K₁ X₀₁ σ₁ t = fc1iMapTet4 emb_neg t) := by
    intro t
    rcases Classical.em (PosCond t) with hP | hNP
    · exact Or.inl ⟨hP, hSplitTet_pos hP⟩
    · exact Or.inr ⟨hNP, hSplitTet_neg hNP⟩

  have hPosCond_all1 : ∀ {t}, t ∈ K₁.tets → PosCond t →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1 := by
    intro t ht ⟨hne, v₀, hv₀, hσ₀⟩ v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_t, hv_notX⟩
    rcases Finset.mem_sdiff.mp hv₀ with ⟨hv₀_t, _⟩
    rcases hSigmaVals t ht hne v hv_t hv_notX with hneg | hpos
    · exfalso
      exact hSigmaConsistent t ht hne ⟨⟨v, hv_t, hneg⟩, ⟨v₀, hv₀_t, hσ₀⟩⟩
    · exact hpos

  have hNegCond_allNeg1 : ∀ {t}, t ∈ K₁.tets → (zhTetFinset t ∩ X₀₁).Nonempty → ¬ PosCond t →
      ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1 := by
    intro t ht hne hNP v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_t, hv_notX⟩
    rcases hSigmaVals t ht hne v hv_t hv_notX with hneg | hpos
    · exact hneg
    · exfalso
      exact hNP ⟨hne, v, hv, hpos⟩

  have hDisjTet_eq : ∀ {t}, zhTetFinset t ∩ X₀₁ = ∅ →
      fc1iMapTet4 emb_pos t = fc1iMapTet4 emb_neg t ∧ ¬ PosCond t := by
    intro t hEmpty
    have hNotInX : ∀ w ∈ zhTetFinset t, w ∉ X₀₁ := by
      intro w hw_t hw_X
      have hmem : w ∈ zhTetFinset t ∩ X₀₁ := Finset.mem_inter.mpr ⟨hw_t, hw_X⟩
      rw [hEmpty] at hmem
      exact Finset.notMem_empty w hmem
    have h1 : emb_pos t.1 = emb_neg t.1 :=
      hEmbPos_notMem (hNotInX t.1 (by simp [zhTetFinset]))
    have h2 : emb_pos t.2.1 = emb_neg t.2.1 :=
      hEmbPos_notMem (hNotInX t.2.1 (by simp [zhTetFinset]))
    have h3 : emb_pos t.2.2.1 = emb_neg t.2.2.1 :=
      hEmbPos_notMem (hNotInX t.2.2.1 (by simp [zhTetFinset]))
    have h4 : emb_pos t.2.2.2 = emb_neg t.2.2.2 :=
      hEmbPos_notMem (hNotInX t.2.2.2 (by simp [zhTetFinset]))
    refine ⟨?_, ?_⟩
    · simp only [fc1iMapTet4, h1, h2, h3, h4]
    · rintro ⟨hne, _⟩
      rw [hEmpty] at hne
      exact Finset.not_nonempty_empty hne

  let g_of : Fin K₁.n → (Fin K₁.n → Fin M_split.n) :=
    fun v => if σ₁ v = 1 then emb_pos else emb_neg

  have hg_of_inj : ∀ v : Fin K₁.n, Function.Injective (g_of v) := by
    intro v
    by_cases hσ : σ₁ v = 1
    · simp only [g_of, if_pos hσ]; exact hInjPos
    · simp only [g_of, if_neg hσ]; exact hInjNeg

  have hg_of_left : ∀ (v w : Fin K₁.n), proj_v (g_of v w) = w := by
    intro v w
    by_cases hσ : σ₁ v = 1
    · simp only [g_of, if_pos hσ]; exact hProjPos w
    · simp only [g_of, if_neg hσ]; exact hProjNeg w

  have hg_of_self : ∀ {v : Fin K₁.n}, v ∉ X₀₁ → g_of v v = emb_neg v := by
    intro v hv
    by_cases hσ : σ₁ v = 1
    · simp only [g_of, if_pos hσ]; exact hEmbPos_notMem hv
    · simp only [g_of, if_neg hσ]

  have hSplitTet_of_off : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n} {v : Fin K₁.n},
      t ∈ K₁.tets → v ∈ zhTetFinset t → v ∉ X₀₁ →
      fc1s1SplitTet K₁ X₀₁ σ₁ t = fc1iMapTet4 (g_of v) t := by
    intro t v ht hv_t hv_notX
    by_cases hInt : (zhTetFinset t ∩ X₀₁).Nonempty
    · have hv_sd : v ∈ zhTetFinset t \ X₀₁ := Finset.mem_sdiff.mpr ⟨hv_t, hv_notX⟩
      by_cases hσ : σ₁ v = 1
      · simp only [g_of, if_pos hσ]
        exact hSplitTet_pos ⟨hInt, v, hv_sd, hσ⟩
      · simp only [g_of, if_neg hσ]
        refine hSplitTet_neg ?_
        intro hP
        exact hσ (hPosCond_all1 ht hP v hv_sd)
    · rw [Finset.not_nonempty_iff_eq_empty] at hInt
      obtain ⟨hMapEq, hNP⟩ := hDisjTet_eq hInt
      rw [hSplitTet_neg hNP]
      by_cases hσ : σ₁ v = 1
      · simp only [g_of, if_pos hσ]; exact hMapEq.symm
      · simp only [g_of, if_neg hσ]

  have hSurfTriTets : ∀ {f : Finset (Fin K₁.n)}, f ∈ fc1SurfTris K₁ X₀₁ →
      ∃ (t_neg t_pos : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        t_neg ∈ K₁.tets ∧ t_pos ∈ K₁.tets ∧ t_neg ≠ t_pos ∧
        f ⊆ zhTetFinset t_neg ∧ f ⊆ zhTetFinset t_pos ∧
        ¬ PosCond t_neg ∧ PosCond t_pos := by
    intro f hf
    obtain ⟨hf_subX, hf_card, _⟩ := hMemSurfTris.mp hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨t_neg, ht_neg, hf_neg, hσ_neg⟩, ⟨t_pos, ht_pos, hf_pos, hσ_pos⟩⟩ := hTwoSided f hf
    have hNP_neg : ¬ PosCond t_neg := by
      rintro ⟨_, v, hv, hσv⟩
      have hv_f : v ∈ zhTetFinset t_neg \ f :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hf_subX hv
      have := hσ_neg v hv_f
      omega
    have hP_pos : PosCond t_pos := by
      have hInt_pos : (zhTetFinset t_pos ∩ X₀₁).Nonempty := by
        rcases hf_ne with ⟨x, hx⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hf_pos hx, hf_subX hx⟩⟩
      have hSd_pos : (zhTetFinset t_pos \ X₀₁).Nonempty :=
        Finset.sdiff_nonempty.mpr (hTetNotSubX t_pos ht_pos)
      rcases hSd_pos with ⟨v₀, hv₀⟩
      have hv₀_f : v₀ ∈ zhTetFinset t_pos \ f :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hf_subX hv₀
      exact ⟨hInt_pos, v₀, hv₀, hσ_pos v₀ hv₀_f⟩
    have hne_t : t_neg ≠ t_pos := fun hEq => hNP_neg (hEq ▸ hP_pos)
    exact ⟨t_neg, t_pos, ht_neg, ht_pos, hne_t, hf_neg, hf_pos, hNP_neg, hP_pos⟩

  
  
  
  have hTetImageProj : ∀ t,
      (zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)).image proj_v = zhTetFinset t := by
    intro t
    rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq, hTetMap, Finset.image_image]
      ext w; simp [hProjPos]
    · rw [hEq, hTetMap, Finset.image_image]
      ext w; simp [hProjNeg]

  have hM1 : M_split.tets ≠ [] := by
    change K₁.tets.map (fc1s1SplitTet K₁ X₀₁ σ₁) ≠ []
    exact mt List.map_eq_nil_iff.mp hK1_M1

  have hM2 : (M_split.tets.map zhTetFinset).Nodup := by
    have hMapEq : (M_split.tets.map zhTetFinset).map (Finset.image proj_v) =
        K₁.tets.map zhTetFinset := by
      change ((K₁.tets.map (fc1s1SplitTet K₁ X₀₁ σ₁)).map zhTetFinset).map
        (Finset.image proj_v) = K₁.tets.map zhTetFinset
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun t _ => hTetImageProj t)
    exact List.Nodup.of_map (Finset.image proj_v) (hMapEq ▸ hK1_M2)

  have hM3 : ∀ t' ∈ M_split.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq, hTetMap, Finset.card_image_of_injective _ hInjPos]
      exact hK1_M3 t ht
    · rw [hEq, hTetMap, Finset.card_image_of_injective _ hInjNeg]
      exact hK1_M3 t ht

  have hM4 : ∀ u : Fin M_split.n, ∃ t' ∈ M_split.tets, u ∈ zhTetFinset t' := by
    intro u
    by_cases hp : proj_v u ∈ X₀₁
    · have hp_sv : proj_v u ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by
        rw [hSurfVerts]; exact hp
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hp_sv
      rcases hp_sv with ⟨f, hf, hxf⟩
      obtain ⟨t_neg, t_pos, ht_neg, ht_pos, _, hf_neg, hf_pos, hNP_neg, hP_pos⟩ := hSurfTriTets hf
      rcases hVertCases u with ⟨hu, _⟩ | ⟨hu, _, _⟩
      · refine ⟨fc1s1SplitTet K₁ X₀₁ σ₁ t_neg, List.mem_map_of_mem ht_neg, ?_⟩
        rw [hSplitTet_neg hNP_neg, hTetMap, hu]
        exact Finset.mem_image_of_mem emb_neg (hf_neg hxf)
      · refine ⟨fc1s1SplitTet K₁ X₀₁ σ₁ t_pos, List.mem_map_of_mem ht_pos, ?_⟩
        rw [hSplitTet_pos hP_pos, hTetMap, hu]
        exact Finset.mem_image_of_mem emb_pos (hf_pos hxf)
    · obtain ⟨t, ht, hv_t⟩ := hK1_M4 (proj_v u)
      obtain ⟨hu_neg, hu_pos, _, _⟩ := hOffSurf_eq hp
      refine ⟨fc1s1SplitTet K₁ X₀₁ σ₁ t, List.mem_map_of_mem ht, ?_⟩
      rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, hTetMap, hu_pos]
        exact Finset.mem_image_of_mem emb_pos hv_t
      · rw [hEq, hTetMap, hu_neg]
        exact Finset.mem_image_of_mem emb_neg hv_t

  have hM6 : ∀ t'₁ ∈ M_split.tets, ∀ t'₂ ∈ M_split.tets, t'₁ ≠ t'₂ →
      ∀ a' b' c' : Fin M_split.n,
        ¬ (zhTetHasOrientedFace t'₁ a' b' c' = true ∧
           zhTetHasOrientedFace t'₂ a' b' c' = true) := by
    have hEvenPull : ∀ (g : Fin K₁.n → Fin M_split.n),
        (∀ w, proj_v (g w) = w) →
        ∀ (x y z : Fin K₁.n) (a' b' c' : Fin M_split.n),
          zhEvenCycle3 (g x) (g y) (g z) a' b' c' = true →
          zhEvenCycle3 x y z (proj_v a') (proj_v b') (proj_v c') = true := by
      intro g hg_l x y z a' b' c' hEv
      simp only [zhEvenCycle3, decide_eq_true_eq] at hEv ⊢
      rcases hEv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨hg_l x, hg_l y, hg_l z⟩
      · exact Or.inr (Or.inl ⟨hg_l y, hg_l z, hg_l x⟩)
      · exact Or.inr (Or.inr ⟨hg_l z, hg_l x, hg_l y⟩)
    have hOriPull : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (a' b' c' : Fin M_split.n),
        zhTetHasOrientedFace (fc1s1SplitTet K₁ X₀₁ σ₁ t) a' b' c' = true →
        zhTetHasOrientedFace t (proj_v a') (proj_v b') (proj_v c') = true := by
      intro t a' b' c' hOri
      have hByG : ∀ (g : Fin K₁.n → Fin M_split.n), (∀ w, proj_v (g w) = w) →
          zhTetHasOrientedFace (fc1iMapTet4 g t) a' b' c' = true →
          zhTetHasOrientedFace t (proj_v a') (proj_v b') (proj_v c') = true := by
        intro g hg_l hO
        simp only [zhTetHasOrientedFace, fc1iMapTet4, Bool.or_eq_true] at hO ⊢
        rcases hO with ((h1 | h2) | h3) | h4
        · exact Or.inl (Or.inl (Or.inl (hEvenPull g hg_l _ _ _ _ _ _ h1)))
        · exact Or.inl (Or.inl (Or.inr (hEvenPull g hg_l _ _ _ _ _ _ h2)))
        · exact Or.inl (Or.inr (hEvenPull g hg_l _ _ _ _ _ _ h3))
        · exact Or.inr (hEvenPull g hg_l _ _ _ _ _ _ h4)
      rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq] at hOri; exact hByG emb_pos hProjPos hOri
      · rw [hEq] at hOri; exact hByG emb_neg hProjNeg hOri
    intro t'₁ ht'₁ t'₂ ht'₂ hne a' b' c' ⟨hO1, hO2⟩
    rcases List.mem_map.mp ht'₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp ht'₂ with ⟨t₂, ht₂, rfl⟩
    have ht12 : t₁ ≠ t₂ := fun hEq => hne (congrArg _ hEq)
    exact hK1_M6 t₁ ht₁ t₂ ht₂ ht12 (proj_v a') (proj_v b') (proj_v c')
      ⟨hOriPull t₁ a' b' c' hO1, hOriPull t₂ a' b' c' hO2⟩

  have hFiltSplitLen : ∀ f' : Finset (Fin M_split.n),
      (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
        (K₁.tets.filter (fun t => decide (f' ⊆ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)))).length := by
    intro f'
    have hGen : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        ((L.map (fc1s1SplitTet K₁ X₀₁ σ₁)).filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
          (L.filter (fun t => decide (f' ⊆ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons, List.filter_cons]
        split_ifs <;> simp [ih]
    exact hGen K₁.tets

  have hLen1OfUnique : ∀ {α : Type} [DecidableEq α] {L : List α} {a : α},
      L.Nodup → a ∈ L → (∀ x ∈ L, x = a) → L.length = 1 := by
    intro α _ L a hNd ha hOnly
    have hTF : L.toFinset = {a} := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨fun hx => hOnly x hx, fun h => h ▸ ha⟩
    rw [← List.toFinset_card_of_nodup hNd, hTF, Finset.card_singleton]

  have hSurfMult1 : ∀ {f : Finset (Fin K₁.n)}, f ∈ fc1SurfTris K₁ X₀₁ →
      (K₁.tets.filter (fun t => decide (f.image emb_neg ⊆
        zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)))).length = 1 ∧
      (K₁.tets.filter (fun t => decide (f.image emb_pos ⊆
        zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)))).length = 1 := by
    intro f hf
    obtain ⟨hf_subX, hf_card, _⟩ := hMemSurfTris.mp hf
    obtain ⟨x₀, hx₀⟩ : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t_neg, t_pos, ht_neg, ht_pos, ht_ne, hf_neg, hf_pos, hNP_neg, hP_pos⟩ := hSurfTriTets hf
    have hNotBdry_f : ¬ K₁.isBdryFace f := by
      intro hBdry
      have hInt : (zhTetFinset t_neg ∩ X₀₁).Nonempty :=
        ⟨x₀, Finset.mem_inter.mpr ⟨hf_neg hx₀, hf_subX hx₀⟩⟩
      exact hTetNoBdry t_neg ht_neg hInt x₀ (hf_neg hx₀) f hBdry hx₀
    have hLf_len : (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
      rcases hK1_M5 f hf_card ⟨t_neg, ht_neg, hf_neg⟩ with h1 | h2
      · exact False.elim (hNotBdry_f ⟨hf_card, h1⟩)
      · exact h2
    let L_f := K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))
    have hLf_nd : L_f.Nodup := hK1_tets_nd.filter _
    have ht_neg_Lf : t_neg ∈ L_f := List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩
    have ht_pos_Lf : t_pos ∈ L_f := List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩
    have hSub2 : ({t_neg, t_pos} : Finset _) ⊆ L_f.toFinset := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [List.mem_toFinset]
      rcases ht with rfl | rfl <;> assumption
    have hEq2 : ({t_neg, t_pos} : Finset _) = L_f.toFinset :=
      Finset.eq_of_subset_of_card_le hSub2 (by
        rw [List.toFinset_card_of_nodup hLf_nd, Finset.card_pair ht_ne, hLf_len])
    have hInLf_iff : ∀ t, (t ∈ K₁.tets ∧ f ⊆ zhTetFinset t) ↔ (t = t_neg ∨ t = t_pos) := by
      intro t
      have h1 : (t ∈ K₁.tets ∧ f ⊆ zhTetFinset t) ↔ t ∈ L_f.toFinset := by
        simp [L_f]
      rw [h1, ← hEq2]
      simp
    constructor
    · refine hLen1OfUnique (a := t_neg) (hK1_tets_nd.filter _) ?_ ?_
      · refine List.mem_filter.mpr ⟨ht_neg, decide_eq_true ?_⟩
        rw [hSplitTet_neg hNP_neg, hTetMap]
        exact Finset.image_subset_image hf_neg
      · intro t ht_f
        obtain ⟨ht, hsub_dec⟩ := List.mem_filter.mp ht_f
        have hsub : f.image emb_neg ⊆ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) :=
          of_decide_eq_true hsub_dec
        have hf_t : f ⊆ zhTetFinset t := by
          have := Finset.image_subset_image (f := proj_v) hsub
          rw [hTetImageProj t, Finset.image_image] at this
          convert this
          ext w; simp [hProjNeg]
        rcases (hInLf_iff t).mp ⟨ht, hf_t⟩ with rfl | rfl
        · rfl
        · exfalso
          rw [hSplitTet_pos hP_pos, hTetMap] at hsub
          have hu_in : emb_neg x₀ ∈ Finset.univ.image emb_pos :=
            Finset.image_subset_image (Finset.subset_univ _)
              (hsub (Finset.mem_image_of_mem emb_neg hx₀))
          exact (hImgPos_iff (emb_neg x₀)).mp hu_in
            (Finset.mem_image_of_mem emb_neg (hf_subX hx₀))
    · refine hLen1OfUnique (a := t_pos) (hK1_tets_nd.filter _) ?_ ?_
      · refine List.mem_filter.mpr ⟨ht_pos, decide_eq_true ?_⟩
        rw [hSplitTet_pos hP_pos, hTetMap]
        exact Finset.image_subset_image hf_pos
      · intro t ht_f
        obtain ⟨ht, hsub_dec⟩ := List.mem_filter.mp ht_f
        have hsub : f.image emb_pos ⊆ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) :=
          of_decide_eq_true hsub_dec
        have hf_t : f ⊆ zhTetFinset t := by
          have := Finset.image_subset_image (f := proj_v) hsub
          rw [hTetImageProj t, Finset.image_image] at this
          convert this
          ext w; simp [hProjPos]
        rcases (hInLf_iff t).mp ⟨ht, hf_t⟩ with rfl | rfl
        · exfalso
          rw [hSplitTet_neg hNP_neg, hTetMap] at hsub
          have hu_in : emb_pos x₀ ∈ Finset.univ.image emb_neg :=
            Finset.image_subset_image (Finset.subset_univ _)
              (hsub (Finset.mem_image_of_mem emb_pos hx₀))
          exact (hImgNeg_iff (emb_pos x₀)).mp hu_in
            (Finset.mem_image_of_mem emb_pos (hf_subX hx₀))
        · rfl

  have hOffFaceMultEq : ∀ {f : Finset (Fin K₁.n)} {v_star : Fin K₁.n},
      v_star ∈ f → v_star ∉ X₀₁ →
      (K₁.tets.filter (fun t => decide (f.image (g_of v_star) ⊆
        zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)))) =
        K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
    intro f v_star hv_f hv_notX
    refine List.filter_congr (fun t ht => ?_)
    simp only [decide_eq_decide]
    constructor
    · intro hsub
      have := Finset.image_subset_image (f := proj_v) hsub
      rw [hTetImageProj t, Finset.image_image] at this
      convert this
      ext w; simp [hg_of_left v_star]
    · intro hsub
      rw [hSplitTet_of_off ht (hsub hv_f) hv_notX, hTetMap]
      exact Finset.image_subset_image hsub

  have hBdryFaceDisjX : ∀ {f_b : Finset (Fin K₁.n)}, K₁.isBdryFace f_b →
      (∃ t₀ ∈ K₁.tets, f_b ⊆ zhTetFinset t₀ ∧ zhTetFinset t₀ ∩ X₀₁ = ∅) ∧
      Disjoint f_b X₀₁ ∧
      ∀ v_star : Fin K₁.n, f_b.image (g_of v_star) = f_b.image emb_neg := by
    intro f_b hBdry
    have hLenPos : 0 < (K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length := by
      rw [hBdry.2]; omega
    obtain ⟨t₀, ht₀_f⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff_ne_nil.mp hLenPos)
    obtain ⟨ht₀, hfb_t₀_dec⟩ := List.mem_filter.mp ht₀_f
    have hfb_t₀ : f_b ⊆ zhTetFinset t₀ := of_decide_eq_true hfb_t₀_dec
    obtain ⟨v₀, hv₀⟩ : f_b.Nonempty := Finset.card_pos.mp (by rw [hBdry.1]; omega)
    have hEmpty : zhTetFinset t₀ ∩ X₀₁ = ∅ := by
      by_contra hne
      have hne' : (zhTetFinset t₀ ∩ X₀₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hTetNoBdry t₀ ht₀ hne' v₀ (hfb_t₀ hv₀) f_b hBdry hv₀
    have hDisj : Disjoint f_b X₀₁ := by
      rw [Finset.disjoint_left]
      intro w hw_fb hw_X
      have : w ∈ zhTetFinset t₀ ∩ X₀₁ := Finset.mem_inter.mpr ⟨hfb_t₀ hw_fb, hw_X⟩
      rw [hEmpty] at this
      exact Finset.notMem_empty w this
    refine ⟨⟨t₀, ht₀, hfb_t₀, hEmpty⟩, hDisj, ?_⟩
    intro v_star
    refine Finset.image_congr (fun w hw => ?_)
    have hw_notX : w ∉ X₀₁ := Finset.disjoint_left.mp hDisj hw
    by_cases hσ : σ₁ v_star = 1
    · simp only [g_of, if_pos hσ]; exact hEmbPos_notMem hw_notX
    · simp only [g_of, if_neg hσ]

  have hFaceClass : ∀ (f' : Finset (Fin M_split.n))
      (t₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      f'.card = 3 → t₀ ∈ K₁.tets → f' ⊆ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t₀) →
      ((M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
       (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      ((M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 →
        f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
        ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ f' = f_b.image emb_neg) := by
    intro f' t₀ hf'_card ht₀ hf'_sub
    let f : Finset (Fin K₁.n) := f'.image proj_v
    have hf_sub_t₀ : f ⊆ zhTetFinset t₀ := by
      rw [← hTetImageProj t₀]
      exact Finset.image_subset_image hf'_sub
    have hf'_reconstruct : ∀ (g : Fin K₁.n → Fin M_split.n),
        (∀ w, proj_v (g w) = w) → f' ⊆ (zhTetFinset t₀).image g → f.image g = f' := by
      intro g hg_l hsub_g
      ext u
      simp only [f, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        rcases Finset.mem_image.mp (hsub_g hu') with ⟨w, _, rfl⟩
        rwa [hg_l w]
      · intro hu
        rcases Finset.mem_image.mp (hsub_g hu) with ⟨w, _, rfl⟩
        exact ⟨w, ⟨g w, hu, hg_l w⟩, rfl⟩
    have hf_card : f.card = 3 := by
      rcases hSplitTet_dich t₀ with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, hTetMap] at hf'_sub
        have hfg := hf'_reconstruct emb_pos hProjPos hf'_sub
        rw [← Finset.card_image_of_injective f hInjPos, hfg, hf'_card]
      · rw [hEq, hTetMap] at hf'_sub
        have hfg := hf'_reconstruct emb_neg hProjNeg hf'_sub
        rw [← Finset.card_image_of_injective f hInjNeg, hfg, hf'_card]
    by_cases hf_X : f ⊆ X₀₁
    · have hf_surf : f ∈ fc1SurfTris K₁ X₀₁ :=
        hMemSurfTris.mpr ⟨hf_X, hf_card, t₀, ht₀, hf_sub_t₀⟩
      obtain ⟨hM_neg, hM_pos⟩ := hSurfMult1 hf_surf
      rcases hSplitTet_dich t₀ with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, hTetMap] at hf'_sub
        have hfg : f' = f.image emb_pos := (hf'_reconstruct emb_pos hProjPos hf'_sub).symm
        have hlen1 : (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 := by
          rw [hFiltSplitLen f', hfg]
          exact hM_pos
        exact ⟨Or.inl hlen1, fun _ => Or.inr (Or.inl (hfg ▸ List.mem_map_of_mem hf_surf))⟩
      · rw [hEq, hTetMap] at hf'_sub
        have hfg : f' = f.image emb_neg := (hf'_reconstruct emb_neg hProjNeg hf'_sub).symm
        have hlen1 : (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 := by
          rw [hFiltSplitLen f', hfg]
          exact hM_neg
        exact ⟨Or.inl hlen1, fun _ => Or.inl (hfg ▸ List.mem_map_of_mem hf_surf)⟩
    · obtain ⟨v_star, hv_sd⟩ := Finset.sdiff_nonempty.mpr hf_X
      obtain ⟨hv_f, hv_notX⟩ := Finset.mem_sdiff.mp hv_sd
      have hSplit_t₀ := hSplitTet_of_off ht₀ (hf_sub_t₀ hv_f) hv_notX
      rw [hSplit_t₀, hTetMap] at hf'_sub
      have hfg : f' = f.image (g_of v_star) :=
        (hf'_reconstruct (g_of v_star) (hg_of_left v_star) hf'_sub).symm
      have hLenEq : (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
          (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
        rw [hFiltSplitLen f', hfg, hOffFaceMultEq hv_f hv_notX]
      refine ⟨hLenEq ▸ hK1_M5 f hf_card ⟨t₀, ht₀, hf_sub_t₀⟩, ?_⟩
      intro hlen1
      have hBdry_f : K₁.isBdryFace f := ⟨hf_card, hLenEq ▸ hlen1⟩
      obtain ⟨_, _, hImgEq⟩ := hBdryFaceDisjX hBdry_f
      exact Or.inr (Or.inr ⟨f, hBdry_f, hfg.trans (hImgEq v_star)⟩)

  have hM5 : ∀ f' : Finset (Fin M_split.n), f'.card = 3 →
      (∃ t' ∈ M_split.tets, f' ⊆ zhTetFinset t') →
      (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
      (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    rintro f' hf'_card ⟨t', ht', hf'_sub⟩
    rcases List.mem_map.mp ht' with ⟨t₀, ht₀, rfl⟩
    exact (hFaceClass f' t₀ hf'_card ht₀ hf'_sub).1

  have hBdryComb : ∀ f' : Finset (Fin M_split.n),
      M_split.isBdryFace f' ↔
        (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
         ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ f' = f_b.image emb_neg) := by
    intro f'
    constructor
    · rintro ⟨hf'_card, hlen1⟩
      have hPos : 0 < (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by
        rw [hlen1]; omega
      obtain ⟨t', ht'_f⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff_ne_nil.mp hPos)
      obtain ⟨ht', hsub_dec⟩ := List.mem_filter.mp ht'_f
      rcases List.mem_map.mp ht' with ⟨t₀, ht₀, rfl⟩
      exact (hFaceClass f' t₀ hf'_card ht₀ (of_decide_eq_true hsub_dec)).2 hlen1
    · rintro (hf_neg | hf_pos | ⟨f_b, hBdry, rfl⟩)
      · rcases List.mem_map.mp hf_neg with ⟨f, hf, rfl⟩
        refine ⟨(Finset.card_image_of_injective f hInjNeg).trans (hMemSurfTris.mp hf).2.1, ?_⟩
        rw [hFiltSplitLen]
        exact (hSurfMult1 hf).1
      · rcases List.mem_map.mp hf_pos with ⟨f, hf, rfl⟩
        refine ⟨(Finset.card_image_of_injective f hInjPos).trans (hMemSurfTris.mp hf).2.1, ?_⟩
        rw [hFiltSplitLen]
        exact (hSurfMult1 hf).2
      · obtain ⟨_, hDisj, hImgEq⟩ := hBdryFaceDisjX hBdry
        obtain ⟨v_star, hv_fb⟩ : f_b.Nonempty := Finset.card_pos.mp (by rw [hBdry.1]; omega)
        have hv_notX : v_star ∉ X₀₁ := Finset.disjoint_left.mp hDisj hv_fb
        refine ⟨(Finset.card_image_of_injective f_b hInjNeg).trans hBdry.1, ?_⟩
        rw [hFiltSplitLen, ← hImgEq v_star, hOffFaceMultEq hv_fb hv_notX]
        exact hBdry.2

  
  
  
  have hFull : ∀ {s : Finset (Fin K₁.n)},
      s.Nonempty → s ⊆ X₀₁ → (∃ t ∈ K₁.tets, s ⊆ zhTetFinset t) →
      ∃ f ∈ fc1SurfTris K₁ X₀₁, s ⊆ f := by
    rintro s hs_ne hs_X ⟨t, ht, hs_t⟩
    have hs_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
    have hs_le4 : s.card ≤ 4 := (Finset.card_le_card hs_t).trans (le_of_eq (hK1_M3 t ht))
    have hs_ne4 : s.card ≠ 4 := by
      intro h4
      have hEq : s = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le hs_t (by rw [hK1_M3 t ht, h4])
      exact hTetNotSubX t ht (hEq ▸ hs_X)
    have hCases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases hCases with h1 | h2 | h3
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hx_X : x ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by
        rw [hSurfVerts]; exact hs_X (Finset.mem_singleton_self x)
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx_X
      rcases hx_X with ⟨f, hf, hxf⟩
      exact ⟨f, hf, Finset.singleton_subset_iff.mpr hxf⟩
    · have hs_edge : s ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
        hFullEdge s h2 hs_X ⟨t, ht, hs_t⟩
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hs_edge
      exact hs_edge.2
    · exact ⟨s, hMemSurfTris.mpr ⟨hs_X, h3, t, ht, hs_t⟩, Finset.Subset.refl _⟩

  have hExPos : ∀ {n : ℕ} {z : Fin n → ℝ},
      (∀ u, 0 ≤ z u) → (∑ u : Fin n, z u = 1) → ∃ u : Fin n, 0 < z u := by
    intro n z hnn hsum
    by_contra hNo
    push_neg at hNo
    have hZero : ∑ u : Fin n, z u = 0 :=
      Finset.sum_eq_zero (fun u _ => le_antisymm (hNo u) (hnn u))
    linarith

  have hUnivBdryEdges : ∀ (u : Fin M_split.n) (e' : Finset (Fin M_split.n)),
      e' ∈ surf2BdryEdges M_split.n (fc1s1LkTris M_split u) ↔
        (e'.card = 2 ∧ u ∉ e' ∧ M_split.isBdryFace (insert u e')) := by
    intro u e'
    have hLenRel : u ∉ e' →
        ((fc1s1LkTris M_split u).filter (fun s => decide (e' ⊆ s))).length =
          (M_split.tets.filter (fun t' => decide (insert u e' ⊆ zhTetFinset t'))).length := by
      intro hu_not
      have hSubIff : ∀ s : Finset (Fin M_split.n),
          (u ∈ s ∧ e' ⊆ s \ {u}) ↔ insert u e' ⊆ s := by
        intro s
        constructor
        · rintro ⟨hus, hes⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact hus
          · exact (Finset.mem_sdiff.mp (hes hxe)).1
        · intro hsub
          refine ⟨hsub (Finset.mem_insert_self u e'), fun x hxe => ?_⟩
          exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem hxe),
            fun hxu => hu_not (Finset.mem_singleton.mp hxu ▸ hxe)⟩
      have hGen : ∀ L : List (Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n),
          (((L.filter (fun t' => decide (u ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {u})).filter (fun s => decide (e' ⊆ s))).length =
            (L.filter (fun t' => decide (insert u e' ⊆ zhTetFinset t'))).length := by
        intro L
        induction L with
        | nil => rfl
        | cons t' ts ih =>
          by_cases hu_t : u ∈ zhTetFinset t'
          · have hIff : e' ⊆ zhTetFinset t' \ {u} ↔ insert u e' ⊆ zhTetFinset t' :=
              ⟨fun h => (hSubIff _).mp ⟨hu_t, h⟩, fun h => ((hSubIff _).mpr h).2⟩
            simp only [List.filter_cons, hu_t, decide_true, ↓reduceIte, List.map_cons, hIff]
            split_ifs <;> simp [ih]
          · have hNotIns : ¬ (insert u e' ⊆ zhTetFinset t') :=
              fun h => hu_t (h (Finset.mem_insert_self u e'))
            simp only [List.filter_cons, hu_t, hNotIns, decide_false, Bool.false_eq_true,
              ↓reduceIte, ih]
      exact hGen M_split.tets
    constructor
    · intro he'
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      obtain ⟨⟨he'_card, s₀, hs₀, he'_s₀⟩, hlen1⟩ := he'
      have hu_not : u ∉ e' := by
        intro hu_e'
        rcases List.mem_map.mp hs₀ with ⟨t', _, rfl⟩
        exact (Finset.mem_sdiff.mp (he'_s₀ hu_e')).2 (Finset.mem_singleton_self u)
      refine ⟨he'_card, hu_not, ?_, (hLenRel hu_not).symm.trans hlen1⟩
      rw [Finset.card_insert_of_notMem hu_not, he'_card]
    · rintro ⟨he'_card, hu_not, _, hlen1⟩
      have hLkLen : ((fc1s1LkTris M_split u).filter (fun s => decide (e' ⊆ s))).length = 1 :=
        (hLenRel hu_not).trans hlen1
      have hPos : 0 < ((fc1s1LkTris M_split u).filter (fun s => decide (e' ⊆ s))).length := by
        rw [hLkLen]; omega
      obtain ⟨s₀, hs₀_f⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff_ne_nil.mp hPos)
      obtain ⟨hs₀, he'_dec⟩ := List.mem_filter.mp hs₀_f
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨he'_card, s₀, hs₀, of_decide_eq_true he'_dec⟩, hLkLen⟩

  have hUnivStarRev : ∀ (u : Fin M_split.n) (z : Fin M_split.n → ℝ),
      (∃ f' : Finset (Fin M_split.n),
        M_split.isBdryFace f' ∧ u ∈ f' ∧ z ∈ zhSimplexCarrier M_split.n f') →
      z ∈ M_split.closedStar u ∩ M_split.bdryCarrier := by
    rintro u z ⟨f', hBdry, hu_f', hz_f'⟩
    refine ⟨?_, ⟨f', hBdry, hz_f'⟩⟩
    have hPos : 0 < (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by
      rw [hBdry.2]; omega
    obtain ⟨t', ht'_f⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff_ne_nil.mp hPos)
    obtain ⟨ht', hsub_dec⟩ := List.mem_filter.mp ht'_f
    have hsub : f' ⊆ zhTetFinset t' := of_decide_eq_true hsub_dec
    exact ⟨t', ht', hsub hu_f', hz_f'.1, hz_f'.2.1,
      fun w hw => hz_f'.2.2 w (fun hwf => hw (hsub hwf))⟩

  have hRelabel : ∀ (tris : List (Finset (Fin K₁.n))) (g : Fin K₁.n → Fin M_split.n),
      Function.Injective g →
      let tris' := tris.map (fun f => f.image g)
      ((IsClosedCombSurf2 K₁.n tris ∧
        IsSimpleGraphConn (surf2Verts K₁.n tris) tris ∧
        ((surf2Verts K₁.n tris).card : ℤ) - ((surf2Edges K₁.n tris).card : ℤ) +
          (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 M_split.n tris' ∧
        IsSimpleGraphConn (surf2Verts M_split.n tris') tris' ∧
        ((surf2Verts M_split.n tris').card : ℤ) - ((surf2Edges M_split.n tris').card : ℤ) +
          (tris'.length : ℤ) = 2) ∧
      (IsCombDisk2 K₁.n tris → IsCombDisk2 M_split.n tris') := by
    intro tris g hg tris'
    have hg_img : Function.Injective (fun s : Finset (Fin K₁.n) => s.image g) :=
      Finset.image_injective hg
    have hVertsPush : ∀ cells : List (Finset (Fin K₁.n)),
        Finset.univ.filter (fun u' : Fin M_split.n => ∃ c' ∈ cells.map (fun c => c.image g), u' ∈ c') =
          (Finset.univ.filter (fun u : Fin K₁.n => ∃ c ∈ cells, u ∈ c)).image g := by
      intro cells
      ext u'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hu'⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨c, hc, hu⟩, rfl⟩
      · rintro ⟨u, ⟨c, hc, hu⟩, rfl⟩
        exact ⟨c.image g, ⟨c, hc, rfl⟩, Finset.mem_image_of_mem g hu⟩
    have hDegPush : ∀ (cells : List (Finset (Fin K₁.n))) (u : Fin K₁.n),
        ((cells.map (fun c => c.image g)).filter (fun c' => decide (g u ∈ c'))).length =
          (cells.filter (fun c => decide (u ∈ c))).length := by
      intro cells u
      have hFilt : (cells.map (fun c => c.image g)).filter (fun c' => decide (g u ∈ c')) =
          (cells.filter (fun c => decide (u ∈ c))).map (fun c => c.image g) := by
        induction cells with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.map_cons, List.filter_cons, hg.mem_finset_image]
          split_ifs <;> simp [ih]
      rw [hFilt, List.length_map]
    have hDeg1CardPush : ∀ cells : List (Finset (Fin K₁.n)),
        let cells' := cells.map (fun c => c.image g)
        let V := Finset.univ.filter (fun u : Fin K₁.n => ∃ c ∈ cells, u ∈ c)
        let V' := Finset.univ.filter (fun u' : Fin M_split.n => ∃ c' ∈ cells', u' ∈ c')
        (V'.filter (fun u' => (cells'.filter (fun c' => decide (u' ∈ c'))).length = 1)).card =
          (V.filter (fun u => (cells.filter (fun c => decide (u ∈ c))).length = 1)).card := by
      intro cells cells' V V'
      have hSet : V'.filter (fun u' => (cells'.filter (fun c' => decide (u' ∈ c'))).length = 1) =
          (V.filter (fun u => (cells.filter (fun c => decide (u ∈ c))).length = 1)).image g := by
        ext u'
        rw [show V' = V.image g from hVertsPush cells]
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hdeg⟩
          rw [hDegPush cells u] at hdeg
          exact ⟨u, ⟨hu, hdeg⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hdeg⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, (hDegPush cells u).trans hdeg⟩
      rw [hSet, Finset.card_image_of_injective _ hg]
    have hWalkPush : ∀ {P : Finset (Fin K₁.n) → Prop} {P' : Finset (Fin M_split.n) → Prop},
        (∀ c, P c → P' (c.image g)) →
        ∀ {u v : Fin K₁.n},
          Relation.ReflTransGen (fun a b => ∃ c, P c ∧ a ∈ c ∧ b ∈ c) u v →
          Relation.ReflTransGen (fun a' b' => ∃ c', P' c' ∧ a' ∈ c' ∧ b' ∈ c') (g u) (g v) := by
      intro P P' hPP' u v h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hab _ ih =>
        rcases hab with ⟨c, hc, ha, hb⟩
        exact Relation.ReflTransGen.head
          ⟨c.image g, hPP' c hc, Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
    have hConnPush : ∀ cells : List (Finset (Fin K₁.n)),
        IsSimpleGraphConn (Finset.univ.filter (fun u : Fin K₁.n => ∃ c ∈ cells, u ∈ c)) cells →
        IsSimpleGraphConn
          (Finset.univ.filter (fun u' : Fin M_split.n => ∃ c' ∈ cells.map (fun c => c.image g), u' ∈ c'))
          (cells.map (fun c => c.image g)) := by
      intro cells ⟨hNe, hWalk⟩
      rw [hVertsPush cells]
      refine ⟨hNe.image g, ?_⟩
      intro u' hu' v' hv'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hWalkPush (fun _ hc => List.mem_map_of_mem hc) (hWalk u hu v hv)
    have hSurfVerts' : surf2Verts M_split.n tris' = (surf2Verts K₁.n tris).image g :=
      hVertsPush tris
    have hSurfVertsCard : (surf2Verts M_split.n tris').card = (surf2Verts K₁.n tris).card := by
      rw [hSurfVerts', Finset.card_image_of_injective _ hg]
    have hSurfEdges : surf2Edges M_split.n tris' = (surf2Edges K₁.n tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2Edges, tris', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨hcard, _, ⟨f, hf, rfl⟩, hsub⟩
        rcases Finset.subset_image_iff.mp hsub with ⟨e, he_sub, rfl⟩
        have he_card : e.card = 2 := by
          rw [← Finset.card_image_of_injective e hg]; exact hcard
        exact ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
      · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
        exact ⟨(Finset.card_image_of_injective e hg).trans he_card,
          f.image g, ⟨f, hf, rfl⟩, Finset.image_subset_image he_sub⟩
    have hSurfEdgesCard : (surf2Edges M_split.n tris').card = (surf2Edges K₁.n tris).card := by
      rw [hSurfEdges, Finset.card_image_of_injective _ hg_img]
    have hEdgeMult : ∀ e : Finset (Fin K₁.n),
        (tris'.filter (fun f' => decide (e.image g ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hGen : ∀ L : List (Finset (Fin K₁.n)),
          ((L.map (fun f => f.image g)).filter (fun f' => decide (e.image g ⊆ f'))) =
            (L.filter (fun f => decide (e ⊆ f))).map (fun f => f.image g) := by
        intro L
        induction L with
        | nil => rfl
        | cons f fs ih =>
          simp only [List.map_cons, List.filter_cons, Finset.image_subset_image_iff hg]
          split_ifs <;> simp [ih]
      dsimp only [tris']
      rw [hGen tris, List.length_map]
    have hSurfBdryEdges : surf2BdryEdges M_split.n tris' =
        (surf2BdryEdges K₁.n tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, hSurfEdges, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hlen⟩
        rw [hEdgeMult e] at hlen
        exact ⟨e, ⟨he, hlen⟩, rfl⟩
      · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, (hEdgeMult e).trans hlen⟩
    have hBdryVertIff : ∀ v : Fin K₁.n,
        (∃ e' ∈ surf2BdryEdges M_split.n tris', g v ∈ e') ↔
          (∃ e ∈ surf2BdryEdges K₁.n tris, v ∈ e) := by
      intro v
      simp only [hSurfBdryEdges, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
        exact ⟨e, he, hg.mem_finset_image.mp hv⟩
      · rintro ⟨e, he, hv⟩
        exact ⟨e.image g, ⟨e, he, rfl⟩, Finset.mem_image_of_mem g hv⟩
    have hLkEdges : ∀ v : Fin K₁.n,
        (tris'.filter (fun f' => decide (g v ∈ f'))).map (fun f' => f' \ {g v}) =
          ((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
            (fun s => s.image g) := by
      intro v
      have hGen : ∀ L : List (Finset (Fin K₁.n)),
          ((L.map (fun f => f.image g)).filter (fun f' => decide (g v ∈ f'))).map
            (fun f' => f' \ {g v}) =
            ((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
              (fun s => s.image g) := by
        intro L
        induction L with
        | nil => rfl
        | cons f fs ih =>
          simp only [List.map_cons, List.filter_cons, hg.mem_finset_image]
          split_ifs
          · simp only [List.map_cons, ih, Finset.image_sdiff f {v} hg, Finset.image_singleton]
          · exact ih
      exact hGen tris
    constructor
    · rintro ⟨⟨hNe, hNd, hCard3, hMult2, hLinks⟩, hConn, hChi⟩
      refine ⟨⟨mt List.map_eq_nil_iff.mp hNe, hNd.map hg_img, ?_, ?_, ?_⟩,
        hConnPush tris hConn, ?_⟩
      · intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injective f hg]
        exact hCard3 f hf
      · intro e' he'
        rw [hSurfEdges] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hEdgeMult e]
        exact hMult2 e he
      · intro v' hv'
        rw [hSurfVerts'] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        obtain ⟨hLkConn, hLkDeg⟩ := hLinks v hv
        dsimp only
        rw [hLkEdges v]
        refine ⟨hConnPush _ hLkConn, ?_⟩
        intro u' hu'
        rw [hVertsPush] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegPush _ u]
        exact hLkDeg u hu
      · rw [hSurfVertsCard, hSurfEdgesCard]
        dsimp only [tris']
        rw [List.length_map]
        exact hChi
    · rintro ⟨hNe, hNd, hCard3, hMult12, hLinks, hConn, hBdryNe, hBdryWalk, hChi⟩
      refine ⟨mt List.map_eq_nil_iff.mp hNe, hNd.map hg_img, ?_, ?_, ?_,
        hConnPush tris hConn, ?_, ?_, ?_⟩
      · intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injective f hg]
        exact hCard3 f hf
      · intro e' he'
        rw [hSurfEdges] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hEdgeMult e]
        exact hMult12 e he
      · intro v' hv'
        rw [hSurfVerts'] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hLinks v hv
        dsimp only
        rw [hLkEdges v]
        refine ⟨hConnPush _ hLkConn, ?_, ?_⟩
        · intro hEx'
          obtain ⟨hDeg1Card, hDeg12⟩ := hLkBdry ((hBdryVertIff v).mp hEx')
          refine ⟨(hDeg1CardPush _).trans hDeg1Card, ?_⟩
          intro u' hu'
          rw [hVertsPush] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegPush _ u]
          exact hDeg12 u hu
        · intro hNotEx'
          have hNotEx : ¬ ∃ e ∈ surf2BdryEdges K₁.n tris, v ∈ e :=
            fun hEx => hNotEx' ((hBdryVertIff v).mpr hEx)
          intro u' hu'
          rw [hVertsPush] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegPush _ u]
          exact hLkInt hNotEx u hu
      · rw [hSurfBdryEdges]
        exact hBdryNe.image _
      · intro u' hu' v' hv'
        rcases hu' with ⟨e₁', he₁', hu₁'⟩
        rw [hSurfBdryEdges] at he₁'
        rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hu₁' with ⟨u, hu₁, rfl⟩
        rcases hv' with ⟨e₂', he₂', hv₂'⟩
        rw [hSurfBdryEdges] at he₂'
        rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
        rcases Finset.mem_image.mp hv₂' with ⟨v, hv₂, rfl⟩
        refine hWalkPush (fun e he => ?_)
          (hBdryWalk u ⟨e₁, he₁, hu₁⟩ v ⟨e₂, he₂, hv₂⟩)
        rw [hSurfBdryEdges]
        exact Finset.mem_image_of_mem _ he
      · rw [hSurfVertsCard, hSurfEdgesCard]
        dsimp only [tris']
        rw [List.length_map]
        exact hChi

  have hSurfStarZeroChord : ∀ (g_ε : Fin K₁.n → Fin M_split.n)
      (X_ε X_other : Finset (Fin M_split.n))
      (tris_ε tris_other : List (Finset (Fin M_split.n)))
      (x : Fin K₁.n),
      Function.Injective g_ε →
      (∀ w, proj_v (g_ε w) = w) →
      X_ε = X₀₁.image g_ε →
      tris_ε = (fc1SurfTris K₁ X₀₁).map (fun f => f.image g_ε) →
      Disjoint X_ε X_other →
      (∀ y ∈ X_other, proj_v y ∈ X₀₁) →
      (∀ f' ∈ tris_other, f' ⊆ X_other) →
      (∀ f', M_split.isBdryFace f' ↔
        (f' ∈ tris_ε ∨ f' ∈ tris_other ∨
         ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ f' = f_b.image emb_neg)) →
      (∀ t ∈ K₁.tets, g_ε x ∈ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) →
        fc1s1SplitTet K₁ X₀₁ σ₁ t = fc1iMapTet4 g_ε t) →
      x ∈ X₀₁ →
      IsCombDisk2 M_split.n (fc1s1LkTris M_split (g_ε x)) →
      let lkTris := fc1s1LkTris M_split (g_ε x)
      ((∀ f' : Finset (Fin M_split.n), M_split.isBdryFace f' → g_ε x ∉ f') →
        IsClosedCombSurf2 M_split.n lkTris ∧
        IsSimpleGraphConn (surf2Verts M_split.n lkTris) lkTris ∧
        ((surf2Verts M_split.n lkTris).card : ℤ) -
          ((surf2Edges M_split.n lkTris).card : ℤ) + (lkTris.length : ℤ) = 2) ∧
      ((∃ f' : Finset (Fin M_split.n), M_split.isBdryFace f' ∧ g_ε x ∈ f') →
        IsCombDisk2 M_split.n lkTris ∧
        (∀ e' : Finset (Fin M_split.n),
          e' ∈ surf2BdryEdges M_split.n lkTris ↔
            (e'.card = 2 ∧ g_ε x ∉ e' ∧ M_split.isBdryFace (insert (g_ε x) e'))) ∧
        M_split.closedStar (g_ε x) ∩ M_split.bdryCarrier =
          {z : Fin M_split.n → ℝ | ∃ f' : Finset (Fin M_split.n),
            M_split.isBdryFace f' ∧ g_ε x ∈ f' ∧ z ∈ zhSimplexCarrier M_split.n f'}) := by
    intro g_ε X_ε X_other tris_ε tris_other x hg_inj hg_left hXε hTrisε hDisjO
      hOtherProj hOtherSub hBdrySym hTetPin hx hDisk_u lkTris
    have hx_sv : x ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by
      rw [hSurfVerts]; exact hx
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hx_sv
    obtain ⟨f_x, hf_x, hxf_x⟩ := hx_sv
    have hExBdry : ∃ f' : Finset (Fin M_split.n), M_split.isBdryFace f' ∧ g_ε x ∈ f' := by
      refine ⟨f_x.image g_ε, (hBdrySym _).mpr (Or.inl ?_), Finset.mem_image_of_mem g_ε hxf_x⟩
      rw [hTrisε]
      exact List.mem_map_of_mem hf_x
    refine ⟨fun hNo => False.elim (by rcases hExBdry with ⟨f', hf', huf'⟩; exact hNo f' hf' huf'),
      fun _ => ⟨hDisk_u, hUnivBdryEdges (g_ε x), ?_⟩⟩
    ext z
    constructor
    · rintro ⟨⟨t', ht', hu_t', hz_t'⟩, ⟨f'_0, hf'_0, hz_f0⟩⟩
      rcases List.mem_map.mp ht' with ⟨t₁, ht₁, rfl⟩
      have hEq_t₁ := hTetPin t₁ ht₁ hu_t'
      rw [hEq_t₁, hTetMap] at hu_t' hz_t'
      have hx_t₁ : x ∈ zhTetFinset t₁ := hg_inj.mem_finset_image.mp hu_t'
      have hInt_t₁ : (zhTetFinset t₁ ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx_t₁, hx⟩⟩
      obtain ⟨u_star, hu_pos⟩ := hExPos hz_t'.1 hz_t'.2.1
      have hu_ne0 : z u_star ≠ 0 := ne_of_gt hu_pos
      have hu_in_t₁ : u_star ∈ (zhTetFinset t₁).image g_ε := by
        by_contra hni; exact hu_ne0 (hz_t'.2.2 u_star hni)
      have hu_in_f0 : u_star ∈ f'_0 := by
        by_contra hni; exact hu_ne0 (hz_f0.2.2 u_star hni)
      rcases Finset.mem_image.mp hu_in_t₁ with ⟨v_star, hv_t₁, rfl⟩
      have hf0_in_ε : f'_0 ∈ tris_ε := by
        rcases (hBdrySym f'_0).mp hf'_0 with h_in | h_other | ⟨f_b, hBdry_fb, rfl⟩
        · exact h_in
        · exfalso
          have hv_other : g_ε v_star ∈ X_other := hOtherSub f'_0 h_other hu_in_f0
          have hv_X : v_star ∈ X₀₁ := by
            rw [← hg_left v_star]
            exact hOtherProj (g_ε v_star) hv_other
          exact Finset.disjoint_left.mp hDisjO
            (hXε ▸ Finset.mem_image_of_mem g_ε hv_X) hv_other
        · exfalso
          rcases Finset.mem_image.mp hu_in_f0 with ⟨w_b, hw_fb, hEq_wb⟩
          have hvw : w_b = v_star := by
            have := congrArg proj_v hEq_wb
            rwa [hg_left, hProjNeg] at this
          subst hvw
          exact hTetNoBdry t₁ ht₁ hInt_t₁ w_b hv_t₁ f_b hBdry_fb hw_fb
      rw [hTrisε] at hf0_in_ε
      rcases List.mem_map.mp hf0_in_ε with ⟨f_0, hf_0, rfl⟩
      have hf0_subX : f_0 ⊆ X₀₁ := (hMemSurfTris.mp hf_0).1
      let s : Finset (Fin K₁.n) := insert x (zhTetFinset t₁ ∩ f_0)
      have hs_ne : s.Nonempty := Finset.insert_nonempty x _
      have hs_subX : s ⊆ X₀₁ :=
        Finset.insert_subset_iff.mpr ⟨hx, Finset.inter_subset_right.trans hf0_subX⟩
      have hs_sub_t₁ : s ⊆ zhTetFinset t₁ :=
        Finset.insert_subset_iff.mpr ⟨hx_t₁, Finset.inter_subset_left⟩
      obtain ⟨f, hf, hs_f⟩ := hFull hs_ne hs_subX ⟨t₁, ht₁, hs_sub_t₁⟩
      refine ⟨f.image g_ε, (hBdrySym _).mpr (Or.inl (hTrisε ▸ List.mem_map_of_mem hf)),
        Finset.mem_image_of_mem g_ε (hs_f (Finset.mem_insert_self x _)),
        hz_t'.1, hz_t'.2.1, ?_⟩
      intro u' hu'_not
      by_contra hzu'
      have hu'_t₁ : u' ∈ (zhTetFinset t₁).image g_ε := by
        by_contra hni; exact hzu' (hz_t'.2.2 u' hni)
      have hu'_f0 : u' ∈ f_0.image g_ε := by
        by_contra hni; exact hzu' (hz_f0.2.2 u' hni)
      have hu'_inter : u' ∈ (zhTetFinset t₁ ∩ f_0).image g_ε := by
        rw [Finset.image_inter (zhTetFinset t₁) f_0 hg_inj]
        exact Finset.mem_inter.mpr ⟨hu'_t₁, hu'_f0⟩
      have hu'_s : u' ∈ f.image g_ε :=
        Finset.image_subset_image ((Finset.subset_insert x _).trans hs_f) hu'_inter
      exact hu'_not hu'_s
    · exact hUnivStarRev (g_ε x) z

  have hM7 : ∀ u : Fin M_split.n,
      let lkTris := (M_split.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {u})
      ((∀ f' : Finset (Fin M_split.n), M_split.isBdryFace f' → u ∉ f') →
        IsClosedCombSurf2 M_split.n lkTris ∧
        IsSimpleGraphConn (surf2Verts M_split.n lkTris) lkTris ∧
        ((surf2Verts M_split.n lkTris).card : ℤ) -
          ((surf2Edges M_split.n lkTris).card : ℤ) + (lkTris.length : ℤ) = 2) ∧
      ((∃ f' : Finset (Fin M_split.n), M_split.isBdryFace f' ∧ u ∈ f') →
        IsCombDisk2 M_split.n lkTris ∧
        (∀ e' : Finset (Fin M_split.n),
          e' ∈ surf2BdryEdges M_split.n lkTris ↔
            (e'.card = 2 ∧ u ∉ e' ∧ M_split.isBdryFace (insert u e'))) ∧
        M_split.closedStar u ∩ M_split.bdryCarrier =
          {z : Fin M_split.n → ℝ | ∃ f' : Finset (Fin M_split.n),
            M_split.isBdryFace f' ∧ u ∈ f' ∧ z ∈ zhSimplexCarrier M_split.n f'}) := by
    intro u
    change ((∀ f' : Finset (Fin M_split.n), M_split.isBdryFace f' → u ∉ f') →
        IsClosedCombSurf2 M_split.n (fc1s1LkTris M_split u) ∧
        IsSimpleGraphConn (surf2Verts M_split.n (fc1s1LkTris M_split u)) (fc1s1LkTris M_split u) ∧
        ((surf2Verts M_split.n (fc1s1LkTris M_split u)).card : ℤ) -
          ((surf2Edges M_split.n (fc1s1LkTris M_split u)).card : ℤ) +
          ((fc1s1LkTris M_split u).length : ℤ) = 2) ∧
      ((∃ f' : Finset (Fin M_split.n), M_split.isBdryFace f' ∧ u ∈ f') →
        IsCombDisk2 M_split.n (fc1s1LkTris M_split u) ∧
        (∀ e' : Finset (Fin M_split.n),
          e' ∈ surf2BdryEdges M_split.n (fc1s1LkTris M_split u) ↔
            (e'.card = 2 ∧ u ∉ e' ∧ M_split.isBdryFace (insert u e'))) ∧
        M_split.closedStar u ∩ M_split.bdryCarrier =
          {z : Fin M_split.n → ℝ | ∃ f' : Finset (Fin M_split.n),
            M_split.isBdryFace f' ∧ u ∈ f' ∧ z ∈ zhSimplexCarrier M_split.n f'})
    have hProjXNeg : ∀ y ∈ X_neg, proj_v y ∈ X₀₁ := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; rwa [hProjNeg]
    have hProjXPos : ∀ y ∈ X_pos, proj_v y ∈ X₀₁ := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; rwa [hProjPos]
    by_cases hp : proj_v u ∈ X₀₁
    · rcases hVertCases u with ⟨hu_eq, _⟩ | ⟨hu_eq, _, _⟩
      · rw [hu_eq]
        refine hSurfStarZeroChord emb_neg X_neg X_pos tris_neg tris_pos (proj_v u)
          hInjNeg hProjNeg rfl rfl hDisjX hProjXPos (fun _ hf => hTrisSubPos hf)
          hBdryComb ?_ hp (hDisks (proj_v u) hp).1
        intro t _ hmem
        rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exfalso
          rw [hEq, hTetMap] at hmem
          have hu_in : emb_neg (proj_v u) ∈ Finset.univ.image emb_pos :=
            Finset.image_subset_image (Finset.subset_univ _) hmem
          exact (hImgPos_iff _).mp hu_in (Finset.mem_image_of_mem emb_neg hp)
        · exact hEq
      · rw [hu_eq]
        refine hSurfStarZeroChord emb_pos X_pos X_neg tris_pos tris_neg (proj_v u)
          hInjPos hProjPos rfl rfl hDisjX.symm hProjXNeg (fun _ hf => hTrisSubNeg hf)
          (fun f' => (hBdryComb f').trans (by tauto)) ?_ hp (hDisks (proj_v u) hp).2
        intro t _ hmem
        rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · exact hEq
        · exfalso
          rw [hEq, hTetMap] at hmem
          have hu_in : emb_pos (proj_v u) ∈ Finset.univ.image emb_neg :=
            Finset.image_subset_image (Finset.subset_univ _) hmem
          exact (hImgNeg_iff _).mp hu_in (Finset.mem_image_of_mem emb_pos hp)
    · let v : Fin K₁.n := proj_v u
      have hv_notX : v ∉ X₀₁ := hp
      obtain ⟨hu_neg, _, hu_nNeg, hu_nPos⟩ := hOffSurf_eq hv_notX
      have hg_self : g_of v v = u := (hg_of_self hv_notX).trans hu_neg.symm
      have hLkOff : fc1s1LkTris M_split u =
          (fc1s1LkTris K₁ v).map (fun s => s.image (g_of v)) := by
        have hGen : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
            (∀ t ∈ L, t ∈ K₁.tets) →
            (((L.map (fc1s1SplitTet K₁ X₀₁ σ₁)).filter
              (fun t' => decide (u ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {u})) =
              ((L.filter (fun t => decide (v ∈ zhTetFinset t))).map
                (fun t => zhTetFinset t \ {v})).map (fun s => s.image (g_of v)) := by
          intro L hSub
          induction L with
          | nil => rfl
          | cons t ts ih =>
            have ht : t ∈ K₁.tets := hSub t List.mem_cons_self
            have hSub' : ∀ t' ∈ ts, t' ∈ K₁.tets :=
              fun t' ht' => hSub t' (List.mem_cons_of_mem t ht')
            have hIff : u ∈ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) ↔ v ∈ zhTetFinset t := by
              constructor
              · intro hu_t
                rw [← hTetImageProj t]
                exact Finset.mem_image_of_mem proj_v hu_t
              · intro hv_t
                rw [hSplitTet_of_off ht hv_t hv_notX, hTetMap, ← hg_self]
                exact Finset.mem_image_of_mem (g_of v) hv_t
            by_cases hv_t : v ∈ zhTetFinset t
            · have hu_t : u ∈ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) := hIff.mpr hv_t
              have hSdiffEq : zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) \ {u} =
                  (zhTetFinset t \ {v}).image (g_of v) := by
                rw [hSplitTet_of_off ht hv_t hv_notX, hTetMap, ← hg_self,
                  ← Finset.image_singleton, Finset.image_sdiff _ _ (hg_of_inj v)]
              simp only [List.map_cons, List.filter_cons, hu_t, hv_t, decide_true, ↓reduceIte,
                hSdiffEq, ih hSub']
            · have hu_nt : u ∉ zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t) := mt hIff.mp hv_t
              simp only [List.map_cons, List.filter_cons, hu_nt, hv_t, decide_false,
                Bool.false_eq_true, ↓reduceIte, ih hSub']
        exact hGen K₁.tets (fun _ ht => ht)
      have hBdryVertOff : (∃ f' : Finset (Fin M_split.n), M_split.isBdryFace f' ∧ u ∈ f') ↔
          (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ v ∈ f_b) := by
        constructor
        · rintro ⟨f', hf', hu_f'⟩
          rcases (hBdryComb f').mp hf' with h_neg | h_pos | ⟨f_b, hBdry_fb, rfl⟩
          · exact False.elim (hu_nNeg (hTrisSubNeg h_neg hu_f'))
          · exact False.elim (hu_nPos (hTrisSubPos h_pos hu_f'))
          · rw [hu_neg, hInjNeg.mem_finset_image] at hu_f'
            exact ⟨f_b, hBdry_fb, hu_f'⟩
        · rintro ⟨f_b, hBdry_fb, hv_fb⟩
          exact ⟨f_b.image emb_neg,
            (hBdryComb _).mpr (Or.inr (Or.inr ⟨f_b, hBdry_fb, rfl⟩)),
            hu_neg ▸ Finset.mem_image_of_mem emb_neg hv_fb⟩
      constructor
      · intro hNoBdry'
        have hNoBdry_K : ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → v ∉ f_b :=
          fun f_b hf_b hv_fb =>
            let ⟨f', hf', hu_f'⟩ := hBdryVertOff.mpr ⟨f_b, hf_b, hv_fb⟩
            hNoBdry' f' hf' hu_f'
        have hSph_K := (hK1_M7 v).1 hNoBdry_K
        rw [hLkOff]
        exact (hRelabel (fc1s1LkTris K₁ v) (g_of v) (hg_of_inj v)).1 hSph_K
      · intro hExBdry'
        have hExBdry_K : ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ v ∈ f_b :=
          hBdryVertOff.mp hExBdry'
        obtain ⟨hDisk_K, _, hStar_K⟩ := (hK1_M7 v).2 hExBdry_K
        have hDisk_M : IsCombDisk2 M_split.n (fc1s1LkTris M_split u) := by
          rw [hLkOff]
          exact (hRelabel (fc1s1LkTris K₁ v) (g_of v) (hg_of_inj v)).2 hDisk_K
        refine ⟨hDisk_M, hUnivBdryEdges u, ?_⟩
        ext z
        constructor
        · rintro ⟨⟨t', ht', hu_t', hz_t'⟩, ⟨f'_0, hf'_0, hz_f0⟩⟩
          rcases List.mem_map.mp ht' with ⟨t₁, ht₁, rfl⟩
          have hv_t₁ : v ∈ zhTetFinset t₁ := by
            rw [← hTetImageProj t₁]
            exact Finset.mem_image_of_mem proj_v hu_t'
          have hEmpty_t₁ : zhTetFinset t₁ ∩ X₀₁ = ∅ := by
            by_contra hne
            rcases hExBdry_K with ⟨f_bv, hBdry_bv, hv_bv⟩
            exact hTetNoBdry t₁ ht₁ (Finset.nonempty_iff_ne_empty.mpr hne)
              v hv_t₁ f_bv hBdry_bv hv_bv
          obtain ⟨_, hNP_t₁⟩ := hDisjTet_eq hEmpty_t₁
          rw [hSplitTet_neg hNP_t₁, hTetMap] at hz_t'
          have hTet1Off : ∀ u' ∈ (zhTetFinset t₁).image emb_neg,
              u' ∉ X_neg ∧ u' ∉ X_pos := by
            intro u' hu'
            rcases Finset.mem_image.mp hu' with ⟨q, hq_t₁, rfl⟩
            have hq_notX : q ∉ X₀₁ := by
              intro hq_X
              have hmem : q ∈ zhTetFinset t₁ ∩ X₀₁ := Finset.mem_inter.mpr ⟨hq_t₁, hq_X⟩
              rw [hEmpty_t₁] at hmem
              exact Finset.notMem_empty q hmem
            have hp_q : proj_v (emb_neg q) ∉ X₀₁ := by rwa [hProjNeg]
            exact (hOffSurf_eq hp_q).2.2
          let w : Fin K₁.n → ℝ := fun i => z (emb_neg i)
          have hw_nn : ∀ i, 0 ≤ w i := fun i => hz_t'.1 (emb_neg i)
          have hw_sum : ∑ i : Fin K₁.n, w i = 1 := by
            have hTot : (∑ i : Fin K₁.n, z (Fin.castAdd X₀₁.card i)) +
                (∑ j : Fin X₀₁.card, z (Fin.natAdd K₁.n j)) = 1 := by
              rw [← Fin.sum_univ_add]
              exact hz_t'.2.1
            have hZeroPos : (∑ j : Fin X₀₁.card, z (Fin.natAdd K₁.n j)) = 0 := by
              refine Finset.sum_eq_zero (fun j _ => hz_t'.2.2 _ ?_)
              intro hIn
              let xSub := X₀₁.equivFin.symm j
              have hPosMem : Fin.natAdd K₁.n j ∈ X_pos := by
                have hEq : emb_pos xSub.1 = Fin.natAdd K₁.n j := by
                  rw [hEmbPos_mem xSub.1 xSub.2]; simp [xSub]
                exact hEq ▸ Finset.mem_image_of_mem emb_pos xSub.2
              exact (hTet1Off _ hIn).2 hPosMem
            rw [hZeroPos, add_zero] at hTot
            exact hTot
          have hw_t₁ : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
            ⟨hw_nn, hw_sum, fun i hi =>
              hz_t'.2.2 (emb_neg i) (mt hInjNeg.mem_finset_image.mp hi)⟩
          have hw_star : w ∈ K₁.closedStar v := ⟨t₁, ht₁, hv_t₁, hw_t₁⟩
          obtain ⟨u_star, hu_pos⟩ := hExPos hz_t'.1 hz_t'.2.1
          have hu_ne0 : z u_star ≠ 0 := ne_of_gt hu_pos
          have hu_in_t₁ : u_star ∈ (zhTetFinset t₁).image emb_neg := by
            by_contra hni; exact hu_ne0 (hz_t'.2.2 u_star hni)
          have hu_in_f0 : u_star ∈ f'_0 := by
            by_contra hni; exact hu_ne0 (hz_f0.2.2 u_star hni)
          have hw_bdry : w ∈ K₁.bdryCarrier := by
            rcases (hBdryComb f'_0).mp hf'_0 with h_neg | h_pos | ⟨f_1, hBdry_f1, rfl⟩
            · exact False.elim ((hTet1Off u_star hu_in_t₁).1 (hTrisSubNeg h_neg hu_in_f0))
            · exact False.elim ((hTet1Off u_star hu_in_t₁).2 (hTrisSubPos h_pos hu_in_f0))
            · exact ⟨f_1, hBdry_f1, hw_nn, hw_sum, fun i hi =>
                hz_f0.2.2 (emb_neg i) (mt hInjNeg.mem_finset_image.mp hi)⟩
          have hw_inter : w ∈ K₁.closedStar v ∩ K₁.bdryCarrier := ⟨hw_star, hw_bdry⟩
          rw [hStar_K] at hw_inter
          rcases hw_inter with ⟨f, hBdry_f, hv_f, hw_f⟩
          refine ⟨f.image emb_neg,
            (hBdryComb _).mpr (Or.inr (Or.inr ⟨f, hBdry_f, rfl⟩)),
            hu_neg ▸ Finset.mem_image_of_mem emb_neg hv_f,
            hz_t'.1, hz_t'.2.1, ?_⟩
          intro u' hu'_not
          by_cases hu'_img : u' ∈ Finset.univ.image emb_neg
          · rcases Finset.mem_image.mp hu'_img with ⟨i, _, rfl⟩
            have hi_not : i ∉ f := fun hif => hu'_not (Finset.mem_image_of_mem emb_neg hif)
            exact hw_f.2.2 i hi_not
          · exact hz_t'.2.2 u' (fun hIn =>
              hu'_img (Finset.image_subset_image (Finset.subset_univ _) hIn))
        · exact hUnivStarRev u z

  have hManSplit : IsFC1CombMan3 M_split := ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7⟩

  
  
  
  have hPiSingle : ∀ u : Fin M_split.n,
      π_split (Pi.single u 1) = Pi.single (proj_v u) 1 := by
    intro u
    change (∑ u' : Fin (K₁.n + X₀₁.card),
      ((Pi.single u (1 : ℝ) : Fin (K₁.n + X₀₁.card) → ℝ) u') •
        (Pi.single (proj_v u') (1 : ℝ) : Fin K₁.n → ℝ)) =
      (Pi.single (proj_v u) (1 : ℝ) : Fin K₁.n → ℝ)
    rw [Fintype.sum_eq_single u]
    · simp
    · intro u' hu'
      simp [Pi.single_apply, hu']

  have hConj5 : ∀ x ∈ X₀₁,
      π_split (Pi.single (emb_neg x) 1) = Pi.single x 1 ∧
      π_split (Pi.single (emb_pos x) 1) = Pi.single x 1 := by
    intro x _
    rw [hPiSingle, hPiSingle, hProjNeg, hProjPos]
    exact ⟨rfl, rfl⟩

  have hPiCoord : ∀ (z : Fin M_split.n → ℝ) (i : Fin K₁.n),
      (π_split z) i = z (emb_neg i) + if i ∈ X₀₁ then z (emb_pos i) else 0 := by
    intro z i
    change (∑ u : Fin (K₁.n + X₀₁.card),
      z u • Pi.single (proj_v u) (1 : ℝ)) i =
      z (emb_neg i) + if i ∈ X₀₁ then z (emb_pos i) else 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Fin.sum_univ_add]
    have hSum1 : (∑ k : Fin K₁.n,
        z (Fin.castAdd X₀₁.card k) *
          (if i = proj_v (Fin.castAdd X₀₁.card k) then (1 : ℝ) else 0)) =
        z (emb_neg i) := by
      rw [Fintype.sum_eq_single i]
      · change z (emb_neg i) * (if i = proj_v (emb_neg i) then (1 : ℝ) else 0) = z (emb_neg i)
        rw [hProjNeg i]
        simp
      · intro k hk
        change z (emb_neg k) * (if i = proj_v (emb_neg k) then (1 : ℝ) else 0) = 0
        rw [hProjNeg k]
        simp [hk.symm]
    have hSum2 : (∑ j : Fin X₀₁.card,
        z (Fin.natAdd K₁.n j) *
          (if i = proj_v (Fin.natAdd K₁.n j) then (1 : ℝ) else 0)) =
        if i ∈ X₀₁ then z (emb_pos i) else 0 := by
      by_cases hi : i ∈ X₀₁
      · rw [if_pos hi]
        let j₀ : Fin X₀₁.card := X₀₁.equivFin ⟨i, hi⟩
        rw [Fintype.sum_eq_single j₀]
        · have hp0 : proj_v (Fin.natAdd K₁.n j₀) = i := by
            rw [← hEmbPos_mem i hi]; exact hProjPos i
          rw [hp0, ← hEmbPos_mem i hi]
          simp
        · intro j hj
          have hpj : proj_v (Fin.natAdd K₁.n j) = (X₀₁.equivFin.symm j).1 := by
            change Fin.addCases id (fun j' => (X₀₁.equivFin.symm j').1) (Fin.natAdd K₁.n j) =
              (X₀₁.equivFin.symm j).1
            rw [Fin.addCases_right]
          have hne_i : i ≠ (X₀₁.equivFin.symm j).1 := by
            intro hEq
            apply hj
            apply X₀₁.equivFin.symm.injective
            ext
            simp [j₀, hEq.symm]
          rw [hpj]
          simp [hne_i]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hpj : proj_v (Fin.natAdd K₁.n j) = (X₀₁.equivFin.symm j).1 := by
          change Fin.addCases id (fun j' => (X₀₁.equivFin.symm j').1) (Fin.natAdd K₁.n j) =
            (X₀₁.equivFin.symm j).1
          rw [Fin.addCases_right]
        have hne_i : i ≠ (X₀₁.equivFin.symm j).1 :=
          fun hEq => hi (hEq ▸ (X₀₁.equivFin.symm j).2)
        rw [hpj]
        simp [hne_i]
    rw [hSum1, hSum2]

  have hConj6 : ∀ z : Fin M_split.n → ℝ,
      fc1sMu K₁ X₀₁ (π_split z) =
        (∑ x ∈ X₀₁, z (emb_neg x)) + (∑ x ∈ X₀₁, z (emb_pos x)) := by
    intro z
    unfold fc1sMu
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hPiCoord z x, if_pos hx]

  have hSecCoord : ∀ (g : Fin K₁.n → Fin M_split.n),
      (∀ i, proj_v (g i) = i) →
      ∀ (z : Fin M_split.n → ℝ),
        (∀ u, u ∉ Finset.univ.image g → z u = 0) →
        ∀ i : Fin K₁.n, (π_split z) i = z (g i) := by
    intro g hg_l z hz_supp i
    change (∑ u : Fin (K₁.n + X₀₁.card), z u • Pi.single (proj_v u) (1 : ℝ)) i = z (g i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single (g i)]
    · rw [hg_l i]; simp
    · intro u hu_ne
      by_cases hu_img : u ∈ Finset.univ.image g
      · rcases Finset.mem_image.mp hu_img with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun hEq => hu_ne (hEq ▸ rfl)
        rw [hg_l j]
        simp [Pi.single_apply, hij]
      · rw [hz_supp u hu_img, zero_mul]

  have hSecInj : ∀ (g : Fin K₁.n → Fin M_split.n),
      (∀ i, proj_v (g i) = i) →
      ∀ {z₁ z₂ : Fin M_split.n → ℝ},
        (∀ u, u ∉ Finset.univ.image g → z₁ u = 0) →
        (∀ u, u ∉ Finset.univ.image g → z₂ u = 0) →
        π_split z₁ = π_split z₂ → z₁ = z₂ := by
    intro g hg_l z₁ z₂ hz₁ hz₂ hEq
    ext u
    by_cases hu : u ∈ Finset.univ.image g
    · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rw [← hSecCoord g hg_l z₁ hz₁ i, ← hSecCoord g hg_l z₂ hz₂ i, hEq]
    · rw [hz₁ u hu, hz₂ u hu]

  have hSecSimp : ∀ (g : Fin K₁.n → Fin M_split.n),
      Function.Injective g → (∀ i, proj_v (g i) = i) →
      ∀ s : Finset (Fin K₁.n),
        π_split '' zhSimplexCarrier M_split.n (s.image g) = zhSimplexCarrier K₁.n s := by
    intro g hg_inj hg_l s
    ext w
    constructor
    · rintro ⟨z, ⟨hz_nn, hz_sum, hz_supp⟩, rfl⟩
      have hz_univ : ∀ u, u ∉ Finset.univ.image g → z u = 0 :=
        fun u hu => hz_supp u (fun hs => hu (Finset.image_subset_image (Finset.subset_univ _) hs))
      have hc : ∀ i, (π_split z) i = z (g i) := hSecCoord g hg_l z hz_univ
      refine ⟨fun i => (hc i).symm ▸ hz_nn (g i), ?_, ?_⟩
      · have h1 : (∑ i : Fin K₁.n, (π_split z) i) = ∑ i : Fin K₁.n, z (g i) :=
          Finset.sum_congr rfl (fun i _ => hc i)
        have h2 : (∑ i : Fin K₁.n, z (g i)) = ∑ u ∈ Finset.univ.image g, z u :=
          (Finset.sum_image (fun x _ y _ h => hg_inj h)).symm
        have h3 : (∑ u ∈ Finset.univ.image g, z u) = ∑ u : Fin M_split.n, z u :=
          Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz_univ u hu)
        rw [h1, h2, h3, hz_sum]
      · intro i hi
        rw [hc i]
        exact hz_supp (g i) (mt hg_inj.mem_finset_image.mp hi)
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      let z : Fin M_split.n → ℝ := ∑ i : Fin K₁.n, w i • Pi.single (g i) (1 : ℝ)
      have hz_at : ∀ j : Fin K₁.n, z (g j) = w j := by
        intro j
        dsimp only [z]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Fintype.sum_eq_single j]
        · simp
        · intro i hij
          have hg_ne : g j ≠ g i := fun hEq => hij (hg_inj hEq.symm)
          simp [Pi.single_apply, hg_ne]
      have hz_univ : ∀ u : Fin M_split.n, u ∉ Finset.univ.image g → z u = 0 := by
        intro u hu
        dsimp only [z]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hne : u ≠ g i := fun hEq =>
          hu (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
        simp [Pi.single_apply, hne]
      refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro u
        by_cases hu : u ∈ Finset.univ.image g
        · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
          rw [hz_at j]
          exact hw_nn j
        · rw [hz_univ u hu]
      · have h1 : (∑ u : Fin M_split.n, z u) = ∑ u ∈ Finset.univ.image g, z u :=
          (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz_univ u hu)).symm
        have h2 : (∑ u ∈ Finset.univ.image g, z u) = ∑ j : Fin K₁.n, z (g j) :=
          Finset.sum_image (fun x _ y _ h => hg_inj h)
        have h3 : (∑ j : Fin K₁.n, z (g j)) = ∑ j : Fin K₁.n, w j :=
          Finset.sum_congr rfl (fun j _ => hz_at j)
        rw [h1, h2, h3, hw_sum]
      · intro u hu_not
        by_cases hu_img : u ∈ Finset.univ.image g
        · rcases Finset.mem_image.mp hu_img with ⟨j, _, rfl⟩
          rw [hz_at j]
          exact hw_supp j (fun hjs => hu_not (Finset.mem_image_of_mem g hjs))
        · exact hz_univ u hu_img
      · ext i
        rw [hSecCoord g hg_l z hz_univ i, hz_at i]

  have hSurfSuppSub : ∀ (g : Fin K₁.n → Fin M_split.n)
      {z : Fin M_split.n → ℝ},
      z ∈ surf2Carrier M_split.n ((fc1SurfTris K₁ X₀₁).map (fun f => f.image g)) →
      ∀ u, u ∉ Finset.univ.image g → z u = 0 := by
    intro g z hz u hu
    rcases hz with ⟨f', hf', hz_f'⟩
    rcases List.mem_map.mp hf' with ⟨f, _, rfl⟩
    exact hz_f'.2.2 u (fun huf => hu (Finset.image_subset_image (Finset.subset_univ _) huf))

  have hConj11 : Set.InjOn π_split S_neg_all := by
    intro z₁ hz₁ z₂ hz₂ hEq
    exact hSecInj emb_neg hProjNeg (hSurfSuppSub emb_neg hz₁) (hSurfSuppSub emb_neg hz₂) hEq

  have hConj12 : Set.InjOn π_split S_pos_all := by
    intro z₁ hz₁ z₂ hz₂ hEq
    exact hSecInj emb_pos hProjPos (hSurfSuppSub emb_pos hz₁) (hSurfSuppSub emb_pos hz₂) hEq

  have hSurfPush : ∀ (g : Fin K₁.n → Fin M_split.n),
      Function.Injective g → (∀ i, proj_v (g i) = i) →
      π_split '' surf2Carrier M_split.n ((fc1SurfTris K₁ X₀₁).map (fun f => f.image g)) =
        S_all := by
    intro g hg_inj hg_l
    ext w
    constructor
    · rintro ⟨z, ⟨f', hf', hz_f'⟩, rfl⟩
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      have hImg := hSecSimp g hg_inj hg_l f
      have hw_f : π_split z ∈ zhSimplexCarrier K₁.n f := by
        rw [← hImg]
        exact ⟨z, hz_f', rfl⟩
      exact ⟨f, hf, hw_f⟩
    · rintro ⟨f, hf, hw_f⟩
      have hImg := hSecSimp g hg_inj hg_l f
      have hw_img : w ∈ π_split '' zhSimplexCarrier M_split.n (f.image g) := by
        rw [hImg]
        exact hw_f
      rcases hw_img with ⟨z, hz_f, rfl⟩
      exact ⟨z, ⟨f.image g, List.mem_map_of_mem hf, hz_f⟩, rfl⟩

  have hConj9 : π_split '' S_neg_all = S_all := hSurfPush emb_neg hInjNeg hProjNeg
  have hConj10 : π_split '' S_pos_all = S_all := hSurfPush emb_pos hInjPos hProjPos

  have hTetCarrierEq : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      π_split '' zhSimplexCarrier M_split.n (zhTetFinset (fc1s1SplitTet K₁ X₀₁ σ₁ t)) =
        zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t
    rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq, hTetMap]
      exact hSecSimp emb_pos hInjPos hProjPos (zhTetFinset t)
    · rw [hEq, hTetMap]
      exact hSecSimp emb_neg hInjNeg hProjNeg (zhTetFinset t)

  have hConj7 : π_split '' M_split.carrier = K₁.carrier := by
    ext w
    constructor
    · rintro ⟨z, ⟨t', ht', hz_t'⟩, rfl⟩
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      rw [← hTetCarrierEq t]
      exact ⟨z, hz_t', rfl⟩
    · rintro ⟨t, ht, hw_t⟩
      rw [← hTetCarrierEq t] at hw_t
      rcases hw_t with ⟨z, hz_t, rfl⟩
      exact ⟨z, ⟨fc1s1SplitTet K₁ X₀₁ σ₁ t, List.mem_map_of_mem ht, hz_t⟩, rfl⟩

  have hConj15 : ∀ t' ∈ M_split.tets,
      ∃ t ∈ K₁.tets,
        π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
          zhSimplexCarrier K₁.n (zhTetFinset t) ∧
        (zhTetFinset t' ∩ X_neg = ∅ ∨
         zhTetFinset t' ∩ X_neg = (zhTetFinset t ∩ X₀₁).image emb_neg) ∧
        (zhTetFinset t' ∩ X_pos = ∅ ∨
         zhTetFinset t' ∩ X_pos = (zhTetFinset t ∩ X₀₁).image emb_pos) := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    refine ⟨t, ht, hTetCarrierEq t, ?_⟩
    rcases hSplitTet_dich t with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · rw [hEq, hTetMap, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hu_t, hu_neg⟩
        exact (hImgPos_iff u).mp
          (Finset.image_subset_image (Finset.subset_univ _) hu_t) hu_neg
      · rw [hEq, hTetMap]
        exact (Finset.image_inter (zhTetFinset t) X₀₁ hInjPos).symm
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · rw [hEq, hTetMap]
        exact (Finset.image_inter (zhTetFinset t) X₀₁ hInjNeg).symm
      · rw [hEq, hTetMap, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hu_t, hu_pos⟩
        exact (hImgNeg_iff u).mp
          (Finset.image_subset_image (Finset.subset_univ _) hu_t) hu_pos

  have hSingleInSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {i : Fin n},
      i ∈ s → Pi.single i (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s i his
    refine ⟨fun j => by by_cases h : j = i <;> simp [Pi.single_apply, h], ?_, ?_⟩
    · rw [Fintype.sum_eq_single i (fun j hj => by simp [Pi.single_apply, hj])]
      simp
    · intro j hj
      have hji : j ≠ i := fun hEq => hj (hEq ▸ his)
      simp [Pi.single_apply, hji]

  have hConj16 : ∀ f' : Finset (Fin M_split.n),
      M_split.isBdryFace f' ↔
        (f' ∈ tris_neg ∨ f' ∈ tris_pos ∨
         (Disjoint f' (X_neg ∪ X_pos) ∧
          ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
            π_split '' zhSimplexCarrier M_split.n f' = zhSimplexCarrier K₁.n f_b)) := by
    intro f'
    rw [hBdryComb f']
    have hThirdIff :
        (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ f' = f_b.image emb_neg) ↔
        (Disjoint f' (X_neg ∪ X_pos) ∧
         ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
           π_split '' zhSimplexCarrier M_split.n f' = zhSimplexCarrier K₁.n f_b) := by
      constructor
      · rintro ⟨f_b, hBdry, rfl⟩
        obtain ⟨_, hDisj_fb, _⟩ := hBdryFaceDisjX hBdry
        refine ⟨?_, f_b, hBdry, hSecSimp emb_neg hInjNeg hProjNeg f_b⟩
        rw [Finset.disjoint_left]
        intro u hu_fb hu_union
        rcases Finset.mem_image.mp hu_fb with ⟨w, hw_fb, rfl⟩
        have hw_notX : proj_v (emb_neg w) ∉ X₀₁ := by
          rw [hProjNeg]; exact Finset.disjoint_left.mp hDisj_fb hw_fb
        obtain ⟨_, _, hn_neg, hn_pos⟩ := hOffSurf_eq hw_notX
        rcases Finset.mem_union.mp hu_union with h1 | h2
        · exact hn_neg h1
        · exact hn_pos h2
      · rintro ⟨hDisj_f', f_b, hBdry, hCarrEq⟩
        refine ⟨f_b, hBdry, ?_⟩
        have hf'_sub_neg : f' ⊆ Finset.univ.image emb_neg := by
          intro u hu
          rw [hImgNeg_iff]
          intro hu_pos
          exact Finset.disjoint_left.mp hDisj_f' hu (Finset.mem_union_right _ hu_pos)
        ext u
        constructor
        · intro hu_f'
          rcases Finset.mem_image.mp (hf'_sub_neg hu_f') with ⟨i, _, rfl⟩
          have hSing_f' : Pi.single (emb_neg i) (1 : ℝ) ∈ zhSimplexCarrier M_split.n f' :=
            hSingleInSimp hu_f'
          have hSing_fb : π_split (Pi.single (emb_neg i) (1 : ℝ)) ∈ zhSimplexCarrier K₁.n f_b := by
            rw [← hCarrEq]
            exact ⟨_, hSing_f', rfl⟩
          rw [hPiSingle, hProjNeg] at hSing_fb
          have hi_fb : i ∈ f_b := by
            by_contra hni
            have h0 := hSing_fb.2.2 i hni
            simp at h0
          exact Finset.mem_image_of_mem emb_neg hi_fb
        · intro hu_img
          rcases Finset.mem_image.mp hu_img with ⟨i, hi_fb, rfl⟩
          have hSing_fb : Pi.single i (1 : ℝ) ∈ π_split '' zhSimplexCarrier M_split.n f' := by
            rw [hCarrEq]
            exact hSingleInSimp hi_fb
          rcases hSing_fb with ⟨z, hz_f', hz_eq⟩
          have hz_univ : ∀ u', u' ∉ Finset.univ.image emb_neg → z u' = 0 :=
            fun u' hu' => hz_f'.2.2 u' (fun hIn => hu' (hf'_sub_neg hIn))
          have hzi : z (emb_neg i) = 1 := by
            rw [← hSecCoord emb_neg hProjNeg z hz_univ i, hz_eq]
            simp
          by_contra hni
          linarith [hz_f'.2.2 (emb_neg i) hni]
    exact or_congr Iff.rfl (or_congr Iff.rfl hThirdIff)

  have hConj8 : π_split '' M_split.bdryCarrier = K₁.bdryCarrier ∪ S_all := by
    ext w
    constructor
    · rintro ⟨z, ⟨f', hf', hz_f'⟩, rfl⟩
      rcases (hBdryComb f').mp hf' with h_neg | h_pos | ⟨f_b, hBdry_fb, rfl⟩
      · right
        rw [← hConj9]
        exact ⟨z, ⟨f', h_neg, hz_f'⟩, rfl⟩
      · right
        rw [← hConj10]
        exact ⟨z, ⟨f', h_pos, hz_f'⟩, rfl⟩
      · left
        refine ⟨f_b, hBdry_fb, ?_⟩
        rw [← hSecSimp emb_neg hInjNeg hProjNeg f_b]
        exact ⟨z, hz_f', rfl⟩
    · rintro (⟨f_b, hBdry_fb, hw_fb⟩ | hw_S)
      · rw [← hSecSimp emb_neg hInjNeg hProjNeg f_b] at hw_fb
        rcases hw_fb with ⟨z, hz_fb, rfl⟩
        exact ⟨z, ⟨f_b.image emb_neg,
          (hBdryComb _).mpr (Or.inr (Or.inr ⟨f_b, hBdry_fb, rfl⟩)), hz_fb⟩, rfl⟩
      · rw [← hConj9] at hw_S
        rcases hw_S with ⟨z, ⟨f', hf'_neg, hz_f'⟩, rfl⟩
        exact ⟨z, ⟨f', (hBdryComb _).mpr (Or.inl hf'_neg), hz_f'⟩, rfl⟩

  have hOffWitness : ∀ {w : Fin K₁.n → ℝ},
      w ∈ K₁.carrier → w ∉ S_all → ∃ v_star : Fin K₁.n, v_star ∉ X₀₁ ∧ 0 < w v_star := by
    rintro w ⟨t, ht, hw_t⟩ hw_notS
    by_contra hNo
    push_neg at hNo
    have hw_zero_off : ∀ v : Fin K₁.n, v ∉ X₀₁ → w v = 0 :=
      fun v hv => le_antisymm (hNo v hv) (hw_t.1 v)
    let s : Finset (Fin K₁.n) := zhTetFinset t ∩ X₀₁
    have hw_supp_s : ∀ i : Fin K₁.n, i ∉ s → w i = 0 := by
      intro i hi
      by_cases hi_X : i ∈ X₀₁
      · exact hw_t.2.2 i (fun hi_t => hi (Finset.mem_inter.mpr ⟨hi_t, hi_X⟩))
      · exact hw_zero_off i hi_X
    obtain ⟨i₀, hi₀_pos⟩ := hExPos hw_t.1 hw_t.2.1
    have hi₀_s : i₀ ∈ s := by
      by_contra hni
      linarith [hw_supp_s i₀ hni]
    obtain ⟨f, hf, hs_f⟩ := hFull ⟨i₀, hi₀_s⟩ Finset.inter_subset_right
      ⟨t, ht, Finset.inter_subset_left⟩
    exact hw_notS ⟨f, hf, hw_t.1, hw_t.2.1,
      fun i hif => hw_supp_s i (fun his => hif (hs_f his))⟩

  have hFiberSurfIff : ∀ {z : Fin M_split.n → ℝ}, z ∈ M_split.carrier →
      (z ∈ S_neg_all ∪ S_pos_all ↔ π_split z ∈ S_all) := by
    intro z hz_carr
    constructor
    · rintro (hz_neg | hz_pos)
      · rw [← hConj9]; exact ⟨z, hz_neg, rfl⟩
      · rw [← hConj10]; exact ⟨z, hz_pos, rfl⟩
    · intro hw_S
      rcases hz_carr with ⟨t', ht', hz_t'⟩
      rcases List.mem_map.mp ht' with ⟨t₁, _, rfl⟩
      rcases hSplitTet_dich t₁ with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, hTetMap] at hz_t'
        have hz_univ : ∀ u, u ∉ Finset.univ.image emb_pos → z u = 0 :=
          fun u hu => hz_t'.2.2 u (fun hIn => hu (Finset.image_subset_image (Finset.subset_univ _) hIn))
        rw [← hConj10] at hw_S
        rcases hw_S with ⟨z', hz'_pos, hz'_eq⟩
        have hzz' : z = z' :=
          hSecInj emb_pos hProjPos hz_univ (hSurfSuppSub emb_pos hz'_pos) hz'_eq.symm
        exact Or.inr (hzz' ▸ hz'_pos)
      · rw [hEq, hTetMap] at hz_t'
        have hz_univ : ∀ u, u ∉ Finset.univ.image emb_neg → z u = 0 :=
          fun u hu => hz_t'.2.2 u (fun hIn => hu (Finset.image_subset_image (Finset.subset_univ _) hIn))
        rw [← hConj9] at hw_S
        rcases hw_S with ⟨z', hz'_neg, hz'_eq⟩
        have hzz' : z = z' :=
          hSecInj emb_neg hProjNeg hz_univ (hSurfSuppSub emb_neg hz'_neg) hz'_eq.symm
        exact Or.inl (hzz' ▸ hz'_neg)

  have hConj14 : π_split '' (M_split.carrier \ (S_neg_all ∪ S_pos_all)) =
      K₁.carrier \ S_all := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz_carr, hz_not⟩, rfl⟩
      refine ⟨?_, mt (hFiberSurfIff hz_carr).mpr hz_not⟩
      rw [← hConj7]
      exact ⟨z, hz_carr, rfl⟩
    · rintro ⟨hw_carr, hw_notS⟩
      rw [← hConj7] at hw_carr
      rcases hw_carr with ⟨z, hz_carr, rfl⟩
      exact ⟨z, ⟨hz_carr, mt (hFiberSurfIff hz_carr).mp hw_notS⟩, rfl⟩

  have hOffSuppPin : ∀ {z : Fin M_split.n → ℝ} {v_star : Fin K₁.n},
      z ∈ M_split.carrier → v_star ∉ X₀₁ → 0 < (π_split z) v_star →
      ∀ u, u ∉ Finset.univ.image (g_of v_star) → z u = 0 := by
    rintro z v_star ⟨t', ht', hz_t'⟩ hv_notX hv_pos u hu_not
    rcases List.mem_map.mp ht' with ⟨t₁, ht₁, rfl⟩
    have hz_emb : 0 < z (emb_neg v_star) := by
      have hc := hPiCoord z v_star
      rw [if_neg hv_notX, add_zero] at hc
      linarith
    have hv_t₁ : v_star ∈ zhTetFinset t₁ := by
      rcases hSplitTet_dich t₁ with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, hTetMap] at hz_t'
        rw [← hEmbPos_notMem hv_notX] at hz_emb
        by_contra hni
        have := hz_t'.2.2 (emb_pos v_star) (mt hInjPos.mem_finset_image.mp hni)
        linarith
      · rw [hEq, hTetMap] at hz_t'
        by_contra hni
        have := hz_t'.2.2 (emb_neg v_star) (mt hInjNeg.mem_finset_image.mp hni)
        linarith
    rw [hSplitTet_of_off ht₁ hv_t₁ hv_notX, hTetMap] at hz_t'
    exact hz_t'.2.2 u (fun hIn => hu_not (Finset.image_subset_image (Finset.subset_univ _) hIn))

  have hConj13 : Set.InjOn π_split (M_split.carrier \ (S_neg_all ∪ S_pos_all)) := by
    rintro z₁ ⟨hz₁_carr, hz₁_not⟩ z₂ ⟨hz₂_carr, hz₂_not⟩ hEq
    have hw_carr : π_split z₁ ∈ K₁.carrier := by
      rw [← hConj7]; exact ⟨z₁, hz₁_carr, rfl⟩
    have hw_notS : π_split z₁ ∉ S_all := mt (hFiberSurfIff hz₁_carr).mpr hz₁_not
    obtain ⟨v_star, hv_notX, hv_pos1⟩ := hOffWitness hw_carr hw_notS
    have hv_pos2 : 0 < (π_split z₂) v_star := hEq ▸ hv_pos1
    exact hSecInj (g_of v_star) (hg_of_left v_star)
      (hOffSuppPin hz₁_carr hv_notX hv_pos1)
      (hOffSuppPin hz₂_carr hv_notX hv_pos2) hEq

  have hConj17 : ∀ z ∈ M_split.carrier, π_split z ∉ S_all → ∀ x ∈ X₀₁,
      (0 < z (emb_neg x) → ∀ t ∈ K₁.tets, π_split z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1) ∧
      (0 < z (emb_pos x) → ∀ t ∈ K₁.tets, π_split z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
        ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1) := by
    intro z hz_carr hw_notS x hx
    have hw_carr : π_split z ∈ K₁.carrier := by
      rw [← hConj7]; exact ⟨z, hz_carr, rfl⟩
    obtain ⟨v_star, hv_notX, hv_pos⟩ := hOffWitness hw_carr hw_notS
    rcases hz_carr with ⟨t', ht', hz_t'⟩
    rcases List.mem_map.mp ht' with ⟨t₁, ht₁, rfl⟩
    have hz_emb_v : 0 < z (emb_neg v_star) := by
      have hc := hPiCoord z v_star
      rw [if_neg hv_notX, add_zero] at hc
      linarith
    have hv_t₁ : v_star ∈ zhTetFinset t₁ := by
      rcases hSplitTet_dich t₁ with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, hTetMap] at hz_t'
        rw [← hEmbPos_notMem hv_notX] at hz_emb_v
        by_contra hni
        have := hz_t'.2.2 (emb_pos v_star) (mt hInjPos.mem_finset_image.mp hni)
        linarith
      · rw [hEq, hTetMap] at hz_t'
        by_contra hni
        have := hz_t'.2.2 (emb_neg v_star) (mt hInjNeg.mem_finset_image.mp hni)
        linarith
    have hv_sd_t₁ : v_star ∈ zhTetFinset t₁ \ X₀₁ := Finset.mem_sdiff.mpr ⟨hv_t₁, hv_notX⟩
    constructor
    · intro hzx_neg t ht hw_t v hv_sd
      have hNP_t₁ : ¬ PosCond t₁ := by
        intro hP
        have hEq := hSplitTet_pos hP
        have hu_in : emb_neg x ∈ (zhTetFinset t₁).image emb_pos := by
          by_contra hni
          have h0 : z (emb_neg x) = 0 := by
            rw [hEq, hTetMap] at hz_t'
            exact hz_t'.2.2 (emb_neg x) hni
          linarith
        exact (hImgPos_iff (emb_neg x)).mp
          (Finset.image_subset_image (Finset.subset_univ _) hu_in)
          (Finset.mem_image_of_mem emb_neg hx)
      have hx_t₁ : x ∈ zhTetFinset t₁ := by
        have hEq := hSplitTet_neg hNP_t₁
        by_contra hni
        have h0 : z (emb_neg x) = 0 := by
          rw [hEq, hTetMap] at hz_t'
          exact hz_t'.2.2 (emb_neg x) (mt hInjNeg.mem_finset_image.mp hni)
        linarith
      have hInt_t₁ : (zhTetFinset t₁ ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx_t₁, hx⟩⟩
      have hσ_vstar : σ₁ v_star = -1 := hNegCond_allNeg1 ht₁ hInt_t₁ hNP_t₁ v_star hv_sd_t₁
      have hwx_pos : 0 < (π_split z) x := by
        have hc := hPiCoord z x
        rw [if_pos hx] at hc
        have hnn_pos : 0 ≤ z (emb_pos x) := hz_t'.1 (emb_pos x)
        linarith
      have hx_t : x ∈ zhTetFinset t := by
        by_contra hni; linarith [hw_t.2.2 x hni]
      have hvstar_t : v_star ∈ zhTetFinset t := by
        by_contra hni; linarith [hw_t.2.2 v_star hni]
      have hInt_t : (zhTetFinset t ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx⟩⟩
      rcases Finset.mem_sdiff.mp hv_sd with ⟨hv_t, hv_notX'⟩
      rcases hSigmaVals t ht hInt_t v hv_t hv_notX' with hneg | hpos
      · exact hneg
      · exfalso
        exact hSigmaConsistent t ht hInt_t ⟨⟨v_star, hvstar_t, hσ_vstar⟩, ⟨v, hv_t, hpos⟩⟩
    · intro hzx_pos t ht hw_t v hv_sd
      have hP_t₁ : PosCond t₁ := by
        by_contra hNP
        have hEq := hSplitTet_neg hNP
        have hu_in : emb_pos x ∈ (zhTetFinset t₁).image emb_neg := by
          by_contra hni
          have h0 : z (emb_pos x) = 0 := by
            rw [hEq, hTetMap] at hz_t'
            exact hz_t'.2.2 (emb_pos x) hni
          linarith
        exact (hImgNeg_iff (emb_pos x)).mp
          (Finset.image_subset_image (Finset.subset_univ _) hu_in)
          (Finset.mem_image_of_mem emb_pos hx)
      have hσ_vstar : σ₁ v_star = 1 := hPosCond_all1 ht₁ hP_t₁ v_star hv_sd_t₁
      have hwx_pos : 0 < (π_split z) x := by
        have hc := hPiCoord z x
        rw [if_pos hx] at hc
        have hnn_neg : 0 ≤ z (emb_neg x) := hz_t'.1 (emb_neg x)
        linarith
      have hx_t : x ∈ zhTetFinset t := by
        by_contra hni; linarith [hw_t.2.2 x hni]
      have hvstar_t : v_star ∈ zhTetFinset t := by
        by_contra hni; linarith [hw_t.2.2 v_star hni]
      have hInt_t : (zhTetFinset t ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx_t, hx⟩⟩
      rcases Finset.mem_sdiff.mp hv_sd with ⟨hv_t, hv_notX'⟩
      rcases hSigmaVals t ht hInt_t v hv_t hv_notX' with hneg | hpos
      · exfalso
        exact hSigmaConsistent t ht hInt_t ⟨⟨v, hv_t, hneg⟩, ⟨v_star, hvstar_t, hσ_vstar⟩⟩
      · exact hpos

  exact ⟨hManSplit, hInjNeg.injOn, hInjPos.injOn, hDisjX,
    hConj5, hConj6, hConj7, hConj8, hConj9, hConj10,
    hConj11, hConj12, hConj13, hConj14, hConj15, hConj16, hConj17⟩


theorem fc1s_direct_split_surface_half_link_is_disk2 : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      let M_split := fc1s1BuildSplitMan K₁ X₀₁ σ₁
      ∀ x ∈ X₀₁,
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (fc1s1EmbNeg K₁ X₀₁ x)) ∧
        IsCombDisk2 M_split.n (fc1s1LkTris M_split (fc1s1EmbPos K₁ X₀₁ x)) :=
by
  
  
  
  have hStepA : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris ≠ [] →
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      (∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
      (surf2BdryEdges N tris).Nonempty →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
        Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂) →
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1 := by
    intro N tris _hNe hNodup hCard3 hMult hBdryNe hConn1 hDualConn
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F_set : Finset (Finset (Fin N)) := tris.toFinset
    let E_set : Finset (Finset (Fin N)) := surf2Edges N tris
    let V_set : Finset (Fin N) := surf2Verts N tris
    have hF_card : F_set.card = tris.length := List.toFinset_card_of_nodup hNodup
    let d2 : (↥F_set → ZMod 2) →ₗ[ZMod 2] (↥E_set → ZMod 2) :=
      { toFun := fun c e => ∑ f : ↥F_set, if e.1 ⊆ f.1 then c f else 0
        map_add' := fun c₁ c₂ => by
          ext e; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero] }
    let d1 : (↥E_set → ZMod 2) →ₗ[ZMod 2] (↥V_set → ZMod 2) :=
      { toFun := fun z v => ∑ e : ↥E_set, if v.1 ∈ e.1 then z e else 0
        map_add' := fun z₁ z₂ => by
          ext v; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          ext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero] }
    let aug : (↥V_set → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun g => ∑ v : ↥V_set, g v
        map_add' := fun g₁ g₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
        map_smul' := fun r g => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    have hFilterF_card : ∀ e : Finset (Fin N),
        ((Finset.univ : Finset ↥F_set).filter (fun f => e ⊆ f.1)).card =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hImg : ((Finset.univ : Finset ↥F_set).filter (fun f => e ⊆ f.1)).image Subtype.val =
          (tris.filter (fun f => decide (e ⊆ f))).toFinset := by
        ext s
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists, F_set, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨a, ha_mem, he_a, rfl⟩
          exact ⟨ha_mem, he_a⟩
        · rintro ⟨hs_mem, he_s⟩
          exact ⟨s, hs_mem, he_s, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, hImg]
      exact List.toFinset_card_of_nodup (hNodup.filter _)
    
    have hKer_d2 : ∀ c : ↥F_set → ZMod 2, d2 c = 0 → c = 0 := by
      intro c hc
      have hc_eval : ∀ e : ↥E_set,
          (∑ f ∈ (Finset.univ : Finset ↥F_set).filter (fun f => e.1 ⊆ f.1), c f) = 0 := by
        intro e
        rw [Finset.sum_filter]
        exact congrFun hc e
      obtain ⟨e₀, he₀_bdry⟩ := hBdryNe
      obtain ⟨he₀_E, he₀_len1⟩ := Finset.mem_filter.mp he₀_bdry
      have hS0_card : ((Finset.univ : Finset ↥F_set).filter (fun f => e₀ ⊆ f.1)).card = 1 := by
        rw [hFilterF_card e₀, he₀_len1]
      obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp hS0_card
      have hf₀_zero : c f₀ = 0 := by
        have h0 := hc_eval ⟨e₀, he₀_E⟩
        dsimp only at h0
        rw [hf₀_eq, Finset.sum_singleton] at h0
        exact h0
      have hStepAdj : ∀ (f₁ f₂ : ↥F_set), (f₁.1 ∩ f₂.1).card = 2 → c f₁ = c f₂ := by
        intro f₁ f₂ hInt2
        let e : Finset (Fin N) := f₁.1 ∩ f₂.1
        have hf₁_mem : f₁.1 ∈ tris := List.mem_toFinset.mp f₁.2
        have he_E : e ∈ E_set := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInt2, f₁.1, hf₁_mem, Finset.inter_subset_left⟩
        have hf₁₂_ne : f₁ ≠ f₂ := by
          intro hEq
          have hc3 : f₁.1.card = 3 := hCard3 f₁.1 hf₁_mem
          rw [hEq, Finset.inter_self] at hInt2
          have hc3' : f₂.1.card = 3 := hCard3 f₂.1 (List.mem_toFinset.mp f₂.2)
          omega
        let S_e := (Finset.univ : Finset ↥F_set).filter (fun f => e ⊆ f.1)
        have hSub : ({f₁, f₂} : Finset ↥F_set) ⊆ S_e := by
          intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_left⟩
          · rw [Finset.mem_singleton.mp hf2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right⟩
        have hPair2 : ({f₁, f₂} : Finset ↥F_set).card = 2 := Finset.card_pair hf₁₂_ne
        have hSe_le2 : S_e.card ≤ 2 := by
          have hm := hMult e he_E
          have hc := hFilterF_card e
          dsimp only [S_e]
          omega
        have hEq_Se : ({f₁, f₂} : Finset ↥F_set) = S_e :=
          Finset.eq_of_subset_of_card_le hSub (by omega)
        have hSum0 := hc_eval ⟨e, he_E⟩
        dsimp only at hSum0
        change (∑ f ∈ S_e, c f) = 0 at hSum0
        rw [← hEq_Se, Finset.sum_pair hf₁₂_ne] at hSum0
        exact CharTwo.add_eq_zero.mp hSum0
      funext f
      have hWalk := hDualConn f.1 (List.mem_toFinset.mp f.2) f₀.1 (List.mem_toFinset.mp f₀.2)
      have hWalkEq : ∀ (a : Finset (Fin N)),
          Relation.ReflTransGen (fun x y => x ∈ tris ∧ y ∈ tris ∧ (x ∩ y).card = 2) a f₀.1 →
          ∀ ha : a ∈ F_set, c ⟨a, ha⟩ = c f₀ := by
        intro a hRT
        refine Relation.ReflTransGen.head_induction_on hRT ?_ ?_
        · intro ha
          have hSubEq : (⟨f₀.1, ha⟩ : ↥F_set) = f₀ := Subtype.ext rfl
          rw [hSubEq]
        · intro x y hxy _ ih hx
          have hy : y ∈ F_set := List.mem_toFinset.mpr hxy.2.1
          exact (hStepAdj ⟨x, hx⟩ ⟨y, hy⟩ hxy.2.2).trans (ih hy)
      exact (hWalkEq f.1 hWalk f.2).trans hf₀_zero
    have hInj_d2 : Function.Injective d2 := by
      intro c₁ c₂ hEq
      have h0 : d2 (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
      exact sub_eq_zero.mp (hKer_d2 (c₁ - c₂) h0)
    have hRank_d2 : Module.finrank (ZMod 2) ↥(LinearMap.range d2) = tris.length := by
      rw [LinearMap.finrank_range_of_inj hInj_d2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hF_card]
    
    have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      change (∑ e : ↥E_set, if v.1 ∈ e.1 then (∑ f : ↥F_set, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hInner : ∀ e : ↥E_set,
          (if v.1 ∈ e.1 then (∑ f : ↥F_set, if e.1 ⊆ f.1 then c f else 0) else 0) =
            ∑ f : ↥F_set, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        intro e
        by_cases hv : v.1 ∈ e.1 <;> simp [hv]
      simp_rw [hInner]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun f _ => ?_)
      by_cases hvf : v.1 ∈ f.1
      · have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
        have hErase2 : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hCard3 f.1 hf_tris]
        obtain ⟨a, b, hab, hEraseEq⟩ := Finset.card_eq_two.mp hErase2
        have ha_er : a ∈ f.1.erase v.1 := by rw [hEraseEq]; simp
        have hb_er : b ∈ f.1.erase v.1 := by rw [hEraseEq]; simp
        have ha_ne : a ≠ v.1 := (Finset.mem_erase.mp ha_er).1
        have hb_ne : b ≠ v.1 := (Finset.mem_erase.mp hb_er).1
        have ha_f : a ∈ f.1 := Finset.mem_of_mem_erase ha_er
        have hb_f : b ∈ f.1 := Finset.mem_of_mem_erase hb_er
        let e₁_raw : Finset (Fin N) := {v.1, a}
        let e₂_raw : Finset (Fin N) := {v.1, b}
        have he₁_sub : e₁_raw ⊆ f.1 := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hvf
          · rw [Finset.mem_singleton.mp hu']; exact ha_f
        have he₂_sub : e₂_raw ⊆ f.1 := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hvf
          · rw [Finset.mem_singleton.mp hu']; exact hb_f
        have he₁_E : e₁_raw ∈ E_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair ha_ne.symm, f.1, hf_tris, he₁_sub⟩
        have he₂_E : e₂_raw ∈ E_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hb_ne.symm, f.1, hf_tris, he₂_sub⟩
        let e₁ : ↥E_set := ⟨e₁_raw, he₁_E⟩
        let e₂ : ↥E_set := ⟨e₂_raw, he₂_E⟩
        have he₁₂_ne : e₁ ≠ e₂ := by
          intro hEq
          have hRawEq : ({v.1, a} : Finset (Fin N)) = {v.1, b} := congrArg Subtype.val hEq
          have ha_in : a ∈ ({v.1, b} : Finset (Fin N)) := by rw [← hRawEq]; simp
          rcases Finset.mem_insert.mp ha_in with rfl | hab'
          · exact ha_ne rfl
          · exact hab (Finset.mem_singleton.mp hab')
        have hFilterEq : (Finset.univ : Finset ↥E_set).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have hEr1 : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card2]
            obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hEr1
            have hw_er : w ∈ e.1.erase v.1 := by rw [hwEq]; simp
            have hw_fer : w ∈ f.1.erase v.1 :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1, hef (Finset.mem_of_mem_erase hw_er)⟩
            rw [hEraseEq] at hw_fer
            have he_ins : e.1 = {v.1, w} := by rw [← Finset.insert_erase hve, hwEq]
            rcases Finset.mem_insert.mp hw_fer with rfl | hwb
            · left; exact Subtype.ext he_ins
            · right; rw [Finset.mem_singleton.mp hwb] at he_ins; exact Subtype.ext he_ins
          · rintro (rfl | rfl)
            · exact ⟨by simp [e₁, e₁_raw], he₁_sub⟩
            · exact ⟨by simp [e₂, e₂_raw], he₂_sub⟩
        rw [← Finset.sum_filter, hFilterEq, Finset.sum_pair he₁₂_ne, CharTwo.add_self_eq_zero]
      · refine Finset.sum_eq_zero (fun e _ => ?_)
        have hFalse : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun ⟨hve, hef⟩ => hvf (hef hve)
        simp [hFalse]
    have hLe_ker_d1 : tris.length ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := by
      rw [← hRank_d2]
      exact Submodule.finrank_mono hRange_le_ker
    
    let indV : ↥V_set → (↥V_set → ZMod 2) := fun u w => if w = u then 1 else 0
    let indE : ↥E_set → (↥E_set → ZMod 2) := fun e e' => if e' = e then 1 else 0
    obtain ⟨v₀_raw, hv₀_raw⟩ := hConn1.1
    let v₀ : ↥V_set := ⟨v₀_raw, hv₀_raw⟩
    have hRange_eq_ker : LinearMap.range d1 = LinearMap.ker aug := by
      apply le_antisymm
      · rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker]
        change (∑ v : ↥V_set, ∑ e : ↥E_set, if v.1 ∈ e.1 then z e else 0) = 0
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun e _ => ?_)
        obtain ⟨_, he_card2, f, hf_tris, hef⟩ := Finset.mem_filter.mp e.2
        obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he_card2
        have ha_V : a ∈ V_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_tris, hef (by rw [he_eq]; simp)⟩
        have hb_V : b ∈ V_set :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_tris, hef (by rw [he_eq]; simp)⟩
        let va : ↥V_set := ⟨a, ha_V⟩
        let vb : ↥V_set := ⟨b, hb_V⟩
        have hvab_ne : va ≠ vb := fun h => hab (congrArg Subtype.val h)
        have hFilterV : (Finset.univ : Finset ↥V_set).filter (fun v => v.1 ∈ e.1) = {va, vb} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_eq,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hva | hvb)
            · exact Or.inl (Subtype.ext hva)
            · exact Or.inr (Subtype.ext hvb)
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
        rw [← Finset.sum_filter, hFilterV, Finset.sum_pair hvab_ne, CharTwo.add_self_eq_zero]
      · intro g hg
        rw [LinearMap.mem_ker] at hg
        have hStep1 : ∀ (a b : ↥V_set), (∃ f ∈ tris, a.1 ∈ f ∧ b.1 ∈ f) →
            indV a + indV b ∈ LinearMap.range d1 := by
          rintro a b ⟨f, hf_tris, haf, hbf⟩
          by_cases hab : a = b
          · subst hab
            have hZero : indV a + indV a = 0 := by
              ext w; exact CharTwo.add_self_eq_zero (indV a w)
            rw [hZero]
            exact Submodule.zero_mem _
          · have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
            let e_raw : Finset (Fin N) := {a.1, b.1}
            have he_sub : e_raw ⊆ f := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact haf
              · rw [Finset.mem_singleton.mp hu']; exact hbf
            have he_E : e_raw ∈ E_set :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab_val, f, hf_tris, he_sub⟩
            refine ⟨indE ⟨e_raw, he_E⟩, ?_⟩
            ext w
            change (∑ e : ↥E_set, if w.1 ∈ e.1 then (if e = ⟨e_raw, he_E⟩ then (1 : ZMod 2) else 0) else 0) =
              (if w = a then 1 else 0) + (if w = b then 1 else 0)
            have hLHS : (∑ e : ↥E_set, if w.1 ∈ e.1 then (if e = ⟨e_raw, he_E⟩ then (1 : ZMod 2) else 0) else 0) =
                if w.1 ∈ e_raw then 1 else 0 := by
              have hSwap : ∀ e : ↥E_set,
                  (if w.1 ∈ e.1 then (if e = ⟨e_raw, he_E⟩ then (1 : ZMod 2) else 0) else 0) =
                    if e = ⟨e_raw, he_E⟩ then (if w.1 ∈ e.1 then 1 else 0) else 0 := by
                intro e; by_cases h1 : e = ⟨e_raw, he_E⟩ <;> simp [h1]
              simp_rw [hSwap]
              simp
            rw [hLHS]
            dsimp only [e_raw]
            by_cases hwa : w = a
            · subst hwa; simp [hab]
            · by_cases hwb : w = b
              · subst hwb; simp [Ne.symm hab]
              · have hwa' : w.1 ≠ a.1 := fun h => hwa (Subtype.ext h)
                have hwb' : w.1 ≠ b.1 := fun h => hwb (Subtype.ext h)
                simp [hwa, hwb, hwa', hwb']
        have hPairRange : ∀ u : ↥V_set, indV u + indV v₀ ∈ LinearMap.range d1 := by
          intro u
          have hWalk := hConn1.2 u.1 u.2 v₀.1 v₀.2
          have hInd : ∀ (x : Fin N),
              Relation.ReflTransGen (fun p q => ∃ f ∈ tris, p ∈ f ∧ q ∈ f) x v₀.1 →
              ∀ hx : x ∈ V_set, indV ⟨x, hx⟩ + indV v₀ ∈ LinearMap.range d1 := by
            intro x hRT
            refine Relation.ReflTransGen.head_induction_on hRT ?_ ?_
            · intro hx
              have hEq : (⟨v₀.1, hx⟩ : ↥V_set) = v₀ := Subtype.ext rfl
              rw [hEq]
              have hZero : indV v₀ + indV v₀ = 0 := by
                ext w; exact CharTwo.add_self_eq_zero (indV v₀ w)
              rw [hZero]; exact Submodule.zero_mem _
            · intro p q hpq _ ih hp
              rcases hpq with ⟨f, hf_tris, hpf, hqf⟩
              have hq : q ∈ V_set :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_tris, hqf⟩
              have h1 := hStep1 ⟨p, hp⟩ ⟨q, hq⟩ ⟨f, hf_tris, hpf, hqf⟩
              have h2 := ih hq
              have hSumEq : (indV ⟨p, hp⟩ + indV ⟨q, hq⟩) + (indV ⟨q, hq⟩ + indV v₀) =
                  indV ⟨p, hp⟩ + indV v₀ := by
                ext w
                simp only [Pi.add_apply]
                calc (indV ⟨p, hp⟩ w + indV ⟨q, hq⟩ w) + (indV ⟨q, hq⟩ w + indV v₀ w)
                    = indV ⟨p, hp⟩ w + (indV ⟨q, hq⟩ w + indV ⟨q, hq⟩ w) + indV v₀ w := by ring
                  _ = indV ⟨p, hp⟩ w + indV v₀ w := by
                      rw [CharTwo.add_self_eq_zero, add_zero]
              rw [← hSumEq]
              exact Submodule.add_mem _ h1 h2
          exact hInd u.1 hWalk u.2
        have hg_eq : g = ∑ u : ↥V_set, g u • (indV u + indV v₀) := by
          ext w
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib]
          have h1 : (∑ u : ↥V_set, g u * indV u w) = g w := by
            simp only [indV, mul_ite, mul_one, mul_zero]
            have hEqIf : ∀ u : ↥V_set, (if w = u then g u else 0) = if u = w then g u else 0 := by
              intro u
              by_cases h : u = w
              · subst h; simp
              · have h' : w ≠ u := Ne.symm h; simp [h, h']
            simp_rw [hEqIf]
            simp
          have h2 : (∑ u : ↥V_set, g u * indV v₀ w) = 0 := by
            rw [← Finset.sum_mul]
            change aug g * indV v₀ w = 0
            rw [hg, zero_mul]
          rw [h1, h2, add_zero]
        rw [hg_eq]
        exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ (g u) (hPairRange u))
    have hSurj_aug : Function.Surjective aug := by
      intro r
      refine ⟨r • indV v₀, ?_⟩
      change (∑ v : ↥V_set, r * (if v = v₀ then (1 : ZMod 2) else 0)) = r
      simp [mul_ite]
    have hRange_aug_top : LinearMap.range aug = ⊤ := LinearMap.range_eq_top.mpr hSurj_aug
    have hRank_aug : Module.finrank (ZMod 2) ↥(LinearMap.range aug) = 1 := by
      rw [hRange_aug_top, finrank_top, Module.finrank_self]
    have hRN_aug := LinearMap.finrank_range_add_finrank_ker aug
    rw [hRank_aug, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN_aug
    have hRN_d1 := LinearMap.finrank_range_add_finrank_ker d1
    rw [hRange_eq_ker, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN_d1
    have hCalc : V_set.card + tris.length ≤ 1 + E_set.card :=
      calc V_set.card + tris.length
          = (1 + Module.finrank (ZMod 2) ↥(LinearMap.ker aug)) + tris.length := by rw [← hRN_aug]
        _ ≤ (1 + Module.finrank (ZMod 2) ↥(LinearMap.ker aug)) +
              Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := Nat.add_le_add_left hLe_ker_d1 _
        _ = 1 + (Module.finrank (ZMod 2) ↥(LinearMap.ker aug) +
              Module.finrank (ZMod 2) ↥(LinearMap.ker d1)) := by ring
        _ = 1 + E_set.card := by rw [hRN_d1]
    dsimp only [V_set, E_set] at hCalc
    omega

  
  
  
  have hRTSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) →
      ∀ {u v : α}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
    intro α R hSym u v huv
    refine Relation.ReflTransGen.head_induction_on huv .refl ?_
    intro a c hac _ ih
    exact Relation.ReflTransGen.tail ih (hSym a c hac)

  have hBarrier : ∀ {α : Type} {R R_sub : α → α → Prop} {P_dom P_bar : α → Prop} {z₀ : α},
      (∀ a, P_bar a → Relation.ReflTransGen R_sub a z₀) →
      (∀ a c, P_dom a → ¬ P_bar a → R a c → R_sub a c ∧ P_dom c) →
      ∀ w, Relation.ReflTransGen R w z₀ → P_dom w → Relation.ReflTransGen R_sub w z₀ := by
    intro α R R_sub P_dom P_bar z₀ hBarInit hStep w hw
    refine Relation.ReflTransGen.head_induction_on hw ?_ ?_
    · intro _; exact Relation.ReflTransGen.refl
    · intro a c hac _ ih ha_dom
      by_cases ha_bar : P_bar a
      · exact hBarInit a ha_bar
      · obtain ⟨hac_sub, hc_dom⟩ := hStep a c ha_dom ha_bar hac
        exact Relation.ReflTransGen.head hac_sub (ih hc_dom)

  have hFilterCompLen : ∀ {α : Type} (L : List α) (p₁ p₂ : α → Bool),
      (∀ a ∈ L, p₂ a = !p₁ a) →
      (L.filter p₁).length + (L.filter p₂).length = L.length := by
    intro α L p₁ p₂ hComp
    induction L with
    | nil => rfl
    | cons a tl ih =>
      have ha : p₂ a = !p₁ a := hComp a List.mem_cons_self
      have htl : (tl.filter p₁).length + (tl.filter p₂).length = tl.length :=
        ih (fun b hb => hComp b (List.mem_cons_of_mem a hb))
      simp only [List.filter_cons, ha]
      cases p₁ a <;> simp <;> omega

  
  
  
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ hState M_split x hx
  rcases hState with ⟨hFC1, _, _, _, _, _, _, _, _,
    hSurfClosed, hSurfVerts, hNoFullTet, hFullEdges, hIntStar,
    _hSigmaZero, hSigmaPM, hNoMixed, hTwoSided, _, _, _⟩
  rcases hFC1 with ⟨_, _hTetsNodup, _hTetCard4, _, _, _, hVertLinks⟩

  let L_full : List (Finset (Fin K₁.n)) :=
    (K₁.tets.filter (fun t => decide (x ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {x})
  let L_half : ℤ → List (Finset (Fin K₁.n)) :=
    fun ε => L_full.filter (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = ε))
  let S_tris : List (Finset (Fin K₁.n)) := fc1SurfTris K₁ X₀₁
  let C_x : List (Finset (Fin K₁.n)) :=
    (S_tris.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
  let V_Cx : Finset (Fin K₁.n) :=
    Finset.univ.filter (fun u => ∃ e ∈ C_x, u ∈ e)

  
  
  
  have hx_not_bdry : ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → x ∉ f_b := by
    intro f_b hfb hxfb
    have hlen1 : (K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length = 1 := hfb.2
    cases hfl : K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) with
    | nil => rw [hfl] at hlen1; contradiction
    | cons t _ =>
      have ht_mem : t ∈ K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) := by
        rw [hfl]; exact List.mem_cons_self
      obtain ⟨ht_tets, hfb_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hfb_sub : f_b ⊆ zhTetFinset t := of_decide_eq_true hfb_sub_dec
      have hxt : x ∈ zhTetFinset t := hfb_sub hxfb
      have hne : (zhTetFinset t ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩
      exact (hIntStar t ht_tets hne).2 x hxt f_b hfb hxfb

  obtain ⟨hClosedFull, hConnFull, hChiFull⟩ := (hVertLinks x).1 hx_not_bdry
  rcases hClosedFull with ⟨_hFullNe, hFullNodup, hFullCard3, hFullMult2, hFullLk⟩
  rcases hSurfClosed with ⟨_hSNe, hSNodup, hSCard3, _hSMult2, hSLk⟩

  have hx_Sverts : x ∈ surf2Verts K₁.n S_tris := by
    dsimp only [S_tris]; rwa [hSurfVerts]
  obtain ⟨hConnCx, hRegCx⟩ := hSLk x hx_Sverts

  have hCx_nodup : C_x.Nodup := by
    refine List.Nodup.map_on ?_ (hSNodup.filter _)
    intro f₁ hf₁ f₂ hf₂ hEq
    have hx₁ : x ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hx₂ : x ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    rw [← Finset.insert_erase hx₁, ← Finset.sdiff_singleton_eq_erase, hEq,
      Finset.sdiff_singleton_eq_erase, Finset.insert_erase hx₂]

  have hCx_props : ∀ e ∈ C_x, e.card = 2 ∧ x ∉ e ∧ e ⊆ X₀₁ ∧ e ⊆ V_Cx := by
    intro e he
    rcases List.mem_map.mp he with ⟨f, hf_fil, rfl⟩
    obtain ⟨hf_S, hxf_dec⟩ := List.mem_filter.mp hf_fil
    have hxf : x ∈ f := of_decide_eq_true hxf_dec
    have hf_pow : f ∈ (X₀₁.powersetCard 3).toList := (List.mem_filter.mp hf_S).1
    have hf_subX : f ⊆ X₀₁ := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).1
    refine ⟨?_, by simp, ?_, ?_⟩
    · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxf, hSCard3 f hf_S]
    · exact fun u hu => hf_subX (Finset.sdiff_subset hu)
    · exact fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {x}, he, hu⟩

  have hCx_nonempty : C_x.toFinset.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hConnCx.1
    obtain ⟨_, e₀, he₀, _⟩ := Finset.mem_filter.mp hu₀
    exact ⟨e₀, List.mem_toFinset.mpr he₀⟩

  have hVCx_card_eq : V_Cx.card = C_x.toFinset.card := by
    have hDbl : (∑ y ∈ V_Cx, (C_x.toFinset.filter (fun e => y ∈ e)).card) =
        ∑ e ∈ C_x.toFinset, (V_Cx.filter (fun y => y ∈ e)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hLHS : (∑ y ∈ V_Cx, (C_x.toFinset.filter (fun e => y ∈ e)).card) = V_Cx.card * 2 := by
      have hEach : ∀ y ∈ V_Cx, (C_x.toFinset.filter (fun e => y ∈ e)).card = 2 := by
        intro y hy
        have hEqSet : C_x.toFinset.filter (fun e => y ∈ e) =
            (C_x.filter (fun e => decide (y ∈ e))).toFinset := by
          ext e; simp
        rw [hEqSet, List.toFinset_card_of_nodup (hCx_nodup.filter _)]
        exact hRegCx y hy
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
    have hRHS : (∑ e ∈ C_x.toFinset, (V_Cx.filter (fun y => y ∈ e)).card) =
        C_x.toFinset.card * 2 := by
      have hEach : ∀ e ∈ C_x.toFinset, (V_Cx.filter (fun y => y ∈ e)).card = 2 := by
        intro e he
        obtain ⟨he_card2, _, _, he_subV⟩ := hCx_props e (List.mem_toFinset.mp he)
        have hEqE : V_Cx.filter (fun y => y ∈ e) = e := by
          ext y
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hy => ⟨he_subV hy, hy⟩⟩
        rw [hEqE, he_card2]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
    omega

  
  have hSignDich_tet : ∀ t ∈ K₁.tets, x ∈ zhTetFinset t →
      ((∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1) ∧ ¬ (∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1)) ∨
      ((∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1) ∧ ¬ (∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1)) := by
    intro t ht hxt
    have hne_inter : (zhTetFinset t ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩
    obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoFullTet t ht)
    have hv₀_diff : v₀ ∈ zhTetFinset t \ X₀₁ := Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩
    rcases hSigmaPM t ht hne_inter v₀ hv₀_t hv₀_notX with hv₀_neg | hv₀_pos
    · left
      refine ⟨?_, fun hAll1 => by have := hAll1 v₀ hv₀_diff; omega⟩
      intro v hv
      obtain ⟨hv_t, hv_notX⟩ := Finset.mem_sdiff.mp hv
      rcases hSigmaPM t ht hne_inter v hv_t hv_notX with hv_neg | hv_pos
      · exact hv_neg
      · exfalso
        exact hNoMixed t ht hne_inter ⟨⟨v₀, hv₀_t, hv₀_neg⟩, ⟨v, hv_t, hv_pos⟩⟩
    · right
      refine ⟨?_, fun hAllNeg => by have := hAllNeg v₀ hv₀_diff; omega⟩
      intro v hv
      obtain ⟨hv_t, hv_notX⟩ := Finset.mem_sdiff.mp hv
      rcases hSigmaPM t ht hne_inter v hv_t hv_notX with hv_neg | hv_pos
      · exfalso
        exact hNoMixed t ht hne_inter ⟨⟨v, hv_t, hv_neg⟩, ⟨v₀, hv₀_t, hv₀_pos⟩⟩
      · exact hv_pos

  have hSdiffX_eq : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (zhTetFinset t \ {x}) \ X₀₁ = zhTetFinset t \ X₀₁ := by
    intro t
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hvt, _⟩, hvX⟩; exact ⟨hvt, hvX⟩
    · rintro ⟨hvt, hvX⟩; exact ⟨⟨hvt, fun h => hvX (h ▸ hx)⟩, hvX⟩

  have hPredComp_full : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      ∀ s ∈ L_full,
        decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε) = !decide (∀ v ∈ s \ X₀₁, σ₁ v = ε) := by
    intro ε hε s hs
    rcases List.mem_map.mp hs with ⟨t, ht_fil, rfl⟩
    obtain ⟨ht_tets, hxt_dec⟩ := List.mem_filter.mp ht_fil
    have hxt : x ∈ zhTetFinset t := of_decide_eq_true hxt_dec
    rw [hSdiffX_eq t]
    rcases hSignDich_tet t ht_tets hxt with ⟨hNeg, hNotPos⟩ | ⟨hPos, hNotNeg⟩
    · rcases hε with rfl | rfl
      · rw [show -(-1 : ℤ) = 1 from rfl, decide_eq_false hNotPos, decide_eq_true hNeg]; rfl
      · rw [show -(1 : ℤ) = -1 from rfl, decide_eq_true hNeg, decide_eq_false hNotPos]; rfl
    · rcases hε with rfl | rfl
      · rw [show -(-1 : ℤ) = 1 from rfl, decide_eq_true hPos, decide_eq_false hNotNeg]; rfl
      · rw [show -(1 : ℤ) = -1 from rfl, decide_eq_false hNotNeg, decide_eq_true hPos]; rfl

  have hLenSum_half : (L_half (-1)).length + (L_half 1).length = L_full.length := by
    refine hFilterCompLen L_full
      (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = -1))
      (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = 1)) (fun s hs => ?_)
    have h := hPredComp_full (-1) (Or.inl rfl) s hs
    rw [show -(-1 : ℤ) = 1 from rfl] at h
    exact h

  have hMultSum_half : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) → ∀ e : Finset (Fin K₁.n),
      ((L_half ε).filter (fun s => decide (e ⊆ s))).length +
      ((L_half (-ε)).filter (fun s => decide (e ⊆ s))).length =
      (L_full.filter (fun s => decide (e ⊆ s))).length := by
    intro ε hε e
    dsimp only [L_half]
    rw [← List.filter_comm (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = ε)) (fun s => decide (e ⊆ s)) L_full,
        ← List.filter_comm (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε)) (fun s => decide (e ⊆ s)) L_full]
    exact hFilterCompLen (L_full.filter (fun s => decide (e ⊆ s))) _ _
      (fun s hs => hPredComp_full ε hε s (List.mem_of_mem_filter hs))

  
  have hCx_in_both : ∀ e ∈ C_x.toFinset,
      e ∈ surf2Edges K₁.n (L_half (-1)) ∧
      e ∈ surf2Edges K₁.n (L_half 1) ∧
      ((L_half (-1)).filter (fun s => decide (e ⊆ s))).length = 1 ∧
      ((L_half 1).filter (fun s => decide (e ⊆ s))).length = 1 := by
    intro e he_fin
    have he_Cx : e ∈ C_x := List.mem_toFinset.mp he_fin
    obtain ⟨he_card2, _, _, _⟩ := hCx_props e he_Cx
    rcases List.mem_map.mp he_Cx with ⟨f, hf_fil, rfl⟩
    obtain ⟨hf_S, hxf_dec⟩ := List.mem_filter.mp hf_fil
    have hxf : x ∈ f := of_decide_eq_true hxf_dec
    have hf_subX : f ⊆ X₀₁ :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_S).1)).1
    obtain ⟨⟨t_neg, ht_neg, hf_tneg, hσ_neg⟩, ⟨t_pos, ht_pos, hf_tpos, hσ_pos⟩⟩ :=
      hTwoSided f hf_S
    let s_neg := zhTetFinset t_neg \ {x}
    let s_pos := zhTetFinset t_pos \ {x}
    have hs_neg_full : s_neg ∈ L_full :=
      List.mem_map.mpr ⟨t_neg, List.mem_filter.mpr ⟨ht_neg, decide_eq_true (hf_tneg hxf)⟩, rfl⟩
    have hs_pos_full : s_pos ∈ L_full :=
      List.mem_map.mpr ⟨t_pos, List.mem_filter.mpr ⟨ht_pos, decide_eq_true (hf_tpos hxf)⟩, rfl⟩
    have hs_neg_half : s_neg ∈ L_half (-1) := by
      refine List.mem_filter.mpr ⟨hs_neg_full, decide_eq_true ?_⟩
      intro u hu
      rw [hSdiffX_eq t_neg] at hu
      obtain ⟨hu_t, hu_notX⟩ := Finset.mem_sdiff.mp hu
      exact hσ_neg u (Finset.mem_sdiff.mpr ⟨hu_t, fun huf => hu_notX (hf_subX huf)⟩)
    have hs_pos_half : s_pos ∈ L_half 1 := by
      refine List.mem_filter.mpr ⟨hs_pos_full, decide_eq_true ?_⟩
      intro u hu
      rw [hSdiffX_eq t_pos] at hu
      obtain ⟨hu_t, hu_notX⟩ := Finset.mem_sdiff.mp hu
      exact hσ_pos u (Finset.mem_sdiff.mpr ⟨hu_t, fun huf => hu_notX (hf_subX huf)⟩)
    have he_sneg : f \ {x} ⊆ s_neg := Finset.sdiff_subset_sdiff hf_tneg Finset.Subset.rfl
    have he_spos : f \ {x} ⊆ s_pos := Finset.sdiff_subset_sdiff hf_tpos Finset.Subset.rfl
    have he_Eneg : f \ {x} ∈ surf2Edges K₁.n (L_half (-1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s_neg, hs_neg_half, he_sneg⟩
    have he_Epos : f \ {x} ∈ surf2Edges K₁.n (L_half 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s_pos, hs_pos_half, he_spos⟩
    have he_Efull : f \ {x} ∈ surf2Edges K₁.n L_full :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s_neg, hs_neg_full, he_sneg⟩
    have hPos_neg : 0 < ((L_half (-1)).filter (fun s => decide (f \ {x} ⊆ s))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hs_neg_half, decide_eq_true he_sneg⟩)
    have hPos_pos : 0 < ((L_half 1).filter (fun s => decide (f \ {x} ⊆ s))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hs_pos_half, decide_eq_true he_spos⟩)
    have hSum2 : ((L_half (-1)).filter (fun s => decide (f \ {x} ⊆ s))).length +
        ((L_half 1).filter (fun s => decide (f \ {x} ⊆ s))).length = 2 := by
      have h1 := hMultSum_half (-1) (Or.inl rfl) (f \ {x})
      rw [show -(-1 : ℤ) = 1 from rfl] at h1
      rw [h1]
      exact hFullMult2 (f \ {x}) he_Efull
    exact ⟨he_Eneg, he_Epos, by omega, by omega⟩

  
  have hNonCx_mult2 : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      ∀ e ∈ surf2Edges K₁.n (L_half ε), e ∉ C_x.toFinset →
      ((L_half ε).filter (fun s => decide (e ⊆ s))).length = 2 ∧
      ((L_half (-ε)).filter (fun s => decide (e ⊆ s))).length = 0 := by
    intro ε hε e he_E he_notCx
    obtain ⟨_, he_card2, s₀, hs₀_half, he_s₀⟩ := Finset.mem_filter.mp he_E
    obtain ⟨hs₀_full, hs₀_sign_dec⟩ := List.mem_filter.mp hs₀_half
    have hs₀_sign : ∀ v ∈ s₀ \ X₀₁, σ₁ v = ε := of_decide_eq_true hs₀_sign_dec
    rcases List.mem_map.mp hs₀_full with ⟨t₀', ht₀'_fil, hs₀_eq⟩
    obtain ⟨ht₀'_tets, hxt₀'_dec⟩ := List.mem_filter.mp ht₀'_fil
    have hxt₀' : x ∈ zhTetFinset t₀' := of_decide_eq_true hxt₀'_dec
    have hx_not_e : x ∉ e := by
      intro hxe
      have hxs₀ : x ∈ s₀ := he_s₀ hxe
      rw [← hs₀_eq] at hxs₀
      simp at hxs₀
    have he_not_subX : ¬ (e ⊆ X₀₁) := by
      intro heX
      let f : Finset (Fin K₁.n) := insert x e
      have hf_card3 : f.card = 3 := by
        dsimp only [f]; rw [Finset.card_insert_of_notMem hx_not_e, he_card2]
      have hf_subX : f ⊆ X₀₁ := Finset.insert_subset_iff.mpr ⟨hx, heX⟩
      have hf_sub_t : f ⊆ zhTetFinset t₀' := by
        refine Finset.insert_subset_iff.mpr ⟨hxt₀', ?_⟩
        intro u hu
        have hus₀ : u ∈ s₀ := he_s₀ hu
        rw [← hs₀_eq] at hus₀
        exact Finset.sdiff_subset hus₀
      have hf_pow : f ∈ (X₀₁.powersetCard 3).toList :=
        Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf_subX, hf_card3⟩)
      have hf_S : f ∈ S_tris :=
        List.mem_filter.mpr ⟨hf_pow, decide_eq_true ⟨t₀', ht₀'_tets, hf_sub_t⟩⟩
      have hxf : x ∈ f := Finset.mem_insert_self x e
      have hf_sdiff : f \ {x} = e := by
        dsimp only [f]
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hx_not_e]
      have he_Cx : e ∈ C_x := by
        rw [← hf_sdiff]
        exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_S, decide_eq_true hxf⟩, rfl⟩
      exact he_notCx (List.mem_toFinset.mpr he_Cx)
    obtain ⟨w, hwe, hw_notX⟩ := Finset.not_subset.mp he_not_subX
    have hσw : σ₁ w = ε := hs₀_sign w (Finset.mem_sdiff.mpr ⟨he_s₀ hwe, hw_notX⟩)
    have hOpp0 : ((L_half (-ε)).filter (fun s => decide (e ⊆ s))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs_opp
      simp only [decide_eq_true_eq]
      intro hes
      have hs_opp_sign : ∀ v ∈ s \ X₀₁, σ₁ v = -ε :=
        of_decide_eq_true (List.mem_filter.mp hs_opp).2
      have hσw_opp : σ₁ w = -ε := hs_opp_sign w (Finset.mem_sdiff.mpr ⟨hes hwe, hw_notX⟩)
      rcases hε with rfl | rfl <;> omega
    have he_Efull : e ∈ surf2Edges K₁.n L_full :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, s₀, hs₀_full, he_s₀⟩
    have hSum := hMultSum_half ε hε e
    rw [hOpp0, hFullMult2 e he_Efull] at hSum
    exact ⟨by omega, hOpp0⟩

  have hBdryEq : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      surf2BdryEdges K₁.n (L_half ε) = C_x.toFinset := by
    intro ε hε
    ext e
    simp only [surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨he_E, hlen1⟩
      by_contra hNotCx
      have h2 := (hNonCx_mult2 ε hε e he_E hNotCx).1
      omega
    · intro he_Cx
      rcases hε with rfl | rfl
      · exact ⟨(hCx_in_both e he_Cx).1, (hCx_in_both e he_Cx).2.2.1⟩
      · exact ⟨(hCx_in_both e he_Cx).2.1, (hCx_in_both e he_Cx).2.2.2⟩

  
  have hVertFull_inter_X : ∀ y ∈ surf2Verts K₁.n L_full, y ∈ X₀₁ ↔ y ∈ V_Cx := by
    intro y hy_full
    constructor
    · intro hyX
      obtain ⟨_, s, hs_full, hys⟩ := Finset.mem_filter.mp hy_full
      rcases List.mem_map.mp hs_full with ⟨t, ht_fil, rfl⟩
      obtain ⟨ht_tets, hxt_dec⟩ := List.mem_filter.mp ht_fil
      have hxt : x ∈ zhTetFinset t := of_decide_eq_true hxt_dec
      obtain ⟨hyt, hy_not_x⟩ := Finset.mem_sdiff.mp hys
      have hy_ne_x : y ≠ x := fun h => hy_not_x (Finset.mem_singleton.mpr h)
      let e_xy : Finset (Fin K₁.n) := {x, y}
      have he_card2 : e_xy.card = 2 := Finset.card_pair hy_ne_x.symm
      have he_subX : e_xy ⊆ X₀₁ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hx
        · rw [Finset.mem_singleton.mp hu']; exact hyX
      have he_sub_t : e_xy ⊆ zhTetFinset t := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hxt
        · rw [Finset.mem_singleton.mp hu']; exact hyt
      have he_surf : e_xy ∈ surf2Edges K₁.n S_tris :=
        hFullEdges e_xy he_card2 he_subX ⟨t, ht_tets, he_sub_t⟩
      obtain ⟨_, _, f, hf_S, hef⟩ := Finset.mem_filter.mp he_surf
      have hxf : x ∈ f := hef (by simp [e_xy])
      have hyf : y ∈ f := hef (by simp [e_xy])
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {x}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_S, decide_eq_true hxf⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hyf, fun h => hy_ne_x (Finset.mem_singleton.mp h)⟩
    · intro hy_VCx
      obtain ⟨_, e, he_Cx, hye⟩ := Finset.mem_filter.mp hy_VCx
      exact (hCx_props e he_Cx).2.2.1 hye

  
  have hEdges_union : surf2Edges K₁.n (L_half (-1)) ∪ surf2Edges K₁.n (L_half 1) =
      surf2Edges K₁.n L_full := by
    ext e
    simp only [Finset.mem_union, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hc, s, hs, hes⟩ | ⟨hc, s, hs, hes⟩)
      · exact ⟨hc, s, List.mem_of_mem_filter hs, hes⟩
      · exact ⟨hc, s, List.mem_of_mem_filter hs, hes⟩
    · rintro ⟨hc, s, hs_full, hes⟩
      by_cases hp : decide (∀ v ∈ s \ X₀₁, σ₁ v = -1) = true
      · exact Or.inl ⟨hc, s, List.mem_filter.mpr ⟨hs_full, hp⟩, hes⟩
      · have hp1 : decide (∀ v ∈ s \ X₀₁, σ₁ v = 1) = true := by
          have hcomp := hPredComp_full (-1) (Or.inl rfl) s hs_full
          rw [show -(-1 : ℤ) = 1 from rfl] at hcomp
          rw [hcomp]
          cases hdec : decide (∀ v ∈ s \ X₀₁, σ₁ v = -1)
          · rfl
          · exact absurd hdec hp
        exact Or.inr ⟨hc, s, List.mem_filter.mpr ⟨hs_full, hp1⟩, hes⟩

  have hEdges_inter : surf2Edges K₁.n (L_half (-1)) ∩ surf2Edges K₁.n (L_half 1) =
      C_x.toFinset := by
    ext e
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨he_neg, he_pos⟩
      by_contra hNotCx
      have h0 := (hNonCx_mult2 (-1) (Or.inl rfl) e he_neg hNotCx).2
      rw [show -(-1 : ℤ) = 1 from rfl] at h0
      obtain ⟨_, _, s, hs_pos, hes⟩ := Finset.mem_filter.mp he_pos
      have hPosLen : 0 < ((L_half 1).filter (fun s => decide (e ⊆ s))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hs_pos, decide_eq_true hes⟩)
      omega
    · intro he_Cx
      exact ⟨(hCx_in_both e he_Cx).1, (hCx_in_both e he_Cx).2.1⟩

  have hVerts_union : surf2Verts K₁.n (L_half (-1)) ∪ surf2Verts K₁.n (L_half 1) =
      surf2Verts K₁.n L_full := by
    ext y
    simp only [Finset.mem_union, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨s, hs, hys⟩ | ⟨s, hs, hys⟩)
      · exact ⟨s, List.mem_of_mem_filter hs, hys⟩
      · exact ⟨s, List.mem_of_mem_filter hs, hys⟩
    · rintro ⟨s, hs_full, hys⟩
      by_cases hp : decide (∀ v ∈ s \ X₀₁, σ₁ v = -1) = true
      · exact Or.inl ⟨s, List.mem_filter.mpr ⟨hs_full, hp⟩, hys⟩
      · have hp1 : decide (∀ v ∈ s \ X₀₁, σ₁ v = 1) = true := by
          have hcomp := hPredComp_full (-1) (Or.inl rfl) s hs_full
          rw [show -(-1 : ℤ) = 1 from rfl] at hcomp
          rw [hcomp]
          cases hdec : decide (∀ v ∈ s \ X₀₁, σ₁ v = -1)
          · rfl
          · exact absurd hdec hp
        exact Or.inr ⟨s, List.mem_filter.mpr ⟨hs_full, hp1⟩, hys⟩

  have hVCx_sub_verts : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      V_Cx ⊆ surf2Verts K₁.n (L_half ε) := by
    intro ε hε y hy
    obtain ⟨_, e, he_Cx, hye⟩ := Finset.mem_filter.mp hy
    have he_fin : e ∈ C_x.toFinset := List.mem_toFinset.mpr he_Cx
    have he_E : e ∈ surf2Edges K₁.n (L_half ε) := by
      rcases hε with rfl | rfl
      · exact (hCx_in_both e he_fin).1
      · exact (hCx_in_both e he_fin).2.1
    obtain ⟨_, _, s, hs, hes⟩ := Finset.mem_filter.mp he_E
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hes hye⟩

  have hVerts_inter : surf2Verts K₁.n (L_half (-1)) ∩ surf2Verts K₁.n (L_half 1) = V_Cx := by
    ext y
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hy_neg, hy_pos⟩
      have hy_full : y ∈ surf2Verts K₁.n L_full := by
        rw [← hVerts_union]; exact Finset.mem_union_left _ hy_neg
      by_cases hyX : y ∈ X₀₁
      · exact (hVertFull_inter_X y hy_full).mp hyX
      · exfalso
        obtain ⟨_, s_neg, hs_neg, hys_neg⟩ := Finset.mem_filter.mp hy_neg
        obtain ⟨_, s_pos, hs_pos, hys_pos⟩ := Finset.mem_filter.mp hy_pos
        have h1 : σ₁ y = -1 :=
          (of_decide_eq_true (List.mem_filter.mp hs_neg).2) y (Finset.mem_sdiff.mpr ⟨hys_neg, hyX⟩)
        have h2 : σ₁ y = 1 :=
          (of_decide_eq_true (List.mem_filter.mp hs_pos).2) y (Finset.mem_sdiff.mpr ⟨hys_pos, hyX⟩)
        omega
    · intro hy_VCx
      exact ⟨hVCx_sub_verts (-1) (Or.inl rfl) hy_VCx, hVCx_sub_verts 1 (Or.inr rfl) hy_VCx⟩

  have hChiSum :
      (((surf2Verts K₁.n (L_half (-1))).card : ℤ) -
        ((surf2Edges K₁.n (L_half (-1))).card : ℤ) + ((L_half (-1)).length : ℤ)) +
      (((surf2Verts K₁.n (L_half 1)).card : ℤ) -
        ((surf2Edges K₁.n (L_half 1)).card : ℤ) + ((L_half 1).length : ℤ)) = 2 := by
    change ((surf2Verts K₁.n L_full).card : ℤ) -
        ((surf2Edges K₁.n L_full).card : ℤ) + (L_full.length : ℤ) = 2 at hChiFull
    have hV_ie := Finset.card_union_add_card_inter
      (surf2Verts K₁.n (L_half (-1))) (surf2Verts K₁.n (L_half 1))
    rw [hVerts_union, hVerts_inter] at hV_ie
    have hE_ie := Finset.card_union_add_card_inter
      (surf2Edges K₁.n (L_half (-1))) (surf2Edges K₁.n (L_half 1))
    rw [hEdges_union, hEdges_inter] at hE_ie
    omega

  
  
  
  have hHalfProps : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      let L_ε := L_half ε
      L_ε ≠ [] ∧
      L_ε.Nodup ∧
      (∀ s ∈ L_ε, s.card = 3) ∧
      (∀ e ∈ surf2Edges K₁.n L_ε,
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 1 ∨
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 2) ∧
      (∀ y ∈ surf2Verts K₁.n L_ε,
        let lkEdges := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      IsSimpleGraphConn (surf2Verts K₁.n L_ε) L_ε ∧
      (surf2BdryEdges K₁.n L_ε).Nonempty ∧
      (∀ u : Fin K₁.n, (∃ e ∈ surf2BdryEdges K₁.n L_ε, u ∈ e) →
        ∀ v : Fin K₁.n, (∃ e ∈ surf2BdryEdges K₁.n L_ε, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges K₁.n L_ε, a ∈ e ∧ b ∈ e) u v) ∧
      ((surf2Verts K₁.n L_ε).card : ℤ) - ((surf2Edges K₁.n L_ε).card : ℤ) + (L_ε.length : ℤ) ≤ 1 := by
    intro ε hε
    let L_ε := L_half ε
    have hBdry_ε : surf2BdryEdges K₁.n L_ε = C_x.toFinset := hBdryEq ε hε
    have hBdryNe_ε : (surf2BdryEdges K₁.n L_ε).Nonempty := by
      rw [hBdry_ε]; exact hCx_nonempty
    have hNe_ε : L_ε ≠ [] := by
      intro hNil
      obtain ⟨e₀, he₀⟩ := hBdryNe_ε
      obtain ⟨_, _, s₀, hs₀, _⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter e₀ he₀)
      rw [hNil] at hs₀
      exact List.not_mem_nil hs₀
    have hNodup_ε : L_ε.Nodup := hFullNodup.filter _
    have hCard3_ε : ∀ s ∈ L_ε, s.card = 3 :=
      fun s hs => hFullCard3 s (List.mem_of_mem_filter hs)
    have hMult_ε : ∀ e ∈ surf2Edges K₁.n L_ε,
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 1 ∨
        (L_ε.filter (fun s => decide (e ⊆ s))).length = 2 := by
      intro e he_E
      by_cases heCx : e ∈ C_x.toFinset
      · left
        rcases hε with rfl | rfl
        · exact (hCx_in_both e heCx).2.2.1
        · exact (hCx_in_both e heCx).2.2.2
      · right
        exact (hNonCx_mult2 ε hε e he_E heCx).1
    have hBdryConn_ε : ∀ u : Fin K₁.n, (∃ e ∈ surf2BdryEdges K₁.n L_ε, u ∈ e) →
        ∀ v : Fin K₁.n, (∃ e ∈ surf2BdryEdges K₁.n L_ε, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges K₁.n L_ε, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      simp only [hBdry_ε, List.mem_toFinset] at hu hv ⊢
      exact hConnCx.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    
    have hOffX_all_in_Lε : ∀ a ∈ surf2Verts K₁.n L_ε, a ∉ X₀₁ →
        ∀ s ∈ L_full, a ∈ s → s ∈ L_ε := by
      intro a ha_V ha_notX s hs_full has
      obtain ⟨_, s₀, hs₀, has₀⟩ := Finset.mem_filter.mp ha_V
      have hσa : σ₁ a = ε :=
        (of_decide_eq_true (List.mem_filter.mp hs₀).2) a (Finset.mem_sdiff.mpr ⟨has₀, ha_notX⟩)
      refine List.mem_filter.mpr ⟨hs_full, ?_⟩
      by_contra hNotDec
      have hDecFalse : decide (∀ v ∈ s \ X₀₁, σ₁ v = ε) = false :=
        Bool.eq_false_iff.mpr hNotDec
      have hOppTrue : decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε) = true := by
        rw [hPredComp_full ε hε s hs_full, hDecFalse]; rfl
      have hσa_opp : σ₁ a = -ε :=
        (of_decide_eq_true hOppTrue) a (Finset.mem_sdiff.mpr ⟨has, ha_notX⟩)
      rcases hε with rfl | rfl <;> omega
    
    have hVertLk_ε : ∀ y ∈ surf2Verts K₁.n L_ε,
        let lkEdges := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro y hy_Vε
      let lkEdges := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let G_full := (L_full.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
      let V_G := Finset.univ.filter (fun u => ∃ s ∈ G_full, u ∈ s)
      have hy_Vfull : y ∈ surf2Verts K₁.n L_full := by
        obtain ⟨_, f, hf, hyf⟩ := Finset.mem_filter.mp hy_Vε
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, List.mem_of_mem_filter hf, hyf⟩
      obtain ⟨hConnG, hRegG⟩ := hFullLk y hy_Vfull
      have hBdryIff_VCx : (∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) ↔ y ∈ V_Cx := by
        simp only [hBdry_ε, List.mem_toFinset, V_Cx, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy_bdry : ∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e
      · 
        have hy_VCx : y ∈ V_Cx := hBdryIff_VCx.mp hy_bdry
        have hyX : y ∈ X₀₁ := (hVertFull_inter_X y hy_Vfull).mpr hy_VCx
        have hSdiffY_eq : ∀ f : Finset (Fin K₁.n), (f \ {y}) \ X₀₁ = f \ X₀₁ := by
          intro f; ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (h ▸ hyX)⟩, h2⟩⟩
        have hLk_as_filter : lkEdges =
            G_full.filter (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = ε)) := by
          dsimp only [lkEdges, G_full, L_ε, L_half]
          rw [← List.filter_comm (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = ε)) (fun f => decide (y ∈ f)) L_full]
          conv_rhs => rw [List.filter_map]
          congr 1
          refine List.filter_congr (fun f _ => ?_)
          simp only [Function.comp_apply, hSdiffY_eq f]
        let G_opp := G_full.filter (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε))
        have hPredComp_G : ∀ s ∈ G_full,
            decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε) = !decide (∀ v ∈ s \ X₀₁, σ₁ v = ε) := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_fil, rfl⟩
          rw [hSdiffY_eq f]
          exact hPredComp_full ε hε f (List.mem_of_mem_filter hf_fil)
        have hDegSum_G : ∀ u : Fin K₁.n,
            (lkEdges.filter (fun s => decide (u ∈ s))).length +
            (G_opp.filter (fun s => decide (u ∈ s))).length =
            (G_full.filter (fun s => decide (u ∈ s))).length := by
          intro u
          rw [hLk_as_filter]
          dsimp only [G_opp]
          rw [← List.filter_comm (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = ε)) (fun s => decide (u ∈ s)) G_full,
              ← List.filter_comm (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε)) (fun s => decide (u ∈ s)) G_full]
          exact hFilterCompLen (G_full.filter (fun s => decide (u ∈ s))) _ _
            (fun s hs => hPredComp_G s (List.mem_of_mem_filter hs))
        
        have hCx_y_len2 : (C_x.filter (fun e => decide (y ∈ e))).length = 2 := hRegCx y hy_VCx
        have hCx_y_nd : (C_x.filter (fun e => decide (y ∈ e))).Nodup := hCx_nodup.filter _
        have hPairCx : ∃ e₁ e₂ : Finset (Fin K₁.n),
            e₁ ≠ e₂ ∧ C_x.filter (fun e => decide (y ∈ e)) = [e₁, e₂] := by
          match hL : C_x.filter (fun e => decide (y ∈ e)) with
          | [] => rw [hL] at hCx_y_len2; simp at hCx_y_len2
          | [_] => rw [hL] at hCx_y_len2; simp at hCx_y_len2
          | [e₁, e₂] =>
            rw [hL, List.nodup_cons, List.mem_singleton] at hCx_y_nd
            exact ⟨e₁, e₂, hCx_y_nd.1, rfl⟩
          | _ :: _ :: _ :: _ => rw [hL] at hCx_y_len2; simp at hCx_y_len2
        obtain ⟨e₁, e₂, he₁₂_ne, hCx_y_eq⟩ := hPairCx
        have he₁_mem : e₁ ∈ C_x.filter (fun e => decide (y ∈ e)) := by rw [hCx_y_eq]; simp
        have he₂_mem : e₂ ∈ C_x.filter (fun e => decide (y ∈ e)) := by rw [hCx_y_eq]; simp
        have he₁_Cx : e₁ ∈ C_x := List.mem_of_mem_filter he₁_mem
        have he₂_Cx : e₂ ∈ C_x := List.mem_of_mem_filter he₂_mem
        have hye₁ : y ∈ e₁ := of_decide_eq_true (List.mem_filter.mp he₁_mem).2
        have hye₂ : y ∈ e₂ := of_decide_eq_true (List.mem_filter.mp he₂_mem).2
        have hEr1 : (e₁.erase y).card = 1 := by
          rw [Finset.card_erase_of_mem hye₁, (hCx_props e₁ he₁_Cx).1]
        have hEr2 : (e₂.erase y).card = 1 := by
          rw [Finset.card_erase_of_mem hye₂, (hCx_props e₂ he₂_Cx).1]
        obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hEr1
        obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hEr2
        have hz₁_ne_y : z₁ ≠ y :=
          (Finset.mem_erase.mp (by rw [hz₁_eq]; exact Finset.mem_singleton_self z₁)).1
        have hz₂_ne_y : z₂ ≠ y :=
          (Finset.mem_erase.mp (by rw [hz₂_eq]; exact Finset.mem_singleton_self z₂)).1
        have he₁_pair : e₁ = {y, z₁} := by rw [← Finset.insert_erase hye₁, hz₁_eq]
        have he₂_pair : e₂ = {y, z₂} := by rw [← Finset.insert_erase hye₂, hz₂_eq]
        have hz₁₂_ne : z₁ ≠ z₂ := by
          intro hEq
          exact he₁₂_ne (by rw [he₁_pair, he₂_pair, hEq])
        
        have hVG_inter_X : ∀ u ∈ V_G, u ∈ X₀₁ → u = z₁ ∨ u = z₂ := by
          intro u hu_VG huX
          obtain ⟨_, s, hs_G, hus⟩ := Finset.mem_filter.mp hu_VG
          rcases List.mem_map.mp hs_G with ⟨f, hf_fil, rfl⟩
          obtain ⟨hf_full, hyf_dec⟩ := List.mem_filter.mp hf_fil
          have hyf : y ∈ f := of_decide_eq_true hyf_dec
          obtain ⟨huf, hu_not_y⟩ := Finset.mem_sdiff.mp hus
          have hu_ne_y : u ≠ y := fun h => hu_not_y (Finset.mem_singleton.mpr h)
          rcases List.mem_map.mp hf_full with ⟨t, ht_fil, hf_eq⟩
          obtain ⟨ht_tets, hxt_dec⟩ := List.mem_filter.mp ht_fil
          have hxt : x ∈ zhTetFinset t := of_decide_eq_true hxt_dec
          have hy_t : y ∈ zhTetFinset t \ {x} := hf_eq ▸ hyf
          have hu_t : u ∈ zhTetFinset t \ {x} := hf_eq ▸ huf
          have hy_ne_x : y ≠ x := fun h => (Finset.mem_sdiff.mp hy_t).2 (Finset.mem_singleton.mpr h)
          have hu_ne_x : u ≠ x := fun h => (Finset.mem_sdiff.mp hu_t).2 (Finset.mem_singleton.mpr h)
          let f₀ : Finset (Fin K₁.n) := {x, y, u}
          have hf₀_card3 : f₀.card = 3 := by
            dsimp only [f₀]
            have hx_not : x ∉ ({y, u} : Finset (Fin K₁.n)) := by
              simp [hy_ne_x.symm, hu_ne_x.symm]
            rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair hu_ne_y.symm]
          have hf₀_subX : f₀ ⊆ X₀₁ := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hx
            · rcases Finset.mem_insert.mp hw' with rfl | hw''
              · exact hyX
              · rw [Finset.mem_singleton.mp hw'']; exact huX
          have hf₀_sub_t : f₀ ⊆ zhTetFinset t := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hxt
            · rcases Finset.mem_insert.mp hw' with rfl | hw''
              · exact Finset.sdiff_subset hy_t
              · rw [Finset.mem_singleton.mp hw'']; exact Finset.sdiff_subset hu_t
          have hf₀_S : f₀ ∈ S_tris :=
            List.mem_filter.mpr
              ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf₀_subX, hf₀_card3⟩),
               decide_eq_true ⟨t, ht_tets, hf₀_sub_t⟩⟩
          have hf₀_sdiff : f₀ \ {x} = {y, u} := by
            dsimp only [f₀]
            have hx_not : x ∉ ({y, u} : Finset (Fin K₁.n)) := by
              simp [hy_ne_x.symm, hu_ne_x.symm]
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hx_not]
          have hyu_Cx : ({y, u} : Finset (Fin K₁.n)) ∈ C_x := by
            rw [← hf₀_sdiff]
            exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_S, decide_eq_true (by simp [f₀])⟩, rfl⟩
          have hyu_fil : ({y, u} : Finset (Fin K₁.n)) ∈ C_x.filter (fun e => decide (y ∈ e)) :=
            List.mem_filter.mpr ⟨hyu_Cx, decide_eq_true (by simp)⟩
          rw [hCx_y_eq] at hyu_fil
          rcases List.mem_cons.mp hyu_fil with hEq1 | hEq2'
          · left
            have hu_in : u ∈ ({y, z₁} : Finset (Fin K₁.n)) := by
              rw [← he₁_pair, ← hEq1]; simp
            rcases Finset.mem_insert.mp hu_in with rfl | huz₁
            · exact absurd rfl hu_ne_y
            · exact Finset.mem_singleton.mp huz₁
          · right
            have hEq2 : ({y, u} : Finset (Fin K₁.n)) = e₂ := List.mem_singleton.mp hEq2'
            have hu_in : u ∈ ({y, z₂} : Finset (Fin K₁.n)) := by
              rw [← he₂_pair, ← hEq2]; simp
            rcases Finset.mem_insert.mp hu_in with rfl | huz₂
            · exact absurd rfl hu_ne_y
            · exact Finset.mem_singleton.mp huz₂
        
        have hz_deg1 : ∀ z : Fin K₁.n, z ≠ y → ({y, z} : Finset (Fin K₁.n)) ∈ C_x →
            z ∈ lkVerts ∧ (lkEdges.filter (fun s => decide (z ∈ s))).length = 1 := by
          intro z hz_ne_y hyz_Cx
          have hyz_fin : ({y, z} : Finset (Fin K₁.n)) ∈ C_x.toFinset :=
            List.mem_toFinset.mpr hyz_Cx
          have hyz_Eε : ({y, z} : Finset (Fin K₁.n)) ∈ surf2Edges K₁.n L_ε := by
            rcases hε with rfl | rfl
            · exact (hCx_in_both {y, z} hyz_fin).1
            · exact (hCx_in_both {y, z} hyz_fin).2.1
          have hyz_Eopp : ({y, z} : Finset (Fin K₁.n)) ∈ surf2Edges K₁.n (L_half (-ε)) := by
            rcases hε with rfl | rfl
            · simpa using (hCx_in_both {y, z} hyz_fin).2.1
            · simpa using (hCx_in_both {y, z} hyz_fin).1
          obtain ⟨_, _, f_ε, hf_ε, hyz_fε⟩ := Finset.mem_filter.mp hyz_Eε
          obtain ⟨_, _, f_op, hf_op, hyz_fop⟩ := Finset.mem_filter.mp hyz_Eopp
          have hy_fε : y ∈ f_ε := hyz_fε (by simp)
          have hz_sε : z ∈ f_ε \ {y} :=
            Finset.mem_sdiff.mpr ⟨hyz_fε (by simp), fun h => hz_ne_y (Finset.mem_singleton.mp h)⟩
          have hsε_lk : f_ε \ {y} ∈ lkEdges :=
            List.mem_map.mpr ⟨f_ε, List.mem_filter.mpr ⟨hf_ε, decide_eq_true hy_fε⟩, rfl⟩
          have hz_lkV : z ∈ lkVerts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_ε \ {y}, hsε_lk, hz_sε⟩
          have hz_VG : z ∈ V_G := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_ε \ {y}, ?_, hz_sε⟩
            rw [hLk_as_filter] at hsε_lk
            exact List.mem_of_mem_filter hsε_lk
          have hy_fop : y ∈ f_op := hyz_fop (by simp)
          have hz_sop : z ∈ f_op \ {y} :=
            Finset.mem_sdiff.mpr ⟨hyz_fop (by simp), fun h => hz_ne_y (Finset.mem_singleton.mp h)⟩
          have hsop_G : f_op \ {y} ∈ G_opp := by
            obtain ⟨hf_op_full, hf_op_dec⟩ := List.mem_filter.mp hf_op
            refine List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨f_op, List.mem_filter.mpr ⟨hf_op_full, decide_eq_true hy_fop⟩, rfl⟩, ?_⟩
            rwa [hSdiffY_eq f_op]
          have hPos1 : 0 < (lkEdges.filter (fun s => decide (z ∈ s))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hsε_lk, decide_eq_true hz_sε⟩)
          have hPos2 : 0 < (G_opp.filter (fun s => decide (z ∈ s))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hsop_G, decide_eq_true hz_sop⟩)
          have hSum2 := hDegSum_G z
          rw [hRegG z hz_VG] at hSum2
          exact ⟨hz_lkV, by omega⟩
        obtain ⟨hz₁_lkV, hz₁_deg1⟩ := hz_deg1 z₁ hz₁_ne_y (he₁_pair ▸ he₁_Cx)
        obtain ⟨hz₂_lkV, hz₂_deg1⟩ := hz_deg1 z₂ hz₂_ne_y (he₂_pair ▸ he₂_Cx)
        
        have hu_other_deg2 : ∀ u ∈ lkVerts, u ≠ z₁ → u ≠ z₂ →
            u ∉ X₀₁ ∧ (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
          intro u hu_lkV hu_nz1 hu_nz2
          obtain ⟨_, s₀, hs₀_lk, hus₀⟩ := Finset.mem_filter.mp hu_lkV
          rw [hLk_as_filter] at hs₀_lk
          obtain ⟨hs₀_G, hs₀_dec⟩ := List.mem_filter.mp hs₀_lk
          have hu_VG : u ∈ V_G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀_G, hus₀⟩
          have hu_notX : u ∉ X₀₁ := by
            intro huX
            rcases hVG_inter_X u hu_VG huX with rfl | rfl
            · exact hu_nz1 rfl
            · exact hu_nz2 rfl
          have hσu : σ₁ u = ε :=
            (of_decide_eq_true hs₀_dec) u (Finset.mem_sdiff.mpr ⟨hus₀, hu_notX⟩)
          have hOpp0 : (G_opp.filter (fun s => decide (u ∈ s))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro s hs_opp
            simp only [decide_eq_true_eq]
            intro hus
            have hσu_opp : σ₁ u = -ε :=
              (of_decide_eq_true (List.mem_filter.mp hs_opp).2) u (Finset.mem_sdiff.mpr ⟨hus, hu_notX⟩)
            rcases hε with rfl | rfl <;> omega
          have hSum2 := hDegSum_G u
          rw [hOpp0, hRegG u hu_VG] at hSum2
          exact ⟨hu_notX, by omega⟩
        have hDeg1_filter_eq :
            lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {z₁, z₂} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu_lkV, hdeg1⟩
            by_contra hNotPair
            obtain ⟨hnz1, hnz2⟩ := not_or.mp hNotPair
            have hdeg2 := (hu_other_deg2 u hu_lkV hnz1 hnz2).2
            omega
          · rintro (rfl | rfl)
            · exact ⟨hz₁_lkV, hz₁_deg1⟩
            · exact ⟨hz₂_lkV, hz₂_deg1⟩
        have hDeg_1_or_2 : ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
          intro u hu_lkV
          by_cases hu1 : u = z₁
          · subst hu1; exact Or.inl hz₁_deg1
          · by_cases hu2 : u = z₂
            · subst hu2; exact Or.inl hz₂_deg1
            · exact Or.inr (hu_other_deg2 u hu_lkV hu1 hu2).2
        
        have hLk_nodup : lkEdges.Nodup := by
          refine List.Nodup.map_on ?_ (hNodup_ε.filter _)
          intro f₁ hf₁ f₂ hf₂ hEq
          have hy₁ : y ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
          have hy₂ : y ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
          rw [← Finset.insert_erase hy₁, ← Finset.sdiff_singleton_eq_erase, hEq,
            Finset.sdiff_singleton_eq_erase, Finset.insert_erase hy₂]
        have hLk_card2 : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_fil, rfl⟩
          obtain ⟨hf_ε, hyf_dec⟩ := List.mem_filter.mp hf_fil
          have hyf : y ∈ f := of_decide_eq_true hyf_dec
          refine ⟨?_, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {y}, hs, hu⟩⟩
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hyf, hCard3_ε f hf_ε]
        let R_lk : Fin K₁.n → Fin K₁.n → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
        have hRlk_symm : ∀ a b, R_lk a b → R_lk b a := fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
        let U_ε : Finset (Fin K₁.n) :=
          @Finset.filter _ (fun u => Relation.ReflTransGen R_lk z₁ u) (Classical.decPred _) lkVerts
        have hz₁_U : z₁ ∈ U_ε := by
          refine @Finset.mem_filter _ _ (Classical.decPred _) lkVerts z₁ |>.mpr ⟨hz₁_lkV, .refl⟩
        have hEven_sum : 2 ∣ ∑ u ∈ U_ε, (lkEdges.filter (fun s => decide (u ∈ s))).length := by
          have hDeg_as_card : ∀ u ∈ U_ε,
              (lkEdges.filter (fun s => decide (u ∈ s))).length =
                (lkEdges.toFinset.filter (fun s => u ∈ s)).card := by
            intro u _
            have hEq : lkEdges.toFinset.filter (fun s => u ∈ s) =
                (lkEdges.filter (fun s => decide (u ∈ s))).toFinset := by
              ext s; simp
            rw [hEq, List.toFinset_card_of_nodup (hLk_nodup.filter _)]
          rw [Finset.sum_congr rfl hDeg_as_card]
          have hSwap : (∑ u ∈ U_ε, (lkEdges.toFinset.filter (fun s => u ∈ s)).card) =
              ∑ s ∈ lkEdges.toFinset, (U_ε.filter (fun u => u ∈ s)).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          rw [hSwap]
          refine Finset.dvd_sum (fun s hs_fin => ?_)
          obtain ⟨hs_card2, hs_subV⟩ := hLk_card2 s (List.mem_toFinset.mp hs_fin)
          by_cases hHit : ∃ a ∈ U_ε, a ∈ s
          · obtain ⟨a, ha_U, has⟩ := hHit
            have ha_rt : Relation.ReflTransGen R_lk z₁ a :=
              (@Finset.mem_filter _ _ (Classical.decPred _) lkVerts a |>.mp ha_U).2
            have hAll_s : U_ε.filter (fun u => u ∈ s) = s := by
              ext b
              simp only [Finset.mem_filter]
              refine ⟨fun h => h.2, fun hbs => ⟨?_, hbs⟩⟩
              exact (@Finset.mem_filter _ _ (Classical.decPred _) lkVerts b).mpr
                ⟨hs_subV hbs, Relation.ReflTransGen.tail ha_rt ⟨s, List.mem_toFinset.mp hs_fin, has, hbs⟩⟩
            rw [hAll_s, hs_card2]
          · have hEmpty_s : U_ε.filter (fun u => u ∈ s) = ∅ := by
              ext b
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              exact fun hbU hbs => hHit ⟨b, hbU, hbs⟩
            rw [hEmpty_s, Finset.card_empty]
            exact dvd_zero 2
        have hz₂_U : z₂ ∈ U_ε := by
          by_contra hz₂_notU
          have hSplit := Finset.sum_erase_add U_ε
            (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length) hz₁_U
          have hRest2 : ∀ u ∈ U_ε.erase z₁,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
            intro u hu_er
            obtain ⟨hu_nz1, hu_U⟩ := Finset.mem_erase.mp hu_er
            have hu_lkV : u ∈ lkVerts :=
              (@Finset.mem_filter _ _ (Classical.decPred _) lkVerts u |>.mp hu_U).1
            have hu_nz2 : u ≠ z₂ := fun h => hz₂_notU (h ▸ hu_U)
            exact (hu_other_deg2 u hu_lkV hu_nz1 hu_nz2).2
          rw [Finset.sum_congr rfl hRest2, Finset.sum_const, smul_eq_mul, hz₁_deg1] at hSplit
          rcases hEven_sum with ⟨k, hk⟩
          omega
        have hz₁₂_rt : Relation.ReflTransGen R_lk z₁ z₂ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) lkVerts z₂ |>.mp hz₂_U).2
        have hz₂₁_rt : Relation.ReflTransGen R_lk z₂ z₁ :=
          hRTSymm hRlk_symm hz₁₂_rt
        
        have hToZ1 : ∀ w ∈ lkVerts, Relation.ReflTransGen R_lk w z₁ := by
          intro w hw_lkV
          have hw_VG : w ∈ V_G := by
            obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hw_lkV
            rw [hLk_as_filter] at hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, List.mem_of_mem_filter hs, hws⟩
          have hz₁_VG : z₁ ∈ V_G := by
            obtain ⟨_, s, hs, hzs⟩ := Finset.mem_filter.mp hz₁_lkV
            rw [hLk_as_filter] at hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, List.mem_of_mem_filter hs, hzs⟩
          refine hBarrier (P_dom := fun a : Fin K₁.n => a ∈ lkVerts)
            (P_bar := fun a : Fin K₁.n => a = z₁ ∨ a = z₂)
            ?hBar ?hSt w (hConnG.2 w hw_VG z₁ hz₁_VG) hw_lkV
          · rintro a (rfl | rfl)
            · exact .refl
            · exact hz₂₁_rt
          · rintro a c ha_lkV ha_notBar ⟨s, hs_G, has, hcs⟩
            obtain ⟨ha_nz1, ha_nz2⟩ := not_or.mp ha_notBar
            have ha_notX : a ∉ X₀₁ := (hu_other_deg2 a ha_lkV ha_nz1 ha_nz2).1
            obtain ⟨_, s₀, hs₀_lk, has₀⟩ := Finset.mem_filter.mp ha_lkV
            rw [hLk_as_filter] at hs₀_lk
            have hσa : σ₁ a = ε :=
              (of_decide_eq_true (List.mem_filter.mp hs₀_lk).2) a (Finset.mem_sdiff.mpr ⟨has₀, ha_notX⟩)
            have hs_lk : s ∈ lkEdges := by
              rw [hLk_as_filter]
              refine List.mem_filter.mpr ⟨hs_G, ?_⟩
              by_contra hNotDec
              have hDecF : decide (∀ v ∈ s \ X₀₁, σ₁ v = ε) = false :=
                Bool.eq_false_iff.mpr hNotDec
              have hOppT : decide (∀ v ∈ s \ X₀₁, σ₁ v = -ε) = true := by
                rw [hPredComp_G s hs_G, hDecF]; rfl
              have hσa_opp : σ₁ a = -ε :=
                (of_decide_eq_true hOppT) a (Finset.mem_sdiff.mpr ⟨has, ha_notX⟩)
              rcases hε with rfl | rfl <;> omega
            exact ⟨⟨s, hs_lk, has, hcs⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_lk, hcs⟩⟩
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := by
          refine ⟨⟨z₁, hz₁_lkV⟩, fun u hu v hv => ?_⟩
          exact Relation.ReflTransGen.trans (hToZ1 u hu)
            (hRTSymm hRlk_symm (hToZ1 v hv))
        refine ⟨hConnLk, fun _ => ⟨?_, hDeg_1_or_2⟩, fun h => absurd hy_bdry h⟩
        rw [hDeg1_filter_eq]
        exact Finset.card_pair hz₁₂_ne
      · 
        have hy_notVCx : y ∉ V_Cx := fun h => hy_bdry (hBdryIff_VCx.mpr h)
        have hy_notX : y ∉ X₀₁ := fun hyX => hy_notVCx ((hVertFull_inter_X y hy_Vfull).mp hyX)
        have hFilterY_eq : L_ε.filter (fun f => decide (y ∈ f)) =
            L_full.filter (fun f => decide (y ∈ f)) := by
          dsimp only [L_ε, L_half]
          rw [← List.filter_comm (fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = ε)) (fun f => decide (y ∈ f)) L_full,
              List.filter_eq_self]
          intro f hf_fil
          have hf_full : f ∈ L_full := List.mem_of_mem_filter hf_fil
          have hyf : y ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
          have hf_in : f ∈ L_ε := hOffX_all_in_Lε y hy_Vε hy_notX f hf_full hyf
          exact (List.mem_filter.mp hf_in).2
        have hLkEq : lkEdges = G_full := by dsimp only [lkEdges, G_full]; rw [hFilterY_eq]
        have hVEq : lkVerts = V_G := by dsimp only [lkVerts, V_G]; rw [hLkEq]
        change IsSimpleGraphConn V_G G_full at hConnG
        change ∀ u ∈ V_G, (G_full.filter (fun s => decide (u ∈ s))).length = 2 at hRegG
        change IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges K₁.n L_ε, y ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
        refine ⟨by rwa [hLkEq, hVEq], fun h => absurd h hy_bdry, fun _ => ?_⟩
        rw [hLkEq, hVEq]
        exact hRegG
    
    obtain ⟨y₀, hy₀_VCx⟩ := hConnCx.1
    let R_ε : Fin K₁.n → Fin K₁.n → Prop := fun a b => ∃ s ∈ L_ε, a ∈ s ∧ b ∈ s
    have hRε_symm : ∀ a b, R_ε a b → R_ε b a := fun _ _ ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
    have hVCx_to_y₀ : ∀ a ∈ V_Cx, Relation.ReflTransGen R_ε a y₀ := by
      intro a ha_VCx
      refine Relation.ReflTransGen.head_induction_on (hConnCx.2 a ha_VCx y₀ hy₀_VCx) .refl ?_
      rintro p q ⟨e, he_Cx, hpe, hqe⟩ _ ih
      have he_fin : e ∈ C_x.toFinset := List.mem_toFinset.mpr he_Cx
      have he_Eε : e ∈ surf2Edges K₁.n L_ε := by
        rcases hε with rfl | rfl
        · exact (hCx_in_both e he_fin).1
        · exact (hCx_in_both e he_fin).2.1
      obtain ⟨_, _, s, hs, hes⟩ := Finset.mem_filter.mp he_Eε
      exact Relation.ReflTransGen.head ⟨s, hs, hes hpe, hes hqe⟩ ih
    have hAll_to_y₀ : ∀ w ∈ surf2Verts K₁.n L_ε, Relation.ReflTransGen R_ε w y₀ := by
      intro w hw_Vε
      have hw_Vfull : w ∈ surf2Verts K₁.n L_full := by
        obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hw_Vε
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, List.mem_of_mem_filter hs, hws⟩
      have hy₀_Vfull : y₀ ∈ surf2Verts K₁.n L_full := by
        obtain ⟨_, s, hs, hys⟩ := Finset.mem_filter.mp (hVCx_sub_verts ε hε hy₀_VCx)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, List.mem_of_mem_filter hs, hys⟩
      refine hBarrier (P_dom := fun a : Fin K₁.n => a ∈ surf2Verts K₁.n L_ε)
        (P_bar := fun a : Fin K₁.n => a ∈ V_Cx)
        hVCx_to_y₀ ?_ w (hConnFull.2 w hw_Vfull y₀ hy₀_Vfull) hw_Vε
      rintro a c ha_Vε ha_notVCx ⟨s, hs_full, has, hcs⟩
      have ha_Vfull : a ∈ surf2Verts K₁.n L_full := by
        obtain ⟨_, s₀, hs₀, has₀⟩ := Finset.mem_filter.mp ha_Vε
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, List.mem_of_mem_filter hs₀, has₀⟩
      have ha_notX : a ∉ X₀₁ :=
        fun haX => ha_notVCx ((hVertFull_inter_X a ha_Vfull).mp haX)
      have hs_ε : s ∈ L_ε := hOffX_all_in_Lε a ha_Vε ha_notX s hs_full has
      exact ⟨⟨s, hs_ε, has, hcs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_ε, hcs⟩⟩
    have hConn1_ε : IsSimpleGraphConn (surf2Verts K₁.n L_ε) L_ε := by
      refine ⟨⟨y₀, hVCx_sub_verts ε hε hy₀_VCx⟩, fun u hu v hv => ?_⟩
      exact Relation.ReflTransGen.trans (hAll_to_y₀ u hu)
        (hRTSymm hRε_symm (hAll_to_y₀ v hv))
    
    let R_dual : Finset (Fin K₁.n) → Finset (Fin K₁.n) → Prop :=
      fun a b => a ∈ L_ε ∧ b ∈ L_ε ∧ (a ∩ b).card = 2
    have hTwoSharePair : ∀ (f₁ f₂ : Finset (Fin K₁.n)) (y a : Fin K₁.n),
        f₁ ∈ L_ε → f₂ ∈ L_ε → y ≠ a → y ∈ f₁ → a ∈ f₁ → y ∈ f₂ → a ∈ f₂ →
        Relation.ReflTransGen R_dual f₁ f₂ := by
      intro f₁ f₂ y a hf₁ hf₂ hya hy1 ha1 hy2 ha2
      by_cases hEq : f₁ = f₂
      · subst hEq; exact .refl
      · refine Relation.ReflTransGen.single ⟨hf₁, hf₂, ?_⟩
        have hSub : ({y, a} : Finset (Fin K₁.n)) ⊆ f₁ ∩ f₂ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hza
          · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
          · rw [Finset.mem_singleton.mp hza]; exact Finset.mem_inter.mpr ⟨ha1, ha2⟩
        have h2le : 2 ≤ (f₁ ∩ f₂).card := by
          simpa [Finset.card_pair hya] using Finset.card_le_card hSub
        have hle3 : (f₁ ∩ f₂).card ≤ 3 := by
          rw [← hCard3_ε f₁ hf₁]; exact Finset.card_le_card Finset.inter_subset_left
        have hne3 : (f₁ ∩ f₂).card ≠ 3 := by
          intro h3
          have hIntEq1 : f₁ ∩ f₂ = f₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard3_ε f₁ hf₁, h3])
          have hf₁_sub : f₁ ⊆ f₂ := hIntEq1 ▸ Finset.inter_subset_right
          have hf₁_eq : f₁ = f₂ :=
            Finset.eq_of_subset_of_card_le hf₁_sub (by rw [hCard3_ε f₁ hf₁, hCard3_ε f₂ hf₂])
          exact hEq hf₁_eq
        omega
    have hSameVertDual : ∀ (y : Fin K₁.n) (f₁ f₂ : Finset (Fin K₁.n)),
        f₁ ∈ L_ε → f₂ ∈ L_ε → y ∈ f₁ → y ∈ f₂ →
        Relation.ReflTransGen R_dual f₁ f₂ := by
      intro y f₁ f₂ hf₁ hf₂ hy1 hy2
      have hy_Vε : y ∈ surf2Verts K₁.n L_ε :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hy1⟩
      let lkEdges_y := (L_ε.filter (fun f => decide (y ∈ f))).map (fun f => f \ {y})
      let lkVerts_y := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_y, u ∈ s)
      have hConn_y : IsSimpleGraphConn lkVerts_y lkEdges_y := (hVertLk_ε y hy_Vε).1
      have hne1 : (f₁ \ {y}).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hy1, hCard3_ε f₁ hf₁]
        omega
      have hne2 : (f₂ \ {y}).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hy2, hCard3_ε f₂ hf₂]
        omega
      obtain ⟨u₁, hu₁⟩ := hne1
      obtain ⟨u₂, hu₂⟩ := hne2
      have hs₁_lk : f₁ \ {y} ∈ lkEdges_y :=
        List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hy1⟩, rfl⟩
      have hs₂_lk : f₂ \ {y} ∈ lkEdges_y :=
        List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hy2⟩, rfl⟩
      have hu₁_V : u₁ ∈ lkVerts_y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {y}, hs₁_lk, hu₁⟩
      have hu₂_V : u₂ ∈ lkVerts_y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂ \ {y}, hs₂_lk, hu₂⟩
      have hWalk_u := hConn_y.2 u₁ hu₁_V u₂ hu₂_V
      have hChain : ∀ (a : Fin K₁.n),
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges_y, p ∈ s ∧ q ∈ s) a u₂ →
          ∀ f' ∈ L_ε, y ∈ f' → a ∈ f' \ {y} → Relation.ReflTransGen R_dual f' f₂ := by
        intro a hRT
        refine Relation.ReflTransGen.head_induction_on hRT ?_ ?_
        · intro f' hf' hy' hu₂'
          have hy_ne_u₂ : y ≠ u₂ :=
            fun h => (Finset.mem_sdiff.mp hu₂).2 (Finset.mem_singleton.mpr h.symm)
          exact hTwoSharePair f' f₂ y u₂ hf' hf₂ hy_ne_u₂ hy'
            (Finset.sdiff_subset hu₂') hy2 (Finset.sdiff_subset hu₂)
        · rintro p q ⟨s, hs_lk, hps, hqs⟩ _ ih f' hf' hy' hp'
          rcases List.mem_map.mp hs_lk with ⟨h₀, hh₀_fil, rfl⟩
          obtain ⟨hh₀_ε, hyh₀_dec⟩ := List.mem_filter.mp hh₀_fil
          have hyh₀ : y ∈ h₀ := of_decide_eq_true hyh₀_dec
          have hy_ne_p : y ≠ p :=
            fun h => (Finset.mem_sdiff.mp hps).2 (Finset.mem_singleton.mpr h.symm)
          exact Relation.ReflTransGen.trans
            (hTwoSharePair f' h₀ y p hf' hh₀_ε hy_ne_p hy'
              (Finset.sdiff_subset hp') hyh₀ (Finset.sdiff_subset hps))
            (ih h₀ hh₀_ε hyh₀ hqs)
      exact hChain u₁ hWalk_u f₁ hf₁ hy1 hu₁
    have hDualConn_ε : ∀ f₁ ∈ L_ε, ∀ f₂ ∈ L_ε, Relation.ReflTransGen R_dual f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by rw [hCard3_ε f₁ hf₁]; omega)
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by rw [hCard3_ε f₂ hf₂]; omega)
      have hv₁_V : v₁ ∈ surf2Verts K₁.n L_ε :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hv₁⟩
      have hv₂_V : v₂ ∈ surf2Verts K₁.n L_ε :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hv₂⟩
      have hWalk_v := hConn1_ε.2 v₁ hv₁_V v₂ hv₂_V
      have hChainV : ∀ (a : Fin K₁.n),
          Relation.ReflTransGen R_ε a v₂ →
          ∀ f' ∈ L_ε, a ∈ f' → Relation.ReflTransGen R_dual f' f₂ := by
        intro a hRT
        refine Relation.ReflTransGen.head_induction_on hRT ?_ ?_
        · intro f' hf' hv₂'
          exact hSameVertDual v₂ f' f₂ hf' hf₂ hv₂' hv₂
        · rintro p q ⟨s, hs_ε, hps, hqs⟩ _ ih f' hf' hp'
          exact Relation.ReflTransGen.trans
            (hSameVertDual p f' s hf' hs_ε hp' hps)
            (ih s hs_ε hqs)
      exact hChainV v₁ hWalk_v f₁ hf₁ hv₁
    have hChiLe1_ε := hStepA K₁.n L_ε hNe_ε hNodup_ε hCard3_ε hMult_ε hBdryNe_ε hConn1_ε hDualConn_ε
    exact ⟨hNe_ε, hNodup_ε, hCard3_ε, hMult_ε, hVertLk_ε, hConn1_ε, hBdryNe_ε, hBdryConn_ε, hChiLe1_ε⟩

  
  obtain ⟨hNe_neg, hNd_neg, hC3_neg, hM_neg, hVL_neg, hC1_neg, hBN_neg, hBC_neg, hLe_neg⟩ :=
    hHalfProps (-1) (Or.inl rfl)
  obtain ⟨hNe_pos, hNd_pos, hC3_pos, hM_pos, hVL_pos, hC1_pos, hBN_pos, hBC_pos, hLe_pos⟩ :=
    hHalfProps 1 (Or.inr rfl)

  have hDisk_neg : IsCombDisk2 K₁.n (L_half (-1)) :=
    ⟨hNe_neg, hNd_neg, hC3_neg, hM_neg, hVL_neg, hC1_neg, hBN_neg, hBC_neg, by omega⟩
  have hDisk_pos : IsCombDisk2 K₁.n (L_half 1) :=
    ⟨hNe_pos, hNd_pos, hC3_pos, hM_pos, hVL_pos, hC1_pos, hBN_pos, hBC_pos, by omega⟩

  
  
  
  have hInj_neg : Function.Injective (fc1s1EmbNeg K₁ X₀₁) :=
    Fin.castAdd_injective K₁.n X₀₁.card

  have hInj_pos : Function.Injective (fc1s1EmbPos K₁ X₀₁) := by
    intro w₁ w₂ hEq
    unfold fc1s1EmbPos at hEq
    by_cases hw₁ : w₁ ∈ X₀₁ <;> by_cases hw₂ : w₂ ∈ X₀₁
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      have hSub := X₀₁.equivFin.injective (Fin.natAdd_injective X₀₁.card K₁.n hEq)
      exact congrArg Subtype.val hSub
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      have hVal := congrArg Fin.val hEq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hVal
      omega
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      have hVal := congrArg Fin.val hEq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hVal
      omega
    · simp only [hw₁, hw₂, ↓reduceDIte] at hEq
      exact Fin.castAdd_injective K₁.n X₀₁.card hEq

  have hMapTetFinset : ∀ (g : Fin K₁.n → Fin (K₁.n + X₀₁.card))
      (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro g t
    ext u
    simp [zhTetFinset, fc1iMapTet4]

  have hx_pos_not_in_neg : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      fc1s1EmbPos K₁ X₀₁ x ∉ (zhTetFinset t).image (fc1s1EmbNeg K₁ X₀₁) := by
    intro t hMem
    rcases Finset.mem_image.mp hMem with ⟨w, _, hwEq⟩
    have hVal := congrArg Fin.val hwEq
    unfold fc1s1EmbNeg fc1s1EmbPos at hVal
    simp only [hx, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd] at hVal
    omega

  have hx_neg_not_in_pos : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      fc1s1EmbNeg K₁ X₀₁ x ∉ (zhTetFinset t).image (fc1s1EmbPos K₁ X₀₁) := by
    intro t hMem
    rcases Finset.mem_image.mp hMem with ⟨w, _, hwEq⟩
    have hVal := congrArg Fin.val hwEq
    unfold fc1s1EmbNeg fc1s1EmbPos at hVal
    by_cases hw : w ∈ X₀₁
    · simp only [hw, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd] at hVal
      omega
    · simp only [hw, ↓reduceDIte, Fin.val_castAdd] at hVal
      exact hw (Fin.ext hVal ▸ hx)

  have hMemImgInj : ∀ {g : Fin K₁.n → Fin (K₁.n + X₀₁.card)},
      Function.Injective g →
      ∀ (s : Finset (Fin K₁.n)) (a : Fin K₁.n), g a ∈ s.image g ↔ a ∈ s := by
    intro g hg s a
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨b, hb, hba⟩
      exact hg hba ▸ hb
    · exact fun h => Finset.mem_image_of_mem g h

  have hLk_pos_eq : fc1s1LkTris M_split (fc1s1EmbPos K₁ X₀₁ x) =
      (L_half 1).map (fun s => s.image (fc1s1EmbPos K₁ X₀₁)) := by
    dsimp only [fc1s1LkTris, M_split, fc1s1BuildSplitMan, L_half, L_full]
    rw [List.filter_map, List.map_map, List.filter_map, List.filter_filter, List.map_map]
    have hFilEq : K₁.tets.filter
        ((fun t => decide (fc1s1EmbPos K₁ X₀₁ x ∈ zhTetFinset t)) ∘ fc1s1SplitTet K₁ X₀₁ σ₁) =
      K₁.tets.filter (fun a =>
        ((fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = 1)) ∘ (fun t => zhTetFinset t \ {x})) a &&
          decide (x ∈ zhTetFinset a)) := by
      refine List.filter_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hSdiffX_eq t]
      unfold fc1s1SplitTet
      split_ifs with hCond
      · have hCondP : (zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1 :=
          @of_decide_eq_true _ (Classical.propDecidable _) hCond
        rw [hMapTetFinset]
        have hMemIff : fc1s1EmbPos K₁ X₀₁ x ∈ (zhTetFinset t).image (fc1s1EmbPos K₁ X₀₁) ↔
            x ∈ zhTetFinset t := hMemImgInj hInj_pos (zhTetFinset t) x
        by_cases hxt : x ∈ zhTetFinset t
        · obtain ⟨_, v₁, hv₁_diff, hσ₁⟩ := hCondP
          rcases hSignDich_tet t ht hxt with ⟨hAllNeg, _⟩ | ⟨hAllPos, _⟩
          · have := hAllNeg v₁ hv₁_diff; omega
          · rw [decide_eq_true (hMemIff.mpr hxt), decide_eq_true hAllPos, decide_eq_true hxt]; rfl
        · rw [decide_eq_false (mt hMemIff.mp hxt), decide_eq_false hxt, Bool.and_false]
      · have hNotCondP : ¬ ((zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1) :=
          fun hp => hCond (@decide_eq_true _ (Classical.propDecidable _) hp)
        rw [hMapTetFinset]
        have hNotMem : fc1s1EmbPos K₁ X₀₁ x ∉ (zhTetFinset t).image (fc1s1EmbNeg K₁ X₀₁) :=
          hx_pos_not_in_neg t
        by_cases hxt : x ∈ zhTetFinset t
        · have hne : (zhTetFinset t ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩
          rcases hSignDich_tet t ht hxt with ⟨_, hNotAll1⟩ | ⟨hAll1, _⟩
          · rw [decide_eq_false hNotMem, decide_eq_false hNotAll1, Bool.false_and]
          · exfalso
            obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoFullTet t ht)
            exact hNotCondP ⟨hne, v₀, Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩,
              hAll1 v₀ (Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩)⟩
        · rw [decide_eq_false hNotMem, decide_eq_false hxt, Bool.and_false]
    rw [hFilEq]
    refine List.map_congr_left (fun t ht_fil => ?_)
    simp only [Function.comp_apply]
    obtain ⟨ht, hBoth⟩ := List.mem_filter.mp ht_fil
    obtain ⟨hAll1_dec, hxt_dec⟩ := Bool.and_eq_true_iff.mp hBoth
    have hxt : x ∈ zhTetFinset t := of_decide_eq_true hxt_dec
    dsimp only [Function.comp_apply] at hAll1_dec
    rw [hSdiffX_eq t] at hAll1_dec
    have hAll1 : ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1 := of_decide_eq_true hAll1_dec
    obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoFullTet t ht)
    have hCond : (zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1 :=
      ⟨⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩,
       v₀, Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩, hAll1 v₀ (Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩)⟩
    unfold fc1s1SplitTet
    have hDecT : @decide ((zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1)
        (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) hCond
    rw [hDecT]
    simp only [↓reduceIte, hMapTetFinset]
    rw [← Finset.image_singleton (fc1s1EmbPos K₁ X₀₁) x,
        ← Finset.image_sdiff (zhTetFinset t) {x} hInj_pos]

  have hLk_neg_eq : fc1s1LkTris M_split (fc1s1EmbNeg K₁ X₀₁ x) =
      (L_half (-1)).map (fun s => s.image (fc1s1EmbNeg K₁ X₀₁)) := by
    dsimp only [fc1s1LkTris, M_split, fc1s1BuildSplitMan, L_half, L_full]
    rw [List.filter_map, List.map_map, List.filter_map, List.filter_filter, List.map_map]
    have hFilEq : K₁.tets.filter
        ((fun t => decide (fc1s1EmbNeg K₁ X₀₁ x ∈ zhTetFinset t)) ∘ fc1s1SplitTet K₁ X₀₁ σ₁) =
      K₁.tets.filter (fun a =>
        ((fun s => decide (∀ v ∈ s \ X₀₁, σ₁ v = -1)) ∘ (fun t => zhTetFinset t \ {x})) a &&
          decide (x ∈ zhTetFinset a)) := by
      refine List.filter_congr (fun t ht => ?_)
      simp only [Function.comp_apply, hSdiffX_eq t]
      unfold fc1s1SplitTet
      split_ifs with hCond
      · have hCondP : (zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1 :=
          @of_decide_eq_true _ (Classical.propDecidable _) hCond
        rw [hMapTetFinset]
        have hNotMem : fc1s1EmbNeg K₁ X₀₁ x ∉ (zhTetFinset t).image (fc1s1EmbPos K₁ X₀₁) :=
          hx_neg_not_in_pos t
        by_cases hxt : x ∈ zhTetFinset t
        · obtain ⟨_, v₁, hv₁_diff, hσ₁⟩ := hCondP
          have hNotAllNeg : ¬ (∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1) :=
            fun hAllNeg => by have := hAllNeg v₁ hv₁_diff; omega
          rw [decide_eq_false hNotMem, decide_eq_false hNotAllNeg, Bool.false_and]
        · rw [decide_eq_false hNotMem, decide_eq_false hxt, Bool.and_false]
      · have hNotCondP : ¬ ((zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1) :=
          fun hp => hCond (@decide_eq_true _ (Classical.propDecidable _) hp)
        rw [hMapTetFinset]
        have hMemIff : fc1s1EmbNeg K₁ X₀₁ x ∈ (zhTetFinset t).image (fc1s1EmbNeg K₁ X₀₁) ↔
            x ∈ zhTetFinset t := hMemImgInj hInj_neg (zhTetFinset t) x
        by_cases hxt : x ∈ zhTetFinset t
        · have hne : (zhTetFinset t ∩ X₀₁).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxt, hx⟩⟩
          rcases hSignDich_tet t ht hxt with ⟨hAllNeg, _⟩ | ⟨hAll1, _⟩
          · rw [decide_eq_true (hMemIff.mpr hxt), decide_eq_true hAllNeg, decide_eq_true hxt]; rfl
          · exfalso
            obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNoFullTet t ht)
            exact hNotCondP ⟨hne, v₀, Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩,
              hAll1 v₀ (Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩)⟩
        · rw [decide_eq_false (mt hMemIff.mp hxt), decide_eq_false hxt, Bool.and_false]
    rw [hFilEq]
    refine List.map_congr_left (fun t ht_fil => ?_)
    simp only [Function.comp_apply]
    obtain ⟨_, hBoth⟩ := List.mem_filter.mp ht_fil
    obtain ⟨hAllNeg_dec, _⟩ := Bool.and_eq_true_iff.mp hBoth
    dsimp only [Function.comp_apply] at hAllNeg_dec
    rw [hSdiffX_eq t] at hAllNeg_dec
    have hAllNeg : ∀ v ∈ zhTetFinset t \ X₀₁, σ₁ v = -1 := of_decide_eq_true hAllNeg_dec
    have hNotCond : ¬ ((zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1) := by
      rintro ⟨_, v₁, hv₁_diff, hσ₁⟩
      have := hAllNeg v₁ hv₁_diff
      omega
    unfold fc1s1SplitTet
    have hDecF : @decide ((zhTetFinset t ∩ X₀₁).Nonempty ∧ ∃ v ∈ zhTetFinset t \ X₀₁, σ₁ v = 1)
        (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) hNotCond
    rw [hDecF]
    simp only [Bool.false_eq_true, ↓reduceIte, hMapTetFinset]
    rw [← Finset.image_singleton (fc1s1EmbNeg K₁ X₀₁) x,
        ← Finset.image_sdiff (zhTetFinset t) {x} hInj_neg]

  
  have hRelabelDisk : ∀ (N₁ N₂ : ℕ) (tris : List (Finset (Fin N₁))) (g : Fin N₁ → Fin N₂),
      Function.Injective g →
      IsCombDisk2 N₁ tris →
      IsCombDisk2 N₂ (tris.map (fun f => f.image g)) := by
    intro N₁ N₂ tris g hg hDisk
    rcases hDisk with ⟨hNe, hNodup, hCard3, hMult, hVLk, hConn1, hBdryNe, hBdryConn, hChi1⟩
    let tris' := tris.map (fun f => f.image g)
    have hg_set : Function.Injective (fun s : Finset (Fin N₁) => s.image g) :=
      Finset.image_injective hg
    have hMemImgG : ∀ (s : Finset (Fin N₁)) (a : Fin N₁), g a ∈ s.image g ↔ a ∈ s := by
      intro s a
      exact ⟨fun h => by rcases Finset.mem_image.mp h with ⟨b, hb, hba⟩; exact hg hba ▸ hb,
             fun h => Finset.mem_image_of_mem g h⟩
    have hSubImgG : ∀ (s₁ s₂ : Finset (Fin N₁)), s₁.image g ⊆ s₂.image g ↔ s₁ ⊆ s₂ := by
      intro s₁ s₂
      refine ⟨fun h a ha => (hMemImgG s₂ a).mp (h (Finset.mem_image_of_mem g ha)),
              Finset.image_subset_image⟩
    have hPushGraphConn : ∀ (V : Finset (Fin N₁)) (C : List (Finset (Fin N₁))),
        IsSimpleGraphConn V C →
        IsSimpleGraphConn (V.image g) (C.map (fun c => c.image g)) := by
      rintro V C ⟨hVne, hVconn⟩
      refine ⟨hVne.image g, fun u' hu' v' hv' => ?_⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      refine Relation.ReflTransGen.head_induction_on (hVconn u hu v hv) .refl ?_
      rintro a b ⟨c, hc, hac, hbc⟩ _ ih
      exact Relation.ReflTransGen.head
        ⟨c.image g, List.mem_map.mpr ⟨c, hc, rfl⟩,
         Finset.mem_image_of_mem g hac, Finset.mem_image_of_mem g hbc⟩ ih
    have hVerts_img : surf2Verts N₂ tris' = (surf2Verts N₁ tris).image g := by
      ext v'
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, tris', List.mem_map]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hv'⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hvf, rfl⟩
        exact ⟨v, ⟨f, hf, hvf⟩, rfl⟩
      · rintro ⟨v, ⟨f, hf, hvf⟩, rfl⟩
        exact ⟨f.image g, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem g hvf⟩
    have hEdges_img : surf2Edges N₂ tris' = (surf2Edges N₁ tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, tris', List.mem_map]
      constructor
      · rintro ⟨hc2, _, ⟨f, hf, rfl⟩, he'f⟩
        obtain ⟨e, hef, rfl⟩ := Finset.subset_image_iff.mp he'f
        rw [Finset.card_image_of_injective e hg] at hc2
        exact ⟨e, ⟨hc2, f, hf, hef⟩, rfl⟩
      · rintro ⟨e, ⟨hc2, f, hf, hef⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective e hg]; exact hc2,
          f.image g, ⟨f, hf, rfl⟩, Finset.image_subset_image hef⟩
    have hMult_img : ∀ e : Finset (Fin N₁),
        (tris'.filter (fun f' => decide (e.image g ⊆ f'))).length =
        (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      dsimp only [tris']
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr (fun f _ => ?_)
      simp only [Function.comp_apply, hSubImgG]
    have hBdry_img : surf2BdryEdges N₂ tris' =
        (surf2BdryEdges N₁ tris).image (fun e => e.image g) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, hEdges_img, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, heE, rfl⟩, hlen1⟩
        rw [hMult_img e] at hlen1
        exact ⟨e, ⟨heE, hlen1⟩, rfl⟩
      · rintro ⟨e, ⟨heE, hlen1⟩, rfl⟩
        exact ⟨⟨e, heE, rfl⟩, by rw [hMult_img e]; exact hlen1⟩
    have hNe' : tris' ≠ [] := by
      cases tris with
      | nil => exact absurd rfl hNe
      | cons _ _ => simp [tris']
    have hNodup' : tris'.Nodup := hNodup.map hg_set
    have hCard3' : ∀ f' ∈ tris', f'.card = 3 := by
      intro f' hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      rw [Finset.card_image_of_injective f hg]
      exact hCard3 f hf
    have hMult' : ∀ e' ∈ surf2Edges N₂ tris',
        (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
        (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      rw [hEdges_img] at he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rw [hMult_img e]
      exact hMult e he
    have hVLk' : ∀ v' ∈ surf2Verts N₂ tris',
        let lkEdges' := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        IsSimpleGraphConn lkVerts' lkEdges' ∧
        ((∃ e' ∈ surf2BdryEdges N₂ tris', v' ∈ e') →
          (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ lkVerts',
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((¬ ∃ e' ∈ surf2BdryEdges N₂ tris', v' ∈ e') →
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro v' hv'
      rw [hVerts_img] at hv'
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      obtain ⟨hLkConn, hLkBdry, hLkInt⟩ := hVLk v hv
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let lkEdges' := (tris'.filter (fun f' => decide (g v ∈ f'))).map (fun f' => f' \ {g v})
      let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
      have hLkEdges_eq : lkEdges' = lkEdges.map (fun s => s.image g) := by
        dsimp only [lkEdges', lkEdges, tris']
        rw [List.filter_map, List.map_map, List.map_map]
        have hFEq : tris.filter ((fun f' => decide (g v ∈ f')) ∘ fun f => f.image g) =
            tris.filter (fun f => decide (v ∈ f)) := by
          refine List.filter_congr (fun f _ => ?_)
          simp only [Function.comp_apply, hMemImgG]
        rw [hFEq]
        refine List.map_congr_left (fun f _ => ?_)
        simp only [Function.comp_apply]
        rw [← Finset.image_singleton g v, ← Finset.image_sdiff f {v} hg]
      have hLkVerts_eq : lkVerts' = lkVerts.image g := by
        ext u'
        simp only [lkVerts', lkVerts, hLkEdges_eq, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, List.mem_map]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hu's⟩
          rcases Finset.mem_image.mp hu's with ⟨u, hus, rfl⟩
          exact ⟨u, ⟨s, hs, hus⟩, rfl⟩
        · rintro ⟨u, ⟨s, hs, hus⟩, rfl⟩
          exact ⟨s.image g, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem g hus⟩
      have hLkDeg_eq : ∀ u : Fin N₁,
          (lkEdges'.filter (fun s' => decide (g u ∈ s'))).length =
          (lkEdges.filter (fun s => decide (u ∈ s))).length := by
        intro u
        rw [hLkEdges_eq, List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr (fun s _ => ?_)
        simp only [Function.comp_apply, hMemImgG]
      have hBdryVert_iff : (∃ e' ∈ surf2BdryEdges N₂ tris', g v ∈ e') ↔
          (∃ e ∈ surf2BdryEdges N₁ tris, v ∈ e) := by
        simp only [hBdry_img, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, hgve⟩
          exact ⟨e, he, (hMemImgG e v).mp hgve⟩
        · rintro ⟨e, he, hve⟩
          exact ⟨e.image g, ⟨e, he, rfl⟩, Finset.mem_image_of_mem g hve⟩
      change IsSimpleGraphConn lkVerts' lkEdges' ∧
        ((∃ e' ∈ surf2BdryEdges N₂ tris', g v ∈ e') →
          (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ lkVerts',
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((¬ ∃ e' ∈ surf2BdryEdges N₂ tris', g v ∈ e') →
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2)
      refine ⟨by rw [hLkVerts_eq, hLkEdges_eq]; exact hPushGraphConn lkVerts lkEdges hLkConn,
        fun hB' => ?_, fun hNB' => ?_⟩
      · obtain ⟨hCard2_deg1, hDeg12⟩ := hLkBdry (hBdryVert_iff.mp hB')
        refine ⟨?_, ?_⟩
        · have hFilDeg1 : lkVerts'.filter
              (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
            (lkVerts.filter
              (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image g := by
            ext u'
            simp only [hLkVerts_eq, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hdeg⟩
              rw [hLkDeg_eq u] at hdeg
              exact ⟨u, ⟨hu, hdeg⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hdeg⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, by rw [hLkDeg_eq u]; exact hdeg⟩
          rw [hFilDeg1, Finset.card_image_of_injective _ hg]
          exact hCard2_deg1
        · intro u' hu'
          rw [hLkVerts_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hLkDeg_eq u]
          exact hDeg12 u hu
      · have hDeg2 := hLkInt (fun hB => hNB' (hBdryVert_iff.mpr hB))
        intro u' hu'
        rw [hLkVerts_eq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hLkDeg_eq u]
        exact hDeg2 u hu
    have hConn1' : IsSimpleGraphConn (surf2Verts N₂ tris') tris' := by
      rw [hVerts_img]
      exact hPushGraphConn (surf2Verts N₁ tris) tris hConn1
    have hBdryNe' : (surf2BdryEdges N₂ tris').Nonempty := by
      rw [hBdry_img]; exact hBdryNe.image _
    have hBdryConn' : ∀ u' : Fin N₂, (∃ e' ∈ surf2BdryEdges N₂ tris', u' ∈ e') →
        ∀ v' : Fin N₂, (∃ e' ∈ surf2BdryEdges N₂ tris', v' ∈ e') →
          Relation.ReflTransGen (fun a' b' => ∃ e' ∈ surf2BdryEdges N₂ tris', a' ∈ e' ∧ b' ∈ e') u' v' := by
      intro u' ⟨e₁', he₁', hu'e⟩ v' ⟨e₂', he₂', hv'e⟩
      rw [hBdry_img] at he₁' he₂'
      rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
      rcases Finset.mem_image.mp hu'e with ⟨u, hue₁, rfl⟩
      rcases Finset.mem_image.mp hv'e with ⟨v, hve₂, rfl⟩
      refine Relation.ReflTransGen.head_induction_on
        (hBdryConn u ⟨e₁, he₁, hue₁⟩ v ⟨e₂, he₂, hve₂⟩) .refl ?_
      rintro a b ⟨e, he, ha, hb⟩ _ ih
      exact Relation.ReflTransGen.head
        ⟨e.image g, by rw [hBdry_img]; exact Finset.mem_image_of_mem _ he,
         Finset.mem_image_of_mem g ha, Finset.mem_image_of_mem g hb⟩ ih
    have hChi1' : ((surf2Verts N₂ tris').card : ℤ) -
        ((surf2Edges N₂ tris').card : ℤ) + (tris'.length : ℤ) = 1 := by
      rw [hVerts_img, hEdges_img, Finset.card_image_of_injective _ hg,
        Finset.card_image_of_injective _ hg_set, List.length_map]
      exact hChi1
    exact ⟨hNe', hNodup', hCard3', hMult', hVLk', hConn1', hBdryNe', hBdryConn', hChi1'⟩

  refine ⟨?_, ?_⟩
  · rw [hLk_neg_eq]
    exact hRelabelDisk K₁.n M_split.n (L_half (-1)) (fc1s1EmbNeg K₁ X₀₁) hInj_neg hDisk_neg
  · rw [hLk_pos_eq]
    exact hRelabelDisk K₁.n M_split.n (L_half 1) (fc1s1EmbPos K₁ X₀₁) hInj_pos hDisk_pos


theorem fc1s_stage1_and_direct_vertex_split_man3 : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      HasFC1CompressibleComp W₁₁ K ι_K X₀ →
      ∃ (K₁ : ZHCombMan3)
        (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus₁ : Finset (Fin K₁.n))
        (X₀₁ : Finset (Fin K₁.n))
        (σ₁ : Fin K₁.n → ℤ)
        (W₁ : List (Fin K₁.n))
        (M_split : ZHCombMan3)
        (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (emb_neg emb_pos : Fin K₁.n → Fin M_split.n),
        IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ ∧
        HasFC1CompressibleComp W₁₁ K₁ ι₁ X₀₁ ∧
        fc1GenusSqSum K₁ X₀₁ = fc1GenusSqSum K X₀ ∧
        FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ ∧
        FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
    hMan_W11 hBdry_W11 ht0 hState hComp
  have hBisect : FC1iMidBisectSpec := fc1_interior_edge_mid_bisect_invariants
  obtain ⟨K₁, ι₁, f_minus₁, X₀₁, σ₁, W₁, hState₁, hComp₁, hGenEq, hIso₁⟩ :=
    fc1s_stage1_bdry_isolation_and_slice_invariance hBisect W₁₁ t₀
      K ι_K f_minus_K X₀ σ_side W_loop hMan_W11 hBdry_W11 ht0 hState hComp
  have hDisks :
      ∀ x ∈ X₀₁,
        IsCombDisk2 (fc1s1BuildSplitMan K₁ X₀₁ σ₁).n
          (fc1s1LkTris (fc1s1BuildSplitMan K₁ X₀₁ σ₁) (fc1s1EmbNeg K₁ X₀₁ x)) ∧
        IsCombDisk2 (fc1s1BuildSplitMan K₁ X₀₁ σ₁).n
          (fc1s1LkTris (fc1s1BuildSplitMan K₁ X₀₁ σ₁) (fc1s1EmbPos K₁ X₀₁ x)) :=
    fc1s_direct_split_surface_half_link_is_disk2 W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ hState₁
  have hSplit :
      FC1SDirectSplitSpec K₁ X₀₁ σ₁
        (fc1s1BuildSplitMan K₁ X₀₁ σ₁)
        (fc1s1SplitPi K₁ X₀₁)
        (fc1s1EmbNeg K₁ X₀₁)
        (fc1s1EmbPos K₁ X₀₁) :=
    fc1s_direct_split_facets_geom_and_base_links W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      hState₁ hDisks
  exact ⟨K₁, ι₁, f_minus₁, X₀₁, σ₁, W₁,
    fc1s1BuildSplitMan K₁ X₀₁ σ₁,
    fc1s1SplitPi K₁ X₀₁,
    fc1s1EmbNeg K₁ X₀₁,
    fc1s1EmbPos K₁ X₀₁,
    hState₁, hComp₁, hGenEq, hIso₁, hSplit⟩


theorem fc1sc_extract_innermost_split_bdry_loop : CombDisk2SquareParamProp →
    (∀ (m : ℕ) (Deep : Finset (GridVert m)),
      2 ≤ m →
      (∀ u ∈ Deep, ¬ isGridBdryVert m u) →
      ∃ (N_D : ℕ)
        (geom_D : (Fin N_D → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (tris_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (cyc_of : Finset (GridVert m) → List (Fin N_D))
        (comps : List (Finset (GridVert m)))
        (filled_of : Finset (GridVert m) → Finset (GridVert m))
        (holes_of : Finset (GridVert m) → List (Finset (GridVert m)))
        (tris_int_of tris_col_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (lam_bdry : Finset (GridVert m) → (Fin N_D → ℝ) → ℝ),
        FC1SCKuhnSd1LaminarSpec m Deep N_D geom_D tris_of cyc_of
          comps filled_of holes_of tris_int_of tris_col_of lam_bdry) →
    ∀ (W₁₁ M₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)),
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      (∀ γ : ℝ → (Fin M₀.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M₀.carrier γ) →
      ∀ (K₁ : ZHCombMan3)
        (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus₁ : Finset (Fin K₁.n))
        (X₀₁ : Finset (Fin K₁.n))
        (σ₁ : Fin K₁.n → ℤ)
        (W₁ : List (Fin K₁.n))
        (M_split : ZHCombMan3)
        (π_split : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (emb_neg emb_pos : Fin K₁.n → Fin M_split.n),
        IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
        FC1SDirectSplitSpec K₁ X₀₁ σ₁ M_split π_split emb_neg emb_pos →
        HasFC1CompressibleComp W₁₁ K₁ ι₁ X₀₁ →
        ∃ (C_star : Finset (Fin K₁.n))
          (ε_star : ℤ)
          (γ₀ : ℝ → (Fin M_split.n → ℝ)),
          C_star ∈ fc1SurfComps K₁ X₀₁ ∧
          (ε_star = -1 ∨ ε_star = 1) ∧
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
          γ₀ 0 = γ₀ 1 ∧
          Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1)
            (surf2Carrier M_split.n
              (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))).map
                (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg)))) ∧
          IsZHNullhomotopicLoopIn M_split.carrier γ₀ ∧
          ¬ IsZHNullhomotopicLoopIn
            (surf2Carrier M_split.n
              (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))).map
                (fun f => f.image (if ε_star = 1 then emb_pos else emb_neg))))
            γ₀ :=
by
  intro hDiskParam
  have hQuotCont : ∀ {X Z E : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
      [TopologicalSpace E] {Q : Set X} {q : X → Z} {h : X → E} (g : Z → E),
      IsCompact Q → IsClosed Q → ContinuousOn q Q → ContinuousOn h Q →
      (∀ x ∈ Q, g (q x) = h x) → ContinuousOn g (q '' Q) := by
    intro X Z E _ _ _ _ Q q h g hCompQ hClosedQ hq hh hgq
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨q '' (Q ∩ h ⁻¹' C), ?_, ?_⟩
    · have hCl_pre : IsClosed (Q ∩ h ⁻¹' C) :=
        hh.preimage_isClosed_of_isClosed hClosedQ hC
      have hComp_pre : IsCompact (Q ∩ h ⁻¹' C) :=
        hCompQ.of_isClosed_subset hCl_pre Set.inter_subset_left
      exact (hComp_pre.image_of_continuousOn (hq.mono Set.inter_subset_left)).isClosed
    · ext z
      constructor
      · rintro ⟨hzC, x, hxQ, rfl⟩
        refine ⟨⟨x, ⟨hxQ, ?_⟩, rfl⟩, ⟨x, hxQ, rfl⟩⟩
        change h x ∈ C
        rw [← hgq x hxQ]
        exact hzC
      · rintro ⟨⟨x, ⟨hxQ, hxC⟩, rfl⟩, _⟩
        refine ⟨?_, ⟨x, hxQ, rfl⟩⟩
        change g (q x) ∈ C
        rw [hgq x hxQ]
        exact hxC
  have hSimpComp : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (simplexCarrier N s) := by
    intro N s
    have hClosed : IsClosed (simplexCarrier N s) := by
      have hEq : simplexCarrier N s =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | ∑ i : Fin N, w i = 1} ∩
          (⋂ i ∈ {j : Fin N | j ∉ s}, {w : Fin N → ℝ | w i = 0}) := by
        ext w; simp [simplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
      exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
    refine (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hClosed ?_
    intro w hw i _
    exact ⟨hw.1 i, (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2.1⟩
  have hSurfComp : ∀ (N : ℕ) (tris : List (Finset (Fin N))), IsCompact (surf2Carrier N tris) := by
    intro N tris
    have hEq : surf2Carrier N tris = ⋃ f ∈ tris.toFinset, simplexCarrier N f := by
      ext w; simp only [surf2Carrier, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]
    rw [hEq]
    exact tris.toFinset.isCompact_biUnion fun f _ => hSimpComp N f
  have hManComp : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, simplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp only [ZHCombMan3.carrier, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]
      rfl
    rw [hEq]
    exact K.tets.toFinset.isCompact_biUnion fun t _ => hSimpComp K.n (zhTetFinset t)
  have hS1 :
      ((∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
          ∃ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = p) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          sqPerimParam 1 (8 * t) ∈ closedSquare2 1 ∧
            max (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|) = 1) ∧
        (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (α : ℝ → (Fin n_t → ℝ)),
          IsZHNullhomotopicLoopIn Y α →
          ∃ D : ℝ × ℝ → (Fin n_t → ℝ),
            ContinuousOn D (closedSquare2 1) ∧
            Set.MapsTo D (closedSquare2 1) Y ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, D (sqPerimParam 1 (8 * t)) = α t) ∧
        (∀ (N n_t : ℕ) (S_sq : Set (Fin N → ℝ)) (geom_D : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ))
            (Y : Set (Fin n_t → ℝ)) (F_sq : (Fin N → ℝ) → (Fin n_t → ℝ)),
          IsCompact S_sq →
          Set.InjOn geom_D S_sq →
          geom_D '' S_sq = closedSquare2 1 →
          ContinuousOn F_sq S_sq →
          Set.MapsTo F_sq S_sq Y →
          ∃ D_sq : ℝ × ℝ → (Fin n_t → ℝ),
            ContinuousOn D_sq (closedSquare2 1) ∧
            Set.MapsTo D_sq (closedSquare2 1) Y ∧
            (∀ w ∈ S_sq, D_sq (geom_D w) = F_sq w) ∧
            IsZHNullhomotopicLoopIn Y (fun t => D_sq (sqPerimParam 1 (8 * t))))) ∧
      (∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
        IsCombDisk2 N tris →
        IsBdryCycleWalk2 N tris cyc →
        ∃ ω : ℝ → (Fin N → ℝ),
          ContinuousOn ω (Set.Icc (0 : ℝ) 1) ∧
          ω 0 = ω 1 ∧
          ω '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N tris ∧
          surf2BdryCarrier N tris ⊆ surf2Carrier N tris ∧
          (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (f : (Fin N → ℝ) → (Fin n_t → ℝ)),
            IsZHNullhomotopicLoopIn Y (fun t => f (ω t)) →
            ∃ G : (Fin N → ℝ) → (Fin n_t → ℝ),
              ContinuousOn G (surf2Carrier N tris) ∧
              Set.MapsTo G (surf2Carrier N tris) Y ∧
              ∀ w ∈ surf2BdryCarrier N tris, G w = f w) ∧
          (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (G : (Fin N → ℝ) → (Fin n_t → ℝ)),
            ContinuousOn G (surf2Carrier N tris) →
            Set.MapsTo G (surf2Carrier N tris) Y →
            IsZHNullhomotopicLoopIn Y (fun t => G (ω t)))) ∧
      (∀ (N n_t : ℕ) (α_idx : Type) (tris_tot tris_base : List (Finset (Fin N)))
          (L : List α_idx) (tris_sub : α_idx → List (Finset (Fin N)))
          (Y : Set (Fin n_t → ℝ)) (G_base : (Fin N → ℝ) → (Fin n_t → ℝ))
          (G_sub : Fin L.length → (Fin N → ℝ) → (Fin n_t → ℝ)),
        surf2Carrier N tris_tot = surf2Carrier N tris_base ∪ ⋃ a ∈ L, surf2Carrier N (tris_sub a) →
        (∀ i j : Fin L.length, i ≠ j →
          Disjoint (surf2Carrier N (tris_sub (L[i.val]'i.isLt)))
                   (surf2Carrier N (tris_sub (L[j.val]'j.isLt)))) →
        ContinuousOn G_base (surf2Carrier N tris_base) →
        Set.MapsTo G_base (surf2Carrier N tris_base) Y →
        (∀ i : Fin L.length,
          ContinuousOn (G_sub i) (surf2Carrier N (tris_sub (L[i.val]'i.isLt))) ∧
          Set.MapsTo (G_sub i) (surf2Carrier N (tris_sub (L[i.val]'i.isLt))) Y ∧
          ∀ w ∈ surf2Carrier N tris_base ∩ surf2Carrier N (tris_sub (L[i.val]'i.isLt)),
            G_sub i w = G_base w) →
        ∃ G : (Fin N → ℝ) → (Fin n_t → ℝ),
          ContinuousOn G (surf2Carrier N tris_tot) ∧
          Set.MapsTo G (surf2Carrier N tris_tot) Y ∧
          ∀ w ∈ surf2Carrier N tris_base, G w = G_base w) := by
    have hClosedSq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp [closedSquare2, abs_le]
      tauto
    have hCompSq : IsCompact (closedSquare2 1) := by
      rw [hClosedSq]
      exact isCompact_Icc.prod isCompact_Icc
    have hIsClosedSq : IsClosed (closedSquare2 1) := hCompSq.isClosed
    let perim01 : ℝ → ℝ × ℝ := fun t =>
      (max (-1) (min 1 (3 - 8 * t)) + max 0 (8 * t - 6),
       max (-1) (min 1 (-1 + 8 * t) - max 0 (8 * t - 4)))
    have hCont_perim : Continuous perim01 := by
      dsimp only [perim01]
      fun_prop
    have hPerimQ1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 4 → perim01 t = (1, -1 + 8 * t) := by
      intro t ht0 ht1
      dsimp only [perim01]
      have hx1 : min (1 : ℝ) (3 - 8 * t) = 1 := min_eq_left (by linarith)
      have hx2 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
      have hy1 : min (1 : ℝ) (-1 + 8 * t) = -1 + 8 * t := min_eq_right (by linarith)
      have hy2 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
      rw [hx1, hx2, hy1, hy2, sub_zero, add_zero, max_eq_right (by norm_num), max_eq_right (by linarith)]
    have hPerimQ2 : ∀ {t : ℝ}, 1 / 4 ≤ t → t ≤ 1 / 2 → perim01 t = (3 - 8 * t, 1) := by
      intro t ht0 ht1
      dsimp only [perim01]
      have hx1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
      have hx2 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
      have hy1 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
      have hy2 : max (0 : ℝ) (8 * t - 4) = 0 := max_eq_left (by linarith)
      rw [hx1, hx2, hy1, hy2, sub_zero, add_zero, max_eq_right (by linarith), max_eq_right (by norm_num)]
    have hPerimQ3 : ∀ {t : ℝ}, 1 / 2 ≤ t → t ≤ 3 / 4 → perim01 t = (-1, 5 - 8 * t) := by
      intro t ht0 ht1
      dsimp only [perim01]
      have hx1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
      have hx2 : max (0 : ℝ) (8 * t - 6) = 0 := max_eq_left (by linarith)
      have hy1 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
      have hy2 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
      rw [hx1, hx2, hy1, hy2, add_zero, max_eq_left (by linarith),
        show (1 : ℝ) - (8 * t - 4) = 5 - 8 * t by ring, max_eq_right (by linarith)]
    have hPerimQ4 : ∀ {t : ℝ}, 3 / 4 ≤ t → t ≤ 1 → perim01 t = (-7 + 8 * t, -1) := by
      intro t ht0 ht1
      dsimp only [perim01]
      have hx1 : min (1 : ℝ) (3 - 8 * t) = 3 - 8 * t := min_eq_right (by linarith)
      have hx2 : max (0 : ℝ) (8 * t - 6) = 8 * t - 6 := max_eq_right (by linarith)
      have hy1 : min (1 : ℝ) (-1 + 8 * t) = 1 := min_eq_left (by linarith)
      have hy2 : max (0 : ℝ) (8 * t - 4) = 8 * t - 4 := max_eq_right (by linarith)
      rw [hx1, hx2, hy1, hy2, max_eq_left (by linarith), max_eq_left (by linarith)]
      ext <;> dsimp <;> ring
    have hPerimEq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = perim01 t := by
      rintro t ⟨ht0, ht1⟩
      rcases lt_or_eq_of_le ht1 with ht_lt | rfl
      · have hfl : Int.floor (8 * t / (8 * (1 : ℝ))) = 0 := by
          rw [show 8 * t / (8 * (1 : ℝ)) = t by ring, Int.floor_eq_iff]
          exact ⟨by norm_num; exact ht0, by norm_num; exact ht_lt⟩
        unfold sqPerimParam
        rw [if_neg (by norm_num)]
        dsimp only
        rw [hfl]
        simp only [Int.cast_zero, mul_zero, sub_zero, mul_one]
        split_ifs with c1 c2 c3
        · rw [hPerimQ1 ht0 (by linarith)]
        · rw [hPerimQ2 (by linarith) (by linarith)]
        · rw [hPerimQ3 (by linarith) (by linarith)]
        · rw [hPerimQ4 (by linarith) ht1]
      · rw [hPerimQ4 (by norm_num) le_rfl]
        unfold sqPerimParam
        rw [if_neg (by norm_num)]
        dsimp only
        have hfl1 : Int.floor (8 * (1 : ℝ) / (8 * 1)) = 1 := by norm_num
        rw [hfl1]
        norm_num
    have hPerimMem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        perim01 t ∈ closedSquare2 1 ∧ max (|(perim01 t).1|) (|(perim01 t).2|) = 1 := by
      rintro t ⟨ht0, ht1⟩
      by_cases q1 : t ≤ 1 / 4
      · rw [hPerimQ1 ht0 q1]
        have ha : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨⟨by norm_num, ha⟩, by simp [ha]⟩
      · by_cases q2 : t ≤ 1 / 2
        · rw [hPerimQ2 (by linarith) q2]
          have ha : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨⟨ha, by norm_num⟩, by simp [ha]⟩
        · by_cases q3 : t ≤ 3 / 4
          · rw [hPerimQ3 (by linarith) q3]
            have ha : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            exact ⟨⟨by norm_num, ha⟩, by simp [ha]⟩
          · rw [hPerimQ4 (by linarith) ht1]
            have ha : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            exact ⟨⟨ha, by norm_num⟩, by simp [ha]⟩
    have hPerimSurj0 : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, perim01 t = p := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hmax
      rcases abs_le.mp hx with ⟨hx0, hx1⟩
      rcases abs_le.mp hy with ⟨hy0, hy1⟩
      have hxy : |x| = 1 ∨ |y| = 1 := by
        rcases max_choice (|x|) (|y|) with hm | hm <;> rw [hm] at hmax
        · exact Or.inl hmax
        · exact Or.inr hmax
      rcases hxy with hax | hay
      · rcases eq_or_eq_neg_of_abs_eq hax with rfl | rfl
        · refine ⟨(1 + y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerimQ1 (by linarith) (by linarith)]
          ext <;> dsimp <;> ring
        · refine ⟨(5 - y) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerimQ3 (by linarith) (by linarith)]
          ext <;> dsimp <;> ring
      · rcases eq_or_eq_neg_of_abs_eq hay with rfl | rfl
        · refine ⟨(3 - x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerimQ2 (by linarith) (by linarith)]
          ext <;> dsimp <;> ring
        · refine ⟨(7 + x) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hPerimQ4 (by linarith) (by linarith)]
          ext <;> dsimp <;> ring
    have hPerimFiber : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
        perim01 t₁ = perim01 t₂ → t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
      rintro t₁ t₂ ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ hEq
      have hBranch : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
          (t ≤ 1 / 4 ∧ perim01 t = (1, -1 + 8 * t)) ∨
          (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ perim01 t = (3 - 8 * t, 1)) ∨
          (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ perim01 t = (-1, 5 - 8 * t)) ∨
          (3 / 4 ≤ t ∧ perim01 t = (-7 + 8 * t, -1)) := by
        intro t h0 h1
        by_cases c1 : t ≤ 1 / 4
        · exact Or.inl ⟨c1, hPerimQ1 h0 c1⟩
        · by_cases c2 : t ≤ 1 / 2
          · exact Or.inr (Or.inl ⟨by linarith, c2, hPerimQ2 (by linarith) c2⟩)
          · by_cases c3 : t ≤ 3 / 4
            · exact Or.inr (Or.inr (Or.inl ⟨by linarith, c3, hPerimQ3 (by linarith) c3⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hPerimQ4 (by linarith) h1⟩))
      rcases hBranch ht1_0 ht1_1 with ⟨b1, e1⟩ | ⟨b1a, b1b, e1⟩ | ⟨b1a, b1b, e1⟩ | ⟨b1, e1⟩ <;>
      rcases hBranch ht2_0 ht2_1 with ⟨b2, e2⟩ | ⟨b2a, b2b, e2⟩ | ⟨b2a, b2b, e2⟩ | ⟨b2, e2⟩ <;>
      rw [e1, e2, Prod.mk.injEq] at hEq
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · linarith
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · linarith
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
    let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCompQ : IsCompact Q_sq := isCompact_Icc.prod isCompact_Icc
    have hClosedQ : IsClosed Q_sq := isClosed_Icc.prod isClosed_Icc
    let q_sq : ℝ × ℝ → ℝ × ℝ := fun p => ((1 - p.1) * (perim01 p.2).1, (1 - p.1) * (perim01 p.2).2)
    have hCont_qsq : Continuous q_sq := by
      dsimp only [q_sq]
      exact (((continuous_const.sub continuous_fst).mul (continuous_fst.comp (hCont_perim.comp continuous_snd))).prodMk
        ((continuous_const.sub continuous_fst).mul (continuous_snd.comp (hCont_perim.comp continuous_snd))))
    have hNorm_qsq : ∀ p ∈ Q_sq, max (|(q_sq p).1|) (|(q_sq p).2|) = 1 - p.1 := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      have h1s : 0 ≤ 1 - s := by linarith
      dsimp only [q_sq]
      rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s, (hPerimMem t ht).2, mul_one]
    have hImg_qsq : q_sq '' Q_sq = closedSquare2 1 := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hm := hNorm_qsq p hp
        have h1 : 1 - p.1 ≤ 1 := by linarith [hp.1.1]
        exact ⟨le_trans (le_max_left _ _) (hm.trans_le h1),
          le_trans (le_max_right _ _) (hm.trans_le h1)⟩
      · intro hz
        let r : ℝ := max (|z.1|) (|z.2|)
        have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
        have hr1 : r ≤ 1 := max_le hz.1 hz.2
        rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
        · have hz1 : z.1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hr_zero.symm.le) (abs_nonneg _))
          have hz2 : z.2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hr_zero.symm.le) (abs_nonneg _))
          refine ⟨(1, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
          ext <;> simp [q_sq, hz1, hz2]
        · have hzr_mem : (z.1 / r, z.2 / r) ∈ closedSquare2 1 := by
            refine ⟨?_, ?_⟩ <;> dsimp <;> rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
            · exact le_max_left _ _
            · exact le_max_right _ _
          have hzr_max : max (|(z.1 / r, z.2 / r).1|) (|(z.2 / r : ℝ)|) = 1 := by
            dsimp only
            rw [abs_div, abs_div, abs_of_pos hr_pos]
            rcases max_choice (|z.1|) (|z.2|) with hm | hm
            · have hle : |z.2| ≤ r := le_max_right _ _
              have hr_eq : r = |z.1| := hm
              have h1 : |z.1| / r = 1 := by rw [← hr_eq]; exact div_self (ne_of_gt hr_pos)
              have h2 : |z.2| / r ≤ 1 := (div_le_one hr_pos).mpr hle
              rw [h1, max_eq_left h2]
            · have hle : |z.1| ≤ r := le_max_left _ _
              have hr_eq : r = |z.2| := hm
              have h2 : |z.2| / r = 1 := by rw [← hr_eq]; exact div_self (ne_of_gt hr_pos)
              have h1 : |z.1| / r ≤ 1 := (div_le_one hr_pos).mpr hle
              rw [h2, max_eq_right h1]
          obtain ⟨t, ht, hpt⟩ := hPerimSurj0 (z.1 / r, z.2 / r) hzr_mem hzr_max
          refine ⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
          dsimp only [q_sq]
          rw [hpt]
          ext <;> dsimp <;> field_simp [ne_of_gt hr_pos] <;> ring
    have hSqCap : ∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (α : ℝ → (Fin n_t → ℝ)),
        IsZHNullhomotopicLoopIn Y α →
        ∃ D : ℝ × ℝ → (Fin n_t → ℝ),
          ContinuousOn D (closedSquare2 1) ∧
          Set.MapsTo D (closedSquare2 1) Y ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, D (sqPerimParam 1 (8 * t)) = α t := by
      intro n_t Y α ⟨H, p₀, hp₀, hCont_H, hMaps_H, hPer_H, hEnd_H⟩
      have hCompat : ∀ p₁ ∈ Q_sq, ∀ p₂ ∈ Q_sq, q_sq p₁ = q_sq p₂ → H p₁ = H p₂ := by
        rintro ⟨s₁, t₁⟩ hp₁ ⟨s₂, t₂⟩ hp₂ hqeq
        have hs_eq : s₁ = s₂ := by
          have h1 := hNorm_qsq (s₁, t₁) hp₁
          have h2 := hNorm_qsq (s₂, t₂) hp₂
          rw [hqeq] at h1
          linarith
        subst hs_eq
        rcases lt_or_eq_of_le hp₁.1.2 with hs_lt | rfl
        · have h1s_ne : 1 - s₁ ≠ 0 := by linarith
          dsimp only [q_sq] at hqeq
          rw [Prod.mk.injEq] at hqeq
          have hp_eq : perim01 t₁ = perim01 t₂ := by
            ext
            · exact mul_left_cancel₀ h1s_ne hqeq.1
            · exact mul_left_cancel₀ h1s_ne hqeq.2
          rcases hPerimFiber hp₁.2 hp₂.2 hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact hPer_H s₁ hp₁.1
          · exact (hPer_H s₁ hp₁.1).symm
        · rw [(hEnd_H t₁ hp₁.2).2, (hEnd_H t₂ hp₂.2).2]
      let D : ℝ × ℝ → (Fin n_t → ℝ) := fun z =>
        @dite _ (z ∈ q_sq '' Q_sq) (Classical.propDecidable _)
          (fun hz => H (Classical.choose hz)) (fun _ => p₀)
      have hDq : ∀ p ∈ Q_sq, D (q_sq p) = H p := by
        intro p hp
        have hz : q_sq p ∈ q_sq '' Q_sq := ⟨p, hp, rfl⟩
        dsimp only [D]
        rw [dif_pos hz]
        obtain ⟨hp', hq'⟩ := Classical.choose_spec hz
        exact hCompat _ hp' _ hp hq'
      have hCont_D : ContinuousOn D (closedSquare2 1) := by
        rw [← hImg_qsq]
        exact hQuotCont D hCompQ hClosedQ hCont_qsq.continuousOn hCont_H hDq
      have hMaps_D : Set.MapsTo D (closedSquare2 1) Y := by
        rw [← hImg_qsq]
        rintro _ ⟨p, hp, rfl⟩
        rw [hDq p hp]
        exact hMaps_H p.1 hp.1 p.2 hp.2
      refine ⟨D, hCont_D, hMaps_D, fun t ht => ?_⟩
      rw [hPerimEq t ht]
      have h0t : ((0 : ℝ), t) ∈ Q_sq := ⟨⟨le_rfl, zero_le_one⟩, ht⟩
      have hq0 : q_sq (0, t) = perim01 t := by ext <;> simp [q_sq]
      rw [← hq0, hDq (0, t) h0t, (hEnd_H t ht).1]
    have hSqGeomContr : ∀ (N n_t : ℕ) (S_sq : Set (Fin N → ℝ))
        (geom_D : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (Y : Set (Fin n_t → ℝ)) (F_sq : (Fin N → ℝ) → (Fin n_t → ℝ)),
        IsCompact S_sq → Set.InjOn geom_D S_sq → geom_D '' S_sq = closedSquare2 1 →
        ContinuousOn F_sq S_sq → Set.MapsTo F_sq S_sq Y →
        ∃ D_sq : ℝ × ℝ → (Fin n_t → ℝ),
          ContinuousOn D_sq (closedSquare2 1) ∧
          Set.MapsTo D_sq (closedSquare2 1) Y ∧
          (∀ w ∈ S_sq, D_sq (geom_D w) = F_sq w) ∧
          IsZHNullhomotopicLoopIn Y (fun t => D_sq (sqPerimParam 1 (8 * t))) := by
      intro N n_t S_sq geom_D Y F_sq hCompS hInjG hImgG hContF hMapsF
      let D_sq : ℝ × ℝ → (Fin n_t → ℝ) := fun p =>
        @dite _ (p ∈ geom_D '' S_sq) (Classical.propDecidable _)
          (fun hp => F_sq (Classical.choose hp)) (fun _ => 0)
      have hDsq_eq : ∀ w ∈ S_sq, D_sq (geom_D w) = F_sq w := by
        intro w hw
        have hp : geom_D w ∈ geom_D '' S_sq := ⟨w, hw, rfl⟩
        dsimp only [D_sq]
        rw [dif_pos hp]
        obtain ⟨hw', hg'⟩ := Classical.choose_spec hp
        exact congrArg F_sq (hInjG hw' hw hg')
      have hContG : Continuous geom_D := geom_D.continuous_of_finiteDimensional
      have hContDsq : ContinuousOn D_sq (closedSquare2 1) := by
        rw [← hImgG]
        exact hQuotCont D_sq hCompS hCompS.isClosed hContG.continuousOn hContF hDsq_eq
      have hMapsDsq : Set.MapsTo D_sq (closedSquare2 1) Y := by
        rw [← hImgG]
        rintro _ ⟨w, hw, rfl⟩
        rw [hDsq_eq w hw]
        exact hMapsF hw
      have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := ⟨by norm_num, by norm_num⟩
      refine ⟨D_sq, hContDsq, hMapsDsq, hDsq_eq, ?_⟩
      refine ⟨fun p => D_sq (q_sq p), D_sq (0, 0), hMapsDsq h00_mem, ?_, ?_, ?_, ?_⟩
      · exact hContDsq.comp hCont_qsq.continuousOn (fun p hp => by rw [← hImg_qsq]; exact ⟨p, hp, rfl⟩)
      · intro s hs t ht
        apply hMapsDsq
        rw [← hImg_qsq]
        exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
      · intro s _
        have hp01 : perim01 0 = perim01 1 := by
          rw [hPerimQ1 le_rfl (by norm_num), hPerimQ4 (by norm_num) le_rfl]
          norm_num
        dsimp only [q_sq]
        rw [hp01]
      · intro t ht
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hPerimEq t ht]
          congr 1
          ext <;> simp [q_sq]
        · dsimp only
          congr 1
          ext <;> simp [q_sq]
    refine ⟨⟨?_, ?_, hSqCap, hSqGeomContr⟩, ?_, ?_⟩
    · intro p hp hmax
      obtain ⟨t, ht, hpt⟩ := hPerimSurj0 p hp hmax
      exact ⟨t, ht, (hPerimEq t ht).trans hpt⟩
    · intro t ht
      rw [hPerimEq t ht]
      exact hPerimMem t ht
    · intro N tris cyc hDisk hWalk
      obtain ⟨sqTris, Φ, _θ, _, hCont_Φ, hInj_Φ, hImg_Φ, _, hProp_Φ, _⟩ :=
        hDiskParam N tris cyc hDisk hWalk
      let ω : ℝ → (Fin N → ℝ) := fun t => Φ (sqPerimParam 1 (8 * t))
      have hBdrySub : surf2BdryCarrier N tris ⊆ surf2Carrier N tris := by
        rintro w ⟨e, he, hw⟩
        have he_ed : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he).1
        obtain ⟨_, _, f, hf, hef⟩ := Finset.mem_filter.mp he_ed
        exact ⟨f, hf, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hie => hi (hef hie))⟩
      have hCont_ω : ContinuousOn ω (Set.Icc (0 : ℝ) 1) := by
        have h1 : ContinuousOn (fun t => Φ (perim01 t)) (Set.Icc (0 : ℝ) 1) :=
          hCont_Φ.comp hCont_perim.continuousOn (fun t ht => (hPerimMem t ht).1)
        exact h1.congr fun t ht => congrArg Φ (hPerimEq t ht)
      have hω01 : ω 0 = ω 1 := by
        dsimp only [ω]
        rw [hPerimEq 0 ⟨le_rfl, zero_le_one⟩, hPerimEq 1 ⟨zero_le_one, le_rfl⟩,
          hPerimQ1 le_rfl (by norm_num), hPerimQ4 (by norm_num) le_rfl]
        norm_num
      have hImg_ω : ω '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N tris := by
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          dsimp only [ω]
          rw [hPerimEq t ht]
          exact (hProp_Φ (perim01 t) (hPerimMem t ht).1).mpr (hPerimMem t ht).2
        · intro hw
          have hw_c : w ∈ Φ '' closedSquare2 1 := hImg_Φ.symm ▸ hBdrySub hw
          rcases hw_c with ⟨p, hp, rfl⟩
          have hmax : max (|p.1|) (|p.2|) = 1 := (hProp_Φ p hp).mp hw
          obtain ⟨t, ht, hpt⟩ := hPerimSurj0 p hp hmax
          refine ⟨t, ht, ?_⟩
          dsimp only [ω]
          rw [hPerimEq t ht, hpt]
      let Φ_inv : (Fin N → ℝ) → ℝ × ℝ := fun w =>
        @dite _ (w ∈ Φ '' closedSquare2 1) (Classical.propDecidable _)
          (fun hw => Classical.choose hw) (fun _ => (0, 0))
      have hΦ_inv_eq : ∀ p ∈ closedSquare2 1, Φ_inv (Φ p) = p := by
        intro p hp
        have hw : Φ p ∈ Φ '' closedSquare2 1 := ⟨p, hp, rfl⟩
        dsimp only [Φ_inv]
        rw [dif_pos hw]
        obtain ⟨hp', hEq'⟩ := Classical.choose_spec hw
        exact hInj_Φ hp' hp hEq'
      have hCont_Φinv : ContinuousOn Φ_inv (surf2Carrier N tris) := by
        rw [← hImg_Φ]
        exact hQuotCont Φ_inv hCompSq hIsClosedSq hCont_Φ continuousOn_id hΦ_inv_eq
      have hMaps_Φinv : Set.MapsTo Φ_inv (surf2Carrier N tris) (closedSquare2 1) := by
        rw [← hImg_Φ]
        rintro _ ⟨p, hp, rfl⟩
        rw [hΦ_inv_eq p hp]
        exact hp
      refine ⟨ω, hCont_ω, hω01, hImg_ω, hBdrySub, ?_, ?_⟩
      · intro n_t Y f hf_null
        obtain ⟨D, hCont_D, hMaps_D, hD_rim⟩ := hSqCap n_t Y (fun t => f (ω t)) hf_null
        refine ⟨fun w => D (Φ_inv w), hCont_D.comp hCont_Φinv hMaps_Φinv,
          hMaps_D.comp hMaps_Φinv, ?_⟩
        intro w hw
        rw [← hImg_ω] at hw
        rcases hw with ⟨t, ht, rfl⟩
        have hsp_mem : sqPerimParam 1 (8 * t) ∈ closedSquare2 1 := by
          rw [hPerimEq t ht]
          exact (hPerimMem t ht).1
        dsimp only [ω]
        rw [hΦ_inv_eq (sqPerimParam 1 (8 * t)) hsp_mem, hD_rim t ht]
      · intro n_t Y G hCont_G hMaps_G
        have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := ⟨by norm_num, by norm_num⟩
        have hΦ00_mem : Φ (0, 0) ∈ surf2Carrier N tris := by
          rw [← hImg_Φ]
          exact ⟨(0, 0), h00_mem, rfl⟩
        have hMaps_Φq : ∀ p ∈ Q_sq, Φ (q_sq p) ∈ surf2Carrier N tris := by
          intro p hp
          rw [← hImg_Φ, ← hImg_qsq]
          exact Set.mem_image_of_mem Φ ⟨p, hp, rfl⟩
        refine ⟨fun p => G (Φ (q_sq p)), G (Φ (0, 0)), hMaps_G hΦ00_mem, ?_, ?_, ?_, ?_⟩
        · refine hCont_G.comp (hCont_Φ.comp hCont_qsq.continuousOn ?_) hMaps_Φq
          intro p hp
          rw [← hImg_qsq]
          exact ⟨p, hp, rfl⟩
        · intro s hs t ht
          exact hMaps_G (hMaps_Φq (s, t) ⟨hs, ht⟩)
        · intro s _
          have hp01 : perim01 0 = perim01 1 := by
            rw [hPerimQ1 le_rfl (by norm_num), hPerimQ4 (by norm_num) le_rfl]
            norm_num
          dsimp only [q_sq]
          rw [hp01]
        · intro t ht
          refine ⟨?_, ?_⟩
          · dsimp only [ω]
            rw [hPerimEq t ht]
            congr 2
            ext <;> simp [q_sq]
          · congr 2
            ext <;> simp [q_sq]
    · intro N n_t α_idx tris_tot tris_base L tris_sub Y G_base G_sub
        hTot hDisj hContBase hMapsBase hSub
      let C_base : Set (Fin N → ℝ) := surf2Carrier N tris_base
      let C_sub : Fin L.length → Set (Fin N → ℝ) :=
        fun i => surf2Carrier N (tris_sub (L[i.val]'i.isLt))
      let U_sub : Set (Fin N → ℝ) := ⋃ i : Fin L.length, C_sub i
      have hClosedBase : IsClosed C_base := (hSurfComp N tris_base).isClosed
      have hClosedSub_i : ∀ i : Fin L.length, IsClosed (C_sub i) :=
        fun i => (hSurfComp N _).isClosed
      have hClosedU : IsClosed U_sub := isClosed_iUnion_of_finite hClosedSub_i
      have hUnionEq : (⋃ a ∈ L, surf2Carrier N (tris_sub a)) = U_sub := by
        ext w
        simp only [Set.mem_iUnion, U_sub, C_sub]
        constructor
        · rintro ⟨a, ha, hw⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
          exact ⟨⟨k, hk⟩, hw⟩
        · rintro ⟨i, hw⟩
          exact ⟨L[i.val]'i.isLt, List.getElem_mem _, hw⟩
      let G : (Fin N → ℝ) → (Fin n_t → ℝ) := fun w =>
        @dite _ (∃ i : Fin L.length, w ∈ C_sub i) (Classical.propDecidable _)
          (fun hw => G_sub (Classical.choose hw) w) (fun _ => G_base w)
      have hG_on_sub : ∀ (i : Fin L.length), ∀ w ∈ C_sub i, G w = G_sub i w := by
        intro i w hw
        have hex : ∃ j : Fin L.length, w ∈ C_sub j := ⟨i, hw⟩
        dsimp only [G]
        rw [dif_pos hex]
        let j := Classical.choose hex
        have hw_j : w ∈ C_sub j := Classical.choose_spec hex
        have hij : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hDisj j i hne) hw_j hw
        change G_sub j w = G_sub i w
        rw [hij]
      have hG_on_base : ∀ w ∈ C_base, G w = G_base w := by
        intro w hw
        by_cases hex : ∃ i : Fin L.length, w ∈ C_sub i
        · rcases hex with ⟨i, hwi⟩
          rw [hG_on_sub i w hwi]
          exact (hSub i).2.2 w ⟨hw, hwi⟩
        · dsimp only [G]
          rw [dif_neg hex]
      have hContU : ContinuousOn G U_sub := by
        rw [continuousOn_iff_isClosed]
        intro F hF
        refine ⟨⋃ i : Fin L.length, C_sub i ∩ (G_sub i) ⁻¹' F, ?_, ?_⟩
        · exact isClosed_iUnion_of_finite fun i =>
            (hSub i).1.preimage_isClosed_of_isClosed (hClosedSub_i i) hF
        · ext w
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, U_sub]
          constructor
          · rintro ⟨hwF, i, hwi⟩
            rw [hG_on_sub i w hwi] at hwF
            exact ⟨⟨i, hwi, hwF⟩, i, hwi⟩
          · rintro ⟨⟨i, hwi, hwF⟩, _⟩
            rw [hG_on_sub i w hwi]
            exact ⟨hwF, i, hwi⟩
      have hContBase' : ContinuousOn G C_base :=
        hContBase.congr fun w hw => hG_on_base w hw
      have hTot' : surf2Carrier N tris_tot = C_base ∪ U_sub := by
        rw [hTot, hUnionEq]
      refine ⟨G, ?_, ?_, hG_on_base⟩
      · rw [hTot']
        exact hContBase'.union_of_isClosed hContU hClosedBase hClosedU
      · rw [hTot']
        rintro w (hw | hw)
        · rw [hG_on_base w hw]
          exact hMapsBase hw
        · obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hw
          rw [hG_on_sub i w hwi]
          exact (hSub i).2.1 hwi
  intro hKuhn W₁₁ M₀ t₀ ι₀ hInj_ι0 hImg_M0 hLoopPush0
    K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
    hState₁ hSplit hComp₁
  have hS2 :
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      ∃ (γ : ℝ → (Fin K₁.n → ℝ))
        (ρ_X : (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ)),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
        γ 0 = γ 1 ∧
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S_all ∧
        IsZHNullhomotopicLoopIn K₁.carrier γ ∧
        ¬ IsZHNullhomotopicLoopIn S_all γ ∧
        (∀ w ∈ S_all, fc1sMu K₁ X₀₁ w = 1 ∧ ρ_X w = w) ∧
        ContinuousOn ρ_X {w ∈ K₁.carrier | 0 < fc1sMu K₁ X₀₁ w} ∧
        Set.MapsTo ρ_X {w ∈ K₁.carrier | 0 < fc1sMu K₁ X₀₁ w} S_all ∧
        ∀ w : Fin K₁.n → ℝ, ∀ i : Fin K₁.n,
          ρ_X w i = if i ∈ X₀₁ then w i / fc1sMu K₁ X₀₁ w else 0 := by
    clear hSplit emb_pos emb_neg π_split M_split hKuhn hDiskParam hS1
    intro S_all
    rcases hState₁ with ⟨hMan_K1, _, hInj_ι1, hImg_K1, _, _, _, _, _, _,
      hSurfVerts_X01, hNotSub_X01, hFullEdges_X01, _⟩
    obtain ⟨C₀, hC₀_mem, γ, hγ_cont, hγ_01, hγ_maps_C0, hγ_ess_C0, hγ_null_W⟩ := hComp₁
    let S_comp : Finset (Fin K₁.n) → Set (Fin K₁.n → ℝ) := fun C =>
      surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))
    have hScomp_sub_all : ∀ C : Finset (Fin K₁.n), S_comp C ⊆ S_all := by
      rintro C w ⟨f, hf, hw⟩
      exact ⟨f, (List.mem_filter.mp hf).1, hw⟩
    have hSall_sub_K1 : S_all ⊆ K₁.carrier := by
      rintro w ⟨f, hf, hw⟩
      have hf_dec := (List.mem_filter.mp hf).2
      obtain ⟨t, ht, hft⟩ := of_decide_eq_true hf_dec
      exact ⟨t, ht, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hft hif))⟩
    have hγ_maps_all : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S_all :=
      fun t ht => hScomp_sub_all C₀ (hγ_maps_C0 ht)
    have hγ_maps_K1 : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K₁.carrier :=
      fun t ht => hSall_sub_K1 (hγ_maps_all ht)
    have hγ_null_K1 : IsZHNullhomotopicLoopIn K₁.carrier γ := by
      let Y : Set (Fin W₁₁.n → ℝ) :=
        W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4))
      have hY_M0 : Y = ι₀ '' M₀.carrier := hImg_M0.symm
      have hY_K1 : Y = ι₁ '' K₁.carrier := hImg_K1.symm
      let ι₀_inv : (Fin W₁₁.n → ℝ) → (Fin M₀.n → ℝ) := fun y =>
        @dite _ (y ∈ ι₀ '' M₀.carrier) (Classical.propDecidable _)
          (fun hy => Classical.choose hy) (fun _ => 0)
      have hι0_left : ∀ x ∈ M₀.carrier, ι₀_inv (ι₀ x) = x := by
        intro x hx
        have hy : ι₀ x ∈ ι₀ '' M₀.carrier := ⟨x, hx, rfl⟩
        dsimp only [ι₀_inv]
        rw [dif_pos hy]
        obtain ⟨hx', heq'⟩ := Classical.choose_spec hy
        exact hInj_ι0 hx' hx heq'
      have hι0_right : ∀ y ∈ Y, ι₀ (ι₀_inv y) = y := by
        intro y hy
        rw [hY_M0] at hy
        rcases hy with ⟨x, hx, rfl⟩
        rw [hι0_left x hx]
      have hCont_ι0inv : ContinuousOn ι₀_inv Y := by
        rw [hY_M0]
        exact hQuotCont ι₀_inv (hManComp M₀) (hManComp M₀).isClosed
          ι₀.continuous_of_finiteDimensional.continuousOn continuousOn_id hι0_left
      have hMaps_ι0inv : Set.MapsTo ι₀_inv Y M₀.carrier := by
        rw [hY_M0]
        rintro _ ⟨x, hx, rfl⟩
        rw [hι0_left x hx]
        exact hx
      let ι₁_inv : (Fin W₁₁.n → ℝ) → (Fin K₁.n → ℝ) := fun y =>
        @dite _ (y ∈ ι₁ '' K₁.carrier) (Classical.propDecidable _)
          (fun hy => Classical.choose hy) (fun _ => 0)
      have hι1_left : ∀ w ∈ K₁.carrier, ι₁_inv (ι₁ w) = w := by
        intro w hw
        have hy : ι₁ w ∈ ι₁ '' K₁.carrier := ⟨w, hw, rfl⟩
        dsimp only [ι₁_inv]
        rw [dif_pos hy]
        obtain ⟨hw', heq'⟩ := Classical.choose_spec hy
        exact hInj_ι1 hw' hw heq'
      have hCont_ι1inv : ContinuousOn ι₁_inv Y := by
        rw [hY_K1]
        exact hQuotCont ι₁_inv (hManComp K₁) (hManComp K₁).isClosed
          ι₁.continuous_of_finiteDimensional.continuousOn continuousOn_id hι1_left
      have hMaps_ι1inv : Set.MapsTo ι₁_inv Y K₁.carrier := by
        rw [hY_K1]
        rintro _ ⟨w, hw, rfl⟩
        rw [hι1_left w hw]
        exact hw
      have hMaps_ι1γ : Set.MapsTo (ι₁ ∘ γ) (Set.Icc (0 : ℝ) 1) Y := by
        intro t ht
        rw [hY_K1]
        exact ⟨γ t, hγ_maps_K1 ht, rfl⟩
      let γ_M0 : ℝ → (Fin M₀.n → ℝ) := fun t => ι₀_inv (ι₁ (γ t))
      have hCont_γM0 : ContinuousOn γ_M0 (Set.Icc (0 : ℝ) 1) :=
        hCont_ι0inv.comp (ι₁.continuous_of_finiteDimensional.comp_continuousOn hγ_cont) hMaps_ι1γ
      have hClosed_γM0 : γ_M0 0 = γ_M0 1 := by
        dsimp only [γ_M0]; rw [hγ_01]
      have hMaps_γM0 : Set.MapsTo γ_M0 (Set.Icc (0 : ℝ) 1) M₀.carrier :=
        hMaps_ι0inv.comp hMaps_ι1γ
      have hNull_W_γM0 : IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ_M0) := by
        obtain ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndH⟩ := hγ_null_W
        refine ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, fun t ht => ?_⟩
        refine ⟨?_, (hEndH t ht).2⟩
        rw [(hEndH t ht).1]
        exact (hι0_right (ι₁ (γ t)) (hMaps_ι1γ ht)).symm
      obtain ⟨H_M0, q₀, hq₀, hCont_HM0, hMaps_HM0, hPer_HM0, hEnd_HM0⟩ :=
        hLoopPush0 γ_M0 hCont_γM0 hClosed_γM0 hMaps_γM0 hNull_W_γM0
      have hMaps_ι0 : Set.MapsTo ι₀ M₀.carrier Y := by
        intro x hx; rw [hY_M0]; exact ⟨x, hx, rfl⟩
      have hCont_push : ContinuousOn (fun x => ι₁_inv (ι₀ x)) M₀.carrier :=
        hCont_ι1inv.comp ι₀.continuous_of_finiteDimensional.continuousOn hMaps_ι0
      have hMaps_push : Set.MapsTo (fun x => ι₁_inv (ι₀ x)) M₀.carrier K₁.carrier :=
        hMaps_ι1inv.comp hMaps_ι0
      refine ⟨fun p => ι₁_inv (ι₀ (H_M0 p)), ι₁_inv (ι₀ q₀), hMaps_push hq₀, ?_, ?_, ?_, ?_⟩
      · exact hCont_push.comp hCont_HM0 (fun p hp => hMaps_HM0 p.1 hp.1 p.2 hp.2)
      · intro s hs t ht
        exact hMaps_push (hMaps_HM0 s hs t ht)
      · intro s hs
        exact congrArg (fun x => ι₁_inv (ι₀ x)) (hPer_HM0 s hs)
      · intro t ht
        refine ⟨?_, congrArg (fun x => ι₁_inv (ι₀ x)) (hEnd_HM0 t ht).2⟩
        dsimp only
        rw [(hEnd_HM0 t ht).1]
        dsimp only [γ_M0]
        rw [hι0_right (ι₁ (γ t)) (hMaps_ι1γ ht), hι1_left (γ t) (hγ_maps_K1 ht)]
    have hγ_ess_all : ¬ IsZHNullhomotopicLoopIn S_all γ := by
      intro ⟨H, p₀, hp₀, hCont_H, hMaps_H, hPer_H, hEnd_H⟩
      have hAdjSymm : ∀ {u v : Fin K₁.n},
          fc1SurfAdj (fc1SurfTris K₁ X₀₁) u v → fc1SurfAdj (fc1SurfTris K₁ X₀₁) v u :=
        fun ⟨f, hf, hu, hv⟩ => ⟨f, hf, hv, hu⟩
      have hRTSymm : ∀ {u v : Fin K₁.n},
          Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) u v →
          Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) v u := by
        intro u v h
        induction h with
        | refl => exact .refl
        | tail _ hab ih => exact (Relation.ReflTransGen.single (hAdjSymm hab)).trans ih
      have hCompDisj : ∀ C₁ ∈ fc1SurfComps K₁ X₀₁, ∀ C₂ ∈ fc1SurfComps K₁ X₀₁,
          C₁ ≠ C₂ → Disjoint C₁ C₂ := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        apply hne
        rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
        have hr₁ : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) v₁ u :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₁).2
        have hr₂ : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) v₂ u :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₂).2
        ext x
        simp only [fc1CompVerts, @Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨fun ⟨hx, hvx⟩ => ⟨hx, hr₂.trans ((hRTSymm hr₁).trans hvx)⟩,
          fun ⟨hx, hvx⟩ => ⟨hx, hr₁.trans ((hRTSymm hr₂).trans hvx)⟩⟩
      have hCarrDisj : ∀ C₁ ∈ fc1SurfComps K₁ X₀₁, ∀ C₂ ∈ fc1SurfComps K₁ X₀₁,
          C₁ ≠ C₂ → Disjoint (S_comp C₁) (S_comp C₂) := by
        intro C₁ hC₁ C₂ hC₂ hne
        have hDisjV := hCompDisj C₁ hC₁ C₂ hC₂ hne
        rw [Set.disjoint_left]
        rintro w ⟨f₁, hf₁, hw₁⟩ ⟨f₂, hf₂, hw₂⟩
        have hf₁_sub : f₁ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hf₂_sub : f₂ ⊆ C₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        have hw_zero : ∀ i : Fin K₁.n, w i = 0 := by
          intro i
          by_cases hi : i ∈ f₁
          · have hi_not_C2 : i ∉ C₂ := Finset.disjoint_left.mp hDisjV (hf₁_sub hi)
            exact hw₂.2.2 i (fun hi2 => hi_not_C2 (hf₂_sub hi2))
          · exact hw₁.2.2 i hi
        have hsum0 : ∑ i : Fin K₁.n, w i = 0 :=
          Finset.sum_eq_zero fun i _ => hw_zero i
        linarith [hw₁.2.1]
      let U₁ : Set (Fin K₁.n → ℝ) := S_comp C₀
      let U₂ : Set (Fin K₁.n → ℝ) := ⋃ C ∈ (fc1SurfComps K₁ X₀₁).erase C₀, S_comp C
      have hCl_U1 : IsClosed U₁ := (hSurfComp K₁.n _).isClosed
      have hCl_U2 : IsClosed U₂ :=
        isClosed_biUnion_finset fun C _ => (hSurfComp K₁.n _).isClosed
      have hDisj_U12 : Disjoint U₁ U₂ := by
        rw [Set.disjoint_iUnion₂_right]
        intro C hC
        exact hCarrDisj C₀ hC₀_mem C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC).symm
      have hSall_sub_U12 : S_all ⊆ U₁ ∪ U₂ := by
        rintro w ⟨f, hf, hw⟩
        have hfc : f ⊆ X₀₁ ∧ f.card = 3 := by
          simpa [fc1SurfTris] using (List.mem_filter.mp hf).1
        obtain ⟨hf_X0, hf_card⟩ := hfc
        obtain ⟨v₀, hv₀_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        let C := fc1CompVerts K₁ X₀₁ v₀
        have hC_mem : C ∈ fc1SurfComps K₁ X₀₁ :=
          Finset.mem_image_of_mem _ (hf_X0 hv₀_f)
        have hf_sub_C : f ⊆ C := by
          intro u hu
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hf_X0 hu, .single ⟨f, hf, hv₀_f, hu⟩⟩
        have hw_SC : w ∈ S_comp C :=
          ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub_C⟩, hw⟩
        by_cases hCC0 : C = C₀
        · subst hCC0; exact Or.inl hw_SC
        · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hCC0, hC_mem⟩) hw_SC)
      let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      let Img : Set (Fin K₁.n → ℝ) := H '' Q_sq
      have hPre_Img : IsPreconnected Img :=
        (isPreconnected_Icc.prod isPreconnected_Icc).image H hCont_H
      have hImg_sub : Img ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨p, hp, rfl⟩
        exact hSall_sub_U12 (hMaps_H p.1 hp.1 p.2 hp.2)
      have hInter_emp : Img ∩ (U₁ ∩ U₂) = ∅ := by
        rw [hDisj_U12.inter_eq, Set.inter_empty]
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hγ0_Img : γ 0 ∈ Img :=
        ⟨(0, 0), ⟨h0_Icc, h0_Icc⟩, (hEnd_H 0 h0_Icc).1⟩
      have hγ0_U1 : γ 0 ∈ U₁ := hγ_maps_C0 h0_Icc
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Img U₁ U₂
          hCl_U1 hCl_U2 hImg_sub hInter_emp with hSub1 | hSub2
      · apply hγ_ess_C0
        have hp0_U1 : p₀ ∈ U₁ := by
          rw [← (hEnd_H 0 h0_Icc).2]
          exact hSub1 ⟨(1, 0), ⟨h1_Icc, h0_Icc⟩, rfl⟩
        exact ⟨H, p₀, hp0_U1, hCont_H,
          fun s hs t ht => hSub1 ⟨(s, t), ⟨hs, ht⟩, rfl⟩, hPer_H, hEnd_H⟩
      · exact Set.disjoint_left.mp hDisj_U12 hγ0_U1 (hSub2 hγ0_Img)
    let ρ_X : (Fin K₁.n → ℝ) → (Fin K₁.n → ℝ) := fun w i =>
      if i ∈ X₀₁ then w i / fc1sMu K₁ X₀₁ w else 0
    have hρ_on_Sall : ∀ w ∈ S_all, fc1sMu K₁ X₀₁ w = 1 ∧ ρ_X w = w := by
      rintro w ⟨f, hf, hw⟩
      have hf_X0 : f ⊆ X₀₁ := by
        have hfc : f ⊆ X₀₁ ∧ f.card = 3 := by
          simpa [fc1SurfTris] using (List.mem_filter.mp hf).1
        exact hfc.1
      have hμ1 : fc1sMu K₁ X₀₁ w = 1 := by
        unfold fc1sMu
        rw [Finset.sum_subset (Finset.subset_univ X₀₁)
          (fun i _ hiX => hw.2.2 i (fun hif => hiX (hf_X0 hif)))]
        exact hw.2.1
      refine ⟨hμ1, ?_⟩
      ext i
      dsimp only [ρ_X]
      by_cases hi : i ∈ X₀₁
      · rw [if_pos hi, hμ1, div_one]
      · rw [if_neg hi, hw.2.2 i (fun hif => hi (hf_X0 hif))]
    have hCont_μ : Continuous (fc1sMu K₁ X₀₁) :=
      continuous_finset_sum _ fun x _ => continuous_apply x
    have hCont_ρ : ContinuousOn ρ_X {w ∈ K₁.carrier | 0 < fc1sMu K₁ X₀₁ w} := by
      rw [continuousOn_pi]
      intro i
      dsimp only [ρ_X]
      by_cases hi : i ∈ X₀₁
      · simp only [hi, ↓reduceIte]
        exact (continuous_apply i).continuousOn.div hCont_μ.continuousOn
          (fun w hw => ne_of_gt hw.2)
      · simp only [hi, ↓reduceIte]
        exact continuousOn_const
    have hMaps_ρ : Set.MapsTo ρ_X {w ∈ K₁.carrier | 0 < fc1sMu K₁ X₀₁ w} S_all := by
      rintro w ⟨⟨t, ht, hw⟩, hμ_pos⟩
      let J : Finset (Fin K₁.n) := zhTetFinset t ∩ X₀₁
      have hμ_eq_J : fc1sMu K₁ X₀₁ w = ∑ x ∈ J, w x := by
        unfold fc1sMu
        refine (Finset.sum_subset Finset.inter_subset_right ?_).symm
        intro x hxX hxJ
        have hxt : x ∉ zhTetFinset t := fun hxt => hxJ (Finset.mem_inter.mpr ⟨hxt, hxX⟩)
        exact hw.2.2 x hxt
      have hJ_ne : J.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, Finset.sum_empty] at hμ_eq_J
        linarith
      have hJ_card_pos : 1 ≤ J.card := Finset.one_le_card.mpr hJ_ne
      have hTet_card : (zhTetFinset t).card = 4 := hMan_K1.2.2.1 t ht
      have hJ_le4 : J.card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hTet_card
      have hJ_ne4 : J.card ≠ 4 := by
        intro h4
        have hEqJ : J = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        apply hNotSub_X01 t ht
        rw [← hEqJ]
        exact Finset.inter_subset_right
      have hEx_f : ∃ f ∈ fc1SurfTris K₁ X₀₁, J ⊆ f := by
        have hCases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
        rcases hCases with hc1 | hc2 | hc3
        · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc1
          have hx₀_mem : x₀ ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by
            rw [hSurfVerts_X01]
            exact Finset.inter_subset_right (hx₀ ▸ Finset.mem_singleton_self x₀)
          obtain ⟨_, f, hf, hx₀_f⟩ := Finset.mem_filter.mp hx₀_mem
          exact ⟨f, hf, hx₀.symm ▸ Finset.singleton_subset_iff.mpr hx₀_f⟩
        · have hJ_ed : J ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
            hFullEdges_X01 J hc2 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
          obtain ⟨_, _, f, hf, hJf⟩ := Finset.mem_filter.mp hJ_ed
          exact ⟨f, hf, hJf⟩
        · refine ⟨J, ?_, Finset.Subset.rfl⟩
          rw [fc1SurfTris, List.mem_filter]
          refine ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc3⟩), ?_⟩
          exact decide_eq_true ⟨t, ht, Finset.inter_subset_left⟩
      obtain ⟨f, hf, hJf⟩ := hEx_f
      refine ⟨f, hf, ?_, ?_, ?_⟩
      · intro i
        dsimp only [ρ_X]
        split_ifs with hi
        · exact div_nonneg (hw.1 i) (le_of_lt hμ_pos)
        · exact le_rfl
      · have hOutJ : ∀ i : Fin K₁.n, i ∉ J → ρ_X w i = 0 := by
          intro i hiJ
          dsimp only [ρ_X]
          split_ifs with hiX
          · have hit : i ∉ zhTetFinset t := fun hit => hiJ (Finset.mem_inter.mpr ⟨hit, hiX⟩)
            rw [hw.2.2 i hit, zero_div]
          · rfl
        rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hiJ => hOutJ i hiJ)]
        have hSumJ : ∑ i ∈ J, ρ_X w i = ∑ i ∈ J, w i / fc1sMu K₁ X₀₁ w := by
          refine Finset.sum_congr rfl fun i hiJ => ?_
          dsimp only [ρ_X]
          rw [if_pos (Finset.inter_subset_right hiJ)]
        rw [hSumJ, ← Finset.sum_div, ← hμ_eq_J, div_self (ne_of_gt hμ_pos)]
      · intro i hif
        dsimp only [ρ_X]
        split_ifs with hiX
        · have hiJ : i ∉ J := fun hiJ => hif (hJf hiJ)
          have hit : i ∉ zhTetFinset t := fun hit => hiJ (Finset.mem_inter.mpr ⟨hit, hiX⟩)
          rw [hw.2.2 i hit, zero_div]
        · rfl
    exact ⟨γ, ρ_X, hγ_cont, hγ_01, hγ_maps_all, hγ_null_K1, hγ_ess_all,
      hρ_on_Sall, hCont_ρ, hMaps_ρ, fun _ _ => rfl⟩
  clear hComp₁ hLoopPush0 hImg_M0 hInj_ι0 ι₀ M₀
  have hS3 :
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let S_side_all : ℤ → Set (Fin M_split.n → ℝ) := fun ε =>
        surf2Carrier M_split.n
          ((fc1SurfTris K₁ X₀₁).map (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
      let S_comp_side : Finset (Fin K₁.n) → ℤ → Set (Fin M_split.n → ℝ) := fun C ε =>
        surf2Carrier M_split.n
          (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C))).map
            (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
      ∃ (π_inv_low : (Fin K₁.n → ℝ) → (Fin M_split.n → ℝ))
        (σ_side_lift : ℤ → (Fin K₁.n → ℝ) → (Fin M_split.n → ℝ))
        (interp_split : ℝ → (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ)),
        ContinuousOn π_inv_low {w ∈ K₁.carrier | fc1sMu K₁ X₀₁ w ≤ 5 / 8} ∧
        Set.MapsTo π_inv_low {w ∈ K₁.carrier | fc1sMu K₁ X₀₁ w ≤ 5 / 8} M_split.carrier ∧
        (∀ w ∈ K₁.carrier, fc1sMu K₁ X₀₁ w ≤ 5 / 8 → π_split (π_inv_low w) = w) ∧
        (∀ z : Fin M_split.n → ℝ, interp_split 0 z = z) ∧
        ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => interp_split p.1 p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K₁ X₀₁ (π_split z)}) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ M_split.carrier,
          0 < fc1sMu K₁ X₀₁ (π_split z) → interp_split lam z ∈ M_split.carrier) ∧
        (∀ z ∈ M_split.carrier, 0 < fc1sMu K₁ X₀₁ (π_split z) →
          interp_split 1 z ∈ S_side_all (-1) ∪ S_side_all 1 ∧
          ∀ i : Fin K₁.n,
            π_split (interp_split 1 z) i =
              if i ∈ X₀₁ then (π_split z) i / fc1sMu K₁ X₀₁ (π_split z) else 0) ∧
        (∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
          ContinuousOn (σ_side_lift ε) S_all ∧
          Set.MapsTo (σ_side_lift ε) S_all (S_side_all ε) ∧
          S_side_all ε ⊆ M_split.carrier ∧
          ∀ z ∈ S_side_all ε, σ_side_lift ε (π_split z) = z) ∧
        (∀ (N : ℕ) (B : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → (Fin M_split.n → ℝ)),
          B.Nonempty →
          IsPreconnected B →
          ContinuousOn g B →
          Set.MapsTo g B (S_side_all (-1) ∪ S_side_all 1) →
          ∃ C ∈ fc1SurfComps K₁ X₀₁, ∃ ε : ℤ,
            (ε = -1 ∨ ε = 1) ∧
            Set.MapsTo g B (S_comp_side C ε) ∧
            S_comp_side C ε ⊆ S_side_all ε) ∧
        (∀ C ∈ fc1SurfComps K₁ X₀₁, ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
          ∀ γ₀ : ℝ → (Fin M_split.n → ℝ),
            IsZHNullhomotopicLoopIn (S_comp_side C ε) γ₀ →
            IsZHNullhomotopicLoopIn S_all (π_split ∘ γ₀)) := by
    clear hS2 hS1 hKuhn hDiskParam
    have hSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {k : Fin n},
        k ∈ s → Pi.single k (1 : ℝ) ∈ zhSimplexCarrier n s := by
      intro n s k hk
      refine ⟨?_, by simp [Pi.single_apply], ?_⟩
      · intro i; by_cases hik : i = k <;> simp [hik]
      · intro i his; exact Pi.single_eq_of_ne (fun hik => his (by rwa [hik])) 1
    intro S_all S_side_all S_comp_side
    rcases hState₁ with ⟨hMan_K1, _, _, _, _, _, _, _, _, _,
      hSurfVerts_X01, hNotSub_X01, hFullEdges_X01, _⟩
    rcases hSplit with ⟨hMan_M, hInj_neg, hInj_pos, hDisj_X, hPi_basis, hMu_split,
      hImg_M, _, hImg_neg, hImg_pos, hInj_Sneg, hInj_Spos,
      hInj_int, _, hTet_split, hBdryFace_M, hSide_sigma⟩
    let X_neg : Finset (Fin M_split.n) := X₀₁.image emb_neg
    let X_pos : Finset (Fin M_split.n) := X₀₁.image emb_pos
    let X_both : Finset (Fin M_split.n) := X_neg ∪ X_pos
    have hCont_π : Continuous π_split := π_split.continuous_of_finiteDimensional
    have hCont_μ : Continuous (fc1sMu K₁ X₀₁) :=
      continuous_finset_sum _ fun x _ => continuous_apply x
    have hMu_on_Sall : ∀ w ∈ S_all, fc1sMu K₁ X₀₁ w = 1 ∧ ∀ i : Fin K₁.n, i ∉ X₀₁ → w i = 0 := by
      rintro w ⟨f, hf, hw⟩
      have hf_X0 : f ⊆ X₀₁ := by
        have hfc : f ⊆ X₀₁ ∧ f.card = 3 := by
          simpa [fc1SurfTris] using (List.mem_filter.mp hf).1
        exact hfc.1
      have hOut : ∀ i : Fin K₁.n, i ∉ X₀₁ → w i = 0 :=
        fun i hi => hw.2.2 i (fun hif => hi (hf_X0 hif))
      refine ⟨?_, hOut⟩
      unfold fc1sMu
      rw [Finset.sum_subset (Finset.subset_univ X₀₁) (fun i _ hi => hOut i hi)]
      exact hw.2.1
    have hMu_sum_X : ∀ z : Fin M_split.n → ℝ,
        fc1sMu K₁ X₀₁ (π_split z) = ∑ k ∈ X_both, z k := by
      intro z
      dsimp only [X_both, X_neg, X_pos]
      rw [Finset.sum_union hDisj_X,
        Finset.sum_image (fun a ha b hb h => hInj_neg ha hb h),
        Finset.sum_image (fun a ha b hb h => hInj_pos ha hb h), ← hMu_split z]
    have hCoordSum : ∀ (z : Fin M_split.n → ℝ), ∀ x ∈ X₀₁,
        π_split z x = z (emb_neg x) + z (emb_pos x) := by
      have hOut_zero : ∀ k : Fin M_split.n, k ∉ X_both →
          ∀ x ∈ X₀₁, π_split (Pi.single k 1) x = 0 := by
        intro k hk x hx
        obtain ⟨t', ht', hk_t'⟩ := hMan_M.2.2.2.1 k
        have hk_M : Pi.single k (1 : ℝ) ∈ M_split.carrier := ⟨t', ht', hSingleMem hk_t'⟩
        have hw_K : π_split (Pi.single k 1) ∈ K₁.carrier := by
          rw [← hImg_M]; exact ⟨Pi.single k 1, hk_M, rfl⟩
        rcases hw_K with ⟨_, _, hw_nn, _, _⟩
        have hsum0 : ∑ y ∈ X₀₁, π_split (Pi.single k 1) y = 0 := by
          change fc1sMu K₁ X₀₁ (π_split (Pi.single k 1)) = 0
          rw [hMu_sum_X]
          exact Finset.sum_eq_zero fun q hq =>
            Pi.single_eq_of_ne (fun hqk => hk (by rwa [← hqk])) 1
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw_nn y)).mp hsum0 x hx
      intro z x hx
      have hne_np : emb_neg x ≠ emb_pos x := by
        intro heq
        exact Finset.disjoint_left.mp hDisj_X
          (Finset.mem_image_of_mem emb_neg hx)
          (heq ▸ Finset.mem_image_of_mem emb_pos hx)
      have hBasis_eval : ∀ k : Fin M_split.n,
          π_split (Pi.single k 1) x =
            (if k = emb_neg x then 1 else 0) + (if k = emb_pos x then 1 else 0) := by
        intro k
        by_cases hkn : k = emb_neg x
        · subst hkn
          rw [(hPi_basis x hx).1, Pi.single_eq_same, if_pos rfl, if_neg hne_np, add_zero]
        · by_cases hkp : k = emb_pos x
          · subst hkp
            rw [(hPi_basis x hx).2, Pi.single_eq_same, if_neg hne_np.symm, if_pos rfl, zero_add]
          · rw [if_neg hkn, if_neg hkp, add_zero]
            by_cases hkb : k ∈ X_both
            · rcases Finset.mem_union.mp hkb with hkN | hkP
              · rcases Finset.mem_image.mp hkN with ⟨y, hy, rfl⟩
                have hxy : x ≠ y := fun h => hkn (h ▸ rfl)
                rw [(hPi_basis y hy).1, Pi.single_eq_of_ne hxy]
              · rcases Finset.mem_image.mp hkP with ⟨y, hy, rfl⟩
                have hxy : x ≠ y := fun h => hkp (h ▸ rfl)
                rw [(hPi_basis y hy).2, Pi.single_eq_of_ne hxy]
            · exact hOut_zero k hkb x hx
      have hz_exp : z = ∑ k : Fin M_split.n, z k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz_exp]
      rw [map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hBasis_eval,
        mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hTetNonMix : ∀ t' ∈ M_split.tets,
        zhTetFinset t' ∩ X_neg = ∅ ∨ zhTetFinset t' ∩ X_pos = ∅ := by
      intro t' ht'
      by_contra hBoth
      push_neg at hBoth
      obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hBoth
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₁).2
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₂).2
      have hq₁_t' : emb_neg x₁ ∈ zhTetFinset t' := (Finset.mem_inter.mp hq₁).1
      have hq₂_t' : emb_pos x₂ ∈ zhTetFinset t' := (Finset.mem_inter.mp hq₂).1
      obtain ⟨t, ht, hImg_t', _, _⟩ := hTet_split t' ht'
      have hCard_t' : (zhTetFinset t').card = 4 := hMan_M.2.2.1 t' ht'
      obtain ⟨v₀, hv₀_t, hv₀_notX⟩ := Finset.not_subset.mp (hNotSub_X01 t ht)
      let z_b : Fin M_split.n → ℝ := fun k => if k ∈ zhTetFinset t' then (1 / 4 : ℝ) else 0
      have hzb_simp : z_b ∈ zhSimplexCarrier M_split.n (zhTetFinset t') := by
        refine ⟨fun k => by dsimp [z_b]; split_ifs <;> norm_num, ?_,
          fun k hk => by dsimp [z_b]; rw [if_neg hk]⟩
        rw [← Finset.sum_subset (Finset.subset_univ (zhTetFinset t'))
          (fun k _ hk => by dsimp [z_b]; rw [if_neg hk])]
        have hconst : ∑ k ∈ zhTetFinset t', z_b k = ∑ _k ∈ zhTetFinset t', (1 / 4 : ℝ) :=
          Finset.sum_congr rfl fun k hk => by dsimp [z_b]; rw [if_pos hk]
        rw [hconst, Finset.sum_const, hCard_t']
        norm_num
      have hzb_M : z_b ∈ M_split.carrier := ⟨t', ht', hzb_simp⟩
      have hπzb_t : π_split z_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
        rw [← hImg_t']; exact ⟨z_b, hzb_simp, rfl⟩
      have hπzb_not_S : π_split z_b ∉ S_all := by
        intro hInS
        have hμ1 : fc1sMu K₁ X₀₁ (π_split z_b) = 1 := (hMu_on_Sall _ hInS).1
        rw [hMu_sum_X] at hμ1
        have hRest0 : ∑ k ∈ Finset.univ \ X_both, z_b k = 0 := by
          have htot : ∑ k : Fin M_split.n, z_b k = 1 := hzb_simp.2.1
          have hsd := Finset.sum_sdiff (s₁ := X_both) (s₂ := Finset.univ) (f := z_b)
            (Finset.subset_univ _)
          linarith
        have hSub_both : zhTetFinset t' ⊆ X_both := by
          intro k hk
          by_contra hk_not
          have hk_sd : k ∈ Finset.univ \ X_both :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_not⟩
          have h0 : z_b k = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hzb_simp.1 j)).mp hRest0 k hk_sd
          dsimp [z_b] at h0
          rw [if_pos hk] at h0
          norm_num at h0
        have hv0_img : Pi.single v₀ (1 : ℝ) ∈ π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') := by
          rw [hImg_t']; exact hSingleMem hv₀_t
        rcases hv0_img with ⟨z₀, hz₀_simp, hπz₀⟩
        have hμ_z0_one : fc1sMu K₁ X₀₁ (π_split z₀) = 1 := by
          rw [hMu_sum_X, Finset.sum_subset (Finset.subset_univ X_both)
            (fun k _ hk => hz₀_simp.2.2 k (fun hkt => hk (hSub_both hkt)))]
          exact hz₀_simp.2.1
        have hμ_z0_zero : fc1sMu K₁ X₀₁ (π_split z₀) = 0 := by
          rw [hπz₀]
          unfold fc1sMu
          exact Finset.sum_eq_zero fun x hx =>
            Pi.single_eq_of_ne (fun hxv => hv₀_notX (by rwa [← hxv])) 1
        linarith
      have hpos1 : 0 < z_b (emb_neg x₁) := by dsimp [z_b]; rw [if_pos hq₁_t']; norm_num
      have hpos2 : 0 < z_b (emb_pos x₂) := by dsimp [z_b]; rw [if_pos hq₂_t']; norm_num
      have hv₀_diff : v₀ ∈ zhTetFinset t \ X₀₁ := Finset.mem_sdiff.mpr ⟨hv₀_t, hv₀_notX⟩
      have hs1 : σ₁ v₀ = -1 :=
        (hSide_sigma z_b hzb_M hπzb_not_S x₁ hx₁).1 hpos1 t ht hπzb_t v₀ hv₀_diff
      have hs2 : σ₁ v₀ = 1 :=
        (hSide_sigma z_b hzb_M hπzb_not_S x₂ hx₂).2 hpos2 t ht hπzb_t v₀ hv₀_diff
      omega
    have hSneg_eq : S_side_all (-1) =
        surf2Carrier M_split.n ((fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_neg)) := by
      dsimp only [S_side_all]; congr 2
    have hSpos_eq : S_side_all 1 =
        surf2Carrier M_split.n ((fc1SurfTris K₁ X₀₁).map (fun f => f.image emb_pos)) := by
      dsimp only [S_side_all]; congr 2
    let Z_low : Set (Fin M_split.n → ℝ) :=
      {z ∈ M_split.carrier | fc1sMu K₁ X₀₁ (π_split z) ≤ 5 / 8}
    let W_low : Set (Fin K₁.n → ℝ) :=
      {w ∈ K₁.carrier | fc1sMu K₁ X₀₁ w ≤ 5 / 8}
    have hClosed_Zlow : IsClosed Z_low :=
      (hManComp M_split).isClosed.inter (isClosed_le (hCont_μ.comp hCont_π) continuous_const)
    have hComp_Zlow : IsCompact Z_low :=
      (hManComp M_split).of_isClosed_subset hClosed_Zlow Set.inter_subset_left
    have hInj_Zlow : Set.InjOn π_split Z_low := by
      refine hInj_int.mono ?_
      intro z hz
      refine ⟨hz.1, ?_⟩
      rintro (hz_neg | hz_pos)
      · have hπS : π_split z ∈ S_all := by dsimp only [S_all]; rw [← hImg_neg]; exact ⟨z, hz_neg, rfl⟩
        linarith [(hMu_on_Sall _ hπS).1, hz.2]
      · have hπS : π_split z ∈ S_all := by dsimp only [S_all]; rw [← hImg_pos]; exact ⟨z, hz_pos, rfl⟩
        linarith [(hMu_on_Sall _ hπS).1, hz.2]
    have hImg_Zlow : π_split '' Z_low = W_low := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzM, hzμ⟩, rfl⟩
        exact ⟨by rw [← hImg_M]; exact ⟨z, hzM, rfl⟩, hzμ⟩
      · rintro ⟨hwK, hwμ⟩
        rw [← hImg_M] at hwK
        rcases hwK with ⟨z, hzM, rfl⟩
        exact ⟨z, ⟨hzM, hwμ⟩, rfl⟩
    let π_inv_low : (Fin K₁.n → ℝ) → (Fin M_split.n → ℝ) := fun w =>
      @dite _ (w ∈ π_split '' Z_low) (Classical.propDecidable _)
        (fun hw => Classical.choose hw) (fun _ => 0)
    have hLow_left : ∀ z ∈ Z_low, π_inv_low (π_split z) = z := by
      intro z hz
      have hw : π_split z ∈ π_split '' Z_low := ⟨z, hz, rfl⟩
      dsimp only [π_inv_low]
      rw [dif_pos hw]
      obtain ⟨hz', heq'⟩ := Classical.choose_spec hw
      exact hInj_Zlow hz' hz heq'
    have hCont_low : ContinuousOn π_inv_low W_low := by
      have hW_eq : W_low = π_split '' Z_low := hImg_Zlow.symm
      rw [hW_eq]
      exact hQuotCont π_inv_low hComp_Zlow hClosed_Zlow hCont_π.continuousOn continuousOn_id hLow_left
    have hMaps_low : Set.MapsTo π_inv_low W_low M_split.carrier := by
      have hW_eq : W_low = π_split '' Z_low := hImg_Zlow.symm
      rw [hW_eq]
      rintro _ ⟨z, hz, rfl⟩
      rw [hLow_left z hz]
      exact hz.1
    have hInv_low : ∀ w ∈ K₁.carrier, fc1sMu K₁ X₀₁ w ≤ 5 / 8 → π_split (π_inv_low w) = w := by
      intro w hwK hwμ
      have hw : w ∈ π_split '' Z_low := by rw [hImg_Zlow]; exact ⟨hwK, hwμ⟩
      rcases hw with ⟨z, hz, rfl⟩
      rw [hLow_left z hz]
    let σ_side_lift : ℤ → (Fin K₁.n → ℝ) → (Fin M_split.n → ℝ) := fun ε w =>
      @dite _ (w ∈ π_split '' S_side_all ε) (Classical.propDecidable _)
        (fun hw => Classical.choose hw) (fun _ => 0)
    have hSide_sub_M : ∀ ε : ℤ, (ε = -1 ∨ ε = 1) → S_side_all ε ⊆ M_split.carrier := by
      rintro ε hε z ⟨f', hf', hz⟩
      have hBdry : M_split.isBdryFace f' := by
        rw [hBdryFace_M]
        rcases hε with rfl | rfl
        · exact Or.inl (by simpa using hf')
        · exact Or.inr (Or.inl (by simpa using hf'))
      obtain ⟨_, hlen⟩ := hBdry
      cases hfl : M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
      | nil => rw [hfl] at hlen; simp at hlen
      | cons t' rest =>
        have ht'_mem : t' ∈ M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht'_tets, hf'_sub_dec⟩ := List.mem_filter.mp ht'_mem
        have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true hf'_sub_dec
        exact ⟨t', ht'_tets, hz.1, hz.2.1, fun k hk => hz.2.2 k (fun hkf => hk (hf'_sub hkf))⟩
    have hSideLift : ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
        ContinuousOn (σ_side_lift ε) S_all ∧
        Set.MapsTo (σ_side_lift ε) S_all (S_side_all ε) ∧
        S_side_all ε ⊆ M_split.carrier ∧
        ∀ z ∈ S_side_all ε, σ_side_lift ε (π_split z) = z := by
      intro ε hε
      have hImg_ε : S_all = π_split '' S_side_all ε := by
        dsimp only [S_all]
        rcases hε with rfl | rfl
        · rw [hSneg_eq]; exact hImg_neg.symm
        · rw [hSpos_eq]; exact hImg_pos.symm
      have hInj_ε : Set.InjOn π_split (S_side_all ε) := by
        rcases hε with rfl | rfl
        · rw [hSneg_eq]; exact hInj_Sneg
        · rw [hSpos_eq]; exact hInj_Spos
      have hComp_ε : IsCompact (S_side_all ε) := hSurfComp M_split.n _
      have hLeft_ε : ∀ z ∈ S_side_all ε, σ_side_lift ε (π_split z) = z := by
        intro z hz
        have hw : π_split z ∈ π_split '' S_side_all ε := ⟨z, hz, rfl⟩
        dsimp only [σ_side_lift]
        rw [dif_pos hw]
        obtain ⟨hz', heq'⟩ := Classical.choose_spec hw
        exact hInj_ε hz' hz heq'
      refine ⟨?_, ?_, hSide_sub_M ε hε, hLeft_ε⟩
      · rw [hImg_ε]
        exact hQuotCont (σ_side_lift ε) hComp_ε hComp_ε.isClosed hCont_π.continuousOn continuousOn_id hLeft_ε
      · rw [hImg_ε]
        rintro _ ⟨z, hz, rfl⟩
        rw [hLeft_ε z hz]
        exact hz
    let ρ_til : (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) := fun z k =>
      if k ∈ X_both then z k / fc1sMu K₁ X₀₁ (π_split z) else 0
    let interp_split : ℝ → (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) := fun lam z =>
      (1 - lam) • z + lam • ρ_til z
    have hInt_0 : ∀ z : Fin M_split.n → ℝ, interp_split 0 z = z := by
      intro z; dsimp only [interp_split]; rw [sub_zero, one_smul, zero_smul, add_zero]
    have hInt_cont : ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => interp_split p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K₁ X₀₁ (π_split z)}) := by
      rw [continuousOn_pi]
      intro k
      dsimp only [interp_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ_til]
      have h1 : ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => (1 - p.1) * p.2 k)
          (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K₁ X₀₁ (π_split z)}) := by
        fun_prop
      refine h1.add (continuous_fst.continuousOn.mul ?_)
      by_cases hk : k ∈ X_both
      · simp only [hk, ↓reduceIte]
        exact (((continuous_apply k).comp continuous_snd).continuousOn).div
          ((hCont_μ.comp (hCont_π.comp continuous_snd)).continuousOn)
          (fun p hp => ne_of_gt hp.2.2)
      · simp only [hk, ↓reduceIte]
        exact continuousOn_const
    have hRhoTil_simp : ∀ {t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n}
        {z : Fin M_split.n → ℝ},
        z ∈ zhSimplexCarrier M_split.n (zhTetFinset t') →
        0 < fc1sMu K₁ X₀₁ (π_split z) →
        ρ_til z ∈ simplexCarrier M_split.n (zhTetFinset t' ∩ X_both) := by
      intro t' z hz hμ_pos
      refine ⟨?_, ?_, ?_⟩
      · intro k
        dsimp only [ρ_til]
        split_ifs with hk
        · exact div_nonneg (hz.1 k) (le_of_lt hμ_pos)
        · exact le_rfl
      · have hOut : ∀ k : Fin M_split.n, k ∉ X_both → ρ_til z k = 0 := by
          intro k hk; dsimp only [ρ_til]; rw [if_neg hk]
        rw [← Finset.sum_subset (Finset.subset_univ X_both) (fun k _ hk => hOut k hk)]
        have hEqSum : ∑ k ∈ X_both, ρ_til z k = ∑ k ∈ X_both, z k / fc1sMu K₁ X₀₁ (π_split z) :=
          Finset.sum_congr rfl fun k hk => by dsimp only [ρ_til]; rw [if_pos hk]
        rw [hEqSum, ← Finset.sum_div, ← hMu_sum_X z, div_self (ne_of_gt hμ_pos)]
      · intro k hk
        dsimp only [ρ_til]
        split_ifs with hkb
        · have hkt : k ∉ zhTetFinset t' := fun hkt => hk (Finset.mem_inter.mpr ⟨hkt, hkb⟩)
          rw [hz.2.2 k hkt, zero_div]
        · rfl
    have hInt_maps : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ M_split.carrier,
        0 < fc1sMu K₁ X₀₁ (π_split z) → interp_split lam z ∈ M_split.carrier := by
      rintro lam ⟨hlam0, hlam1⟩ z ⟨t', ht', hz⟩ hμ_pos
      have hρ := hRhoTil_simp hz hμ_pos
      refine ⟨t', ht', ?_, ?_, ?_⟩
      · intro k
        dsimp only [interp_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith) (hz.1 k)) (mul_nonneg hlam0 (hρ.1 k))
      · dsimp only [interp_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz.2.1, hρ.2.1]
        ring
      · intro k hk
        dsimp only [interp_split, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hz.2.2 k hk, hρ.2.2 k (fun hki => hk (Finset.inter_subset_left hki))]
        ring
    have hFullJ : ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
        ∃ f ∈ fc1SurfTris K₁ X₀₁, zhTetFinset t ∩ X₀₁ ⊆ f := by
      intro t ht hJ_ne
      let J := zhTetFinset t ∩ X₀₁
      have hTet4 : (zhTetFinset t).card = 4 := hMan_K1.2.2.1 t ht
      have hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr hJ_ne
      have hJ_le4 : J.card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hTet4
      have hJ_ne4 : J.card ≠ 4 := by
        intro h4
        have hEqJ : J = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact hNotSub_X01 t ht (hEqJ ▸ Finset.inter_subset_right)
      have hCases : J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
      rcases hCases with hc1 | hc2 | hc3
      · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc1
        have hx₀_mem : x₀ ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by
          rw [hSurfVerts_X01]
          exact Finset.inter_subset_right (hx₀ ▸ Finset.mem_singleton_self x₀)
        obtain ⟨_, f, hf, hx₀_f⟩ := Finset.mem_filter.mp hx₀_mem
        refine ⟨f, hf, ?_⟩
        change J ⊆ f
        rw [hx₀]
        exact Finset.singleton_subset_iff.mpr hx₀_f
      · have hJ_ed : J ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
          hFullEdges_X01 J hc2 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
        obtain ⟨_, _, f, hf, hJf⟩ := Finset.mem_filter.mp hJ_ed
        exact ⟨f, hf, hJf⟩
      · refine ⟨J, ?_, Finset.Subset.rfl⟩
        rw [fc1SurfTris, List.mem_filter]
        exact ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc3⟩),
          decide_eq_true ⟨t, ht, Finset.inter_subset_left⟩⟩
    have hInt_1 : ∀ z ∈ M_split.carrier, 0 < fc1sMu K₁ X₀₁ (π_split z) →
        interp_split 1 z ∈ S_side_all (-1) ∪ S_side_all 1 ∧
        ∀ i : Fin K₁.n,
          π_split (interp_split 1 z) i =
            if i ∈ X₀₁ then (π_split z) i / fc1sMu K₁ X₀₁ (π_split z) else 0 := by
      rintro z ⟨t', ht', hz⟩ hμ_pos
      have h1_eq : interp_split 1 z = ρ_til z := by
        dsimp only [interp_split]; rw [sub_self, zero_smul, one_smul, zero_add]
      rw [h1_eq]
      have hρ_simp := hRhoTil_simp hz hμ_pos
      have hInter_ne : (zhTetFinset t' ∩ X_both).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have h0 : ∀ k : Fin M_split.n, ρ_til z k = 0 := by
          intro k; apply hρ_simp.2.2; rw [hEmp]; exact Finset.notMem_empty k
        have hs0 : ∑ k : Fin M_split.n, ρ_til z k = 0 := Finset.sum_eq_zero fun k _ => h0 k
        linarith [hρ_simp.2.1]
      obtain ⟨t, ht, _, hNeg_or, hPos_or⟩ := hTet_split t' ht'
      have hInSide : ρ_til z ∈ S_side_all (-1) ∪ S_side_all 1 := by
        rcases hTetNonMix t' ht' with hNeg_emp | hPos_emp
        · right
          have hEqPos : zhTetFinset t' ∩ X_both = zhTetFinset t' ∩ X_pos := by
            dsimp only [X_both]; rw [Finset.inter_union_distrib_left, hNeg_emp, Finset.empty_union]
          have hPos_ne : zhTetFinset t' ∩ X_pos ≠ ∅ := by
            rw [← hEqPos]; exact Finset.nonempty_iff_ne_empty.mp hInter_ne
          rcases hPos_or with hEmp | hPos_img
          · exact absurd hEmp hPos_ne
          · have hJt_ne : (zhTetFinset t ∩ X₀₁).Nonempty := by
              by_contra hJt_emp
              rw [Finset.not_nonempty_iff_eq_empty] at hJt_emp
              rw [hJt_emp, Finset.image_empty] at hPos_img
              exact hPos_ne hPos_img
            obtain ⟨f, hf, hJf⟩ := hFullJ t ht hJt_ne
            rw [hSpos_eq]
            refine ⟨f.image emb_pos, List.mem_map.mpr ⟨f, hf, rfl⟩, hρ_simp.1, hρ_simp.2.1, ?_⟩
            intro k hk
            apply hρ_simp.2.2 k
            rw [hEqPos, hPos_img]
            exact fun hkj => hk (Finset.image_subset_image hJf hkj)
        · left
          have hEqNeg : zhTetFinset t' ∩ X_both = zhTetFinset t' ∩ X_neg := by
            dsimp only [X_both]; rw [Finset.inter_union_distrib_left, hPos_emp, Finset.union_empty]
          have hNeg_ne : zhTetFinset t' ∩ X_neg ≠ ∅ := by
            rw [← hEqNeg]; exact Finset.nonempty_iff_ne_empty.mp hInter_ne
          rcases hNeg_or with hEmp | hNeg_img
          · exact absurd hEmp hNeg_ne
          · have hJt_ne : (zhTetFinset t ∩ X₀₁).Nonempty := by
              by_contra hJt_emp
              rw [Finset.not_nonempty_iff_eq_empty] at hJt_emp
              rw [hJt_emp, Finset.image_empty] at hNeg_img
              exact hNeg_ne hNeg_img
            obtain ⟨f, hf, hJf⟩ := hFullJ t ht hJt_ne
            rw [hSneg_eq]
            refine ⟨f.image emb_neg, List.mem_map.mpr ⟨f, hf, rfl⟩, hρ_simp.1, hρ_simp.2.1, ?_⟩
            intro k hk
            apply hρ_simp.2.2 k
            rw [hEqNeg, hNeg_img]
            exact fun hkj => hk (Finset.image_subset_image hJf hkj)
      refine ⟨hInSide, fun i => ?_⟩
      by_cases hi : i ∈ X₀₁
      · rw [if_pos hi, hCoordSum (ρ_til z) i hi]
        have hin : emb_neg i ∈ X_both :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem emb_neg hi)
        have hip : emb_pos i ∈ X_both :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem emb_pos hi)
        dsimp only [ρ_til]
        rw [if_pos hin, if_pos hip, ← add_div, hCoordSum z i hi]
      · rw [if_neg hi]
        have hπ_in_Sall : π_split (ρ_til z) ∈ S_all := by
          dsimp only [S_all]
          rcases hInSide with hL | hR
          · rw [hSneg_eq] at hL; rw [← hImg_neg]; exact ⟨ρ_til z, hL, rfl⟩
          · rw [hSpos_eq] at hR; rw [← hImg_pos]; exact ⟨ρ_til z, hR, rfl⟩
        exact (hMu_on_Sall _ hπ_in_Sall).2 i hi
    have hDisj_sides : Disjoint (S_side_all (-1)) (S_side_all 1) := by
      rw [hSneg_eq, hSpos_eq, Set.disjoint_left]
      rintro z ⟨_, hf₁_map, hz₁⟩ ⟨_, hf₂_map, hz₂⟩
      obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hf₁_map
      obtain ⟨f₂, hf₂, rfl⟩ := List.mem_map.mp hf₂_map
      have hf₁_X0 : f₁ ⊆ X₀₁ :=
        (by simpa [fc1SurfTris] using (List.mem_filter.mp hf₁).1 : f₁ ⊆ X₀₁ ∧ f₁.card = 3).1
      have hf₂_X0 : f₂ ⊆ X₀₁ :=
        (by simpa [fc1SurfTris] using (List.mem_filter.mp hf₂).1 : f₂ ⊆ X₀₁ ∧ f₂.card = 3).1
      have h0 : ∀ k : Fin M_split.n, z k = 0 := by
        intro k
        by_cases hk : k ∈ f₁.image emb_neg
        · have hk_neg : k ∈ X_neg := Finset.image_subset_image hf₁_X0 hk
          have hk_not_pos : k ∉ X_pos := Finset.disjoint_left.mp hDisj_X hk_neg
          exact hz₂.2.2 k (fun hk2 => hk_not_pos (Finset.image_subset_image hf₂_X0 hk2))
        · exact hz₁.2.2 k hk
      have hs0 : ∑ k : Fin M_split.n, z k = 0 := Finset.sum_eq_zero fun k _ => h0 k
      linarith [hz₁.2.1]
    have hAdjSymm : ∀ {u v : Fin K₁.n},
        fc1SurfAdj (fc1SurfTris K₁ X₀₁) u v → fc1SurfAdj (fc1SurfTris K₁ X₀₁) v u :=
      fun ⟨f, hf, hu, hv⟩ => ⟨f, hf, hv, hu⟩
    have hRTSymm : ∀ {u v : Fin K₁.n},
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) u v →
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) v u := by
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact (Relation.ReflTransGen.single (hAdjSymm hab)).trans ih
    have hCompDisj : ∀ C₁ ∈ fc1SurfComps K₁ X₀₁, ∀ C₂ ∈ fc1SurfComps K₁ X₀₁,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      apply hne
      rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
      have hr₁ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₁).2
      have hr₂ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₂).2
      ext x
      simp only [fc1CompVerts, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun ⟨hx, hvx⟩ => ⟨hx, hr₂.trans ((hRTSymm hr₁).trans hvx)⟩,
        fun ⟨hx, hvx⟩ => ⟨hx, hr₁.trans ((hRTSymm hr₂).trans hvx)⟩⟩
    have hCompSide_sub : ∀ C : Finset (Fin K₁.n), ∀ ε : ℤ,
        S_comp_side C ε ⊆ S_side_all ε := by
      rintro C ε z ⟨f', hf', hz⟩
      obtain ⟨f, hf_flt, rfl⟩ := List.mem_map.mp hf'
      exact ⟨_, List.mem_map.mpr ⟨f, (List.mem_filter.mp hf_flt).1, rfl⟩, hz⟩
    have hClassifyRim : ∀ (N : ℕ) (B : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → (Fin M_split.n → ℝ)),
        B.Nonempty → IsPreconnected B → ContinuousOn g B →
        Set.MapsTo g B (S_side_all (-1) ∪ S_side_all 1) →
        ∃ C ∈ fc1SurfComps K₁ X₀₁, ∃ ε : ℤ,
          (ε = -1 ∨ ε = 1) ∧ Set.MapsTo g B (S_comp_side C ε) ∧
          S_comp_side C ε ⊆ S_side_all ε := by
      intro N B g ⟨b₀, hb₀⟩ hPreB hCont_g hMaps_g
      let Img := g '' B
      have hPreImg : IsPreconnected Img := hPreB.image g hCont_g
      have hCl_neg : IsClosed (S_side_all (-1)) := (hSurfComp M_split.n _).isClosed
      have hCl_pos : IsClosed (S_side_all 1) := (hSurfComp M_split.n _).isClosed
      have hSub_both : Img ⊆ S_side_all (-1) ∪ S_side_all 1 := by
        rintro _ ⟨b, hb, rfl⟩; exact hMaps_g hb
      have hEmp_both : Img ∩ (S_side_all (-1) ∩ S_side_all 1) = ∅ := by
        rw [hDisj_sides.inter_eq, Set.inter_empty]
      have hSideChoice : ∃ ε : ℤ, (ε = -1 ∨ ε = 1) ∧ Img ⊆ S_side_all ε := by
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreImg _ _
            hCl_neg hCl_pos hSub_both hEmp_both with hSubNeg | hSubPos
        · exact ⟨-1, Or.inl rfl, hSubNeg⟩
        · exact ⟨1, Or.inr rfl, hSubPos⟩
      obtain ⟨ε, hε, hImg_side⟩ := hSideChoice
      let emb_ε : Fin K₁.n → Fin M_split.n := if ε = 1 then emb_pos else emb_neg
      have hInj_emb : Set.InjOn emb_ε (X₀₁ : Set (Fin K₁.n)) := by
        dsimp only [emb_ε]
        rcases hε with rfl | rfl
        · simp [hInj_neg]
        · simp [hInj_pos]
      have hDisj_comp_side : ∀ C₁ ∈ fc1SurfComps K₁ X₀₁, ∀ C₂ ∈ fc1SurfComps K₁ X₀₁,
          C₁ ≠ C₂ → Disjoint (S_comp_side C₁ ε) (S_comp_side C₂ ε) := by
        intro C₁ hC₁ C₂ hC₂ hne
        have hDisjV := hCompDisj C₁ hC₁ C₂ hC₂ hne
        rw [Set.disjoint_left]
        rintro z ⟨_, hf₁_map, hz₁⟩ ⟨_, hf₂_map, hz₂⟩
        obtain ⟨f₁, hf₁_flt, rfl⟩ := List.mem_map.mp hf₁_map
        obtain ⟨f₂, hf₂_flt, rfl⟩ := List.mem_map.mp hf₂_map
        have hf₁_C1 : f₁ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf₁_flt).2
        have hf₂_C2 : f₂ ⊆ C₂ := of_decide_eq_true (List.mem_filter.mp hf₂_flt).2
        have hf₁_X0 : f₁ ⊆ X₀₁ :=
          (by simpa [fc1SurfTris] using (List.mem_filter.mp (List.mem_filter.mp hf₁_flt).1).1 :
            f₁ ⊆ X₀₁ ∧ f₁.card = 3).1
        have hf₂_X0 : f₂ ⊆ X₀₁ :=
          (by simpa [fc1SurfTris] using (List.mem_filter.mp (List.mem_filter.mp hf₂_flt).1).1 :
            f₂ ⊆ X₀₁ ∧ f₂.card = 3).1
        have h0 : ∀ k : Fin M_split.n, z k = 0 := by
          intro k
          by_cases hk : k ∈ f₁.image emb_ε
          · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hk
            refine hz₂.2.2 _ ?_
            intro hk₂
            obtain ⟨u₂, hu₂, heq_u⟩ := Finset.mem_image.mp hk₂
            have hu_eq : u₁ = u₂ := hInj_emb (hf₁_X0 hu₁) (hf₂_X0 hu₂) heq_u.symm
            exact Finset.disjoint_left.mp hDisjV (hf₁_C1 hu₁) (hu_eq ▸ hf₂_C2 hu₂)
          · exact hz₁.2.2 k hk
        have hs0 : ∑ k : Fin M_split.n, z k = 0 := Finset.sum_eq_zero fun k _ => h0 k
        linarith [hz₁.2.1]
      have hPointComp : ∀ z ∈ S_side_all ε, ∃ C ∈ fc1SurfComps K₁ X₀₁, z ∈ S_comp_side C ε := by
        rintro z ⟨_, hf_map, hz⟩
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf_map
        have hfc : f ⊆ X₀₁ ∧ f.card = 3 := by
          simpa [fc1SurfTris] using (List.mem_filter.mp hf).1
        obtain ⟨hf_X0, hf_card⟩ := hfc
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        let C := fc1CompVerts K₁ X₀₁ v₀
        have hC_mem : C ∈ fc1SurfComps K₁ X₀₁ := Finset.mem_image_of_mem _ (hf_X0 hv₀)
        have hf_C : f ⊆ C := fun u hu =>
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf_X0 hu, .single ⟨f, hf, hv₀, hu⟩⟩
        exact ⟨C, hC_mem, _, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hf_C⟩, rfl⟩, hz⟩
      have hgb₀_side : g b₀ ∈ S_side_all ε := hImg_side ⟨b₀, hb₀, rfl⟩
      obtain ⟨C_star, hC_star, hgb₀_C⟩ := hPointComp (g b₀) hgb₀_side
      let U₁ := S_comp_side C_star ε
      let U₂ := ⋃ C' ∈ (fc1SurfComps K₁ X₀₁).erase C_star, S_comp_side C' ε
      have hCl1 : IsClosed U₁ := (hSurfComp M_split.n _).isClosed
      have hCl2 : IsClosed U₂ := isClosed_biUnion_finset fun C' _ => (hSurfComp M_split.n _).isClosed
      have hDisj12 : Disjoint U₁ U₂ := by
        rw [Set.disjoint_iUnion₂_right]
        intro C' hC'
        exact hDisj_comp_side C_star hC_star C' (Finset.mem_of_mem_erase hC')
          (Finset.ne_of_mem_erase hC').symm
      have hSub12 : Img ⊆ U₁ ∪ U₂ := by
        intro z hz
        obtain ⟨C, hC, hzC⟩ := hPointComp z (hImg_side hz)
        by_cases hEq : C = C_star
        · subst hEq; exact Or.inl hzC
        · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hEq, hC⟩) hzC)
      have hEmp12 : Img ∩ (U₁ ∩ U₂) = ∅ := by rw [hDisj12.inter_eq, Set.inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreImg U₁ U₂
          hCl1 hCl2 hSub12 hEmp12 with hIn1 | hIn2
      · exact ⟨C_star, hC_star, ε, hε, fun b hb => hIn1 ⟨b, hb, rfl⟩, hCompSide_sub C_star ε⟩
      · exfalso
        exact Set.disjoint_left.mp hDisj12 hgb₀_C (hIn2 ⟨b₀, hb₀, rfl⟩)
    have hProjNull : ∀ C ∈ fc1SurfComps K₁ X₀₁, ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
        ∀ γ₀ : ℝ → (Fin M_split.n → ℝ),
          IsZHNullhomotopicLoopIn (S_comp_side C ε) γ₀ →
          IsZHNullhomotopicLoopIn S_all (π_split ∘ γ₀) := by
      intro C _ ε hε γ₀ ⟨H, z₀, hz₀, hContH, hMapsH, hPerH, hEndH⟩
      have hMaps_π_side : Set.MapsTo π_split (S_comp_side C ε) S_all := by
        intro z hz
        have hz_side : z ∈ S_side_all ε := hCompSide_sub C ε hz
        dsimp only [S_all]
        rcases hε with rfl | rfl
        · rw [hSneg_eq] at hz_side; rw [← hImg_neg]; exact ⟨z, hz_side, rfl⟩
        · rw [hSpos_eq] at hz_side; rw [← hImg_pos]; exact ⟨z, hz_side, rfl⟩
      refine ⟨fun p => π_split (H p), π_split z₀, hMaps_π_side hz₀, ?_, ?_, ?_, ?_⟩
      · exact hCont_π.comp_continuousOn hContH
      · intro s hs t ht
        exact hMaps_π_side (hMapsH s hs t ht)
      · intro s hs
        exact congrArg π_split (hPerH s hs)
      · intro t ht
        exact ⟨congrArg π_split (hEndH t ht).1, congrArg π_split (hEndH t ht).2⟩
    exact ⟨π_inv_low, σ_side_lift, interp_split, hCont_low, hMaps_low, hInv_low,
      hInt_0, hInt_cont, hInt_maps, hInt_1, hSideLift, hClassifyRim, hProjNull⟩
  clear hSplit hState₁ W₁ σ₁ f_minus₁ ι₁ t₀ W₁₁ hManComp hSurfComp hSimpComp hQuotCont hDiskParam
  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let S_side_all : ℤ → Set (Fin M_split.n → ℝ) := fun ε =>
    surf2Carrier M_split.n
      ((fc1SurfTris K₁ X₀₁).map (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
  let S_comp_side : Finset (Fin K₁.n) → ℤ → Set (Fin M_split.n → ℝ) := fun C ε =>
    surf2Carrier M_split.n
      (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C))).map
        (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
  rcases hS1 with ⟨⟨hPerimSurj, hPerimMem, hSqCap, hSqGeomContr⟩, hDiskCap, hPaste⟩
  obtain ⟨γ, ρ_X, _hγ_cont, _hγ_01, hγ_maps, hγ_null, hγ_ess,
    hρ_id, hρ_cont, hρ_maps, hρ_eq⟩ := hS2
  obtain ⟨π_inv_low, σ_side_lift, interp_split,
    hLow_cont, hLow_maps, hLow_inv,
    hInt_0, hInt_cont, hInt_maps, hInt_1,
    hSideLift, hClassifyRim, hProjNull⟩ := hS3
  obtain ⟨G₀, hCont_G0, hMaps_G0, hG0_rim⟩ := hSqCap K₁.n K₁.carrier γ hγ_null
  let f_μ : ℝ × ℝ → ℝ := fun p => fc1sMu K₁ X₀₁ (G₀ p)
  have hCont_μ : Continuous (fc1sMu K₁ X₀₁) :=
    continuous_finset_sum _ fun x _ => continuous_apply x
  have hCont_fμ : ContinuousOn f_μ (closedSquare2 1) :=
    hCont_μ.comp_continuousOn hCont_G0
  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩; simp [closedSquare2, abs_le]; tauto
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc
  have hUC : UniformContinuousOn f_μ (closedSquare2 1) :=
    hComp_sq.uniformContinuousOn_of_continuous hCont_fμ
  obtain ⟨δ_uc, hδ_pos, hδ_osc⟩ :=
    Metric.uniformContinuousOn_iff.mp hUC (1 / 8 : ℝ) (by norm_num)
  let m : ℕ := max 2 (⌈2 / δ_uc⌉₊ + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact Nat.cast_pos.mpr this
  have h1m_lt : 1 / (m : ℝ) < δ_uc := by
    have hceil : 2 / δ_uc ≤ (⌈2 / δ_uc⌉₊ : ℝ) := Nat.le_ceil (2 / δ_uc)
    have hm_ge : (⌈2 / δ_uc⌉₊ + 1 : ℕ) ≤ m := le_max_right _ _
    have hm_rge : ((⌈2 / δ_uc⌉₊ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have h2_lt : 2 / δ_uc < (m : ℝ) := by linarith
    rw [div_lt_iff₀ hm_pos]
    have hmul : 2 < δ_uc * (m : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp h2_lt
      linarith
    linarith
  have hBoxOsc : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      |p.1 - q.1| ≤ 1 / (m : ℝ) → |p.2 - q.2| ≤ 1 / (m : ℝ) →
      |f_μ p - f_μ q| < 1 / 8 := by
    intro p hp q hq h1 h2
    have hdist : dist p q < δ_uc := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le h1 h2) h1m_lt
    simpa [Real.dist_eq] using hδ_osc p hp q hq hdist
  have hGridMem : ∀ u : GridVert m, gridVertNom2D m u ∈ closedSquare2 1 := by
    intro u
    have hu1 : (u.1.val : ℝ) ≤ 2 * (m : ℝ) := by
      have : u.1.val ≤ 2 * m := Nat.le_of_lt_succ u.1.isLt
      exact_mod_cast this
    have hu2 : (u.2.val : ℝ) ≤ 2 * (m : ℝ) := by
      have : u.2.val ≤ 2 * m := Nat.le_of_lt_succ u.2.isLt
      exact_mod_cast this
    have h01 : 0 ≤ (u.1.val : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
    have h11 : (u.1.val : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]; linarith
    have h02 : 0 ≤ (u.2.val : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
    have h12 : (u.2.val : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]; linarith
    refine ⟨abs_le.mpr ⟨by dsimp [gridVertNom2D]; linarith, by dsimp [gridVertNom2D]; linarith⟩,
      abs_le.mpr ⟨by dsimp [gridVertNom2D]; linarith, by dsimp [gridVertNom2D]; linarith⟩⟩
  let Deep : Finset (GridVert m) :=
    @Finset.filter _ (fun u => f_μ (gridVertNom2D m u) ≤ 1 / 2)
      (Classical.decPred _) Finset.univ
  have hDeep_int : ∀ u ∈ Deep, ¬ isGridBdryVert m u := by
    intro u hu hBdry
    have hu_le : f_μ (gridVertNom2D m u) ≤ 1 / 2 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).2
    have hSq : gridVertNom2D m u ∈ closedSquare2 1 := hGridMem u
    have hMax1 : max (|(gridVertNom2D m u).1|) (|(gridVertNom2D m u).2|) = 1 := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      rcases hBdry with h10 | h1m | h20 | h2m
      · have hv : |(gridVertNom2D m u).1| = 1 := by
          dsimp [gridVertNom2D]; rw [h10]; norm_num
        rw [hv, max_eq_left hSq.2]
      · have hv : |(gridVertNom2D m u).1| = 1 := by
          dsimp [gridVertNom2D]; rw [h1m, Nat.cast_mul, Nat.cast_ofNat]
          rw [mul_div_cancel_right₀ _ hm_ne]; norm_num
        rw [hv, max_eq_left hSq.2]
      · have hv : |(gridVertNom2D m u).2| = 1 := by
          dsimp [gridVertNom2D]; rw [h20]; norm_num
        rw [hv, max_eq_right hSq.1]
      · have hv : |(gridVertNom2D m u).2| = 1 := by
          dsimp [gridVertNom2D]; rw [h2m, Nat.cast_mul, Nat.cast_ofNat]
          rw [mul_div_cancel_right₀ _ hm_ne]; norm_num
        rw [hv, max_eq_right hSq.1]
    obtain ⟨t_u, ht_u, hEq_u⟩ := hPerimSurj (gridVertNom2D m u) hSq hMax1
    have hf1 : f_μ (gridVertNom2D m u) = 1 := by
      dsimp only [f_μ]
      rw [← hEq_u, hG0_rim t_u ht_u]
      exact (hρ_id (γ t_u) (hγ_maps ht_u)).1
    linarith
  obtain ⟨N_D, geom_D, tris_of, cyc_of, comps, filled_of, holes_of,
    tris_int_of, tris_col_of, lam_bdry, hLam⟩ := hKuhn m Deep hm2 hDeep_int
  let S_sq : Set (Fin N_D → ℝ) := surf2Carrier N_D (tris_of Finset.univ)
  rcases hLam with ⟨hGeomInj, hGeomImg, hGeomBdry, hTrisA, _hCompsNodup, _hDeepNe,
    hCompsSub, hTopSpec, hCompSpec⟩
  have hCont_geom : Continuous geom_D := geom_D.continuous_of_finiteDimensional
  have hMaps_geom_Ssq : Set.MapsTo geom_D S_sq (closedSquare2 1) := by
    intro w hw; rw [← hGeomImg]; exact ⟨w, hw, rfl⟩
  let g_col : (Fin N_D → ℝ) → (Fin K₁.n → ℝ) := fun w => ρ_X (G₀ (geom_D w))
  have hGcol_on_nonDeep : ∀ A : Finset (GridVert m), Disjoint A Deep →
      ContinuousOn g_col (surf2Carrier N_D (tris_of A)) ∧
      Set.MapsTo g_col (surf2Carrier N_D (tris_of A)) S_all := by
    intro A hDisjA
    have hSub_Ssq : surf2Carrier N_D (tris_of A) ⊆ S_sq := (hTrisA A).2.1
    have hMaps_to_pos : Set.MapsTo (fun w => G₀ (geom_D w))
        (surf2Carrier N_D (tris_of A)) {y ∈ K₁.carrier | 0 < fc1sMu K₁ X₀₁ y} := by
      intro w hw
      have hw_sq : geom_D w ∈ closedSquare2 1 := hMaps_geom_Ssq (hSub_Ssq hw)
      refine ⟨hMaps_G0 hw_sq, ?_⟩
      obtain ⟨u, huA, hdx, hdy⟩ := (hTrisA A).2.2 w hw
      have hu_not : u ∉ Deep := Finset.disjoint_left.mp hDisjA huA
      have hu_gt : 1 / 2 < f_μ (gridVertNom2D m u) := by
        by_contra hle
        push_neg at hle
        exact hu_not ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, hle⟩)
      have hosc := hBoxOsc (geom_D w) hw_sq (gridVertNom2D m u) (hGridMem u) hdx hdy
      have hgt : 3 / 8 < f_μ (geom_D w) := by linarith [(abs_lt.mp hosc).1]
      dsimp only [f_μ] at hgt
      linarith
    have hCont_G0g : ContinuousOn (fun w => G₀ (geom_D w)) (surf2Carrier N_D (tris_of A)) :=
      hCont_G0.comp hCont_geom.continuousOn (fun w hw => hMaps_geom_Ssq (hSub_Ssq hw))
    exact ⟨hρ_cont.comp hCont_G0g hMaps_to_pos, hρ_maps.comp hMaps_to_pos⟩
  have hLoopCongr : ∀ {n_t : ℕ} {Y : Set (Fin n_t → ℝ)} {α₁ α₂ : ℝ → (Fin n_t → ℝ)},
      IsZHNullhomotopicLoopIn Y α₁ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, α₁ t = α₂ t) →
      IsZHNullhomotopicLoopIn Y α₂ := by
    rintro n_t Y α₁ α₂ ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndH⟩ hEq
    exact ⟨H, p₀, hp₀, hContH, hMapsH, hPerH,
      fun t ht => ⟨(hEndH t ht).1.trans (hEq t ht), (hEndH t ht).2⟩⟩
  let ω_U : Finset (GridVert m) → ℝ → (Fin N_D → ℝ) := fun U =>
    @dite _ (U ∈ comps) (Classical.propDecidable _)
      (fun hU => Classical.choose
        (hDiskCap N_D (tris_of (filled_of U)) (cyc_of (filled_of U))
          (hCompSpec U hU).1 (hCompSpec U hU).2.1))
      (fun _ => fun _ => 0)
  have hω_U_spec : ∀ U ∈ comps,
      ContinuousOn (ω_U U) (Set.Icc (0 : ℝ) 1) ∧
      ω_U U 0 = ω_U U 1 ∧
      ω_U U '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N_D (tris_of (filled_of U)) ∧
      surf2BdryCarrier N_D (tris_of (filled_of U)) ⊆ surf2Carrier N_D (tris_of (filled_of U)) ∧
      (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (f : (Fin N_D → ℝ) → (Fin n_t → ℝ)),
        IsZHNullhomotopicLoopIn Y (fun t => f (ω_U U t)) →
        ∃ G : (Fin N_D → ℝ) → (Fin n_t → ℝ),
          ContinuousOn G (surf2Carrier N_D (tris_of (filled_of U))) ∧
          Set.MapsTo G (surf2Carrier N_D (tris_of (filled_of U))) Y ∧
          ∀ w ∈ surf2BdryCarrier N_D (tris_of (filled_of U)), G w = f w) ∧
      (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (G : (Fin N_D → ℝ) → (Fin n_t → ℝ)),
        ContinuousOn G (surf2Carrier N_D (tris_of (filled_of U))) →
        Set.MapsTo G (surf2Carrier N_D (tris_of (filled_of U))) Y →
        IsZHNullhomotopicLoopIn Y (fun t => G (ω_U U t))) := by
    intro U hU
    have hEq : ω_U U = Classical.choose
        (hDiskCap N_D (tris_of (filled_of U)) (cyc_of (filled_of U))
          (hCompSpec U hU).1 (hCompSpec U hU).2.1) := by
      dsimp only [ω_U]; rw [dif_pos hU]
    rw [hEq]
    exact Classical.choose_spec
      (hDiskCap N_D (tris_of (filled_of U)) (cyc_of (filled_of U))
        (hCompSpec U hU).1 (hCompSpec U hU).2.1)
  let β_U : Finset (GridVert m) → ℝ → (Fin K₁.n → ℝ) := fun U t => g_col (ω_U U t)
  let E_comps : Finset (Finset (GridVert m)) :=
    @Finset.filter _ (fun U => ¬ IsZHNullhomotopicLoopIn S_all (β_U U))
      (Classical.decPred _) comps.toFinset
  have hE_ne : E_comps.Nonempty := by
    by_contra hE_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hE_emp
    have hAllNull : ∀ U ∈ comps, IsZHNullhomotopicLoopIn S_all (β_U U) := by
      intro U hU
      by_contra hNotNull
      have hInE : U ∈ E_comps :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨List.mem_toFinset.mpr hU, hNotNull⟩
      rw [hE_emp] at hInE
      exact Finset.notMem_empty U hInE
    let M_top := comps.filter
      (fun U => decide (∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U')))
    let W_ext := Finset.univ \ (M_top.foldr (fun U acc => filled_of U ∪ acc) ∅)
    rcases hTopSpec with ⟨hDisj_Wext, hDisj_Mtop, hInter_Mtop, hBdry_univ_sub, hSsq_union⟩
    have hCapTop : ∀ i : Fin M_top.length,
        ∃ G_i : (Fin N_D → ℝ) → (Fin K₁.n → ℝ),
          ContinuousOn G_i (surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt)))) ∧
          Set.MapsTo G_i (surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt)))) S_all ∧
          ∀ w ∈ surf2Carrier N_D (tris_of W_ext) ∩
              surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt))),
            G_i w = g_col w := by
      intro i
      let U := M_top[i.val]'i.isLt
      have hU_top : U ∈ M_top := List.getElem_mem _
      have hU_comps : U ∈ comps := (List.mem_filter.mp hU_top).1
      obtain ⟨G_i, hCont_Gi, hMaps_Gi, hBdry_Gi⟩ :=
        (hω_U_spec U hU_comps).2.2.2.2.1 K₁.n S_all g_col (hAllNull U hU_comps)
      refine ⟨G_i, hCont_Gi, hMaps_Gi, fun w hw => hBdry_Gi w ?_⟩
      rw [← hInter_Mtop U hU_top]
      exact ⟨hw.2, hw.1⟩
    obtain ⟨hCont_Wext, hMaps_Wext⟩ := hGcol_on_nonDeep W_ext hDisj_Wext
    obtain ⟨F_sq, hCont_Fsq, hMaps_Fsq, hFsq_on_Wext⟩ :=
      hPaste N_D K₁.n (Finset (GridVert m)) (tris_of Finset.univ) (tris_of W_ext)
        M_top (fun U => tris_of (filled_of U)) S_all g_col
        (fun i => Classical.choose (hCapTop i))
        hSsq_union hDisj_Mtop hCont_Wext hMaps_Wext
        (fun i => Classical.choose_spec (hCapTop i))
    obtain ⟨D_sq, _hCont_Dsq, _hMaps_Dsq, hDsq_eq, hDsq_null⟩ :=
      hSqGeomContr N_D K₁.n S_sq geom_D S_all F_sq
        (hTrisA Finset.univ).1 hGeomInj hGeomImg hCont_Fsq hMaps_Fsq
    apply hγ_ess
    refine hLoopCongr hDsq_null fun t ht => ?_
    have hp_mem : sqPerimParam 1 (8 * t) ∈
        {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} := hPerimMem t ht
    rw [← hGeomBdry] at hp_mem
    rcases hp_mem with ⟨w_t, hw_bdry, hgw_t⟩
    have hw_Wext : w_t ∈ surf2Carrier N_D (tris_of W_ext) := hBdry_univ_sub hw_bdry
    have hw_Ssq : w_t ∈ S_sq := (hTrisA W_ext).2.1 hw_Wext
    rw [← hgw_t, hDsq_eq w_t hw_Ssq, hFsq_on_Wext w_t hw_Wext]
    dsimp only [g_col]
    rw [hgw_t, hG0_rim t ht]
    exact (hρ_id (γ t) (hγ_maps ht)).2
  obtain ⟨U_star, hU_star_E, hU_star_min⟩ :=
    Finset.exists_min_image E_comps (fun U => (filled_of U).card) hE_ne
  have hU_star_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hU_star_E
  have hU_star_comps : U_star ∈ comps := List.mem_toFinset.mp hU_star_filt.1
  have hU_star_ess : ¬ IsZHNullhomotopicLoopIn S_all (β_U U_star) := hU_star_filt.2
  have hU_star_Deep : U_star ⊆ Deep := (hCompsSub U_star hU_star_comps).2.1
  let hs := holes_of U_star
  rcases hCompSpec U_star hU_star_comps with
    ⟨_hDisk_fill, _hWalk_fill, hBdry_fill_sub, _hHs_nodup, hDisj_hs, hFill_union,
     hHoleSpec, hComp_Cint, hComp_Ccol, hU_int_col, hCont_lam, hLam_Icc,
     hLam_int0, hLam_outer1, hLam_hole1, hCol_nonDeep⟩
  have hSub_Ustar_Ssq : surf2Carrier N_D (tris_of U_star) ⊆ S_sq := (hTrisA U_star).2.1
  have hMaps_Ustar_low : Set.MapsTo (fun w => G₀ (geom_D w))
      (surf2Carrier N_D (tris_of U_star)) {y ∈ K₁.carrier | fc1sMu K₁ X₀₁ y ≤ 5 / 8} := by
    intro w hw
    have hw_sq : geom_D w ∈ closedSquare2 1 := hMaps_geom_Ssq (hSub_Ustar_Ssq hw)
    refine ⟨hMaps_G0 hw_sq, ?_⟩
    obtain ⟨u, huU, hdx, hdy⟩ := (hTrisA U_star).2.2 w hw
    have huD : u ∈ Deep := hU_star_Deep huU
    have hu_le : f_μ (gridVertNom2D m u) ≤ 1 / 2 :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp huD).2
    have hosc := hBoxOsc (geom_D w) hw_sq (gridVertNom2D m u) (hGridMem u) hdx hdy
    have hlt : f_μ (geom_D w) < 5 / 8 := by linarith [(abs_lt.mp hosc).2]
    exact le_of_lt hlt
  let G_til0 : (Fin N_D → ℝ) → (Fin M_split.n → ℝ) := fun w => π_inv_low (G₀ (geom_D w))
  have hCont_Gtil0 : ContinuousOn G_til0 (surf2Carrier N_D (tris_of U_star)) :=
    hLow_cont.comp
      (hCont_G0.comp hCont_geom.continuousOn (fun w hw => hMaps_geom_Ssq (hSub_Ustar_Ssq hw)))
      hMaps_Ustar_low
  have hMaps_Gtil0 : Set.MapsTo G_til0 (surf2Carrier N_D (tris_of U_star)) M_split.carrier :=
    hLow_maps.comp hMaps_Ustar_low
  have hProj_Gtil0 : ∀ w ∈ surf2Carrier N_D (tris_of U_star), π_split (G_til0 w) = G₀ (geom_D w) :=
    fun w hw => hLow_inv _ (hMaps_Ustar_low hw).1 (hMaps_Ustar_low hw).2
  let G_til1 : (Fin N_D → ℝ) → (Fin M_split.n → ℝ) := fun w =>
    interp_split (lam_bdry U_star w) (G_til0 w)
  let C_int := surf2Carrier N_D (tris_int_of U_star)
  let C_col := surf2Carrier N_D (tris_col_of U_star)
  have hCint_sub : C_int ⊆ surf2Carrier N_D (tris_of U_star) := by
    rw [hU_int_col]; exact Set.subset_union_left
  have hCcol_sub : C_col ⊆ surf2Carrier N_D (tris_of U_star) := by
    rw [hU_int_col]; exact Set.subset_union_right
  have hCol_mu_pos : ∀ w ∈ C_col, 0 < fc1sMu K₁ X₀₁ (π_split (G_til0 w)) := by
    intro w hw
    have hw_U : w ∈ surf2Carrier N_D (tris_of U_star) := hCcol_sub hw
    have hw_sq : geom_D w ∈ closedSquare2 1 := hMaps_geom_Ssq (hSub_Ustar_Ssq hw_U)
    obtain ⟨u₀, hu₀_not, hdx, hdy⟩ := hCol_nonDeep w hw
    have hu₀_gt : 1 / 2 < f_μ (gridVertNom2D m u₀) := by
      by_contra hle
      push_neg at hle
      exact hu₀_not ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u₀, hle⟩)
    have hosc := hBoxOsc (geom_D w) hw_sq (gridVertNom2D m u₀) (hGridMem u₀) hdx hdy
    have hgt : 3 / 8 < f_μ (geom_D w) := by linarith [(abs_lt.mp hosc).1]
    rw [hProj_Gtil0 w hw_U]
    dsimp only [f_μ] at hgt
    linarith
  have hCont_Gtil1_int : ContinuousOn G_til1 C_int := by
    refine (hCont_Gtil0.mono hCint_sub).congr fun w hw => ?_
    dsimp only [G_til1]
    rw [hLam_int0 w hw, hInt_0]
  have hCont_Gtil1_col : ContinuousOn G_til1 C_col := by
    refine hInt_cont.comp ((hCont_lam.mono hCcol_sub).prodMk (hCont_Gtil0.mono hCcol_sub)) ?_
    intro w hw
    exact ⟨hLam_Icc w (hCcol_sub hw), hMaps_Gtil0 (hCcol_sub hw), hCol_mu_pos w hw⟩
  have hCont_Gtil1 : ContinuousOn G_til1 (surf2Carrier N_D (tris_of U_star)) := by
    rw [hU_int_col]
    exact hCont_Gtil1_int.union_of_isClosed hCont_Gtil1_col hComp_Cint.isClosed hComp_Ccol.isClosed
  have hMaps_Gtil1 : Set.MapsTo G_til1 (surf2Carrier N_D (tris_of U_star)) M_split.carrier := by
    rw [hU_int_col]
    rintro w (hw | hw)
    · dsimp only [G_til1]; rw [hLam_int0 w hw, hInt_0]; exact hMaps_Gtil0 (hCint_sub hw)
    · exact hInt_maps _ (hLam_Icc w (hCcol_sub hw)) _ (hMaps_Gtil0 (hCcol_sub hw)) (hCol_mu_pos w hw)
  have hGtil1_at_one : ∀ w ∈ surf2Carrier N_D (tris_of U_star), lam_bdry U_star w = 1 →
      G_til1 w ∈ S_side_all (-1) ∪ S_side_all 1 ∧ π_split (G_til1 w) = g_col w := by
    intro w hw hlam1
    have hw_col : w ∈ C_col := by
      have hw_u : w ∈ C_int ∪ C_col := hU_int_col ▸ hw
      rcases hw_u with hw_i | hw_c
      · exfalso; have h0 := hLam_int0 w hw_i; linarith
      · exact hw_c
    obtain ⟨hSide, hCoord⟩ := hInt_1 (G_til0 w) (hMaps_Gtil0 hw) (hCol_mu_pos w hw_col)
    have hEq1 : G_til1 w = interp_split 1 (G_til0 w) := by dsimp only [G_til1]; rw [hlam1]
    rw [hEq1]
    refine ⟨hSide, ?_⟩
    ext i
    rw [hCoord i, hProj_Gtil0 w hw]
    exact (hρ_eq (G₀ (geom_D w)) i).symm
  have hHoleCaps : ∀ idx : Fin hs.length,
      ∃ F_til_H : (Fin N_D → ℝ) → (Fin M_split.n → ℝ),
        ContinuousOn F_til_H (surf2Carrier N_D (tris_of (hs[idx.val]'idx.isLt))) ∧
        Set.MapsTo F_til_H (surf2Carrier N_D (tris_of (hs[idx.val]'idx.isLt))) M_split.carrier ∧
        ∀ w ∈ surf2Carrier N_D (tris_of U_star) ∩
            surf2Carrier N_D (tris_of (hs[idx.val]'idx.isLt)),
          F_til_H w = G_til1 w := by
    intro idx
    let H := hs[idx.val]'idx.isLt
    have hH_mem : H ∈ hs := List.getElem_mem _
    let M_H := comps.filter (fun U' =>
      decide (U' ⊆ H ∧ ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'')))
    let W_H := H \ (M_H.foldr (fun U' acc => filled_of U' ∪ acc) ∅)
    rcases hHoleSpec H hH_mem with
      ⟨hDisk_H, hWalk_H, hInter_UH, _hDisj_HBdry, hCard_MH,
       hDisj_WH, hDisj_MH, hInter_MH, hBdry_H_sub, hH_union⟩
    have hCapMH : ∀ j : Fin M_H.length,
        ∃ C_j : (Fin N_D → ℝ) → (Fin K₁.n → ℝ),
          ContinuousOn C_j (surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt)))) ∧
          Set.MapsTo C_j (surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt)))) S_all ∧
          ∀ w ∈ surf2Carrier N_D (tris_of W_H) ∩
              surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt))),
            C_j w = g_col w := by
      intro j
      let U' := M_H[j.val]'j.isLt
      have hU'_MH : U' ∈ M_H := List.getElem_mem _
      have hU'_comps : U' ∈ comps := (List.mem_filter.mp hU'_MH).1
      have hU'_lt : (filled_of U').card < (filled_of U_star).card := hCard_MH U' hU'_MH
      have hU'_null : IsZHNullhomotopicLoopIn S_all (β_U U') := by
        by_contra hNotNull
        have hInE : U' ∈ E_comps :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨List.mem_toFinset.mpr hU'_comps, hNotNull⟩
        exact absurd (hU_star_min U' hInE) (not_le.mpr hU'_lt)
      obtain ⟨C_j, hCont_Cj, hMaps_Cj, hBdry_Cj⟩ :=
        (hω_U_spec U' hU'_comps).2.2.2.2.1 K₁.n S_all g_col hU'_null
      refine ⟨C_j, hCont_Cj, hMaps_Cj, fun w hw => hBdry_Cj w ?_⟩
      rw [← hInter_MH U' hU'_MH]
      exact ⟨hw.2, hw.1⟩
    obtain ⟨hCont_WH, hMaps_WH⟩ := hGcol_on_nonDeep W_H hDisj_WH
    obtain ⟨F_H, hCont_FH, hMaps_FH, hFH_on_WH⟩ :=
      hPaste N_D K₁.n (Finset (GridVert m)) (tris_of H) (tris_of W_H)
        M_H (fun U' => tris_of (filled_of U')) S_all g_col
        (fun j => Classical.choose (hCapMH j))
        hH_union hDisj_MH hCont_WH hMaps_WH
        (fun j => Classical.choose_spec (hCapMH j))
    let B_H := surf2BdryCarrier N_D (tris_of H)
    obtain ⟨ω_H, hCont_ωH, _hωH_01, hImg_ωH, _⟩ := hDiskCap N_D (tris_of H) (cyc_of H) hDisk_H hWalk_H
    have hBH_ne : B_H.Nonempty := by
      dsimp only [B_H]; rw [← hImg_ωH]; exact ⟨ω_H 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hBH_pre : IsPreconnected B_H := by
      dsimp only [B_H]; rw [← hImg_ωH]; exact isPreconnected_Icc.image ω_H hCont_ωH
    have hBH_sub_U : B_H ⊆ surf2Carrier N_D (tris_of U_star) := by
      dsimp only [B_H]; rw [← hInter_UH]; exact Set.inter_subset_left
    have hMaps_BH_sides : Set.MapsTo G_til1 B_H (S_side_all (-1) ∪ S_side_all 1) :=
      fun w hw => (hGtil1_at_one w (hBH_sub_U hw) (hLam_hole1 H hH_mem w hw)).1
    obtain ⟨_C_H, _hCH, ε_H, hε_H, hMaps_BH_comp, hSub_CH_side⟩ :=
      hClassifyRim N_D B_H G_til1 hBH_ne hBH_pre (hCont_Gtil1.mono hBH_sub_U) hMaps_BH_sides
    obtain ⟨hCont_σH, hMaps_σH, hSide_sub_M, hInv_σH⟩ := hSideLift ε_H hε_H
    refine ⟨fun w => σ_side_lift ε_H (F_H w),
      hCont_σH.comp hCont_FH hMaps_FH,
      fun w hw => hSide_sub_M (hMaps_σH (hMaps_FH hw)),
      fun w hw => ?_⟩
    have hw_BH : w ∈ B_H := by dsimp only [B_H]; rwa [← hInter_UH]
    have hw_WH : w ∈ surf2Carrier N_D (tris_of W_H) := hBdry_H_sub hw_BH
    have hFH_eq : F_H w = π_split (G_til1 w) := by
      rw [hFH_on_WH w hw_WH]
      exact (hGtil1_at_one w hw.1 (hLam_hole1 H hH_mem w hw_BH)).2.symm
    have hG1_side : G_til1 w ∈ S_side_all ε_H := hSub_CH_side (hMaps_BH_comp hw_BH)
    dsimp only
    rw [hFH_eq, hInv_σH (G_til1 w) hG1_side]
  obtain ⟨H_hat, hCont_Hhat, hMaps_Hhat, hHhat_on_U⟩ :=
    hPaste N_D M_split.n (Finset (GridVert m))
      (tris_of (filled_of U_star)) (tris_of U_star)
      hs tris_of M_split.carrier G_til1
      (fun idx => Classical.choose (hHoleCaps idx))
      hFill_union hDisj_hs hCont_Gtil1 hMaps_Gtil1
      (fun idx => Classical.choose_spec (hHoleCaps idx))
  obtain ⟨hCont_ωstar, hClosed_ωstar, hImg_ωstar, hBstar_sub_fill, _, hContr_ωstar⟩ :=
    hω_U_spec U_star hU_star_comps
  let B_star := surf2BdryCarrier N_D (tris_of (filled_of U_star))
  have hBstar_sub_U : B_star ⊆ surf2Carrier N_D (tris_of U_star) :=
    fun w hw => (hBdry_fill_sub hw).1
  have hBstar_ne : B_star.Nonempty := by
    dsimp only [B_star]; rw [← hImg_ωstar]; exact ⟨ω_U U_star 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hBstar_pre : IsPreconnected B_star := by
    dsimp only [B_star]; rw [← hImg_ωstar]; exact isPreconnected_Icc.image (ω_U U_star) hCont_ωstar
  have hMaps_Bstar_sides : Set.MapsTo H_hat B_star (S_side_all (-1) ∪ S_side_all 1) := by
    intro w hw
    rw [hHhat_on_U w (hBstar_sub_U hw)]
    exact (hGtil1_at_one w (hBstar_sub_U hw) (hLam_outer1 w hw)).1
  obtain ⟨C_star, hC_star, ε_star, hε_star, hMaps_Bstar_comp, _⟩ :=
    hClassifyRim N_D B_star H_hat hBstar_ne hBstar_pre
      (hCont_Hhat.mono hBstar_sub_fill) hMaps_Bstar_sides
  let γ₀ : ℝ → (Fin M_split.n → ℝ) := fun t => H_hat (ω_U U_star t)
  have hMaps_ωstar_B : Set.MapsTo (ω_U U_star) (Set.Icc (0 : ℝ) 1) B_star := by
    intro t ht; dsimp only [B_star]; rw [← hImg_ωstar]; exact ⟨t, ht, rfl⟩
  refine ⟨C_star, ε_star, γ₀, hC_star, hε_star,
    hCont_Hhat.comp hCont_ωstar (fun t ht => hBstar_sub_fill (hMaps_ωstar_B ht)),
    congrArg H_hat hClosed_ωstar,
    hMaps_Bstar_comp.comp hMaps_ωstar_B,
    hContr_ωstar M_split.n M_split.carrier H_hat hCont_Hhat hMaps_Hhat,
    ?_⟩
  intro hNull0
  have hNullProj := hProjNull C_star hC_star ε_star hε_star γ₀ hNull0
  apply hU_star_ess
  refine hLoopCongr hNullProj fun t ht => ?_
  have hw_B : ω_U U_star t ∈ B_star := hMaps_ωstar_B ht
  have hw_U : ω_U U_star t ∈ surf2Carrier N_D (tris_of U_star) := hBstar_sub_U hw_B
  dsimp only [Function.comp_apply, γ₀, β_U]
  rw [hHhat_on_U _ hw_U]
  exact (hGtil1_at_one _ hw_U (hLam_outer1 _ hw_B)).2

