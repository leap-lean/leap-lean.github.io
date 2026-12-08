import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part080
import Submission.ConwayDiagram.ZeroHandle.Part123

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ad_slab_torus_bdry_cycles_and_y2_uniqueness : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      ∀ (M : ZHCombMan3)
        (ι_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_M_m T_M_p S_mid_M : Set (Fin M.n → ℝ))
        (v_r2_M v_r3_M : Fin 4 → Fin M.n)
        (X : Finset (Fin M.n))
        (ψ_M y₂_M : (Fin M.n → ℝ) → AddCircle (1 : ℝ))
        (oriTrisX : List (Fin M.n × Fin M.n × Fin M.n)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          M ι_M T_M_m T_M_p S_mid_M v_r2_M v_r3_M X ψ_M y₂_M →
        oriTrisX.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = fc1SurfTris M X →
        (∀ q₁ ∈ oriTrisX, ∀ q₂ ∈ oriTrisX, q₁ ≠ q₂ →
          ∀ u v : Fin M.n,
            ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true)) →
        (let trisX := fc1SurfTris M X
         (∀ C₁ ∈ fc1SurfComps M X, ∀ C₂ ∈ fc1SurfComps M X,
           (surf2BdryEdges M.n (trisX.filter (fun f => decide (f ⊆ C₁)))).Nonempty →
           (surf2BdryEdges M.n (trisX.filter (fun f => decide (f ⊆ C₂)))).Nonempty →
           C₁ = C₂) ∧
         (∀ C ∈ fc1SurfComps M X,
           let trisC := trisX.filter (fun f => decide (f ⊆ C))
           let E_b := surf2BdryEdges M.n trisC
           E_b.Nonempty →
           ∃ (V_m V_p : Finset (Fin M.n)) (L_m L_p : List (Finset (Fin M.n))),
             V_m.Nonempty ∧
             V_p.Nonempty ∧
             Disjoint V_m V_p ∧
             V_m ∪ V_p = E_b.biUnion id ∧
             (∀ e ∈ E_b, e ⊆ V_m ∨ e ⊆ V_p) ∧
             (∀ e : Finset (Fin M.n), e ∈ L_m ↔ (e ∈ E_b ∧ e ⊆ V_m)) ∧
             (∀ e : Finset (Fin M.n), e ∈ L_p ↔ (e ∈ E_b ∧ e ⊆ V_p)) ∧
             IsSimpleGraphConn V_m L_m ∧
             IsSimpleGraphConn V_p L_p)) :=
by
  have hPillar1 : ∀ (n_W : ℕ) (M : ZHCombMan3)
      (ι_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin n_W → ℝ))
      (X₁ : Set (Fin n_W → ℝ))
      (g_slab : (Fin n_W → ℝ) → Torus3)
      (g_slab_inv : Torus3 → (Fin n_W → ℝ))
      (T_lid : Set (Fin M.n → ℝ))
      (x₀_val c₁ : ℝ)
      (ψ_M y₂_M : (Fin M.n → ℝ) → AddCircle (1 : ℝ)),
      Set.InjOn ι_M M.carrier →
      (∀ w ∈ X₁, g_slab_inv (g_slab w) = w) →
      IsClosed T_lid →
      T_lid ⊆ M.carrier →
      ι_M '' T_lid ⊆ X₁ →
      |x₀_val| ≤ 1 / 2 →
      g_slab '' (ι_M '' T_lid) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = x₀_val} →
      ContinuousOn ψ_M M.carrier →
      ContinuousOn y₂_M M.carrier →
      (∀ w ∈ T_lid, (QuotientAddGroup.mk x₀_val, (ψ_M w, y₂_M w)) = g_slab (ι_M w)) →
      let B_lid := {w : Fin M.n → ℝ | w ∈ T_lid ∧ ψ_M w = QuotientAddGroup.mk c₁}
      B_lid.Nonempty ∧
      IsPreconnected B_lid ∧
      ∀ Φ : Fin M.n → ℝ,
        ¬ (∀ w ∈ B_lid, QuotientAddGroup.mk (∑ i : Fin M.n, w i * Φ i) = y₂_M w) := by
    classical
    intro n_W M ι_M X₁ g_slab g_slab_inv T_lid x₀_val c₁ ψ_M y₂_M
      hInj_ιM hLeft_g hCl_lid hSub_lid hImg_X1 hx₀ hImg_lid hCont_ψ hCont_y2 hSlab B_lid
    have hClosedSimp : ∀ s : Finset (Fin M.n), IsClosed (zhSimplexCarrier M.n s) := by
      intro s
      have hEq : zhSimplexCarrier M.n s =
          (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
          (⋂ i : Fin M.n, ⋂ (_ : i ∉ s), {w : Fin M.n → ℝ | w i = 0}) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hCompSimp : ∀ s : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n s) := by
      intro s
      refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin M.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
        (hClosedSimp s) ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M.n, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hCompCarr : IsCompact M.carrier := by
      have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
        ext w
        simp [ZHCombMan3.carrier]
      rw [hEq]
      exact M.tets.toFinset.isCompact_biUnion fun t _ => hCompSimp (zhTetFinset t)
    have hCompLid : IsCompact T_lid :=
      IsCompact.of_isClosed_subset hCompCarr hCl_lid hSub_lid
    have : CompactSpace ↥T_lid := isCompact_iff_compactSpace.mp hCompLid
    let F_lid : ↥T_lid → wtTorus2 := fun w => (ψ_M w.1, y₂_M w.1)
    have hCont_F : Continuous F_lid :=
      ((hCont_ψ.mono hSub_lid).comp_continuous continuous_subtype_val (fun w => w.2)).prodMk
        ((hCont_y2.mono hSub_lid).comp_continuous continuous_subtype_val (fun w => w.2))
    have hInj_F : Function.Injective F_lid := by
      intro w₁ w₂ hEq
      have hgEq : g_slab (ι_M w₁.1) = g_slab (ι_M w₂.1) := by
        rw [← hSlab w₁.1 w₁.2, ← hSlab w₂.1 w₂.2]
        exact congrArg (Prod.mk (QuotientAddGroup.mk x₀_val)) hEq
      have hι1 : ι_M w₁.1 ∈ X₁ := hImg_X1 (Set.mem_image_of_mem _ w₁.2)
      have hι2 : ι_M w₂.1 ∈ X₁ := hImg_X1 (Set.mem_image_of_mem _ w₂.2)
      have hιEq : ι_M w₁.1 = ι_M w₂.1 := by
        calc ι_M w₁.1 = g_slab_inv (g_slab (ι_M w₁.1)) := (hLeft_g _ hι1).symm
          _ = g_slab_inv (g_slab (ι_M w₂.1)) := by rw [hgEq]
          _ = ι_M w₂.1 := hLeft_g _ hι2
      exact Subtype.ext (hInj_ιM (hSub_lid w₁.2) (hSub_lid w₂.2) hιEq)
    have hRepIcc : ∀ a : AddCircle (1 : ℝ), ∃ u : ℝ, |u| ≤ 1 / 2 ∧ QuotientAddGroup.mk u = a := by
      intro a
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
      let k : ℤ := Int.floor (r + 1 / 2)
      let u : ℝ := r - (k : ℝ)
      have hlo : (k : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
      have hhi : r + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
      refine ⟨u, abs_le.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩, ?_⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨k, by dsimp [u]; simp [zsmul_eq_mul]⟩
    have hSurj_F : Function.Surjective F_lid := by
      rintro ⟨a, b⟩
      obtain ⟨u₁, hu₁, ha⟩ := hRepIcc a
      obtain ⟨u₂, hu₂, hb⟩ := hRepIcc b
      let x : R3 := BraidClosure.mkR3 x₀_val u₁ u₂
      have hx_cube : x ∈ closedCube3 (1 / 2) ∧ x 0 = x₀_val := by
        refine ⟨fun i => ?_, by simp [x, BraidClosure.mkR3]⟩
        fin_cases i
        · simpa [x, BraidClosure.mkR3] using hx₀
        · simpa [x, BraidClosure.mkR3] using hu₁
        · simpa [x, BraidClosure.mkR3] using hu₂
      have hproj_mem : torus3Proj x ∈ g_slab '' (ι_M '' T_lid) := by
        rw [hImg_lid]
        exact Set.mem_image_of_mem _ hx_cube
      have hproj_eq : torus3Proj x = (QuotientAddGroup.mk x₀_val, (a, b)) := by
        simp [torus3Proj, x, BraidClosure.mkR3, ha, hb]
      rw [hproj_eq] at hproj_mem
      rcases hproj_mem with ⟨_, ⟨w, hw, rfl⟩, hgw⟩
      refine ⟨⟨w, hw⟩, ?_⟩
      have hpair := (hSlab w hw).trans hgw
      exact (Prod.mk.inj hpair).2
    let e_lid : ↥T_lid ≃ wtTorus2 := Equiv.ofBijective F_lid ⟨hInj_F, hSurj_F⟩
    have hCont_esymm : Continuous e_lid.symm :=
      hCont_F.continuous_symm_of_equiv_compact_to_t2
    let γ : ℝ → (Fin M.n → ℝ) :=
      fun t => (e_lid.symm (QuotientAddGroup.mk c₁, QuotientAddGroup.mk t)).1
    have hCont_γ : Continuous γ :=
      continuous_subtype_val.comp (hCont_esymm.comp (continuous_const.prodMk continuous_quotient_mk'))
    have hF_γ : ∀ t : ℝ, F_lid (e_lid.symm (QuotientAddGroup.mk c₁, QuotientAddGroup.mk t)) =
        (QuotientAddGroup.mk c₁, QuotientAddGroup.mk t) :=
      fun t => e_lid.apply_symm_apply _
    have hγ_mem : ∀ t : ℝ, γ t ∈ B_lid := by
      intro t
      exact ⟨(e_lid.symm _).2, (Prod.mk.inj (hF_γ t)).1⟩
    have hγ_y2 : ∀ t : ℝ, y₂_M (γ t) = QuotientAddGroup.mk t :=
      fun t => (Prod.mk.inj (hF_γ t)).2
    have hBlid_eq : B_lid = γ '' Set.univ := by
      ext w
      constructor
      · rintro ⟨hw_lid, hw_ψ⟩
        obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y₂_M w)
        refine ⟨t, trivial, ?_⟩
        have he : e_lid ⟨w, hw_lid⟩ = (QuotientAddGroup.mk c₁, QuotientAddGroup.mk t) :=
          Prod.ext hw_ψ ht.symm
        exact congrArg Subtype.val ((e_lid.symm_apply_eq.mpr he.symm))
      · rintro ⟨t, _, rfl⟩
        exact hγ_mem t
    refine ⟨⟨γ 0, hγ_mem 0⟩, ?_, ?_⟩
    · rw [hBlid_eq]
      exact isPreconnected_univ.image γ hCont_γ.continuousOn
    · intro Φ hLift
      let g : ℝ → ℝ := fun t => t - ∑ i : Fin M.n, (γ t) i * Φ i
      have hCont_g : Continuous g :=
        continuous_id.sub (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hCont_γ).mul continuous_const)
      have hInt_g : ∀ t : ℝ, ∃ k : ℤ, (k : ℝ) = g t := by
        intro t
        have hmk_eq : (QuotientAddGroup.mk (∑ i : Fin M.n, (γ t) i * Φ i) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk t := by
          rw [hLift (γ t) (hγ_mem t), hγ_y2 t]
        have hzero : (QuotientAddGroup.mk (g t) : AddCircle (1 : ℝ)) = 0 := by
          dsimp only [g]
          rw [QuotientAddGroup.mk_sub, hmk_eq, sub_self]
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
        rcases hzero with ⟨k, hk⟩
        exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
      have hmk10 : (QuotientAddGroup.mk (1 : ℝ) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (0 : ℝ) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by simp⟩
      have hγ10 : γ 1 = γ 0 := by
        dsimp only [γ]
        rw [hmk10]
      have hg10 : g 1 = g 0 + 1 := by
        dsimp only [g]
        rw [hγ10]
        ring
      obtain ⟨k₀, hk₀⟩ := hInt_g 0
      have hmem_half : (k₀ : ℝ) + 1 / 2 ∈ Set.Icc (g 0) (g 1) := by
        exact ⟨by linarith, by linarith⟩
      have hmem_img := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hCont_g.continuousOn hmem_half
      rcases hmem_img with ⟨t_star, _, hgt⟩
      obtain ⟨k_star, hk_star⟩ := hInt_g t_star
      have hreal_eq : ((2 * k_star : ℤ) : ℝ) = ((2 * k₀ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have hint_eq : 2 * k_star = 2 * k₀ + 1 := Int.cast_inj.mp hreal_eq
      omega
  have hPillar2 : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n))
      (T_M_m T_M_p : Set (Fin M.n → ℝ))
      (c₁ : ℝ) (ψ_M : (Fin M.n → ℝ) → AddCircle (1 : ℝ)),
      IsClosed T_M_m →
      IsClosed T_M_p →
      Disjoint T_M_m T_M_p →
      T_M_m ⊆ M.bdryCarrier →
      T_M_p ⊆ M.bdryCarrier →
      {w : Fin M.n → ℝ | w ∈ T_M_m ∧ ψ_M w = QuotientAddGroup.mk c₁}.Nonempty →
      IsPreconnected {w : Fin M.n → ℝ | w ∈ T_M_m ∧ ψ_M w = QuotientAddGroup.mk c₁} →
      {w : Fin M.n → ℝ | w ∈ T_M_p ∧ ψ_M w = QuotientAddGroup.mk c₁}.Nonempty →
      IsPreconnected {w : Fin M.n → ℝ | w ∈ T_M_p ∧ ψ_M w = QuotientAddGroup.mk c₁} →
      surf2Verts M.n (fc1SurfTris M X) = X →
      (∀ w ∈ M.carrier,
        ψ_M w = QuotientAddGroup.mk c₁ ↔ w ∈ surf2Carrier M.n (fc1SurfTris M X)) →
      (∀ v ∈ X,
        (∃ f_b : Finset (Fin M.n), M.isBdryFace f_b ∧ v ∈ f_b) ↔
          ∃ e ∈ surf2BdryEdges M.n (fc1SurfTris M X), v ∈ e) →
      (∀ e : Finset (Fin M.n), e.card = 2 → e ⊆ X →
        ((∃ f_b : Finset (Fin M.n), M.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges M.n (fc1SurfTris M X))) →
      (∀ w ∈ surf2BdryCarrier M.n (fc1SurfTris M X), w ∈ T_M_m ∪ T_M_p) →
      (∀ f ∈ fc1SurfTris M X, ¬ M.isBdryFace f) →
      let trisX := fc1SurfTris M X
      let E_all := surf2BdryEdges M.n trisX
      let B_m := {w : Fin M.n → ℝ | w ∈ T_M_m ∧ ψ_M w = QuotientAddGroup.mk c₁}
      ∃ (V_m V_p C_m C_p : Finset (Fin M.n)) (E_m E_p : Finset (Finset (Fin M.n))),
        V_m.Nonempty ∧
        V_p.Nonempty ∧
        Disjoint V_m V_p ∧
        V_m ∪ V_p = E_all.biUnion id ∧
        (∀ e ∈ E_all, e ⊆ V_m ∨ e ⊆ V_p) ∧
        E_m = E_all.filter (fun e => e ⊆ V_m) ∧
        E_p = E_all.filter (fun e => e ⊆ V_p) ∧
        V_m = E_m.biUnion id ∧
        B_m = (⋃ e ∈ E_m, simplexCarrier M.n e) ∧
        IsSimpleGraphConn V_m E_m.toList ∧
        IsSimpleGraphConn V_p E_p.toList ∧
        C_m ∈ fc1SurfComps M X ∧ V_m ⊆ C_m ∧
        C_p ∈ fc1SurfComps M X ∧ V_p ⊆ C_p ∧
        (∀ C ∈ fc1SurfComps M X,
          C ⊆ X ∧
          (∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C) ∧
          surf2BdryEdges M.n (trisX.filter (fun f => decide (f ⊆ C))) =
            E_all.filter (fun e => e ⊆ C)) ∧
        (∀ C₁ ∈ fc1SurfComps M X, ∀ C₂ ∈ fc1SurfComps M X, C₁ ≠ C₂ → Disjoint C₁ C₂) := by
    clear hPillar1
    classical
    intro M X T_M_m T_M_p c₁ ψ_M
      hCl_m hCl_p hDisj_mp hSub_m_bdry hSub_p_bdry
      hBm_ne hBm_pre hBp_ne hBp_pre
      hSurfVerts hZeroSet hBdryVertIff hBdryEdgeIff hBdryCarrSub hNotBdryFace
      trisX E_all B_m
    let B_p : Set (Fin M.n → ℝ) := {w : Fin M.n → ℝ | w ∈ T_M_p ∧ ψ_M w = QuotientAddGroup.mk c₁}
    have hRTSymm : ∀ {R : Fin M.n → Fin M.n → Prop},
        (∀ a b, R a b → R b a) →
        ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
      intro R hsym u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact (Relation.ReflTransGen.single (hsym _ _ hab)).trans ih
    have hRTMono : ∀ {R Q : Fin M.n → Fin M.n → Prop},
        (∀ a b, R a b → Q a b) →
        ∀ {u v}, Relation.ReflTransGen R u v → Relation.ReflTransGen Q u v := by
      intro R Q himp u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact ih.tail (himp _ _ hab)
    have hBdrySubCarr : M.bdryCarrier ⊆ M.carrier := by
      rintro w ⟨f_b, ⟨_, hlen⟩, hw_fb⟩
      have hne : M.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp at hlen
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
      rcases List.mem_filter.mp ht with ⟨ht_mem, hsub_dec⟩
      have hsub : f_b ⊆ zhTetFinset t := of_decide_eq_true hsub_dec
      exact ⟨t, ht_mem, hw_fb.1, hw_fb.2.1, fun i hi => hw_fb.2.2 i (fun hif => hi (hsub hif))⟩
    have hClosedSimp : ∀ s : Finset (Fin M.n), IsClosed (simplexCarrier M.n s) := by
      intro s
      have hEq : simplexCarrier M.n s =
          (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
          (⋂ i : Fin M.n, ⋂ (_ : i ∉ s), {w : Fin M.n → ℝ | w i = 0}) := by
        ext w
        simp [simplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hConvSimp : ∀ s : Finset (Fin M.n), Convex ℝ (simplexCarrier M.n s) := by
      intro s x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hx.2.1, hy.2.1]
        linarith
      · simp [hx.2.2 i hi, hy.2.2 i hi]
    have hSingleSimp : ∀ (s : Finset (Fin M.n)) {v : Fin M.n},
        v ∈ s → Pi.single v (1 : ℝ) ∈ simplexCarrier M.n s := by
      intro s v hv
      refine ⟨fun i => ?_, ?_, fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hi hv) 1⟩
      · by_cases h : i = v <;> simp [h]
      · simp
    have hMonoSimp : ∀ {s₁ s₂ : Finset (Fin M.n)},
        s₁ ⊆ s₂ → simplexCarrier M.n s₁ ⊆ simplexCarrier M.n s₂ := by
      intro s₁ s₂ hsub w hw
      exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hi1 => hi (hsub hi1))⟩
    have hTriSubX : ∀ f ∈ trisX, f ⊆ X ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
      intro f hf
      rcases List.mem_filter.mp hf with ⟨hf_pow, ht_dec⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hfX, hf3⟩
      exact ⟨hfX, hf3, of_decide_eq_true ht_dec⟩
    have hBdryCarrEq : surf2BdryCarrier M.n trisX = B_m ∪ B_p := by
      ext w
      constructor
      · intro hw
        have hw_mp : w ∈ T_M_m ∪ T_M_p := hBdryCarrSub w hw
        have hw_carr : w ∈ M.carrier := by
          rcases hw_mp with hm | hp
          · exact hBdrySubCarr (hSub_m_bdry hm)
          · exact hBdrySubCarr (hSub_p_bdry hp)
        rcases hw with ⟨e, he_bdry, hw_e⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.2 with ⟨f, hf, hef⟩
        have hw_surf : w ∈ surf2Carrier M.n trisX := ⟨f, hf, hMonoSimp hef hw_e⟩
        have hψ : ψ_M w = QuotientAddGroup.mk c₁ := (hZeroSet w hw_carr).mpr hw_surf
        rcases hw_mp with hm | hp
        · exact Or.inl ⟨hm, hψ⟩
        · exact Or.inr ⟨hp, hψ⟩
      · intro hw_union
        have hw_bdry : w ∈ M.bdryCarrier ∧ ψ_M w = QuotientAddGroup.mk c₁ := by
          rcases hw_union with ⟨hm, hψ⟩ | ⟨hp, hψ⟩
          · exact ⟨hSub_m_bdry hm, hψ⟩
          · exact ⟨hSub_p_bdry hp, hψ⟩
        have hw_carr : w ∈ M.carrier := hBdrySubCarr hw_bdry.1
        have hw_surf : w ∈ surf2Carrier M.n trisX := (hZeroSet w hw_carr).mp hw_bdry.2
        rcases hw_bdry.1 with ⟨f_b, hfb, hw_fb⟩
        rcases hw_surf with ⟨f_s, hfs, hw_fs⟩
        have hfs_X : f_s ⊆ X := (hTriSubX f_s hfs).1
        let S : Finset (Fin M.n) := Finset.univ.filter (fun i => w i ≠ 0)
        have hS_ne : S.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hall0 : ∀ i : Fin M.n, w i = 0 := by
            intro i
            by_contra hne
            have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
            rw [hEmpty] at hi
            exact Finset.notMem_empty i hi
          have hsum0 : ∑ i : Fin M.n, w i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
          linarith [hw_fb.2.1]
        have hS_sub : S ⊆ f_b ∩ X := by
          intro i hi
          have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hifb : i ∈ f_b := by
            by_contra hnifb
            exact hwi (hw_fb.2.2 i hnifb)
          have hifs : i ∈ f_s := by
            by_contra hnifs
            exact hwi (hw_fs.2.2 i hnifs)
          exact Finset.mem_inter.mpr ⟨hifb, hfs_X hifs⟩
        have hw_of_S : ∀ A : Finset (Fin M.n), S ⊆ A → w ∈ simplexCarrier M.n A := by
          intro A hSA
          refine ⟨hw_fs.1, hw_fs.2.1, fun i hiA => ?_⟩
          by_contra hne
          exact hiA (hSA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        have hcard_lo : 1 ≤ (f_b ∩ X).card :=
          le_trans (Finset.one_le_card.mpr hS_ne) (Finset.card_le_card hS_sub)
        have hcard_hi : (f_b ∩ X).card ≤ 3 := by
          calc (f_b ∩ X).card ≤ f_b.card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := hfb.1
        have hcases : (f_b ∩ X).card = 1 ∨ (f_b ∩ X).card = 2 ∨ (f_b ∩ X).card = 3 := by omega
        rcases hcases with hc1 | hc2 | hc3
        · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
          have hv_in : v ∈ f_b ∩ X := by rw [hv_eq]; exact Finset.mem_singleton_self v
          rcases Finset.mem_inter.mp hv_in with ⟨hv_fb, hv_X⟩
          obtain ⟨e, he_all, hv_e⟩ := (hBdryVertIff v hv_X).mp ⟨f_b, hfb, hv_fb⟩
          refine ⟨e, he_all, hw_of_S e ?_⟩
          calc S ⊆ f_b ∩ X := hS_sub
            _ = {v} := hv_eq
            _ ⊆ e := Finset.singleton_subset_iff.mpr hv_e
        · let e : Finset (Fin M.n) := f_b ∩ X
          have he_all : e ∈ E_all :=
            (hBdryEdgeIff e hc2 Finset.inter_subset_right).mp ⟨f_b, hfb, Finset.inter_subset_left⟩
          exact ⟨e, he_all, hw_of_S e hS_sub⟩
        · exfalso
          have hfb_eq : f_b ∩ X = f_b :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hfb.1, hc3])
          have hfb_subX : f_b ⊆ X := by
            rw [← hfb_eq]
            exact Finset.inter_subset_right
          have hne_t : M.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) ≠ [] := by
            intro hnil
            have hlen := hfb.2
            rw [hnil] at hlen
            simp at hlen
          obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne_t
          rcases List.mem_filter.mp ht with ⟨ht_mem, hsub_dec⟩
          have hfb_tris : f_b ∈ trisX := by
            dsimp [trisX, fc1SurfTris]
            refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr
              (Finset.mem_powersetCard.mpr ⟨hfb_subX, hfb.1⟩), ?_⟩
            exact decide_eq_true ⟨t, ht_mem, of_decide_eq_true hsub_dec⟩
          exact hNotBdryFace f_b hfb_tris hfb
    let V_all : Finset (Fin M.n) := E_all.biUnion id
    let V_m : Finset (Fin M.n) := V_all.filter (fun v => Pi.single v (1 : ℝ) ∈ T_M_m)
    let V_p : Finset (Fin M.n) := V_all.filter (fun v => Pi.single v (1 : ℝ) ∈ T_M_p)
    let E_m : Finset (Finset (Fin M.n)) := E_all.filter (fun e => e ⊆ V_m)
    let E_p : Finset (Finset (Fin M.n)) := E_all.filter (fun e => e ⊆ V_p)
    have hDisj_VmVp : Disjoint V_m V_p := by
      rw [Finset.disjoint_left]
      intro v hvm hvp
      exact Set.disjoint_left.mp hDisj_mp (Finset.mem_filter.mp hvm).2 (Finset.mem_filter.mp hvp).2
    have hEdgeCard2 : ∀ e ∈ E_all, e.card = 2 :=
      fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    have hEdgeSplit : ∀ e ∈ E_all,
        (simplexCarrier M.n e ⊆ T_M_m ∧ e ⊆ V_m) ∨
        (simplexCarrier M.n e ⊆ T_M_p ∧ e ⊆ V_p) := by
      intro e he
      have he_sub_mp : simplexCarrier M.n e ⊆ T_M_m ∪ T_M_p := by
        intro w hw
        have hw_b : w ∈ surf2BdryCarrier M.n trisX := ⟨e, he, hw⟩
        rw [hBdryCarrEq] at hw_b
        rcases hw_b with ⟨hm, _⟩ | ⟨hp, _⟩
        · exact Or.inl hm
        · exact Or.inr hp
      have hInterEmpty : simplexCarrier M.n e ∩ (T_M_m ∩ T_M_p) = ∅ := by
        ext w
        constructor
        · rintro ⟨_, hm, hp⟩
          exact False.elim (Set.disjoint_left.mp hDisj_mp hm hp)
        · intro hw; exact False.elim hw
      have hOr := isPreconnected_iff_subset_of_disjoint_closed.mp (hConvSimp e).isPreconnected
        T_M_m T_M_p hCl_m hCl_p he_sub_mp hInterEmpty
      rcases hOr with hsub_m | hsub_p
      · left
        refine ⟨hsub_m, fun v hv => Finset.mem_filter.mpr ⟨?_, hsub_m (hSingleSimp e hv)⟩⟩
        exact Finset.mem_biUnion.mpr ⟨e, he, hv⟩
      · right
        refine ⟨hsub_p, fun v hv => Finset.mem_filter.mpr ⟨?_, hsub_p (hSingleSimp e hv)⟩⟩
        exact Finset.mem_biUnion.mpr ⟨e, he, hv⟩
    have hEdgeSubOr : ∀ e ∈ E_all, e ⊆ V_m ∨ e ⊆ V_p := by
      intro e he
      rcases hEdgeSplit e he with ⟨_, hm⟩ | ⟨_, hp⟩
      · exact Or.inl hm
      · exact Or.inr hp
    have hUnionV : V_m ∪ V_p = V_all := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_union.mp hv with hm | hp
        · exact (Finset.mem_filter.mp hm).1
        · exact (Finset.mem_filter.mp hp).1
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        rcases hEdgeSubOr e he with hm | hp
        · exact Finset.mem_union_left _ (hm hve)
        · exact Finset.mem_union_right _ (hp hve)
    have hVm_biUnion : V_m = E_m.biUnion id := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1 with ⟨e, he, hve⟩
        rcases hEdgeSubOr e he with hm | hp
        · exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hm⟩, hve⟩
        · exact False.elim (Finset.disjoint_left.mp hDisj_VmVp hv (hp hve))
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        exact (Finset.mem_filter.mp he).2 hve
    have hVp_biUnion : V_p = E_p.biUnion id := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1 with ⟨e, he, hve⟩
        rcases hEdgeSubOr e he with hm | hp
        · exact False.elim (Finset.disjoint_left.mp hDisj_VmVp (hm hve) hv)
        · exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hp⟩, hve⟩
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        exact (Finset.mem_filter.mp he).2 hve
    have hBm_eq : B_m = ⋃ e ∈ E_m, simplexCarrier M.n e := by
      ext w
      constructor
      · intro hw
        have hw_u : w ∈ surf2BdryCarrier M.n trisX := by
          rw [hBdryCarrEq]
          exact Or.inl hw
        rcases hw_u with ⟨e, he, hwe⟩
        rcases hEdgeSplit e he with ⟨_, hm⟩ | ⟨hsub_p, _⟩
        · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨he, hm⟩) hwe
        · exact False.elim (Set.disjoint_left.mp hDisj_mp hw.1 (hsub_p hwe))
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨e, he_m, hwe⟩
        rcases Finset.mem_filter.mp he_m with ⟨he, he_Vm⟩
        have hw_u : w ∈ B_m ∪ B_p := by
          rw [← hBdryCarrEq]
          exact ⟨e, he, hwe⟩
        rcases hw_u with hm | hp
        · exact hm
        · exfalso
          rcases hEdgeSplit e he with ⟨hsub_m, _⟩ | ⟨_, hp_sub⟩
          · exact Set.disjoint_left.mp hDisj_mp (hsub_m hwe) hp.1
          · obtain ⟨v, hve⟩ := Finset.card_pos.mp (by rw [hEdgeCard2 e he]; decide)
            exact Finset.disjoint_left.mp hDisj_VmVp (he_Vm hve) (hp_sub hve)
    have hBp_eq : B_p = ⋃ e ∈ E_p, simplexCarrier M.n e := by
      ext w
      constructor
      · intro hw
        have hw_u : w ∈ surf2BdryCarrier M.n trisX := by
          rw [hBdryCarrEq]
          exact Or.inr hw
        rcases hw_u with ⟨e, he, hwe⟩
        rcases hEdgeSplit e he with ⟨hsub_m, _⟩ | ⟨_, hp⟩
        · exact False.elim (Set.disjoint_left.mp hDisj_mp (hsub_m hwe) hw.1)
        · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨he, hp⟩) hwe
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨e, he_p, hwe⟩
        rcases Finset.mem_filter.mp he_p with ⟨he, he_Vp⟩
        have hw_u : w ∈ B_m ∪ B_p := by
          rw [← hBdryCarrEq]
          exact ⟨e, he, hwe⟩
        rcases hw_u with hm | hp
        · exfalso
          rcases hEdgeSplit e he with ⟨_, hm_sub⟩ | ⟨hsub_p, _⟩
          · obtain ⟨v, hve⟩ := Finset.card_pos.mp (by rw [hEdgeCard2 e he]; decide)
            exact Finset.disjoint_left.mp hDisj_VmVp (hm_sub hve) (he_Vp hve)
          · exact Set.disjoint_left.mp hDisj_mp hm.1 (hsub_p hwe)
        · exact hp
    have hVm_ne : V_m.Nonempty := by
      obtain ⟨w, hw⟩ := hBm_ne
      have hw' : w ∈ B_m := hw
      rw [hBm_eq] at hw'
      rcases Set.mem_iUnion₂.mp hw' with ⟨e, he_m, _⟩
      have he_all : e ∈ E_all := (Finset.mem_filter.mp he_m).1
      obtain ⟨v, hve⟩ := Finset.card_pos.mp (by rw [hEdgeCard2 e he_all]; decide)
      exact ⟨v, (Finset.mem_filter.mp he_m).2 hve⟩
    have hVp_ne : V_p.Nonempty := by
      obtain ⟨w, hw⟩ := hBp_ne
      have hw' : w ∈ B_p := hw
      rw [hBp_eq] at hw'
      rcases Set.mem_iUnion₂.mp hw' with ⟨e, he_p, _⟩
      have he_all : e ∈ E_all := (Finset.mem_filter.mp he_p).1
      obtain ⟨v, hve⟩ := Finset.card_pos.mp (by rw [hEdgeCard2 e he_all]; decide)
      exact ⟨v, (Finset.mem_filter.mp he_p).2 hve⟩
    have hConnHelper : ∀ (B_lid : Set (Fin M.n → ℝ)) (V_lid : Finset (Fin M.n))
        (E_lid : Finset (Finset (Fin M.n))),
        IsPreconnected B_lid →
        V_lid.Nonempty →
        V_lid = E_lid.biUnion id →
        B_lid = (⋃ e ∈ E_lid, simplexCarrier M.n e) →
        IsSimpleGraphConn V_lid E_lid.toList := by
      intro B_lid V_lid E_lid hPre hV_ne hV_bi hB_eq
      obtain ⟨u₀, hu₀⟩ := hV_ne
      let R : Fin M.n → Fin M.n → Prop := fun a b => ∃ c ∈ E_lid.toList, a ∈ c ∧ b ∈ c
      have hR_symm : ∀ a b, R a b → R b a := fun _ _ ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩
      let V₁ : Finset (Fin M.n) := V_lid.filter (fun v => Relation.ReflTransGen R u₀ v)
      let V₂ : Finset (Fin M.n) := V_lid.filter (fun v => ¬ Relation.ReflTransGen R u₀ v)
      let E₁ : Finset (Finset (Fin M.n)) := E_lid.filter (fun e => e ⊆ V₁)
      let E₂ : Finset (Finset (Fin M.n)) := E_lid.filter (fun e => e ⊆ V₂)
      let K₁ : Set (Fin M.n → ℝ) := ⋃ e ∈ E₁, simplexCarrier M.n e
      let K₂ : Set (Fin M.n → ℝ) := ⋃ e ∈ E₂, simplexCarrier M.n e
      have hCl₁ : IsClosed K₁ :=
        E₁.finite_toSet.isClosed_biUnion fun e _ => hClosedSimp e
      have hCl₂ : IsClosed K₂ :=
        E₂.finite_toSet.isClosed_biUnion fun e _ => hClosedSimp e
      have hE_dich : ∀ e ∈ E_lid, e ⊆ V₁ ∨ e ⊆ V₂ := by
        intro e he
        have he_V : e ⊆ V_lid := by
          intro x hx
          rw [hV_bi]
          exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
        by_cases hex : ∃ a ∈ e, Relation.ReflTransGen R u₀ a
        · left
          rcases hex with ⟨a, ha, hRa⟩
          intro b hb
          exact Finset.mem_filter.mpr ⟨he_V hb,
            hRa.tail ⟨e, Finset.mem_toList.mpr he, ha, hb⟩⟩
        · right
          intro b hb
          exact Finset.mem_filter.mpr ⟨he_V hb, fun hRb => hex ⟨b, hb, hRb⟩⟩
      have hB_sub : B_lid ⊆ K₁ ∪ K₂ := by
        intro w hw
        rw [hB_eq] at hw
        rcases Set.mem_iUnion₂.mp hw with ⟨e, he, hwe⟩
        rcases hE_dich e he with h1 | h2
        · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨he, h1⟩) hwe)
        · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨he, h2⟩) hwe)
      have hK_disj : K₁ ∩ K₂ = ∅ := by
        ext w
        constructor
        · rintro ⟨hw1, hw2⟩
          rcases Set.mem_iUnion₂.mp hw1 with ⟨e₁, he₁, hwe₁⟩
          rcases Set.mem_iUnion₂.mp hw2 with ⟨e₂, he₂, hwe₂⟩
          have hex_nz : ∃ i : Fin M.n, w i ≠ 0 := by
            by_contra hall0
            have hall0' : ∀ i : Fin M.n, w i = 0 := fun i => by
              by_contra hne
              exact hall0 ⟨i, hne⟩
            have hsum0 : ∑ i : Fin M.n, w i = 0 := Finset.sum_eq_zero fun i _ => hall0' i
            linarith [hwe₁.2.1]
          rcases hex_nz with ⟨i, hwi⟩
          have hi1 : i ∈ e₁ := by
            by_contra hni
            exact hwi (hwe₁.2.2 i hni)
          have hi2 : i ∈ e₂ := by
            by_contra hni
            exact hwi (hwe₂.2.2 i hni)
          have hV1 : i ∈ V₁ := (Finset.mem_filter.mp he₁).2 hi1
          have hV2 : i ∈ V₂ := (Finset.mem_filter.mp he₂).2 hi2
          exact False.elim ((Finset.mem_filter.mp hV2).2 (Finset.mem_filter.mp hV1).2)
        · intro hw; exact False.elim hw
      have hInterEmpty : B_lid ∩ (K₁ ∩ K₂) = ∅ := by
        rw [hK_disj, Set.inter_empty]
      have hu₀_in : Pi.single u₀ (1 : ℝ) ∈ B_lid ∩ K₁ := by
        have hu₀_bi : u₀ ∈ E_lid.biUnion id := hV_bi ▸ hu₀
        rcases Finset.mem_biUnion.mp hu₀_bi with ⟨e₀, he₀, hu₀_e₀⟩
        have he₀_V1 : e₀ ⊆ V₁ := by
          rcases hE_dich e₀ he₀ with h1 | h2
          · exact h1
          · exact False.elim ((Finset.mem_filter.mp (h2 hu₀_e₀)).2 Relation.ReflTransGen.refl)
        refine ⟨?_, Set.mem_biUnion (Finset.mem_filter.mpr ⟨he₀, he₀_V1⟩) (hSingleSimp e₀ hu₀_e₀)⟩
        rw [hB_eq]
        exact Set.mem_biUnion he₀ (hSingleSimp e₀ hu₀_e₀)
      have hB_K1 : B_lid ⊆ K₁ := by
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre K₁ K₂ hCl₁ hCl₂ hB_sub hInterEmpty
          with h1 | h2
        · exact h1
        · exfalso
          have hmem : Pi.single u₀ (1 : ℝ) ∈ K₁ ∩ K₂ := ⟨hu₀_in.2, h2 hu₀_in.1⟩
          rw [hK_disj] at hmem
          exact hmem
      have hReach : ∀ v ∈ V_lid, Relation.ReflTransGen R u₀ v := by
        intro v hv
        have hv_bi : v ∈ E_lid.biUnion id := hV_bi ▸ hv
        rcases Finset.mem_biUnion.mp hv_bi with ⟨e, he, hve⟩
        have hpt_B : Pi.single v (1 : ℝ) ∈ B_lid := by
          rw [hB_eq]
          exact Set.mem_biUnion he (hSingleSimp e hve)
        rcases Set.mem_iUnion₂.mp (hB_K1 hpt_B) with ⟨e₁, he₁, hpt_e₁⟩
        have hv_e₁ : v ∈ e₁ := by
          by_contra hnv
          have h0 := hpt_e₁.2.2 v hnv
          simp at h0
        exact (Finset.mem_filter.mp ((Finset.mem_filter.mp he₁).2 hv_e₁)).2
      exact ⟨⟨u₀, hu₀⟩, fun u hu v hv => (hRTSymm hR_symm (hReach u hu)).trans (hReach v hv)⟩
    have hConn_m : IsSimpleGraphConn V_m E_m.toList :=
      hConnHelper B_m V_m E_m hBm_pre hVm_ne hVm_biUnion hBm_eq
    have hConn_p : IsSimpleGraphConn V_p E_p.toList :=
      hConnHelper B_p V_p E_p hBp_pre hVp_ne hVp_biUnion hBp_eq
    have hAdjSymm : ∀ a b, fc1SurfAdj trisX a b → fc1SurfAdj trisX b a :=
      fun _ _ ⟨f, hf, hu, hv⟩ => ⟨f, hf, hv, hu⟩
    have hCompProps : ∀ C ∈ fc1SurfComps M X,
        C ⊆ X ∧
        (∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C) ∧
        surf2BdryEdges M.n (trisX.filter (fun f => decide (f ⊆ C))) =
          E_all.filter (fun e => e ⊆ C) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨v₀, hv₀, rfl⟩
      have hSubX : fc1CompVerts M X v₀ ⊆ X := Finset.filter_subset _ _
      have hTriCl : ∀ f ∈ trisX, (f ∩ fc1CompVerts M X v₀).Nonempty → f ⊆ fc1CompVerts M X v₀ := by
        intro f hf ⟨a, ha⟩
        rcases Finset.mem_inter.mp ha with ⟨ha_f, ha_C⟩
        have hRa : Relation.ReflTransGen (fc1SurfAdj trisX) v₀ a :=
          (Finset.mem_filter.mp ha_C).2
        have hf_X : f ⊆ X := (hTriSubX f hf).1
        intro b hb_f
        exact Finset.mem_filter.mpr ⟨hf_X hb_f, hRa.tail ⟨f, hf, ha_f, hb_f⟩⟩
      refine ⟨hSubX, hTriCl, ?_⟩
      ext e
      constructor
      · intro he_C
        rcases Finset.mem_filter.mp he_C with ⟨he_edges, hlen_C⟩
        rcases Finset.mem_filter.mp he_edges with ⟨_, he_card, f₀, hf₀_C, hef₀⟩
        rcases List.mem_filter.mp hf₀_C with ⟨hf₀_X, hf₀_sub_dec⟩
        have he_sub_C : e ⊆ fc1CompVerts M X v₀ :=
          Finset.Subset.trans hef₀ (of_decide_eq_true hf₀_sub_dec)
        obtain ⟨v_e, hv_e⟩ := Finset.card_pos.mp (by rw [he_card]; decide)
        have hFiltEq : (trisX.filter (fun f => decide (f ⊆ fc1CompVerts M X v₀))).filter
            (fun f => decide (e ⊆ f)) = trisX.filter (fun f => decide (e ⊆ f)) := by
          rw [List.filter_filter]
          refine List.filter_congr fun f hf => ?_
          by_cases hef : e ⊆ f
          · have hfC : f ⊆ fc1CompVerts M X v₀ :=
              hTriCl f hf ⟨v_e, Finset.mem_inter.mpr ⟨hef hv_e, he_sub_C hv_e⟩⟩
            simp [hef, hfC]
          · simp [hef]
        rw [hFiltEq] at hlen_C
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hlen_C⟩, he_sub_C⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, hef₀⟩
      · intro he_filt
        rcases Finset.mem_filter.mp he_filt with ⟨he_all, he_sub_C⟩
        rcases Finset.mem_filter.mp he_all with ⟨he_edges, hlen_X⟩
        rcases Finset.mem_filter.mp he_edges with ⟨_, he_card, f₀, hf₀_X, hef₀⟩
        obtain ⟨v_e, hv_e⟩ := Finset.card_pos.mp (by rw [he_card]; decide)
        have hf₀_sub_C : f₀ ⊆ fc1CompVerts M X v₀ :=
          hTriCl f₀ hf₀_X ⟨v_e, Finset.mem_inter.mpr ⟨hef₀ hv_e, he_sub_C hv_e⟩⟩
        have hFiltEq : (trisX.filter (fun f => decide (f ⊆ fc1CompVerts M X v₀))).filter
            (fun f => decide (e ⊆ f)) = trisX.filter (fun f => decide (e ⊆ f)) := by
          rw [List.filter_filter]
          refine List.filter_congr fun f hf => ?_
          by_cases hef : e ⊆ f
          · have hfC : f ⊆ fc1CompVerts M X v₀ :=
              hTriCl f hf ⟨v_e, Finset.mem_inter.mpr ⟨hef hv_e, he_sub_C hv_e⟩⟩
            simp [hef, hfC]
          · simp [hef]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card,
          f₀, List.mem_filter.mpr ⟨hf₀_X, decide_eq_true hf₀_sub_C⟩, hef₀⟩, ?_⟩
        rw [hFiltEq]
        exact hlen_X
    have hCompDisj : ∀ C₁ ∈ fc1SurfComps M X, ∀ C₂ ∈ fc1SurfComps M X,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      apply hne
      rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
      have h1w : Relation.ReflTransGen (fc1SurfAdj trisX) v₁ w := (Finset.mem_filter.mp hw₁).2
      have h2w : Relation.ReflTransGen (fc1SurfAdj trisX) v₂ w := (Finset.mem_filter.mp hw₂).2
      have h12 : Relation.ReflTransGen (fc1SurfAdj trisX) v₁ v₂ :=
        h1w.trans (hRTSymm hAdjSymm h2w)
      ext z
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨fun ⟨hz, h1z⟩ => ⟨hz, (hRTSymm hAdjSymm h12).trans h1z⟩,
             fun ⟨hz, h2z⟩ => ⟨hz, h12.trans h2z⟩⟩
    have hVall_subX : V_all ⊆ X := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2 with ⟨f, hf, hef⟩
      rw [← hSurfVerts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hef hve⟩
    obtain ⟨u_m, hu_m⟩ := id hVm_ne
    obtain ⟨u_p, hu_p⟩ := id hVp_ne
    have hu_m_X : u_m ∈ X := hVall_subX (Finset.mem_filter.mp hu_m).1
    have hu_p_X : u_p ∈ X := hVall_subX (Finset.mem_filter.mp hu_p).1
    let C_m : Finset (Fin M.n) := fc1CompVerts M X u_m
    let C_p : Finset (Fin M.n) := fc1CompVerts M X u_p
    have hVm_sub_Cm : V_m ⊆ C_m := by
      intro v hv
      have hRT := hConn_m.2 u_m hu_m v hv
      refine Finset.mem_filter.mpr ⟨hVall_subX (Finset.mem_filter.mp hv).1, ?_⟩
      refine hRTMono ?_ hRT
      rintro a b ⟨e, he_list, ha, hb⟩
      have he_all : e ∈ E_all := (Finset.mem_filter.mp (Finset.mem_toList.mp he_list)).1
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_all).1).2.2 with ⟨f, hf, hef⟩
      exact ⟨f, hf, hef ha, hef hb⟩
    have hVp_sub_Cp : V_p ⊆ C_p := by
      intro v hv
      have hRT := hConn_p.2 u_p hu_p v hv
      refine Finset.mem_filter.mpr ⟨hVall_subX (Finset.mem_filter.mp hv).1, ?_⟩
      refine hRTMono ?_ hRT
      rintro a b ⟨e, he_list, ha, hb⟩
      have he_all : e ∈ E_all := (Finset.mem_filter.mp (Finset.mem_toList.mp he_list)).1
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_all).1).2.2 with ⟨f, hf, hef⟩
      exact ⟨f, hf, hef ha, hef hb⟩
    exact ⟨V_m, V_p, C_m, C_p, E_m, E_p,
      hVm_ne, hVp_ne, hDisj_VmVp, hUnionV, hEdgeSubOr, rfl, rfl, hVm_biUnion, hBm_eq,
      hConn_m, hConn_p,
      Finset.mem_image_of_mem _ hu_m_X, hVm_sub_Cm,
      Finset.mem_image_of_mem _ hu_p_X, hVp_sub_Cp,
      hCompProps, hCompDisj⟩
  have hPillar3 : ∀ (M : ZHCombMan3) (X C V_b : Finset (Fin M.n))
      (y₂_M : (Fin M.n → ℝ) → AddCircle (1 : ℝ))
      (oriTrisX : List (Fin M.n × Fin M.n × Fin M.n)),
      (∀ t ∈ M.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3, y₂_M (zhStdTetEmbed M.n t u) = QuotientAddGroup.mk (m_t u))) →
      (∀ e ∈ surf2Edges M.n (fc1SurfTris M X),
        ((fc1SurfTris M X).filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris M X).filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ X,
        let trisX := fc1SurfTris M X
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        (∃ e ∈ surf2BdryEdges M.n trisX, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2) →
      oriTrisX.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = fc1SurfTris M X →
      (∀ q₁ ∈ oriTrisX, ∀ q₂ ∈ oriTrisX, q₁ ≠ q₂ →
        ∀ u v : Fin M.n, ¬ (fc1edTriHasDirEdge q₁ u v = true ∧ fc1edTriHasDirEdge q₂ u v = true)) →
      C ⊆ X →
      (∀ f ∈ fc1SurfTris M X, (f ∩ C).Nonempty → f ⊆ C) →
      surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) =
        (surf2BdryEdges M.n (fc1SurfTris M X)).filter (fun e => e ⊆ C) →
      V_b = (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).biUnion id →
      IsSimpleGraphConn V_b
        (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).toList →
      let trisC := (fc1SurfTris M X).filter (fun f => decide (f ⊆ C))
      let E_b := surf2BdryEdges M.n trisC
      ∃ Φ : Fin M.n → ℝ, ∀ e ∈ E_b, ∀ w ∈ simplexCarrier M.n e,
        QuotientAddGroup.mk (∑ i : Fin M.n, w i * Φ i) = y₂_M w := by
    clear hPillar1 hPillar2
    classical
    intro M X C V_b y₂_M oriTrisX
      hTetAff hEdgeMult hVertLink hMapOri hNoDupDir
      hC_subX hTriCl hEb_eq hVb_bi hConn_Vb trisC E_b
    let trisX := fc1SurfTris M X
    have hEb_eq' : E_b = (surf2BdryEdges M.n trisX).filter (fun e => e ⊆ C) := hEb_eq
    have hTriSubX : ∀ f ∈ trisX, f ⊆ X ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
      intro f hf
      rcases List.mem_filter.mp hf with ⟨hf_pow, ht_dec⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hfX, hf3⟩
      exact ⟨hfX, hf3, of_decide_eq_true ht_dec⟩
    let V_c : Finset (Fin M.n) := Finset.univ.filter (fun v => ∃ e ∈ E_b, v ∈ e)
    have hVc_eq : V_c = V_b := by
      ext v
      simp [V_c, hVb_bi, E_b, trisC]
    have hEb_ne : E_b.Nonempty := by
      obtain ⟨v₀, hv₀⟩ := hConn_Vb.1
      rw [← hVc_eq] at hv₀
      rcases (Finset.mem_filter.mp hv₀).2 with ⟨e, he, _⟩
      exact ⟨e, he⟩
    have hEb_card2 : ∀ e ∈ E_b, e.card = 2 :=
      fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    have hVc_conn : ∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_b, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      have hRT := hConn_Vb.2 u (hVc_eq ▸ hu) v (hVc_eq ▸ hv)
      clear hu hv
      change Relation.ReflTransGen (fun a b => ∃ e ∈ E_b.toList, a ∈ e ∧ b ∈ e) u v at hRT
      induction hRT with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih =>
        rcases hab with ⟨e, he_list, ha, hb⟩
        exact ih.tail ⟨e, Finset.mem_toList.mp he_list, ha, hb⟩
    have hVc_deg2 : ∀ v ∈ V_c, (E_b.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨e₀, he₀, hv_e₀⟩
      have he₀_filt : e₀ ∈ (surf2BdryEdges M.n trisX).filter (fun e => e ⊆ C) := hEb_eq' ▸ he₀
      rcases Finset.mem_filter.mp he₀_filt with ⟨he₀_all, he₀_C⟩
      have hv_C : v ∈ C := he₀_C hv_e₀
      have hv_X : v ∈ X := hC_subX hv_C
      let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let U_v := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
      have hUv_card : U_v.card = 2 := hVertLink v hv_X ⟨e₀, he₀_all, hv_e₀⟩
      have hLenEq : ∀ u : Fin M.n, u ≠ v →
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (trisX.filter (fun f => decide ({v, u} ⊆ f))).length := by
        intro u huv
        dsimp [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        refine congrArg List.length (List.filter_congr fun f _ => ?_)
        have hiff : (v ∈ f ∧ u ∈ f \ {v}) ↔ ({v, u} : Finset (Fin M.n)) ⊆ f := by
          constructor
          · rintro ⟨hvf, huf⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxu
            · exact hvf
            · rw [Finset.mem_singleton.mp hxu]
              exact (Finset.mem_sdiff.mp huf).1
          · intro hsub
            refine ⟨hsub (Finset.mem_insert_self v {u}), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
            · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            · simpa using huv
        by_cases h : ({v, u} : Finset (Fin M.n)) ⊆ f
        · rcases hiff.mpr h with ⟨h1, h2⟩
          simp [h, h1, h2]
        · have hn : ¬ (v ∈ f ∧ u ∈ f \ {v}) := fun hc => h (hiff.mp hc)
          by_cases hv_in : v ∈ f
          · have hu_nin : u ∉ f \ {v} := fun hu_in => hn ⟨hv_in, hu_in⟩
            simp [h, hv_in, hu_nin]
          · simp [h, hv_in]
      have hUv_iff : ∀ u : Fin M.n, u ∈ U_v ↔ (u ≠ v ∧ ({v, u} : Finset (Fin M.n)) ∈ E_b) := by
        intro u
        constructor
        · intro hu
          rcases Finset.mem_filter.mp hu with ⟨hu_lk, hlen1⟩
          rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s, hs_lk, hus⟩
          rcases List.mem_map.mp hs_lk with ⟨f₁, hf₁_filt, rfl⟩
          rcases List.mem_filter.mp hf₁_filt with ⟨hf₁_X, hvf₁_dec⟩
          have hvf₁ : v ∈ f₁ := of_decide_eq_true hvf₁_dec
          rcases Finset.mem_sdiff.mp hus with ⟨huf₁, huv_s⟩
          have huv : u ≠ v := Finset.notMem_singleton.mp huv_s
          have hsub_f₁ : ({v, u} : Finset (Fin M.n)) ⊆ f₁ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxu
            · exact hvf₁
            · exact (Finset.mem_singleton.mp hxu) ▸ huf₁
          have hf₁_C : f₁ ⊆ C := hTriCl f₁ hf₁_X ⟨v, Finset.mem_inter.mpr ⟨hvf₁, hv_C⟩⟩
          rw [hLenEq u huv] at hlen1
          have he_edges : ({v, u} : Finset (Fin M.n)) ∈ surf2Edges M.n trisX :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f₁, hf₁_X, hsub_f₁⟩
          have he_all : ({v, u} : Finset (Fin M.n)) ∈ surf2BdryEdges M.n trisX :=
            Finset.mem_filter.mpr ⟨he_edges, hlen1⟩
          have he_Eb : ({v, u} : Finset (Fin M.n)) ∈ E_b := by
            rw [hEb_eq']
            exact Finset.mem_filter.mpr ⟨he_all, Finset.Subset.trans hsub_f₁ hf₁_C⟩
          exact ⟨huv, he_Eb⟩
        · rintro ⟨huv, he_Eb⟩
          have he_all : ({v, u} : Finset (Fin M.n)) ∈ surf2BdryEdges M.n trisX :=
            (Finset.mem_filter.mp (hEb_eq' ▸ he_Eb)).1
          rcases Finset.mem_filter.mp he_all with ⟨he_edges, hlen1⟩
          rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨f₁, hf₁_X, hsub_f₁⟩
          have hvf₁ : v ∈ f₁ := hsub_f₁ (Finset.mem_insert_self v {u})
          have huf₁ : u ∈ f₁ := hsub_f₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
          have hu_lk : u ∈ lkVerts := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₁ \ {v}, ?_, ?_⟩
            · exact List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁_X, decide_eq_true hvf₁⟩, rfl⟩
            · exact Finset.mem_sdiff.mpr ⟨huf₁, Finset.notMem_singleton.mpr huv⟩
          refine Finset.mem_filter.mpr ⟨hu_lk, ?_⟩
          rw [hLenEq u huv]
          exact hlen1
      have hImgEq : U_v.image (fun u => ({v, u} : Finset (Fin M.n))) = E_b.filter (fun e => v ∈ e) := by
        ext e
        constructor
        · intro he_img
          rcases Finset.mem_image.mp he_img with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨((hUv_iff u).mp hu).2, Finset.mem_insert_self v {u}⟩
        · intro he_filt
          rcases Finset.mem_filter.mp he_filt with ⟨he_Eb, hv_e⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hEb_card2 _ he_Eb)
          rcases Finset.mem_insert.mp hv_e with rfl | hvb
          · exact Finset.mem_image.mpr ⟨b, (hUv_iff b).mpr ⟨hab.symm, he_Eb⟩, rfl⟩
          · have hvb_eq : v = b := Finset.mem_singleton.mp hvb
            have hav : a ≠ v := fun h => hab (h.trans hvb_eq)
            have hpair : ({v, a} : Finset (Fin M.n)) = {a, b} := by
              rw [hvb_eq, Finset.pair_comm]
            have hva_Eb : ({v, a} : Finset (Fin M.n)) ∈ E_b := by
              rw [hpair]
              exact he_Eb
            exact Finset.mem_image.mpr ⟨a, (hUv_iff a).mpr ⟨hav, hva_Eb⟩, hpair⟩
      have hInjPair : Set.InjOn (fun u : Fin M.n => ({v, u} : Finset (Fin M.n))) (U_v : Set (Fin M.n)) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        dsimp only at hEq
        have hu₂_ne : u₂ ≠ v := ((hUv_iff u₂).mp hu₂).1
        have hu₂_mem : u₂ ∈ ({v, u₁} : Finset (Fin M.n)) := by
          rw [hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
        rcases Finset.mem_insert.mp hu₂_mem with rfl | hu₂_eq
        · exact False.elim (hu₂_ne rfl)
        · exact (Finset.mem_singleton.mp hu₂_eq).symm
      rw [← hImgEq, Finset.card_image_of_injOn hInjPair, hUv_card]
    let triSet : Fin M.n × Fin M.n × Fin M.n → Finset (Fin M.n) := fun q => {q.1, q.2.1, q.2.2}
    let oriTrisC := oriTrisX.filter (fun q => decide (triSet q ⊆ C))
    have hMapOriC : oriTrisC.map triSet = trisC := by
      dsimp [oriTrisC, trisC, trisX]
      rw [← hMapOri, List.filter_map]
      rfl
    have hTrisXNodup : trisX.Nodup :=
      ((X.powersetCard 3).nodup_toList).filter _
    have hTrisCNodup : trisC.Nodup := hTrisXNodup.filter _
    have hOriCNodup : oriTrisC.Nodup :=
      List.Nodup.of_map triSet (hMapOriC.symm ▸ hTrisCNodup)
    have hDistQ : ∀ q ∈ oriTrisC, q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1 := by
      intro q hq
      have hmem : triSet q ∈ trisC := by
        rw [← hMapOriC]
        exact List.mem_map_of_mem hq
      have hcard3 : (triSet q).card = 3 :=
        (hTriSubX _ (List.mem_filter.mp hmem).1).2.1
      refine ⟨?_, ?_, ?_⟩
      · intro h12
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [h12, Finset.insert_idem]; exact Finset.card_le_two
        omega
      · intro h23
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [h23, Finset.pair_eq_singleton]; exact Finset.card_le_two
        omega
      · intro h31
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [h31]
          have hset : ({q.1, q.2.1, q.1} : Finset (Fin M.n)) = {q.1, q.2.1} := by
            ext z; simp [or_comm]
          rw [hset]; exact Finset.card_le_two
        omega
    let triDirs : Fin M.n × Fin M.n × Fin M.n → List (Fin M.n × Fin M.n) :=
      fun q => [(q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)]
    have hTriDirsIff : ∀ q u v, (u, v) ∈ triDirs q ↔ fc1edTriHasDirEdge q u v = true := by
      rintro ⟨a, b, c⟩ u v
      simp [triDirs, fc1edTriHasDirEdge]
    let dirEdgesC : List (Fin M.n × Fin M.n) := oriTrisC.flatMap triDirs
    have hDirEdgesNodup : dirEdgesC.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, c⟩ hq
        rcases hDistQ (a, b, c) hq with ⟨h12, h23, h31⟩
        change a ≠ b at h12
        change b ≠ c at h23
        change c ≠ a at h31
        dsimp [triDirs]
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
          exact ⟨fun h => h12 h.1, fun h => h31.symm h.1⟩
        · simp only [List.mem_singleton, Prod.mk.injEq]
          exact fun h => h23 h.1
      · have hpw := List.nodup_iff_pairwise_ne.mp hOriCNodup
        refine List.Pairwise.imp_of_mem ?_ hpw
        intro q₁ q₂ hq₁ hq₂ hne
        rw [Function.onFun, List.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        exact hNoDupDir q₁ (List.mem_filter.mp hq₁).1 q₂ (List.mem_filter.mp hq₂).1 hne u v
          ⟨(hTriDirsIff q₁ u v).mp h1, (hTriDirsIff q₂ u v).mp h2⟩
    have hTriDirProps : ∀ q ∈ oriTrisC,
        (∀ p ∈ triDirs q, p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin M.n)) ⊆ triSet q) ∧
        (∀ x y : Fin M.n, x ≠ y → ({x, y} : Finset (Fin M.n)) ⊆ triSet q →
          ((x, y) ∈ triDirs q ∨ (y, x) ∈ triDirs q) ∧
          ¬ ((x, y) ∈ triDirs q ∧ (y, x) ∈ triDirs q)) := by
      rintro ⟨a, b, c⟩ hq
      rcases hDistQ (a, b, c) hq with ⟨h12, h23, h31⟩
      change a ≠ b at h12
      change b ≠ c at h23
      change c ≠ a at h31
      refine ⟨?_, ?_⟩
      · rintro ⟨u, v⟩ hp
        simp only [triDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨h12, fun z hz => ?_⟩
          dsimp [triSet]; rcases Finset.mem_insert.mp hz with rfl | hz'
          · simp
          · rw [Finset.mem_singleton.mp hz']; simp
        · refine ⟨h23, fun z hz => ?_⟩
          dsimp [triSet]; rcases Finset.mem_insert.mp hz with rfl | hz'
          · simp
          · rw [Finset.mem_singleton.mp hz']; simp
        · refine ⟨h31, fun z hz => ?_⟩
          dsimp [triSet]; rcases Finset.mem_insert.mp hz with rfl | hz'
          · simp
          · rw [Finset.mem_singleton.mp hz']; simp
      · intro x y hxy hsub
        have hx : x ∈ ({a, b, c} : Finset (Fin M.n)) := hsub (Finset.mem_insert_self x {y})
        have hy : y ∈ ({a, b, c} : Finset (Fin M.n)) :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        constructor
        · simp only [triDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact False.elim (hxy rfl)
          · left; left; exact ⟨rfl, rfl⟩
          · right; right; right; exact ⟨rfl, rfl⟩
          · right; left; exact ⟨rfl, rfl⟩
          · exact False.elim (hxy rfl)
          · left; right; left; exact ⟨rfl, rfl⟩
          · left; right; right; exact ⟨rfl, rfl⟩
          · right; right; left; exact ⟨rfl, rfl⟩
          · exact False.elim (hxy rfl)
        · simp only [triDirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro ⟨hA, hB⟩
          rcases hA with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
            rcases hB with ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩ <;>
            (simp only [ne_eq, Fin.ext_iff] at h12 h23 h31 hx1 hy1 hx2 hy2; omega)
    have hDirMapsTo : ∀ p ∈ dirEdgesC.toFinset,
        ({p.1, p.2} : Finset (Fin M.n)) ∈ surf2Edges M.n trisC := by
      intro p hp
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hp) with ⟨q, hq, hpq⟩
      rcases (hTriDirProps q hq).1 p hpq with ⟨hne, hsub⟩
      have hq_mem : triSet q ∈ trisC := by rw [← hMapOriC]; exact List.mem_map_of_mem hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne, triSet q, hq_mem, hsub⟩
    have hEdgeMultC : ∀ e ∈ surf2Edges M.n trisC,
        (trisC.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, he_card, f₀, hf₀_C, hef₀⟩
      rcases List.mem_filter.mp hf₀_C with ⟨hf₀_X, hf₀_sub⟩
      have he_sub_C : e ⊆ C := Finset.Subset.trans hef₀ (of_decide_eq_true hf₀_sub)
      obtain ⟨v_e, hv_e⟩ := Finset.card_pos.mp (by rw [he_card]; decide)
      have hFiltEq : trisC.filter (fun f => decide (e ⊆ f)) =
          trisX.filter (fun f => decide (e ⊆ f)) := by
        dsimp [trisC]
        rw [List.filter_filter]
        refine List.filter_congr fun f hf => ?_
        by_cases hef : e ⊆ f
        · have hfC : f ⊆ C := hTriCl f hf ⟨v_e, Finset.mem_inter.mpr ⟨hef hv_e, he_sub_C hv_e⟩⟩
          simp [hef, hfC]
        · simp [hef]
      rw [hFiltEq]
      exact hEdgeMult e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, hef₀⟩)
    have hPairCand : ∀ {x y : Fin M.n}, x ≠ y →
        ∀ p ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = {x, y}),
          p = (x, y) ∨ p = (y, x) := by
      intro x y _ p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_in, hp_eq⟩
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hp_in) with ⟨q, hq, hpq⟩
      have hp_ne : p.1 ≠ p.2 := ((hTriDirProps q hq).1 p hpq).1
      have hp1 : p.1 ∈ ({x, y} : Finset (Fin M.n)) := by rw [← hp_eq]; simp
      have hp2 : p.2 ∈ ({x, y} : Finset (Fin M.n)) := by rw [← hp_eq]; simp
      rcases p with ⟨u, v⟩
      dsimp at hp_ne hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · exact False.elim (hp_ne rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hp_ne rfl)
    let B_dir : Finset (Fin M.n × Fin M.n) :=
      dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) ∈ E_b)
    have hBdirProps : ∀ p ∈ B_dir,
        ({p.1, p.2} : Finset (Fin M.n)) ∈ E_b ∧ p.1 ≠ p.2 ∧ p.1 ∈ V_c ∧ p.2 ∈ V_c := by
      intro p hp
      have hp_eb : ({p.1, p.2} : Finset (Fin M.n)) ∈ E_b := (Finset.mem_filter.mp hp).2
      have hp_ne : p.1 ≠ p.2 := by
        intro hEq
        have hc2 := hEb_card2 _ hp_eb
        rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at hc2
        omega
      exact ⟨hp_eb, hp_ne,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p.1, p.2}, hp_eb, by simp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p.1, p.2}, hp_eb, by simp⟩⟩
    have hBdryEdgeXor : ∀ x y : Fin M.n, x ≠ y → ({x, y} : Finset (Fin M.n)) ∈ E_b →
        ((x, y) ∈ B_dir ∧ (y, x) ∉ B_dir) ∨ ((y, x) ∈ B_dir ∧ (x, y) ∉ B_dir) := by
      intro x y hxy he_b
      rcases Finset.mem_filter.mp he_b with ⟨_, hlen1⟩
      have hlen_ori1 : (oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q))).length = 1 := by
        rw [← hMapOriC, List.filter_map, List.length_map] at hlen1
        exact hlen1
      rcases hqs : oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q)) with _ | ⟨q₀, _ | _⟩
      · rw [hqs] at hlen_ori1; simp at hlen_ori1
      · have hq₀_mem : q₀ ∈ oriTrisC ∧ ({x, y} : Finset (Fin M.n)) ⊆ triSet q₀ := by
          have hm : q₀ ∈ oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q)) := by rw [hqs]; simp
          exact ⟨(List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩
        have hOnlyQ₀ : ∀ p ∈ dirEdgesC.toFinset,
            ({p.1, p.2} : Finset (Fin M.n)) = {x, y} → p ∈ triDirs q₀ := by
          intro p hp hp_eq
          rcases List.mem_flatMap.mp (List.mem_toFinset.mp hp) with ⟨q, hq, hpq⟩
          have hsub : ({x, y} : Finset (Fin M.n)) ⊆ triSet q := hp_eq ▸ ((hTriDirProps q hq).1 p hpq).2
          have hq_in : q ∈ oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q)) :=
            List.mem_filter.mpr ⟨hq, decide_eq_true hsub⟩
          rw [hqs, List.mem_singleton] at hq_in
          exact hq_in ▸ hpq
        have hq₀_dir := (hTriDirProps q₀ hq₀_mem.1).2 x y hxy hq₀_mem.2
        rcases hq₀_dir.1 with h1 | h2
        · left
          have hxy_in : (x, y) ∈ dirEdgesC.toFinset :=
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q₀, hq₀_mem.1, h1⟩)
          refine ⟨Finset.mem_filter.mpr ⟨hxy_in, he_b⟩, fun hyx_b => ?_⟩
          exact hq₀_dir.2 ⟨h1, hOnlyQ₀ _ (Finset.mem_filter.mp hyx_b).1 (Finset.pair_comm y x)⟩
        · right
          have hyx_in : (y, x) ∈ dirEdgesC.toFinset :=
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q₀, hq₀_mem.1, h2⟩)
          have hyx_eb : ({y, x} : Finset (Fin M.n)) ∈ E_b := by
            rw [Finset.pair_comm y x]; exact he_b
          refine ⟨Finset.mem_filter.mpr ⟨hyx_in, hyx_eb⟩, fun hxy_b => ?_⟩
          exact hq₀_dir.2 ⟨hOnlyQ₀ _ (Finset.mem_filter.mp hxy_b).1 rfl, h2⟩
      · rw [hqs] at hlen_ori1; simp at hlen_ori1
    have hBdirPairInj : ∀ p₁ ∈ B_dir, ∀ p₂ ∈ B_dir,
        ({p₁.1, p₁.2} : Finset (Fin M.n)) = {p₂.1, p₂.2} → p₁ = p₂ := by
      rintro ⟨x, y⟩ hp₁ p₂ hp₂ hp_eq
      have hxy : x ≠ y := (hBdirProps (x, y) hp₁).2.1
      have heb : ({x, y} : Finset (Fin M.n)) ∈ E_b := (hBdirProps (x, y) hp₁).1
      have hp₂_filt : p₂ ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = {x, y}) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp₂).1, hp_eq.symm⟩
      rcases hPairCand hxy p₂ hp₂_filt with rfl | rfl
      · rfl
      · exfalso
        rcases hBdryEdgeXor x y hxy heb with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn hp₂
        · exact hn hp₁
    have hBdirSumZero : ∀ F : Fin M.n → Fin M.n → ℝ,
        (∀ e ∈ surf2Edges M.n trisC, ∀ x ∈ e, ∀ y ∈ e, F y x = - F x y) →
        (∀ q ∈ oriTrisC, F q.1 q.2.1 + F q.2.1 q.2.2 + F q.2.2 q.1 = 0) →
        ∑ p ∈ B_dir, F p.1 p.2 = 0 := by
      intro F hF_skew hF_tri
      have hFlatSum : ∀ l : List (Fin M.n × Fin M.n × Fin M.n),
          (∀ q ∈ l, F q.1 q.2.1 + F q.2.1 q.2.2 + F q.2.2 q.1 = 0) →
          ((l.flatMap triDirs).map (fun p => F p.1 p.2)).sum = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons q qs ih =>
          simp only [List.flatMap_cons, triDirs, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hq0 := hl q List.mem_cons_self
          have hqs0 := ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
          linarith
      have hTotalZero : ∑ p ∈ dirEdgesC.toFinset, F p.1 p.2 = 0 := by
        rw [List.sum_toFinset _ hDirEdgesNodup]
        exact hFlatSum oriTrisC hF_tri
      have hFibSum : ∑ e ∈ surf2Edges M.n trisC,
          ∑ p ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = e),
            F p.1 p.2 = 0 := by
        rw [Finset.sum_fiberwise_of_maps_to hDirMapsTo]
        exact hTotalZero
      have hIntZero : ∀ e ∈ surf2Edges M.n trisC, e ∉ E_b →
          ∑ p ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = e),
            F p.1 p.2 = 0 := by
        intro e he he_not_b
        have hlen_ne1 : (trisC.filter (fun f => decide (e ⊆ f))).length ≠ 1 := by
          intro h1
          exact he_not_b (Finset.mem_filter.mpr ⟨he, h1⟩)
        have hlen2 : (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := by
          rcases hEdgeMultC e he with h1 | h2
          · exact False.elim (hlen_ne1 h1)
          · exact h2
        have hlen_ori2 : (oriTrisC.filter (fun q => decide (e ⊆ triSet q))).length = 2 := by
          rw [← hMapOriC, List.filter_map, List.length_map] at hlen2
          exact hlen2
        have hnodup_qs : (oriTrisC.filter (fun q => decide (e ⊆ triSet q))).Nodup :=
          hOriCNodup.filter _
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1
        rcases hqs : oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q)) with _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩
        · rw [hqs] at hlen_ori2; simp at hlen_ori2
        · rw [hqs] at hlen_ori2; simp at hlen_ori2
        · rw [hqs] at hnodup_qs
          have hq_ne : q₁ ≠ q₂ := by simpa using hnodup_qs
          have hq₁_mem : q₁ ∈ oriTrisC ∧ ({x, y} : Finset (Fin M.n)) ⊆ triSet q₁ := by
            have hm : q₁ ∈ oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q)) := by rw [hqs]; simp
            exact ⟨(List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩
          have hq₂_mem : q₂ ∈ oriTrisC ∧ ({x, y} : Finset (Fin M.n)) ⊆ triSet q₂ := by
            have hm : q₂ ∈ oriTrisC.filter (fun q => decide ({x, y} ⊆ triSet q)) := by rw [hqs]; simp
            exact ⟨(List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩
          have hd1 := ((hTriDirProps q₁ hq₁_mem.1).2 x y hxy hq₁_mem.2).1
          have hd2 := ((hTriDirProps q₂ hq₂_mem.1).2 x y hxy hq₂_mem.2).1
          have hboth : (x, y) ∈ dirEdgesC.toFinset ∧ (y, x) ∈ dirEdgesC.toFinset := by
            rcases hd1 with h1xy | h1yx <;> rcases hd2 with h2xy | h2yx
            · exfalso
              exact hNoDupDir q₁ (List.mem_filter.mp hq₁_mem.1).1 q₂ (List.mem_filter.mp hq₂_mem.1).1
                hq_ne x y ⟨(hTriDirsIff q₁ x y).mp h1xy, (hTriDirsIff q₂ x y).mp h2xy⟩
            · exact ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q₁, hq₁_mem.1, h1xy⟩),
                     List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q₂, hq₂_mem.1, h2yx⟩)⟩
            · exact ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q₂, hq₂_mem.1, h2xy⟩),
                     List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q₁, hq₁_mem.1, h1yx⟩)⟩
            · exfalso
              exact hNoDupDir q₁ (List.mem_filter.mp hq₁_mem.1).1 q₂ (List.mem_filter.mp hq₂_mem.1).1
                hq_ne y x ⟨(hTriDirsIff q₁ y x).mp h1yx, (hTriDirsIff q₂ y x).mp h2yx⟩
          have hFibEq : dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = {x, y}) =
              {(x, y), (y, x)} := by
            ext p
            constructor
            · intro hp
              rcases hPairCand hxy p hp with rfl | rfl <;> simp
            · intro hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hboth.1, rfl⟩
              · exact Finset.mem_filter.mpr ⟨hboth.2, Finset.pair_comm y x⟩
          rw [hFibEq, Finset.sum_pair (fun h => hxy (Prod.mk.inj h).1)]
          have hskew := hF_skew {x, y} he x (by simp) y (by simp)
          linarith
        · rw [hqs] at hlen_ori2; simp at hlen_ori2
      have hEb_sub : E_b ⊆ surf2Edges M.n trisC := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hEb_sub] at hFibSum
      have hSdiffZero : ∑ e ∈ surf2Edges M.n trisC \ E_b,
          ∑ p ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = e),
            F p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun e he => hIntZero e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
      rw [hSdiffZero, zero_add] at hFibSum
      have hFibBdir : (∑ e ∈ E_b,
          ∑ p ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = e),
            F p.1 p.2) = ∑ p ∈ B_dir, F p.1 p.2 := by
        have hCong : (∑ e ∈ E_b,
            ∑ p ∈ dirEdgesC.toFinset.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = e),
              F p.1 p.2) =
            ∑ e ∈ E_b,
            ∑ p ∈ B_dir.filter (fun p => ({p.1, p.2} : Finset (Fin M.n)) = e),
              F p.1 p.2 := by
          refine Finset.sum_congr rfl fun e he => congrArg (Finset.sum · _) ?_
          ext p
          simp only [B_dir, Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ he⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        rw [hCong, Finset.sum_fiberwise_of_maps_to (fun p hp => (Finset.mem_filter.mp hp).2)]
      rw [← hFibBdir]
      exact hFibSum
    have hOutInOne : ∀ v ∈ V_c,
        (B_dir.filter (fun p => p.1 = v)).card = 1 ∧
        (B_dir.filter (fun p => p.2 = v)).card = 1 := by
      intro v hv
      let Out_v := B_dir.filter (fun p => p.1 = v)
      let In_v := B_dir.filter (fun p => p.2 = v)
      have hDisj : Disjoint Out_v In_v := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 : p.1 = v := (Finset.mem_filter.mp hp1).2
        have h2 : p.2 = v := (Finset.mem_filter.mp hp2).2
        exact (hBdirProps p (Finset.mem_filter.mp hp1).1).2.1 (h1.trans h2.symm)
      have hImgOI : (Out_v ∪ In_v).image (fun p => ({p.1, p.2} : Finset (Fin M.n))) =
          E_b.filter (fun e => v ∈ e) := by
        ext e
        constructor
        · intro he_img
          rcases Finset.mem_image.mp he_img with ⟨p, hp_u, rfl⟩
          rcases Finset.mem_union.mp hp_u with hp1 | hp2
          · rcases Finset.mem_filter.mp hp1 with ⟨hp_b, rfl⟩
            exact Finset.mem_filter.mpr ⟨(hBdirProps p hp_b).1, by simp⟩
          · rcases Finset.mem_filter.mp hp2 with ⟨hp_b, rfl⟩
            exact Finset.mem_filter.mpr ⟨(hBdirProps p hp_b).1, by simp⟩
        · intro he_filt
          rcases Finset.mem_filter.mp he_filt with ⟨he_b, hv_e⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hEb_card2 _ he_b)
          rcases hBdryEdgeXor a b hab he_b with ⟨hab_in, _⟩ | ⟨hba_in, _⟩
          · refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
            rcases Finset.mem_insert.mp hv_e with rfl | hvb
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hab_in, rfl⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hab_in, (Finset.mem_singleton.mp hvb).symm⟩)
          · refine Finset.mem_image.mpr ⟨(b, a), ?_, Finset.pair_comm b a⟩
            rcases Finset.mem_insert.mp hv_e with rfl | hvb
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hba_in, rfl⟩)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hba_in, (Finset.mem_singleton.mp hvb).symm⟩)
      have hSubOI : ∀ p ∈ Out_v ∪ In_v, p ∈ B_dir := by
        intro p hp
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      have hInjOI : Set.InjOn (fun p : Fin M.n × Fin M.n => ({p.1, p.2} : Finset (Fin M.n)))
          ((Out_v ∪ In_v : Finset (Fin M.n × Fin M.n)) : Set (Fin M.n × Fin M.n)) :=
        fun p₁ hp₁ p₂ hp₂ hEq => hBdirPairInj p₁ (hSubOI p₁ hp₁) p₂ (hSubOI p₂ hp₂) hEq
      have hSum2 : Out_v.card + In_v.card = 2 := by
        calc Out_v.card + In_v.card
            = (Out_v ∪ In_v).card := (Finset.card_union_of_disjoint hDisj).symm
          _ = ((Out_v ∪ In_v).image (fun p => ({p.1, p.2} : Finset (Fin M.n)))).card :=
              (Finset.card_image_of_injOn hInjOI).symm
          _ = (E_b.filter (fun e => v ∈ e)).card := by rw [hImgOI]
          _ = 2 := hVc_deg2 v hv
      let F_v : Fin M.n → Fin M.n → ℝ :=
        fun x y => (if x = v then 1 else 0) - (if y = v then 1 else 0)
      have hDiff0 := hBdirSumZero F_v (fun _ _ _ _ _ _ => by dsimp [F_v]; ring)
        (fun _ _ => by dsimp [F_v]; ring)
      have hOutReal : (∑ p ∈ B_dir, (if p.1 = v then (1 : ℝ) else 0)) = (Out_v.card : ℝ) := by
        simp [Out_v, Finset.sum_boole]
      have hInReal : (∑ p ∈ B_dir, (if p.2 = v then (1 : ℝ) else 0)) = (In_v.card : ℝ) := by
        simp [In_v, Finset.sum_boole]
      dsimp [F_v] at hDiff0
      rw [Finset.sum_sub_distrib, hOutReal, hInReal] at hDiff0
      have hEqCard : Out_v.card = In_v.card :=
        Nat.cast_inj.mp (by linarith : (Out_v.card : ℝ) = (In_v.card : ℝ))
      dsimp only [Out_v, In_v] at hSum2 hEqCard ⊢
      omega
    have hExOut : ∀ u : ↥V_c, ∃ w : ↥V_c, (u.1, w.1) ∈ B_dir := by
      intro u
      obtain ⟨⟨x, y⟩, hp⟩ := Finset.card_pos.mp (by rw [(hOutInOne u.1 u.2).1]; decide)
      rcases Finset.mem_filter.mp hp with ⟨hp_b, hp_1⟩
      dsimp only at hp_1
      rw [hp_1] at hp_b
      exact ⟨⟨y, (hBdirProps (u.1, y) hp_b).2.2.2⟩, hp_b⟩
    let nxt : ↥V_c → ↥V_c := fun u => Classical.choose (hExOut u)
    have hnxt_mem : ∀ u : ↥V_c, (u.1, (nxt u).1) ∈ B_dir :=
      fun u => Classical.choose_spec (hExOut u)
    have hnxt_uniq : ∀ u w : ↥V_c, (u.1, w.1) ∈ B_dir → w = nxt u := by
      intro u w hw
      have h1 : (u.1, w.1) ∈ B_dir.filter (fun p => p.1 = u.1) :=
        Finset.mem_filter.mpr ⟨hw, rfl⟩
      have h2 : (u.1, (nxt u).1) ∈ B_dir.filter (fun p => p.1 = u.1) :=
        Finset.mem_filter.mpr ⟨hnxt_mem u, rfl⟩
      have hle1 : (B_dir.filter (fun p => p.1 = u.1)).card ≤ 1 :=
        le_of_eq (hOutInOne u.1 u.2).1
      have hEq := Finset.card_le_one.mp hle1 _ h1 _ h2
      exact Subtype.ext (Prod.mk.inj hEq).2
    have hInj_nxt : Function.Injective nxt := by
      intro u₁ u₂ hEq
      let w := nxt u₁
      have h1 : (u₁.1, w.1) ∈ B_dir.filter (fun p => p.2 = w.1) :=
        Finset.mem_filter.mpr ⟨hnxt_mem u₁, rfl⟩
      have h2 : (u₂.1, w.1) ∈ B_dir.filter (fun p => p.2 = w.1) := by
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        dsimp [w]
        rw [hEq]
        exact hnxt_mem u₂
      have hle1 : (B_dir.filter (fun p => p.2 = w.1)).card ≤ 1 :=
        le_of_eq (hOutInOne w.1 w.2).2
      have hEqP := Finset.card_le_one.mp hle1 _ h1 _ h2
      exact Subtype.ext (Prod.mk.inj hEqP).1
    let eNxt : Equiv.Perm ↥V_c := Equiv.ofBijective nxt (Finite.injective_iff_bijective.mp hInj_nxt)
    have heNxt_apply : ∀ u : ↥V_c, eNxt u = nxt u := fun _ => rfl
    obtain ⟨v₀_val, hv₀_Vb⟩ := hConn_Vb.1
    let u₀ : ↥V_c := ⟨v₀_val, hVc_eq.symm ▸ hv₀_Vb⟩
    have hCancelPow : ∀ {a b : ℕ}, a < b → (eNxt ^ a) u₀ = (eNxt ^ b) u₀ →
        (eNxt ^ (b - a)) u₀ = u₀ := by
      intro a b hab hEq
      have hba : b = a + (b - a) := (Nat.add_sub_of_le (le_of_lt hab)).symm
      have hMul : (eNxt ^ b) u₀ = (eNxt ^ a) ((eNxt ^ (b - a)) u₀) := by
        conv_lhs => rw [hba, pow_add]
        rfl
      rw [hMul] at hEq
      exact (eNxt ^ a).injective hEq.symm
    have hExPos : ∃ m : ℕ, 0 < m ∧ (eNxt ^ m) u₀ = u₀ := by
      obtain ⟨i, j, hij, hEq_ij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card ↥V_c + 1) => (eNxt ^ k.val) u₀) (by simp)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨j.val - i.val, by omega, hCancelPow hlt hEq_ij⟩
      · exact ⟨i.val - j.val, by omega, hCancelPow hgt hEq_ij.symm⟩
    let L : ℕ := Nat.find hExPos
    have hL0 : 0 < L := (Nat.find_spec hExPos).1
    have hLPow : (eNxt ^ L) u₀ = u₀ := (Nat.find_spec hExPos).2
    have hLMin : ∀ m : ℕ, m < L → 0 < m → (eNxt ^ m) u₀ ≠ u₀ :=
      fun m hm hpos h => Nat.find_min hExPos hm ⟨hpos, h⟩
    let cycSub : Fin L → ↥V_c := fun k => (eNxt ^ k.val) u₀
    have hInj_cycSub : Function.Injective cycSub := by
      intro k₁ k₂ hEq
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exact False.elim (hLMin (k₂.val - k₁.val) (by omega) (by omega) (hCancelPow hlt hEq))
      · exact Fin.ext heq
      · exact False.elim (hLMin (k₁.val - k₂.val) (by omega) (by omega) (hCancelPow hgt hEq.symm))
    have hSurj_cycSub : Function.Surjective cycSub := by
      let S : ↥V_c → Prop := fun v => ∃ m : ℕ, m < L ∧ (eNxt ^ m) u₀ = v
      have hS_u0 : S u₀ := ⟨0, hL0, rfl⟩
      have hS_fwd : ∀ v : ↥V_c, S v → S (eNxt v) := by
        rintro v ⟨m, hm, rfl⟩
        have hsucc : eNxt ((eNxt ^ m) u₀) = (eNxt ^ (m + 1)) u₀ := by
          rw [pow_succ']
          rfl
        by_cases hlt : m + 1 < L
        · exact ⟨m + 1, hlt, hsucc.symm⟩
        · have hmL : m + 1 = L := by omega
          refine ⟨0, hL0, ?_⟩
          rw [hsucc, hmL, hLPow]
          rfl
      have hS_bwd : ∀ v w : ↥V_c, S w → eNxt v = w → S v := by
        rintro v w ⟨m, hm, rfl⟩ hvw
        rcases m with _ | m'
        · have hL_pred : L = (L - 1) + 1 := (Nat.sub_add_cancel hL0).symm
          have hEq : eNxt v = eNxt ((eNxt ^ (L - 1)) u₀) := by
            calc eNxt v = u₀ := hvw
              _ = (eNxt ^ L) u₀ := hLPow.symm
              _ = (eNxt ^ ((L - 1) + 1)) u₀ := by rw [← hL_pred]
              _ = eNxt ((eNxt ^ (L - 1)) u₀) := by rw [pow_succ']; rfl
          exact ⟨L - 1, by omega, (eNxt.injective hEq).symm⟩
        · have hEq : eNxt v = eNxt ((eNxt ^ m') u₀) := by
            rw [hvw, pow_succ']
            rfl
          exact ⟨m', by omega, (eNxt.injective hEq).symm⟩
      have hS_step : ∀ a b : Fin M.n,
          Relation.ReflTransGen (fun x y => ∃ e ∈ E_b, x ∈ e ∧ y ∈ e) a b →
          ∀ (ha : a ∈ V_c) (hb : b ∈ V_c), S ⟨a, ha⟩ → S ⟨b, hb⟩ := by
        intro a b hRT
        induction hRT with
        | refl => intro ha hb hSa; exact hSa
        | @tail x y _ hab ih =>
          rcases hab with ⟨e, he, hxe, hye⟩
          intro ha hy hSa
          have hx : x ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hxe⟩
          have hSx : S ⟨x, hx⟩ := ih ha hx hSa
          by_cases hxy : x = y
          · subst hxy
            exact hSx
          · have hpair_eq : ({x, y} : Finset (Fin M.n)) = e := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [hEb_card2 e he, Finset.card_pair hxy])
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact hxe
              · exact (Finset.mem_singleton.mp hzy) ▸ hye
            have hpair_eb : ({x, y} : Finset (Fin M.n)) ∈ E_b := hpair_eq.symm ▸ he
            rcases hBdryEdgeXor x y hxy hpair_eb with ⟨hfwd_in, _⟩ | ⟨hbwd_in, _⟩
            · have heq : (⟨y, hy⟩ : ↥V_c) = eNxt ⟨x, hx⟩ :=
                hnxt_uniq ⟨x, hx⟩ ⟨y, hy⟩ hfwd_in
              rw [heq]
              exact hS_fwd ⟨x, hx⟩ hSx
            · have heq : eNxt ⟨y, hy⟩ = ⟨x, hx⟩ :=
                (hnxt_uniq ⟨y, hy⟩ ⟨x, hx⟩ hbwd_in).symm
              exact hS_bwd ⟨y, hy⟩ ⟨x, hx⟩ hSx heq
      intro v
      obtain ⟨m, hm, hmv⟩ := hS_step u₀.1 v.1 (hVc_conn u₀.1 u₀.2 v.1 v.2) u₀.2 v.2 hS_u0
      exact ⟨⟨m, hm⟩, hmv⟩
    let eqvG : Fin L ≃ ↥V_c := Equiv.ofBijective cycSub ⟨hInj_cycSub, hSurj_cycSub⟩
    have heqvG_apply : ∀ k : Fin L, eqvG k = (eNxt ^ k.val) u₀ := fun _ => rfl
    let aCyc : Fin L → Fin M.n := fun k => (eqvG k).1
    let bCyc : Fin L → Fin M.n := fun k => (eNxt (eqvG k)).1
    have hab_in_Bdir : ∀ k : Fin L, (aCyc k, bCyc k) ∈ B_dir :=
      fun k => hnxt_mem (eqvG k)
    have habCyc_ne : ∀ k : Fin L, aCyc k ≠ bCyc k :=
      fun k => (hBdirProps _ (hab_in_Bdir k)).2.1
    have hBdirImg : Finset.univ.image (fun k : Fin L => (aCyc k, bCyc k)) = B_dir := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        exact hab_in_Bdir k
      · intro hp
        rcases p with ⟨x, y⟩
        have hx : x ∈ V_c := (hBdirProps (x, y) hp).2.2.1
        have hy : y ∈ V_c := (hBdirProps (x, y) hp).2.2.2
        have hy_eq : (⟨y, hy⟩ : ↥V_c) = eNxt ⟨x, hx⟩ := hnxt_uniq ⟨x, hx⟩ ⟨y, hy⟩ hp
        let k : Fin L := eqvG.symm ⟨x, hx⟩
        have hk_eq : eqvG k = ⟨x, hx⟩ := eqvG.apply_symm_apply ⟨x, hx⟩
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        dsimp [aCyc, bCyc]
        rw [hk_eq, ← hy_eq]
    have hInj_abK : Function.Injective (fun k : Fin L => (aCyc k, bCyc k)) := by
      intro k₁ k₂ hEq
      have h1 : (eqvG k₁).1 = (eqvG k₂).1 := (Prod.mk.inj hEq).1
      exact eqvG.injective (Subtype.ext h1)
    have hbCyc_eq_next : ∀ k : Fin L,
        eNxt (eqvG k) = eqvG ⟨(k.val + 1) % L, Nat.mod_lt _ hL0⟩ := by
      intro k
      rw [heqvG_apply, heqvG_apply]
      have hsucc : eNxt ((eNxt ^ k.val) u₀) = (eNxt ^ (k.val + 1)) u₀ := by
        rw [pow_succ']
        rfl
      rw [hsucc]
      dsimp only
      by_cases hlt : k.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
      · have hkL : k.val + 1 = L := by have := k.isLt; omega
        rw [hkL, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hLPow]
    let δ : Fin M.n → Fin M.n → ℝ := fun u v =>
      if h : ∃ d : ℝ, |d| < 1 / 8 ∧ QuotientAddGroup.mk d = y₂_M (Pi.single v 1) - y₂_M (Pi.single u 1)
      then Classical.choose h else 0
    have hCornerTet : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
        ∀ w ∈ zhTetFinset t, ∃ c_w ∈ stdTetSet3, zhStdTetEmbed M.n t c_w = Pi.single w 1 := by
      intro t w hw
      dsimp [zhTetFinset] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · refine ⟨BraidClosure.mkR3 0 0 0, ?_, ?_⟩
        · simp [stdTetSet3, BraidClosure.mkR3]
        · ext j; simp [zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3]
      · refine ⟨BraidClosure.mkR3 1 0 0, ?_, ?_⟩
        · simp [stdTetSet3, BraidClosure.mkR3]
        · ext j; simp [zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3]
      · refine ⟨BraidClosure.mkR3 0 1 0, ?_, ?_⟩
        · simp [stdTetSet3, BraidClosure.mkR3]
        · ext j; simp [zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3]
      · refine ⟨BraidClosure.mkR3 0 0 1, ?_, ?_⟩
        · simp [stdTetSet3, BraidClosure.mkR3]
        · ext j; simp [zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3]
    have hDeltaTet : ∀ t ∈ M.tets, ∀ m_t : R3 →ᵃ[ℝ] ℝ,
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) →
        (∀ u ∈ stdTetSet3, y₂_M (zhStdTetEmbed M.n t u) = QuotientAddGroup.mk (m_t u)) →
        ∀ u v : Fin M.n, ∀ c_u ∈ stdTetSet3, ∀ c_v ∈ stdTetSet3,
          zhStdTetEmbed M.n t c_u = Pi.single u 1 →
          zhStdTetEmbed M.n t c_v = Pi.single v 1 →
          δ u v = m_t c_v - m_t c_u := by
      intro _ _ m_t hBnd hLift u v c_u hc_u c_v hc_v he_u he_v
      have hd₀_bnd : |m_t c_v - m_t c_u| < 1 / 8 := hBnd c_v hc_v c_u hc_u
      have hd₀_mk : (QuotientAddGroup.mk (m_t c_v - m_t c_u) : AddCircle (1 : ℝ)) =
          y₂_M (Pi.single v 1) - y₂_M (Pi.single u 1) := by
        rw [QuotientAddGroup.mk_sub, ← hLift c_v hc_v, ← hLift c_u hc_u, he_v, he_u]
      have hex : ∃ d : ℝ, |d| < 1 / 8 ∧
          QuotientAddGroup.mk d = y₂_M (Pi.single v 1) - y₂_M (Pi.single u 1) :=
        ⟨m_t c_v - m_t c_u, hd₀_bnd, hd₀_mk⟩
      have hspec : |δ u v| < 1 / 8 ∧
          QuotientAddGroup.mk (δ u v) = y₂_M (Pi.single v 1) - y₂_M (Pi.single u 1) := by
        dsimp only [δ]
        simp only [hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hzero : (QuotientAddGroup.mk (δ u v - (m_t c_v - m_t c_u)) : AddCircle (1 : ℝ)) = 0 := by
        rw [QuotientAddGroup.mk_sub, hspec.2, hd₀_mk, sub_self]
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
      rcases hzero with ⟨k, hk⟩
      have hk_eq : (k : ℝ) = δ u v - (m_t c_v - m_t c_u) := by simpa [zsmul_eq_mul] using hk
      have hlt1 : |(k : ℝ)| < 1 := by
        rw [hk_eq]
        calc |δ u v - (m_t c_v - m_t c_u)|
            ≤ |δ u v| + |m_t c_v - m_t c_u| := abs_sub _ _
          _ < 1 / 8 + 1 / 8 := add_lt_add hspec.1 hd₀_bnd
          _ < 1 := by norm_num
      rcases abs_lt.mp hlt1 with ⟨hlo, hhi⟩
      have hk_lo : (-1 : ℤ) < k := by exact_mod_cast hlo
      have hk_hi : k < (1 : ℤ) := by exact_mod_cast hhi
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero] at hk_eq
      linarith
    have hDeltaSkew : ∀ e ∈ surf2Edges M.n trisC, ∀ x ∈ e, ∀ y ∈ e, δ y x = - δ x y := by
      intro e he x hx y hy
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf_C, hef⟩
      rcases (hTriSubX f (List.mem_filter.mp hf_C).1).2.2 with ⟨t, ht, hft⟩
      obtain ⟨m_t, hBnd, hLift⟩ := hTetAff t ht
      obtain ⟨c_x, hc_x, hex⟩ := hCornerTet t x (hft (hef hx))
      obtain ⟨c_y, hc_y, hey⟩ := hCornerTet t y (hft (hef hy))
      rw [hDeltaTet t ht m_t hBnd hLift y x c_y hc_y c_x hc_x hey hex,
          hDeltaTet t ht m_t hBnd hLift x y c_x hc_x c_y hc_y hex hey]
      ring
    have hDeltaTri : ∀ q ∈ oriTrisC, δ q.1 q.2.1 + δ q.2.1 q.2.2 + δ q.2.2 q.1 = 0 := by
      intro q hq
      have hmem : triSet q ∈ trisC := by rw [← hMapOriC]; exact List.mem_map_of_mem hq
      rcases (hTriSubX _ (List.mem_filter.mp hmem).1).2.2 with ⟨t, ht, hft⟩
      obtain ⟨m_t, hBnd, hLift⟩ := hTetAff t ht
      obtain ⟨c_1, hc_1, he1⟩ := hCornerTet t q.1 (hft (by dsimp [triSet]; simp))
      obtain ⟨c_2, hc_2, he2⟩ := hCornerTet t q.2.1 (hft (by dsimp [triSet]; simp))
      obtain ⟨c_3, hc_3, he3⟩ := hCornerTet t q.2.2 (hft (by dsimp [triSet]; simp))
      rw [hDeltaTet t ht m_t hBnd hLift q.1 q.2.1 c_1 hc_1 c_2 hc_2 he1 he2,
          hDeltaTet t ht m_t hBnd hLift q.2.1 q.2.2 c_2 hc_2 c_3 hc_3 he2 he3,
          hDeltaTet t ht m_t hBnd hLift q.2.2 q.1 c_3 hc_3 c_1 hc_1 he3 he1]
      ring
    have hDeltaCycZero : ∑ k : Fin L, δ (aCyc k) (bCyc k) = 0 := by
      have hZero := hBdirSumZero δ hDeltaSkew hDeltaTri
      rw [← hBdirImg, Finset.sum_image (fun x _ y _ h => hInj_abK h)] at hZero
      exact hZero
    obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (y₂_M (Pi.single (aCyc ⟨0, hL0⟩) 1))
    let dStep : ℕ → ℝ := fun j => if hj : j < L then δ (aCyc ⟨j, hj⟩) (bCyc ⟨j, hj⟩) else 0
    have hdStepSumZero : ∑ j ∈ Finset.range L, dStep j = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      convert hDeltaCycZero using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [dStep, k.isLt]
    let Φ : Fin M.n → ℝ := fun i =>
      if hi : i ∈ V_c then r₀ + ∑ j ∈ Finset.range (eqvG.symm ⟨i, hi⟩).val, dStep j else 0
    have hPhiVal : ∀ k : Fin L, Φ (aCyc k) = r₀ + ∑ j ∈ Finset.range k.val, dStep j := by
      intro k
      have hk_in : aCyc k ∈ V_c := (eqvG k).2
      dsimp only [Φ]
      simp only [hk_in, ↓reduceDIte]
      have hsub : (⟨aCyc k, hk_in⟩ : ↥V_c) = eqvG k := Subtype.ext rfl
      rw [hsub, eqvG.symm_apply_apply]
    have hPhiDiff : ∀ k : Fin L, Φ (bCyc k) - Φ (aCyc k) = δ (aCyc k) (bCyc k) := by
      intro k
      let k_next : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL0⟩
      have hb_Phi : Φ (bCyc k) = Φ (aCyc k_next) :=
        congrArg Φ (congrArg Subtype.val (hbCyc_eq_next k))
      rw [hb_Phi, hPhiVal k_next, hPhiVal k]
      by_cases hlt : k.val + 1 < L
      · have hkn : k_next.val = k.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hkn, Finset.sum_range_succ]
        simp [dStep, k.isLt]
      · have hkL : k.val + 1 = L := by have := k.isLt; omega
        have hkn : k_next.val = 0 := by dsimp [k_next]; rw [hkL, Nat.mod_self]
        have hRangeL : ∑ j ∈ Finset.range (k.val + 1), dStep j = 0 := by
          rw [hkL]
          exact hdStepSumZero
        rw [Finset.sum_range_succ] at hRangeL
        rw [hkn, Finset.sum_range_zero]
        have hd_k : dStep k.val = δ (aCyc k) (bCyc k) := by
          dsimp only [dStep]
          simp only [k.isLt, ↓reduceDIte]
        linarith
    have hCycEdges : ∀ k : Fin L, ({aCyc k, bCyc k} : Finset (Fin M.n)) ∈ E_b :=
      fun k => (hBdirProps _ (hab_in_Bdir k)).1
    have hPhiVertLift : ∀ m : ℕ, ∀ hm : m < L,
        (QuotientAddGroup.mk (Φ (aCyc ⟨m, hm⟩)) : AddCircle (1 : ℝ)) =
          y₂_M (Pi.single (aCyc ⟨m, hm⟩) 1) := by
      intro m
      induction m with
      | zero =>
        intro hm0
        rw [hPhiVal ⟨0, hm0⟩, Finset.sum_range_zero, add_zero]
        exact hr₀
      | succ m ih =>
        intro hm1
        have hm : m < L := Nat.lt_of_succ_lt hm1
        have hdiff := hPhiDiff ⟨m, hm⟩
        have hb_eq : bCyc ⟨m, hm⟩ = aCyc ⟨m + 1, hm1⟩ := by
          have hstep : eNxt (eqvG ⟨m, hm⟩) = eqvG ⟨(m + 1) % L, Nat.mod_lt _ hL0⟩ :=
            hbCyc_eq_next ⟨m, hm⟩
          have hfin : (⟨(m + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = ⟨m + 1, hm1⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hm1)
          rw [hfin] at hstep
          exact congrArg Subtype.val hstep
        rw [hb_eq] at hdiff
        have hPhi_succ : Φ (aCyc ⟨m + 1, hm1⟩) =
            Φ (aCyc ⟨m, hm⟩) + δ (aCyc ⟨m, hm⟩) (aCyc ⟨m + 1, hm1⟩) := by linarith
        have he_m : ({aCyc ⟨m, hm⟩, bCyc ⟨m, hm⟩} : Finset (Fin M.n)) ∈ surf2Edges M.n trisC :=
          (Finset.mem_filter.mp (hCycEdges ⟨m, hm⟩)).1
        rcases (Finset.mem_filter.mp he_m).2.2 with ⟨f, hf_C, hef⟩
        rcases (hTriSubX f (List.mem_filter.mp hf_C).1).2.2 with ⟨t, ht, hft⟩
        obtain ⟨m_t, hBnd, hLift⟩ := hTetAff t ht
        have hu_t : aCyc ⟨m, hm⟩ ∈ zhTetFinset t :=
          hft (hef (Finset.mem_insert_self _ _))
        have hv_t : aCyc ⟨m + 1, hm1⟩ ∈ zhTetFinset t := by
          rw [← hb_eq]
          exact hft (hef (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        obtain ⟨c_u, hc_u, heu⟩ := hCornerTet t _ hu_t
        obtain ⟨c_v, hc_v, hev⟩ := hCornerTet t _ hv_t
        have hdel_eq := hDeltaTet t ht m_t hBnd hLift _ _ c_u hc_u c_v hc_v heu hev
        rw [hPhi_succ, QuotientAddGroup.mk_add, ih hm, hdel_eq, QuotientAddGroup.mk_sub,
            ← hLift c_v hc_v, ← hLift c_u hc_u, hev, heu]
        abel
    refine ⟨Φ, ?_⟩
    intro e he_b w hw
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hEb_card2 e he_b)
    have hex_k : ∃ k : Fin L, ({aCyc k, bCyc k} : Finset (Fin M.n)) = {x, y} := by
      rcases hBdryEdgeXor x y hxy he_b with ⟨hxy_in, _⟩ | ⟨hyx_in, _⟩
      · have hmem : (x, y) ∈ Finset.univ.image (fun k : Fin L => (aCyc k, bCyc k)) :=
          hBdirImg.symm ▸ hxy_in
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        exact ⟨k, by rw [(Prod.mk.inj hk).1, (Prod.mk.inj hk).2]⟩
      · have hmem : (y, x) ∈ Finset.univ.image (fun k : Fin L => (aCyc k, bCyc k)) :=
          hBdirImg.symm ▸ hyx_in
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        exact ⟨k, by rw [(Prod.mk.inj hk).1, (Prod.mk.inj hk).2, Finset.pair_comm y x]⟩
    rcases hex_k with ⟨k, hk_pair⟩
    rw [← hk_pair] at he_b hw
    let u := aCyc k
    let v := bCyc k
    have huv : u ≠ v := habCyc_ne k
    have hw_pair_sum : w u + w v = 1 := by
      have hsub : ({u, v} : Finset (Fin M.n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum1 := hw.2.1
      rw [← Finset.sum_subset hsub (fun i _ hi => hw.2.2 i hi), Finset.sum_pair huv] at hsum1
      exact hsum1
    let α : ℝ := w v
    have hwu : w u = 1 - α := by dsimp [α]; linarith
    have hα0 : 0 ≤ α := hw.1 v
    have h1α0 : 0 ≤ 1 - α := by rw [← hwu]; exact hw.1 u
    have hw_comb : (1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ) = w := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hiu : i = u
      · subst hiu
        simp [huv, hwu]
      · by_cases hiv : i = v
        · subst hiv
          simp [hiu, α]
        · have hni : i ∉ ({u, v} : Finset (Fin M.n)) := by simp [hiu, hiv]
          rw [hw.2.2 i hni]
          simp [hiu, hiv]
    have hPhiComb : ∑ i : Fin M.n, w i * Φ i = Φ u + α * δ u v := by
      have hsub : ({u, v} : Finset (Fin M.n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun i _ hi => by simp [hw.2.2 i hi]),
          Finset.sum_pair huv, hwu]
      have hdiff : Φ v - Φ u = δ u v := hPhiDiff k
      rw [← hdiff]
      ring
    have he_edges : ({u, v} : Finset (Fin M.n)) ∈ surf2Edges M.n trisC := (Finset.mem_filter.mp he_b).1
    rcases (Finset.mem_filter.mp he_edges).2.2 with ⟨f, hf_C, hef⟩
    rcases (hTriSubX f (List.mem_filter.mp hf_C).1).2.2 with ⟨t, ht, hft⟩
    obtain ⟨m_t, hBnd, hLift⟩ := hTetAff t ht
    obtain ⟨c_u, hc_u, heu⟩ := hCornerTet t u (hft (hef (Finset.mem_insert_self _ _)))
    obtain ⟨c_v, hc_v, hev⟩ := hCornerTet t v
      (hft (hef (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    let p_α : R3 := AffineMap.lineMap c_u c_v α
    have hp_eq : p_α = (1 - α) • c_u + α • c_v := AffineMap.lineMap_apply_module c_u c_v α
    have hp_tet : p_α ∈ stdTetSet3 := by
      rw [hp_eq]
      rcases hc_u with ⟨hu0, hu1, hu2, hus⟩
      rcases hc_v with ⟨hv0, hv1, hv2, hvs⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    have hp_embed : zhStdTetEmbed M.n t p_α = w := by
      have hlin : zhStdTetEmbed M.n t ((1 - α) • c_u + α • c_v) =
          (1 - α) • zhStdTetEmbed M.n t c_u + α • zhStdTetEmbed M.n t c_v := by
        ext j
        simp [zhStdTetEmbed, zhTetBaryComb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hp_eq, hlin, heu, hev, hw_comb]
    have hm_aff : m_t p_α = m_t c_u + α * δ u v := by
      have hdel := hDeltaTet t ht m_t hBnd hLift u v c_u hc_u c_v hc_v heu hev
      dsimp [p_α]
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hdel]
      simp only [smul_eq_mul]
      ring
    have hmk_lhs : (QuotientAddGroup.mk (Φ u + α * δ u v) : AddCircle (1 : ℝ)) =
        y₂_M (Pi.single u 1) + QuotientAddGroup.mk (α * δ u v) := by
      rw [QuotientAddGroup.mk_add]
      exact congrArg (· + QuotientAddGroup.mk (α * δ u v)) (hPhiVertLift k.val k.isLt)
    have hmk_rhs : (QuotientAddGroup.mk (m_t c_u + α * δ u v) : AddCircle (1 : ℝ)) =
        y₂_M (Pi.single u 1) + QuotientAddGroup.mk (α * δ u v) := by
      rw [QuotientAddGroup.mk_add, ← hLift c_u hc_u, heu]
    rw [hPhiComb, ← hp_embed, hLift p_α hp_tet, hm_aff, hmk_lhs, hmk_rhs]
  classical
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ P₁
    hInj_ι1 hX₁_inter hDisj_T' hCont_g hCont_ginv hMaps_g hMaps_ginv hLeft_g hRight_g
    hImg_g_m hImg_g_p
    M ι_M T_M_m T_M_p S_mid_M v_r2_M v_r3_M X ψ_M y₂_M oriTrisX
    hSlice hMapOri hNoDupDir trisX
  obtain ⟨_, _, _, _, _, _, _, hInj_ιM, _,
      hCl_m, hCl_p, _, hDisj_mp, _, _, hBdry_M,
      hImg_Tm, hImg_Tp, _, _, _, hCont_ψ, hCont_y2, _, _, hSlab_m, hSlab_p, _, hTetAff_full, _,
      hSurfVerts, hZeroSet, _, _, hBdryVertIff, hBdryEdgeIff, hBdryCarrSub,
      ⟨_, _, _, hTwoSided⟩, hEdgeMult, hVertLk_full⟩ := id hSlice
  have hBdrySubCarr : M.bdryCarrier ⊆ M.carrier := by
    rintro w ⟨f_b, ⟨_, hlen⟩, hw_fb⟩
    have hne : M.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_filter.mp ht with ⟨ht_mem, hsub_dec⟩
    have hsub : f_b ⊆ zhTetFinset t := of_decide_eq_true hsub_dec
    exact ⟨t, ht_mem, hw_fb.1, hw_fb.2.1, fun i hi => hw_fb.2.2 i (fun hif => hi (hsub hif))⟩
  have hSub_m_bdry : T_M_m ⊆ M.bdryCarrier := by
    intro w hw
    rw [hBdry_M]
    exact Or.inl (Or.inl hw)
  have hSub_p_bdry : T_M_p ⊆ M.bdryCarrier := by
    intro w hw
    rw [hBdry_M]
    exact Or.inl (Or.inr hw)
  have hSub_m_carr : T_M_m ⊆ M.carrier := Set.Subset.trans hSub_m_bdry hBdrySubCarr
  have hSub_p_carr : T_M_p ⊆ M.carrier := Set.Subset.trans hSub_p_bdry hBdrySubCarr
  have hImg_Tm_X1 : ι_M '' T_M_m ⊆ X₁ := by
    intro z hz
    rw [hImg_Tm] at hz
    have hz_u : z ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_left hz
    rw [← hX₁_inter] at hz_u
    exact hz_u.1
  have hImg_Tp_X1 : ι_M '' T_M_p ⊆ X₁ := by
    intro z hz
    rw [hImg_Tp] at hz
    have hz_u : z ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_right hz
    rw [← hX₁_inter] at hz_u
    exact hz_u.1
  have hImg_lid_m : g'₁_slab '' (ι_M '' T_M_m) =
      torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} := by
    rw [hImg_Tm, hImg_g_m]
  have hImg_lid_p : g'₁_slab '' (ι_M '' T_M_p) =
      torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} := by
    rw [hImg_Tp, hImg_g_p]
  obtain ⟨hBm_ne, hBm_pre, hBm_noSec⟩ :=
    hPillar1 W₁₁.n M ι_M X₁ g'₁_slab g'₁_slab_inv T_M_m (-(1 / 8 : ℝ)) c₁ ψ_M y₂_M
      hInj_ιM hLeft_g hCl_m hSub_m_carr hImg_Tm_X1 (by norm_num) hImg_lid_m
      hCont_ψ hCont_y2 hSlab_m
  obtain ⟨hBp_ne, hBp_pre, _⟩ :=
    hPillar1 W₁₁.n M ι_M X₁ g'₁_slab g'₁_slab_inv T_M_p (1 / 8 : ℝ) c₁ ψ_M y₂_M
      hInj_ιM hLeft_g hCl_p hSub_p_carr hImg_Tp_X1 (by norm_num) hImg_lid_p
      hCont_ψ hCont_y2 hSlab_p
  obtain ⟨V_m, V_p, C_m, C_p, E_m, E_p,
      hVm_ne, hVp_ne, hDisj_VmVp, hUnionV, hEdgeSubOr,
      hEm_eq, hEp_eq, hVm_bi, hBm_eq, hConn_m, hConn_p,
      hCm_mem, hVm_sub_Cm, hCp_mem, hVp_sub_Cp, hCompProps, hCompDisj⟩ :=
    hPillar2 M X T_M_m T_M_p c₁ ψ_M hCl_m hCl_p hDisj_mp hSub_m_bdry hSub_p_bdry
      hBm_ne hBm_pre hBp_ne hBp_pre hSurfVerts hZeroSet hBdryVertIff hBdryEdgeIff
      hBdryCarrSub (fun f hf => (hTwoSided f hf).1)
  let E_all := surf2BdryEdges M.n trisX
  have hEdgeCard2 : ∀ e ∈ E_all, e.card = 2 :=
    fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
  have hCm_eq_Cp : C_m = C_p := by
    by_contra hNe
    have hDisj_CmCp : Disjoint C_m C_p := hCompDisj C_m hCm_mem C_p hCp_mem hNe
    let E_b_Cm := surf2BdryEdges M.n (trisX.filter (fun f => decide (f ⊆ C_m)))
    have hEb_Cm_eq_Em : E_b_Cm = E_m := by
      dsimp only [E_b_Cm, trisX]
      rw [(hCompProps C_m hCm_mem).2.2, hEm_eq]
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he_all, he_Cm⟩
        refine ⟨he_all, ?_⟩
        rcases hEdgeSubOr e he_all with hm | hp
        · exact hm
        · exfalso
          obtain ⟨v, hve⟩ := Finset.card_pos.mp (by rw [hEdgeCard2 e he_all]; decide)
          exact Finset.disjoint_left.mp hDisj_CmCp (he_Cm hve) (hVp_sub_Cp (hp hve))
      · rintro ⟨he_all, he_Vm⟩
        exact ⟨he_all, Finset.Subset.trans he_Vm hVm_sub_Cm⟩
    have hTetAff : ∀ t ∈ M.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3, y₂_M (zhStdTetEmbed M.n t u) = QuotientAddGroup.mk (m_t u)) := by
      intro t ht
      obtain ⟨_, m_t, hBnd, hLift⟩ := hTetAff_full t ht
      exact ⟨m_t, fun u hu v hv => (hBnd u hu v hv).2, fun u hu => (hLift u hu).2⟩
    have hVertLink : ∀ v ∈ X,
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        (∃ e ∈ surf2BdryEdges M.n trisX, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
      fun v hv hex => ((hVertLk_full v hv).2.1 hex).1
    have hVm_bi' : V_m = E_b_Cm.biUnion id := by
      rw [hEb_Cm_eq_Em]
      exact hVm_bi
    have hConn_m' : IsSimpleGraphConn V_m E_b_Cm.toList := by
      rw [hEb_Cm_eq_Em]
      exact hConn_m
    obtain ⟨Φ, hPhiLift⟩ :=
      hPillar3 M X C_m V_m y₂_M oriTrisX hTetAff hEdgeMult hVertLink hMapOri hNoDupDir
        (hCompProps C_m hCm_mem).1 (hCompProps C_m hCm_mem).2.1 (hCompProps C_m hCm_mem).2.2
        hVm_bi' hConn_m'
    refine hBm_noSec Φ (fun w hw => ?_)
    have hw' : w ∈ ⋃ e ∈ E_m, simplexCarrier M.n e := hBm_eq ▸ hw
    rcases Set.mem_iUnion₂.mp hw' with ⟨e, he_m, hwe⟩
    have he_Cm : e ∈ E_b_Cm := hEb_Cm_eq_Em.symm ▸ he_m
    exact hPhiLift e he_Cm w hwe
  have hAnyBdryCompEqCm : ∀ C ∈ fc1SurfComps M X,
      (surf2BdryEdges M.n (trisX.filter (fun f => decide (f ⊆ C)))).Nonempty →
      C = C_m := by
    intro C hC ⟨e, he⟩
    have he_filt : e ∈ E_all.filter (fun e => e ⊆ C) := (hCompProps C hC).2.2 ▸ he
    rcases Finset.mem_filter.mp he_filt with ⟨he_all, he_C⟩
    obtain ⟨v, hve⟩ := Finset.card_pos.mp (by rw [hEdgeCard2 e he_all]; decide)
    have hv_Cm : v ∈ C_m := by
      rcases hEdgeSubOr e he_all with hm | hp
      · exact hVm_sub_Cm (hm hve)
      · rw [hCm_eq_Cp]
        exact hVp_sub_Cp (hp hve)
    by_contra hNe
    exact Finset.disjoint_left.mp (hCompDisj C hC C_m hCm_mem hNe) (he_C hve) hv_Cm
  refine ⟨?_, ?_⟩
  · intro C₁ hC₁ C₂ hC₂ h1 h2
    exact (hAnyBdryCompEqCm C₁ hC₁ h1).trans (hAnyBdryCompEqCm C₂ hC₂ h2).symm
  · intro C hC trisC E_b hNe
    have hCEq : C = C_m := hAnyBdryCompEqCm C hC hNe
    have hEb_eq_Eall : E_b = E_all := by
      dsimp only [E_b, trisC, E_all, trisX]
      rw [(hCompProps C hC).2.2]
      ext e
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro he_all
      rw [hCEq]
      rcases hEdgeSubOr e he_all with hm | hp
      · exact Finset.Subset.trans hm hVm_sub_Cm
      · rw [hCm_eq_Cp]
        exact Finset.Subset.trans hp hVp_sub_Cp
    refine ⟨V_m, V_p, E_m.toList, E_p.toList,
      hVm_ne, hVp_ne, hDisj_VmVp, ?_, ?_, ?_, ?_, hConn_m, hConn_p⟩
    · rw [hEb_eq_Eall]
      exact hUnionV
    · intro e he
      rw [hEb_eq_Eall] at he
      exact hEdgeSubOr e he
    · intro e
      rw [Finset.mem_toList, hEm_eq, Finset.mem_filter, hEb_eq_Eall]
    · intro e
      rw [Finset.mem_toList, hEp_eq, Finset.mem_filter, hEb_eq_Eall]


theorem cut2ad_proper_euler_bounds_and_measure_descent : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      ∀ (K₁ : ZHCombMan3)
        (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
        (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
        (X₀₁ C_star₁ : Finset (Fin K₁.n))
        (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
        (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
        (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
        (X₀' : Finset (Fin K'.n))
        (ψ_K' y₂_K' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
        C_star₁ ∈ fc1SurfComps K₁ X₀₁ →
        0 < cut2CompWeight K₁ X₀₁ C_star₁ →
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' X₀' ψ_K' y₂_K' →
        Cut2ADPatchEulerDecomp K₁ X₀₁ C_star₁ K' X₀' →
        cut2CompMeasure K' X₀' < cut2CompMeasure K₁ X₀₁ :=
by
  classical
  intro hEquiv W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus
    g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ P₁
    hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁ ψ_K₁ y₂_K₁
    K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' X₀' ψ_K' y₂_K'
    hSlice₁ hCstar_mem hw₀_pos hSlice' hDecomp
  let compChi : ∀ (M : ZHCombMan3), Finset (Fin M.n) → Finset (Fin M.n) → ℤ :=
    fun M X C =>
      let trisC := (fc1SurfTris M X).filter (fun f => decide (f ⊆ C))
      (C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ)
  let compHasBdry : ∀ (M : ZHCombMan3), Finset (Fin M.n) → Finset (Fin M.n) → Prop :=
    fun M X C =>
      (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).Nonempty
  have hWeight_bdry : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      compHasBdry M X C → cut2CompWeight M X C = (-compChi M X C).toNat := by
    intro M X C hB
    unfold cut2CompWeight cut2SurfTris
    exact if_pos hB
  have hWeight_closed : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      ¬ compHasBdry M X C → cut2CompWeight M X C = (1 - compChi M X C).toNat := by
    intro M X C hNB
    unfold cut2CompWeight cut2SurfTris
    exact if_neg hNB
  have hSliceBounds :
      ∀ (M : ZHCombMan3)
        (ι_M : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_M_m T_M_p S_mid_M : Set (Fin M.n → ℝ))
        (v_r2_M v_r3_M : Fin 4 → Fin M.n)
        (X : Finset (Fin M.n))
        (ψ_M y₂_M : (Fin M.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          M ι_M T_M_m T_M_p S_mid_M v_r2_M v_r3_M X ψ_M y₂_M →
        (∀ C₁ ∈ fc1SurfComps M X, ∀ C₂ ∈ fc1SurfComps M X,
          compHasBdry M X C₁ → compHasBdry M X C₂ → C₁ = C₂) ∧
        (∀ C ∈ fc1SurfComps M X,
          let trisC := (fc1SurfTris M X).filter (fun f => decide (f ⊆ C))
          (¬ compHasBdry M X C →
            FC1EDCoherentOriSurf2 M.n C trisC ∧
            Even (compChi M X C) ∧ compChi M X C ≤ 2) ∧
          (compHasBdry M X C →
            Even (compChi M X C) ∧ compChi M X C ≤ 0)) := by
    intro M ι_M T_M_m T_M_p S_mid_M v_r2_M v_r3_M X ψ_M y₂_M hSlice_M
    obtain ⟨_, _, _, _, _, hFC1_M, _, _, _,
        _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hVerts_M, _, hNo4_M, _, _, hBdryEdge_M, _,
        ⟨h_M, hValX_M, hTetSign_M, hTwoSided_M⟩, hMult_M, hVertLk_M⟩ := id hSlice_M
    have hTetSign'_M : ∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
        (∀ v ∈ zhTetFinset t, |h_M v - c₁| < 1 / 8 ∧ (h_M v = c₁ ↔ v ∈ X)) ∧
        ((∀ v ∈ zhTetFinset t \ X, h_M v < c₁) ∨ (∀ v ∈ zhTetFinset t \ X, c₁ < h_M v)) :=
      fun t ht hne => ⟨(hTetSign_M t ht hne).1, (hTetSign_M t ht hne).2.2⟩
    obtain ⟨⟨oriTrisX, hMapEq, hNoDupDir⟩, hCompCap⟩ :=
      cut2ad_two_sided_ori_and_two_cycle_cone_cap M X c₁ h_M
        hFC1_M hVerts_M hNo4_M hBdryEdge_M hValX_M hTetSign'_M hTwoSided_M hMult_M hVertLk_M
    obtain ⟨hBdryUniq, hBdryCycles⟩ :=
      cut2ad_slab_torus_bdry_cycles_and_y2_uniqueness
        W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
        hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
        hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
        M ι_M T_M_m T_M_p S_mid_M v_r2_M v_r3_M X ψ_M y₂_M oriTrisX
        hSlice_M hMapEq hNoDupDir
    refine ⟨hBdryUniq, fun C hC => ⟨?_, ?_⟩⟩
    · intro hNB
      have hEmpty : surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hNB
      have hCoh := (hCompCap C hC).1 hEmpty
      have hEvLe := cut2ad_coherent_closed_surf_even_and_le_two M.n C
        ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) hCoh
      exact ⟨hCoh, hEvLe.1, hEvLe.2⟩
    · intro hB
      obtain ⟨V_m, V_p, L_m, L_p, hVm_ne, hVp_ne, hDisj_mp, hUnion_mp, hSub_mp,
          hLm_iff, hLp_iff, hConn_m, hConn_p⟩ := hBdryCycles C hC hB
      obtain ⟨C_hat, tris_hat, hCoh_hat, hChi_hat⟩ :=
        (hCompCap C hC).2 V_m V_p L_m L_p
          hVm_ne hVp_ne hDisj_mp hUnion_mp hSub_mp hLm_iff hLp_iff hConn_m hConn_p
      obtain ⟨⟨k, hk⟩, hLe2⟩ :=
        cut2ad_coherent_closed_surf_even_and_le_two (M.n + 2) C_hat tris_hat hCoh_hat
      have hk' : compChi M X C + 2 = k + k := by
        dsimp only [compChi]
        linarith [hChi_hat, hk]
      have hLe2' : compChi M X C + 2 ≤ 2 := by
        dsimp only [compChi]
        linarith [hChi_hat, hLe2]
      exact ⟨⟨k - 1, by linarith⟩, by linarith⟩
  obtain ⟨_, hBounds₁⟩ := hSliceBounds K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1
    X₀₁ ψ_K₁ y₂_K₁ hSlice₁
  obtain ⟨hBdryUniq', hBounds'⟩ := hSliceBounds K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K'
    X₀' ψ_K' y₂_K' hSlice'
  obtain ⟨bystanders, C'_neg, C'_pos, tris_rem, tris_D_neg, tris_D_pos,
      γ_neg, γ_pos, p_neg, p_pos, r_neg, r_pos,
      hNegMem, hPosMem, hDisj_bp, hCompsEq, hBystSum, hChiJump, hBdryIff, hSepTris,
      hCont_neg, hLoop_neg, hMaps_neg, hEss_neg, hp_neg, hrCont_neg, hrMaps_neg, hrId_neg,
      hCont_pos, hLoop_pos, hMaps_pos, hEss_pos, hp_pos, hrCont_pos, hrMaps_pos, hrId_pos⟩ :=
    hDecomp
  let postComps : Finset (Finset (Fin K'.n)) := {C'_neg, C'_pos}
  have hClosedNegLe0 : C'_neg ≠ C'_pos → ¬ compHasBdry K' X₀' C'_neg →
      compChi K' X₀' C'_neg ≤ 0 := by
    intro hNe hNB_neg
    obtain ⟨hCoh_neg, ⟨k, hk⟩, hLe2⟩ := (hBounds' C'_neg hNegMem).1 hNB_neg
    have hNe2 : compChi K' X₀' C'_neg ≠ 2 := by
      intro hEq2
      obtain ⟨hSub_Dneg, hRem_neg, _, _⟩ := hSepTris hNe
      exact fc1ed_no_sphere_cap_via_two_cone_suspension hEquiv K'.n C'_neg
        ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg)))
        tris_rem tris_D_neg γ_neg p_neg r_neg
        hCoh_neg hEq2 hSub_Dneg hRem_neg
        hCont_neg hLoop_neg hMaps_neg hEss_neg hp_neg hrCont_neg hrMaps_neg hrId_neg
    omega
  have hClosedPosLe0 : C'_neg ≠ C'_pos → ¬ compHasBdry K' X₀' C'_pos →
      compChi K' X₀' C'_pos ≤ 0 := by
    intro hNe hNB_pos
    obtain ⟨hCoh_pos, ⟨k, hk⟩, hLe2⟩ := (hBounds' C'_pos hPosMem).1 hNB_pos
    have hNe2 : compChi K' X₀' C'_pos ≠ 2 := by
      intro hEq2
      obtain ⟨_, _, hSub_Dpos, hRem_pos⟩ := hSepTris hNe
      exact fc1ed_no_sphere_cap_via_two_cone_suspension hEquiv K'.n C'_pos
        ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos)))
        tris_rem tris_D_pos γ_pos p_pos r_pos
        hCoh_pos hEq2 hSub_Dpos hRem_pos
        hCont_pos hLoop_pos hMaps_pos hEss_pos hp_pos hrCont_pos hrMaps_pos hrId_pos
    omega
  let χ₀ : ℤ := compChi K₁ X₀₁ C_star₁
  have hPostLt :
      (∑ C' ∈ postComps, cut2CompWeight K' X₀' C') < cut2CompWeight K₁ X₀₁ C_star₁ := by
    by_cases hB₀ : compHasBdry K₁ X₀₁ C_star₁
    · rw [hWeight_bdry K₁ X₀₁ C_star₁ hB₀]
      have hw₀_pos' : 0 < (-χ₀).toNat := by
        rwa [hWeight_bdry K₁ X₀₁ C_star₁ hB₀] at hw₀_pos
      obtain ⟨⟨k₀, hk₀⟩, hLe0_star⟩ := (hBounds₁ C_star₁ hCstar_mem).2 hB₀
      have hχ₀_le_neg2 : χ₀ ≤ -2 := by
        dsimp only [χ₀] at hw₀_pos' ⊢
        omega
      by_cases hEq : C'_neg = C'_pos
      · have hSingle : postComps = {C'_neg} := by
          dsimp only [postComps]
          rw [hEq, Finset.pair_eq_singleton]
        rw [hSingle, Finset.sum_singleton]
        have hB_neg : compHasBdry K' X₀' C'_neg := by
          obtain ⟨C', hC'_mem, hB_C'⟩ := hBdryIff.mp hB₀
          change C' ∈ postComps at hC'_mem
          rw [hSingle, Finset.mem_singleton] at hC'_mem
          rwa [← hC'_mem]
        have hChi_neg : compChi K' X₀' C'_neg = χ₀ + 2 := by
          have hJ : (∑ C' ∈ postComps, compChi K' X₀' C') = χ₀ + 2 := hChiJump
          rwa [hSingle, Finset.sum_singleton] at hJ
        rw [hWeight_bdry K' X₀' C'_neg hB_neg, hChi_neg]
        omega
      · dsimp only [postComps]
        rw [Finset.sum_pair hEq]
        have hChiPair : compChi K' X₀' C'_neg + compChi K' X₀' C'_pos = χ₀ + 2 := by
          have hJ : (∑ C' ∈ postComps, compChi K' X₀' C') = χ₀ + 2 := hChiJump
          dsimp only [postComps] at hJ
          rwa [Finset.sum_pair hEq] at hJ
        obtain ⟨C'_b, hCb_mem, hB_Cb⟩ := hBdryIff.mp hB₀
        rcases Finset.mem_insert.mp hCb_mem with hCb_neg | hCb_pos
        · have hB_neg : compHasBdry K' X₀' C'_neg := hCb_neg ▸ hB_Cb
          have hNB_pos : ¬ compHasBdry K' X₀' C'_pos := fun hB_pos =>
            hEq (hBdryUniq' C'_neg hNegMem C'_pos hPosMem hB_neg hB_pos)
          have hLe_neg : compChi K' X₀' C'_neg ≤ 0 := ((hBounds' C'_neg hNegMem).2 hB_neg).2
          have hLe_pos : compChi K' X₀' C'_pos ≤ 0 := hClosedPosLe0 hEq hNB_pos
          rw [hWeight_bdry K' X₀' C'_neg hB_neg, hWeight_closed K' X₀' C'_pos hNB_pos]
          omega
        · rw [Finset.mem_singleton] at hCb_pos
          have hB_pos : compHasBdry K' X₀' C'_pos := hCb_pos ▸ hB_Cb
          have hNB_neg : ¬ compHasBdry K' X₀' C'_neg := fun hB_neg =>
            hEq (hBdryUniq' C'_neg hNegMem C'_pos hPosMem hB_neg hB_pos)
          have hLe_pos : compChi K' X₀' C'_pos ≤ 0 := ((hBounds' C'_pos hPosMem).2 hB_pos).2
          have hLe_neg : compChi K' X₀' C'_neg ≤ 0 := hClosedNegLe0 hEq hNB_neg
          rw [hWeight_closed K' X₀' C'_neg hNB_neg, hWeight_bdry K' X₀' C'_pos hB_pos]
          omega
    · rw [hWeight_closed K₁ X₀₁ C_star₁ hB₀]
      have hw₀_pos' : 0 < (1 - χ₀).toNat := by
        rwa [hWeight_closed K₁ X₀₁ C_star₁ hB₀] at hw₀_pos
      obtain ⟨_, ⟨k₀, hk₀⟩, hLe2_star⟩ := (hBounds₁ C_star₁ hCstar_mem).1 hB₀
      have hχ₀_le_0 : χ₀ ≤ 0 := by
        dsimp only [χ₀] at hw₀_pos' ⊢
        omega
      have hNB_neg : ¬ compHasBdry K' X₀' C'_neg := fun hB_neg =>
        hB₀ (hBdryIff.mpr ⟨C'_neg, Finset.mem_insert_self _ _, hB_neg⟩)
      have hNB_pos : ¬ compHasBdry K' X₀' C'_pos := fun hB_pos =>
        hB₀ (hBdryIff.mpr ⟨C'_pos, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hB_pos⟩)
      by_cases hEq : C'_neg = C'_pos
      · have hSingle : postComps = {C'_neg} := by
          dsimp only [postComps]
          rw [hEq, Finset.pair_eq_singleton]
        rw [hSingle, Finset.sum_singleton]
        have hChi_neg : compChi K' X₀' C'_neg = χ₀ + 2 := by
          have hJ : (∑ C' ∈ postComps, compChi K' X₀' C') = χ₀ + 2 := hChiJump
          rwa [hSingle, Finset.sum_singleton] at hJ
        rw [hWeight_closed K' X₀' C'_neg hNB_neg, hChi_neg]
        omega
      · dsimp only [postComps]
        rw [Finset.sum_pair hEq]
        have hChiPair : compChi K' X₀' C'_neg + compChi K' X₀' C'_pos = χ₀ + 2 := by
          have hJ : (∑ C' ∈ postComps, compChi K' X₀' C') = χ₀ + 2 := hChiJump
          dsimp only [postComps] at hJ
          rwa [Finset.sum_pair hEq] at hJ
        have hLe_neg : compChi K' X₀' C'_neg ≤ 0 := hClosedNegLe0 hEq hNB_neg
        have hLe_pos : compChi K' X₀' C'_pos ≤ 0 := hClosedPosLe0 hEq hNB_pos
        rw [hWeight_closed K' X₀' C'_neg hNB_neg, hWeight_closed K' X₀' C'_pos hNB_pos]
        omega
  have hLhs : cut2CompMeasure K' X₀' =
      (∑ C' ∈ bystanders, cut2CompWeight K' X₀' C') +
      (∑ C' ∈ postComps, cut2CompWeight K' X₀' C') := by
    unfold cut2CompMeasure cut2SurfComps
    rw [hCompsEq, Finset.sum_union hDisj_bp]
  have hRhs : cut2CompMeasure K₁ X₀₁ =
      (∑ C ∈ (fc1SurfComps K₁ X₀₁).erase C_star₁, cut2CompWeight K₁ X₀₁ C) +
      cut2CompWeight K₁ X₀₁ C_star₁ := by
    unfold cut2CompMeasure cut2SurfComps
    exact (Finset.sum_erase_add (fc1SurfComps K₁ X₀₁) (cut2CompWeight K₁ X₀₁) hCstar_mem).symm
  rw [hLhs, hRhs, hBystSum]
  exact Nat.add_lt_add_left hPostLt _


theorem cut2_arrangement_2handle_compression_descent : CombDisk2SquareParamProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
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
        ∃ (K' : ZHCombMan3)
          (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
          (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
          (X₀' : Finset (Fin K'.n))
          (ψ_K' y₂_K' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ)),
          IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
            K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' X₀' ψ_K' y₂_K' ∧
          cut2CompMeasure K' X₀' < cut2CompMeasure K X₀ :=
by
  intro _hDiskParam hEquiv hArr
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
    P₁
    hMan_W11 hBdry_W11 ht0 _hMan_M1 hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K C_star σ_attach α_mid E_box
    hSlice hHandle
  obtain ⟨K₁, ι_K₁, T_K₁_m, T_K₁_p, S_mid_K₁, v_r2_1, v_r3_1, X₀₁, C_star₁,
      ψ_K₁, y₂_K₁, E_box₁, u_box, cells_E₁, t_of_cell₁, hSlice₁, hIso₁, hMeas₁⟩ :=
    cut2ad_shell_isolation_and_box_pullback
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      hMan_W11 hBdry_W11 ht0 hInj_ι1 hInter_X1_M1
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K C_star σ_attach α_mid E_box
      hSlice hHandle
  obtain ⟨δ_surg, hδ_surg, hSurgAll⟩ :=
    cut2ad_usurg_blend_and_proper_slice_preservation hEquiv hArr
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      hMan_W11 hBdry_W11 ht0 hInj_ι1
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁ ψ_K₁ y₂_K₁
      σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ hSlice₁ hIso₁
  obtain ⟨hr2_lo, hr2_r3, hr3_hi, _, _, hFC1_K1, hPre_K1, hInj_K1, _,
      hCl_m1, hCl_p1, hCl_s1, hDisj_mp1, hDisj_ms1, hDisj_ps1, hBdry_K1,
      _, _, hShell_K1, _, _, _, _, _, _, _, _, _, _, _,
      hVerts_1, _, hNo4_1, hNoChord_1, _, hBdryEdge_1, _,
      ⟨_, _, _, hTwoSided_1⟩, hMult_1, _⟩ := id hSlice₁
  obtain ⟨M_grid, ℒ, K', ι_K', T_K'_m, T_K'_p, S_mid_K', v_r2_K', v_r3_K', ι_ref, hArrSpec⟩ :=
    cut2ad_shell_preserving_arr_refinement_man3 hEquiv hArr
      W₁₁ K₁ t₀ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1
      δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
      hr2_lo hr2_r3 hr3_hi hMan_W11 hBdry_W11 ht0
      hFC1_K1 hPre_K1 hInj_K1 hCl_m1 hCl_p1 hCl_s1
      hDisj_mp1 hDisj_ms1 hDisj_ps1 hBdry_K1 hShell_K1 hIso₁.1 hδ_surg
  obtain ⟨hSlice', hCore'⟩ :=
    hSurgAll M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref hArrSpec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hVerts_p, _, _, _, _, hBdryEdge_p, _, _, hMult_p, _⟩ := id hSlice'
  have hNotBdry_1 : ∀ f ∈ fc1SurfTris K₁ X₀₁, ¬ K₁.isBdryFace f :=
    fun f hf => (hTwoSided_1 f hf).1
  have hDecomp : Cut2ADPatchEulerDecomp K₁ X₀₁ C_star₁ K' (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref) :=
    cut2ad_surgered_patch_decomp_and_euler_jump hArr
      W₁₁ t₀ X₁ r₂ r₃ c₁ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁ ψ_K₁
      σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hFC1_K1 hVerts_1 hNo4_1 hNoChord_1 hBdryEdge_1 hNotBdry_1 hMult_1
      hIso₁ hArrSpec hVerts_p hBdryEdge_p hMult_p hCore'
  have hHandle₁ := hIso₁.2.2.1
  have hLt₁ : cut2CompMeasure K' (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref) < cut2CompMeasure K₁ X₀₁ :=
    cut2ad_proper_euler_bounds_and_measure_descent hEquiv
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
      hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁ ψ_K₁ y₂_K₁
      K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K'
      (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref)
      (cut2adPsiPrime c₁ σ_attach ψ_K₁ E_box₁ u_box ι_ref)
      (y₂_K₁ ∘ ι_ref)
      hSlice₁ hHandle₁.1 hHandle₁.2.1 hSlice' hDecomp
  rw [hMeas₁] at hLt₁
  exact ⟨K', ι_K', T_K'_m, T_K'_p, S_mid_K', v_r2_K', v_r3_K',
    cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref,
    cut2adPsiPrime c₁ σ_attach ψ_K₁ E_box₁ u_box ι_ref,
    y₂_K₁ ∘ ι_ref, hSlice', hLt₁⟩


theorem cut2e_tet_and_face_stellar_with_bdry : (∀ (K : ZHCombMan3), IsFC1CombMan3 K → ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty → (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) → s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) →
    (∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m), Function.Injective g → let tris' := tris.map (fun f => f.image g); ((IsClosedCombSurf2 n tris ∧ IsSimpleGraphConn (surf2Verts n tris) tris ∧ ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) → IsClosedCombSurf2 m tris' ∧ IsSimpleGraphConn (surf2Verts m tris') tris' ∧ ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧ (IsCombDisk2 n tris → IsCombDisk2 m tris' ∧ ∀ e' : Finset (Fin m), e' ∈ surf2BdryEdges m tris' ↔ ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) →
    (∀ (m : ℕ) (p_a p_b : Fin m) (C : List (Finset (Fin m))), p_a ≠ p_b → C ≠ [] → C.Nodup → (∀ s ∈ C, s.card = 2 ∧ p_a ∉ s ∧ p_b ∉ s) → let V_C := Finset.univ.filter (fun u : Fin m => ∃ s ∈ C, u ∈ s); let tris_susp := C.flatMap (fun s => [insert p_a s, insert p_b s]); IsSimpleGraphConn V_C C → (∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2) → IsClosedCombSurf2 m tris_susp ∧ IsSimpleGraphConn (surf2Verts m tris_susp) tris_susp ∧ ((surf2Verts m tris_susp).card : ℤ) - ((surf2Edges m tris_susp).card : ℤ) + (tris_susp.length : ℤ) = 2) →
    (∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y : Fin n), x ≠ y → (tris.filter (fun f => decide ({x, y} ⊆ f))).length = 2 → let tris' := tris.flatMap (fun f => if x ∈ f ∧ y ∈ f then [f.image (fc1iRepVert y), f.image (fc1iRepVert x)] else [f.image Fin.castSucc]); ((IsClosedCombSurf2 n tris ∧ IsSimpleGraphConn (surf2Verts n tris) tris ∧ ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) → IsClosedCombSurf2 (n + 1) tris' ∧ IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧ ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧ (IsCombDisk2 n tris → IsCombDisk2 (n + 1) tris' ∧ ∀ e' : Finset (Fin (n + 1)), e' ∈ surf2BdryEdges (n + 1) tris' ↔ ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)) →
    (∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y : Fin n), x ≠ y → {x, y} ∈ surf2BdryEdges n tris → let tris' := tris.flatMap (fun f => if x ∈ f ∧ y ∈ f then [f.image (fc1iRepVert y), f.image (fc1iRepVert x)] else [f.image Fin.castSucc]); IsCombDisk2 n tris → IsCombDisk2 (n + 1) tris' ∧ ∀ e' : Finset (Fin (n + 1)), e' ∈ surf2BdryEdges (n + 1) tris' ↔ (∃ e ∈ surf2BdryEdges n tris, e ≠ {x, y} ∧ e' = e.image Fin.castSucc) ∨ e' = {x.castSucc, Fin.last n} ∨ e' = {Fin.last n, y.castSucc}) →
    (∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y z : Fin n), x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin n)) ∈ tris → let tris' := tris.flatMap (fun f => if f = ({x, y, z} : Finset (Fin n)) then [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)] else [f.image Fin.castSucc]); ((IsClosedCombSurf2 n tris ∧ IsSimpleGraphConn (surf2Verts n tris) tris ∧ ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) → IsClosedCombSurf2 (n + 1) tris' ∧ IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧ ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧ (IsCombDisk2 n tris → IsCombDisk2 (n + 1) tris' ∧ ∀ e' : Finset (Fin (n + 1)), e' ∈ surf2BdryEdges (n + 1) tris' ↔ ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)) →
    (∀ (M : ZHCombMan3) (t₀_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      IsFC1CombMan3 M → t₀_M ∈ M.tets →
      let M' : ZHCombMan3 := {
        n := M.n + 1
        tets := M.tets.flatMap (fun t =>
          if zhTetFinset t = zhTetFinset t₀_M then
            [fc1iMapTet4 (fc1iRepVert t.1) t,
             fc1iMapTet4 (fc1iRepVert t.2.1) t,
             fc1iMapTet4 (fc1iRepVert t.2.2.1) t,
             fc1iMapTet4 (fc1iRepVert t.2.2.2) t]
          else
            [fc1iMapTet4 Fin.castSucc t]) }
      let π₄ : (Fin (M.n + 1) → ℝ) → (Fin M.n → ℝ) :=
        fun w i => w i.castSucc + w (Fin.last M.n) * (if i ∈ zhTetFinset t₀_M then (1 / 4 : ℝ) else 0)
      IsFC1CombMan3 M' ∧
      (∃ σ₄ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
        Continuous σ₄ ∧
        Set.MapsTo π₄ M'.carrier M.carrier ∧
        Set.MapsTo σ₄ M.carrier M'.carrier ∧
        (∀ w ∈ M'.carrier, σ₄ (π₄ w) = w) ∧
        (∀ z : Fin M.n → ℝ, π₄ (σ₄ z) = z)) ∧
      (∀ w ∈ M'.carrier, π₄ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier)) ∧
    (∀ (M : ZHCombMan3) (a b c : Fin M.n),
      IsFC1CombMan3 M → a ≠ b → b ≠ c → c ≠ a →
      (∃ t ∈ M.tets, ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) →
      let M' := fc1spgStellarTri M a b c
      let π₃ := fc1spgPiStep a b c
      IsFC1CombMan3 M' ∧
      (∃ σ₃ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
        Continuous σ₃ ∧
        Set.MapsTo π₃ M'.carrier M.carrier ∧
        Set.MapsTo σ₃ M.carrier M'.carrier ∧
        (∀ w ∈ M'.carrier, σ₃ (π₃ w) = w) ∧
        (∀ z : Fin M.n → ℝ, π₃ (σ₃ z) = z)) ∧
      (∀ w ∈ M'.carrier, π₃ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier)) :=
by
  intro hFull hRelabel hSusp hIntEdgeSub hBdryEdgeSub hTriSub
  
  let rep5 : Fin 4 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    ![(4, 1, 2, 3), (0, 4, 2, 3), (0, 1, 4, 3), (0, 1, 2, 4)]
  have hSame5 : ∀ i j : Fin 4, i ≠ j → ∀ p q r : Fin 5,
      ¬ (zhTetHasOrientedFace (rep5 i) p q r = true ∧
         zhTetHasOrientedFace (rep5 j) p q r = true) := by
    decide

  let T4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
  have hSphT4 : IsClosedCombSurf2 4 T4 ∧
      IsSimpleGraphConn (surf2Verts 4 T4) T4 ∧
      ((surf2Verts 4 T4).card : ℤ) - ((surf2Edges 4 T4).card : ℤ) + (T4.length : ℤ) = 2 := by
    refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, ?_, by decide⟩
    · intro v _hv
      refine ⟨⟨by revert v; decide, ?_⟩, by revert v; decide⟩
      intro a ha b hb
      fin_cases v <;> fin_cases a <;> fin_cases b
      all_goals
        first
        | exact Relation.ReflTransGen.refl
        | (apply Relation.ReflTransGen.single; decide)
        | (exfalso; revert ha; decide)
        | (exfalso; revert hb; decide)
    · refine ⟨by decide, ?_⟩
      intro u _hu v _hv
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact Relation.ReflTransGen.refl
        | (apply Relation.ReflTransGen.single; decide)

  let D3_4 : List (Finset (Fin 4)) := [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}]
  have hDisk4 : IsCombDisk2 4 D3_4 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide, ?_, by decide⟩
    · intro v _hv
      refine ⟨⟨by revert v; decide, ?_⟩, ?_, ?_⟩
      · intro a ha b hb
        fin_cases v <;> fin_cases a <;> fin_cases b
        all_goals
          first
          | exact Relation.ReflTransGen.refl
          | (apply Relation.ReflTransGen.single; decide)
          | (refine Relation.ReflTransGen.trans (b := (3 : Fin 4))
               (Relation.ReflTransGen.single ?_) (Relation.ReflTransGen.single ?_) <;> decide)
          | (exfalso; revert ha; decide)
          | (exfalso; revert hb; decide)
      · revert v; decide
      · revert v; decide
    · refine ⟨by decide, ?_⟩
      intro u _hu v _hv
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact Relation.ReflTransGen.refl
        | (apply Relation.ReflTransGen.single; decide)
    · intro u hu v hv
      fin_cases u <;> fin_cases v
      all_goals
        first
        | exact Relation.ReflTransGen.refl
        | (apply Relation.ReflTransGen.single; decide)
        | (exfalso; revert hu; decide)
        | (exfalso; revert hv; decide)

  classical
  
  have hDistinct4 : ∀ {m : ℕ} {t : Fin m × Fin m × Fin m × Fin m},
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    clear hSame5 hSphT4 hDisk4 rep5 T4 D3_4
    intro m ⟨u₀, u₁, u₂, u₃⟩ hcard
    dsimp [zhTetFinset] at hcard ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({u₀, u₀, u₂, u₃} : Finset (Fin m)) = {u₀, u₂, u₃} := by ext; simp
      rw [hsub] at hcard
      have := Finset.card_insert_le u₀ ({u₂, u₃} : Finset (Fin m))
      have := Finset.card_insert_le u₂ ({u₃} : Finset (Fin m))
      rw [Finset.card_singleton] at *; omega
    · have hsub : ({u₀, u₁, u₀, u₃} : Finset (Fin m)) = {u₀, u₁, u₃} := by ext; simp; tauto
      rw [hsub] at hcard
      have := Finset.card_insert_le u₀ ({u₁, u₃} : Finset (Fin m))
      have := Finset.card_insert_le u₁ ({u₃} : Finset (Fin m))
      rw [Finset.card_singleton] at *; omega
    · have hsub : ({u₀, u₁, u₂, u₀} : Finset (Fin m)) = {u₀, u₁, u₂} := by ext; simp; tauto
      rw [hsub] at hcard
      have := Finset.card_insert_le u₀ ({u₁, u₂} : Finset (Fin m))
      have := Finset.card_insert_le u₁ ({u₂} : Finset (Fin m))
      rw [Finset.card_singleton] at *; omega
    · have hsub : ({u₀, u₁, u₁, u₃} : Finset (Fin m)) = {u₀, u₁, u₃} := by ext; simp
      rw [hsub] at hcard
      have := Finset.card_insert_le u₀ ({u₁, u₃} : Finset (Fin m))
      have := Finset.card_insert_le u₁ ({u₃} : Finset (Fin m))
      rw [Finset.card_singleton] at *; omega
    · have hsub : ({u₀, u₁, u₂, u₁} : Finset (Fin m)) = {u₀, u₁, u₂} := by ext; simp; tauto
      rw [hsub] at hcard
      have := Finset.card_insert_le u₀ ({u₁, u₂} : Finset (Fin m))
      have := Finset.card_insert_le u₁ ({u₂} : Finset (Fin m))
      rw [Finset.card_singleton] at *; omega
    · have hsub : ({u₀, u₁, u₂, u₂} : Finset (Fin m)) = {u₀, u₁, u₂} := by ext; simp
      rw [hsub] at hcard
      have := Finset.card_insert_le u₀ ({u₁, u₂} : Finset (Fin m))
      have := Finset.card_insert_le u₁ ({u₂} : Finset (Fin m))
      rw [Finset.card_singleton] at *; omega

  have hInj_rep : ∀ {n : ℕ} (u : Fin n), Function.Injective (fc1iRepVert u) := by
    intro n u x y hxy
    dsimp [fc1iRepVert] at hxy
    split_ifs at hxy with hxu hyu
    · exact hxu.trans hyu.symm
    · exact False.elim ((Fin.castSucc_ne_last y) hxy.symm)
    · exact False.elim ((Fin.castSucc_ne_last x) hxy)
    · exact Fin.castSucc_inj.mp hxy

  have hRange_rep : ∀ {n : ℕ} (u : Fin n) (z : Fin (n + 1)),
      (∃ x : Fin n, fc1iRepVert u x = z) ↔ z ≠ u.castSucc := by
    intro n u z
    constructor
    · rintro ⟨x, rfl⟩ hEq
      dsimp [fc1iRepVert] at hEq
      split_ifs at hEq with hxu
      · exact (Fin.castSucc_ne_last u) hEq.symm
      · exact hxu (Fin.castSucc_inj.mp hEq)
    · refine Fin.lastCases ?_ ?_ z
      · intro _; exact ⟨u, by simp [fc1iRepVert]⟩
      · intro x hne
        have hxu : x ≠ u := fun h => hne (by rw [h])
        exact ⟨x, by simp [fc1iRepVert, hxu]⟩

  have hTetMap : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂) (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro m₁ m₂ g t
    ext y
    simp only [zhTetFinset, fc1iMapTet4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨t.1, Or.inl rfl, rfl⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases ha with rfl | rfl | rfl | rfl <;> tauto

  have hRepImage : ∀ {n : ℕ} (u : Fin n) (S : Finset (Fin n)), u ∈ S →
      S.image (fc1iRepVert u) = insert (Fin.last n) ((S \ {u}).image Fin.castSucc) := by
    intro n u S hu
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    refine Fin.lastCases ?_ ?_ z
    · simp only [true_or, iff_true]
      exact ⟨u, hu, by simp [fc1iRepVert]⟩
    · intro x
      simp only [Fin.castSucc_ne_last, false_or]
      constructor
      · rintro ⟨y, hyS, hyEq⟩
        dsimp [fc1iRepVert] at hyEq
        split_ifs at hyEq with hyu
        · exact False.elim ((Fin.castSucc_ne_last x) hyEq.symm)
        · have hyx : y = x := Fin.castSucc_inj.mp hyEq
          exact ⟨y, ⟨hyS, hyu⟩, by rw [hyx]⟩
      · rintro ⟨y, ⟨hyS, hyu⟩, hyEq⟩
        exact ⟨y, hyS, by simp [fc1iRepVert, hyu, hyEq]⟩

  have hRepSdiff : ∀ {n : ℕ} (u v : Fin n) (S : Finset (Fin n)), u ≠ v →
      S.image (fc1iRepVert u) \ {v.castSucc} = (S \ {v}).image (fc1iRepVert u) := by
    intro n u v S huv
    have hv_eq : ({v} : Finset (Fin n)).image (fc1iRepVert u) = {v.castSucc} := by
      rw [Finset.image_singleton]
      simp [fc1iRepVert, huv.symm]
    rw [Finset.image_sdiff _ _ (hInj_rep u), hv_eq]

  have hCastSdiff : ∀ {n : ℕ} (v : Fin n) (S : Finset (Fin n)),
      S.image Fin.castSucc \ {v.castSucc} = (S \ {v}).image Fin.castSucc := by
    intro n v S
    rw [Finset.image_sdiff _ _ (Fin.castSucc_injective n), Finset.image_singleton]

  have hOriMap : ∀ {m₁ m₂ : ℕ} {g : Fin m₁ → Fin m₂}, Function.Injective g →
      ∀ (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (x y z : Fin m₁),
        zhTetHasOrientedFace (fc1iMapTet4 g t) (g x) (g y) (g z) =
          zhTetHasOrientedFace t x y z := by
    intro m₁ m₂ g hg t x y z
    simp [zhTetHasOrientedFace, zhEvenCycle3, fc1iMapTet4, hg.eq_iff]

  have hOriSub : ∀ {m : ℕ} {t : Fin m × Fin m × Fin m × Fin m} {p q r : Fin m},
      (zhTetFinset t).card = 4 → zhTetHasOrientedFace t p q r = true →
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ ({p, q, r} : Finset (Fin m)) ⊆ zhTetFinset t := by
    clear hSame5 hSphT4 hDisk4 rep5 T4 D3_4 hInj_rep hRange_rep hTetMap hRepImage hRepSdiff hCastSdiff hOriMap
    intro m ⟨u₀, u₁, u₂, u₃⟩ p q r hcard hori
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 hcard
    dsimp at h01 h02 h03 h12 h13 h23
    have hmem : ∀ x, (x = u₀ ∨ x = u₁ ∨ x = u₂ ∨ x = u₃) → x ∈ zhTetFinset (u₀, u₁, u₂, u₃) := by
      intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; exact hx
    dsimp [zhTetHasOrientedFace, zhEvenCycle3] at hori
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hori
    rcases hori with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                       (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                     (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    all_goals
      refine ⟨by first | assumption | (symm; assumption),
              by first | assumption | (symm; assumption),
              by first | assumption | (symm; assumption), ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hmem _ (by tauto)

  have hSameParentOrient : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ u v : Fin n, u ∈ zhTetFinset t → v ∈ zhTetFinset t → u ≠ v →
      ∀ p q r : Fin (n + 1),
        ¬ (zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert u) t) p q r = true ∧
           zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert v) t) p q r = true) := by
    intro n t hcard u v hu hv huv p q r ⟨hp1, hp2⟩
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 hcard
    let g5 : Fin 5 → Fin (n + 1) :=
      ![t.1.castSucc, t.2.1.castSucc, t.2.2.1.castSucc, t.2.2.2.castSucc, Fin.last n]
    have hg5 : Function.Injective g5 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [g5] at hij
      all_goals
        first
        | rfl
        | exact False.elim ((Fin.castSucc_ne_last _) hij)
        | exact False.elim ((Fin.castSucc_ne_last _) hij.symm)
        | exact False.elim (by have := Fin.castSucc_inj.mp hij; tauto)
    have hSlotRep : ∀ w ∈ zhTetFinset t, ∃ k : Fin 4,
        fc1iMapTet4 (fc1iRepVert w) t = fc1iMapTet4 g5 (rep5 k) ∧
        (![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin n) k = w := by
      intro w hw
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · refine ⟨0, ?_, rfl⟩
        simp [fc1iMapTet4, fc1iRepVert, rep5, g5, h01.symm, h02.symm, h03.symm]
      · refine ⟨1, ?_, rfl⟩
        simp [fc1iMapTet4, fc1iRepVert, rep5, g5, h01, h12.symm, h13.symm]
      · refine ⟨2, ?_, rfl⟩
        simp [fc1iMapTet4, fc1iRepVert, rep5, g5, h02, h12, h23.symm]
      · refine ⟨3, ?_, rfl⟩
        simp [fc1iMapTet4, fc1iRepVert, rep5, g5, h03, h13, h23]
    obtain ⟨i, hi_eq, hi_w⟩ := hSlotRep u hu
    obtain ⟨j, hj_eq, hj_w⟩ := hSlotRep v hv
    have hij : i ≠ j := fun h => huv (by rw [← hi_w, ← hj_w, h])
    rw [hi_eq] at hp1
    rw [hj_eq] at hp2
    have hcard_i : (zhTetFinset (fc1iMapTet4 g5 (rep5 i))).card = 4 := by
      rw [← hi_eq, hTetMap, Finset.card_image_of_injective _ (hInj_rep u), hcard]
    obtain ⟨_, _, _, hsub_pqr⟩ := hOriSub hcard_i hp1
    rw [hTetMap] at hsub_pqr
    have hp_in : p ∈ (zhTetFinset (rep5 i)).image g5 := hsub_pqr (by simp)
    have hq_in : q ∈ (zhTetFinset (rep5 i)).image g5 := hsub_pqr (by simp)
    have hr_in : r ∈ (zhTetFinset (rep5 i)).image g5 := hsub_pqr (by simp)
    obtain ⟨p₀, _, rfl⟩ := Finset.mem_image.mp hp_in
    obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hq_in
    obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hr_in
    rw [hOriMap hg5] at hp1 hp2
    exact hSame5 i j hij p₀ q₀ r₀ ⟨hp1, hp2⟩

  have hUnivC7b2 : ∀ (K : ZHCombMan3) (v : Fin K.n) (e : Finset (Fin K.n)),
      e ∈ surf2BdryEdges K.n
        ((K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v})) ↔
      (e.card = 2 ∧ v ∉ e ∧ K.isBdryFace (insert v e)) := by
    intro K v e
    let lkTris := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v})
    have hLenEq : v ∉ e →
        (lkTris.filter (fun f => decide (e ⊆ f))).length =
          (K.tets.filter (fun t => decide (insert v e ⊆ zhTetFinset t))).length := by
      intro hvne
      dsimp [lkTris]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro t _ht
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hsub, hvt⟩ x hx
        rcases Finset.mem_insert.mp hx with rfl | hxe
        · exact hvt
        · exact (Finset.mem_sdiff.mp (hsub hxe)).1
      · intro hsub
        refine ⟨fun x hxe => Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem hxe), ?_⟩,
          hsub (Finset.mem_insert_self v e)⟩
        exact Finset.notMem_singleton.mpr (fun hxv => hvne (hxv ▸ hxe))
    constructor
    · intro he
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨⟨hcard2, ⟨f, hf_mem, he_sub⟩⟩, hlen1⟩
      rcases List.mem_map.mp hf_mem with ⟨t, _, rfl⟩
      have hvne : v ∉ e := fun hve =>
        (Finset.mem_sdiff.mp (he_sub hve)).2 (Finset.mem_singleton_self v)
      refine ⟨hcard2, hvne, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvne, hcard2]
      · rw [← hLenEq hvne]; exact hlen1
    · rintro ⟨hcard2, hvne, _, hlen1⟩
      have hlen_lk : (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 := by
        rw [hLenEq hvne]; exact hlen1
      have hne : lkTris.filter (fun f => decide (e ⊆ f)) ≠ [] := by
        intro hnil; rw [hnil] at hlen_lk; simp at hlen_lk
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.mem_filter, decide_eq_true_eq] at hf
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hcard2, ⟨f, hf.1, hf.2⟩⟩, hlen_lk⟩

  have hUnivC7b3_sup : ∀ (K : ZHCombMan3) (v : Fin K.n) (f : Finset (Fin K.n)) (w : Fin K.n → ℝ),
      K.isBdryFace f → v ∈ f → w ∈ zhSimplexCarrier K.n f →
      w ∈ K.closedStar v ∩ K.bdryCarrier := by
    intro K v f w hf hvf hw
    have hne : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) ≠ [] := by
      intro hnil; have h1 := hf.2; rw [hnil] at h1; simp at h1
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht
    refine ⟨⟨t, ht.1, ht.2 hvf, ?_⟩, ⟨f, hf, hw⟩⟩
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (ht.2 hif))⟩

  have hPermSphere : ∀ {m : ℕ} {L₁ L₂ : List (Finset (Fin m))}, List.Perm L₁ L₂ →
      (IsClosedCombSurf2 m L₁ ∧
       IsSimpleGraphConn (surf2Verts m L₁) L₁ ∧
       ((surf2Verts m L₁).card : ℤ) - ((surf2Edges m L₁).card : ℤ) + (L₁.length : ℤ) = 2) →
      IsClosedCombSurf2 m L₂ ∧
      IsSimpleGraphConn (surf2Verts m L₂) L₂ ∧
      ((surf2Verts m L₂).card : ℤ) - ((surf2Edges m L₂).card : ℤ) + (L₂.length : ℤ) = 2 := by
    intro m L₁ L₂ hP ⟨⟨hne, hnd, hcard3, hedge2, hlk⟩, hconn, heuler⟩
    have hV : surf2Verts m L₁ = surf2Verts m L₂ := by
      ext v; simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr (fun f => and_congr_left (fun _ => hP.mem_iff))
    have hE : surf2Edges m L₁ = surf2Edges m L₂ := by
      ext e; simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (fun _ => exists_congr (fun f => and_congr_left (fun _ => hP.mem_iff)))
    have hConnTrans : ∀ {V₁ V₂ : Finset (Fin m)} {A B : List (Finset (Fin m))},
        (∀ u, u ∈ V₁ ↔ u ∈ V₂) → List.Perm A B → IsSimpleGraphConn V₁ A → IsSimpleGraphConn V₂ B := by
      intro V₁ V₂ A B hViff hAB ⟨⟨w₀, hw₀⟩, hreach⟩
      refine ⟨⟨w₀, (hViff w₀).mp hw₀⟩, fun u hu v hv => ?_⟩
      have hrel := hreach u ((hViff u).mpr hu) v ((hViff v).mpr hv)
      clear hu hv hw₀
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hcA, h1, h2⟩
        exact Relation.ReflTransGen.tail ih ⟨c, hAB.mem_iff.mp hcA, h1, h2⟩
    refine ⟨⟨?_, hP.nodup_iff.mp hnd, fun f hf => hcard3 f (hP.mem_iff.mpr hf), ?_, ?_⟩, ?_, ?_⟩
    · intro hnil; subst hnil; exact hne hP.eq_nil
    · intro e he
      rw [← (hP.filter _).length_eq]
      exact hedge2 e (hE.symm ▸ he)
    · intro v hv
      obtain ⟨hlk_conn, hlk_deg⟩ := hlk v (hV.symm ▸ hv)
      have hP_lk : List.Perm
          ((L₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}))
          ((L₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})) :=
        (hP.filter _).map _
      have hlk_mem : ∀ u : Fin m,
          (∃ s ∈ (L₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), u ∈ s) ↔
          (∃ s ∈ (L₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), u ∈ s) :=
        fun u => exists_congr (fun s => and_congr_left (fun _ => hP_lk.mem_iff))
      refine ⟨?_, fun u hu => ?_⟩
      · refine hConnTrans (fun u => ?_) hP_lk hlk_conn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlk_mem u
      · rw [← (hP_lk.filter _).length_eq]
        refine hlk_deg u ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact (hlk_mem u).mpr hu
    · exact hConnTrans (fun u => by rw [hV]) hP hconn
    · rw [← hV, ← hE, ← hP.length_eq]; exact heuler

  
  have hSectionEngine : ∀ {n : ℕ} (S : Finset (Fin n)) (m_S : (Fin n → ℝ) → ℝ),
      S.Nonempty →
      Continuous m_S →
      (∀ z : Fin n → ℝ, ∀ i ∈ S, m_S z ≤ z i) →
      (∀ z : Fin n → ℝ, ∃ i ∈ S, m_S z = z i) →
      let kR : ℝ := (S.card : ℝ)
      let π_S : (Fin (n + 1) → ℝ) → (Fin n → ℝ) :=
        fun w i => w i.castSucc + w (Fin.last n) * (if i ∈ S then kR⁻¹ else 0)
      let σ_S : (Fin n → ℝ) → (Fin (n + 1) → ℝ) :=
        fun z => Fin.snoc (fun i => if i ∈ S then z i - m_S z else z i) (kR * m_S z)
      Continuous σ_S ∧
      (∀ z : Fin n → ℝ, π_S (σ_S z) = z) ∧
      (∀ (A : Finset (Fin n)) (w : Fin (n + 1) → ℝ),
        w ∈ zhSimplexCarrier (n + 1) (A.image Fin.castSucc) →
        π_S w ∈ zhSimplexCarrier n A) ∧
      (∀ (A : Finset (Fin n)) (u : Fin n) (w : Fin (n + 1) → ℝ),
        S ⊆ A → u ∈ S →
        w ∈ zhSimplexCarrier (n + 1) (A.image (fc1iRepVert u)) →
        π_S w ∈ zhSimplexCarrier n A) ∧
      (∀ (A : Finset (Fin n)) (z : Fin n → ℝ),
        z ∈ zhSimplexCarrier n A → ¬ (S ⊆ A) →
        σ_S z ∈ zhSimplexCarrier (n + 1) (A.image Fin.castSucc)) ∧
      (∀ (A : Finset (Fin n)) (z : Fin n → ℝ),
        z ∈ zhSimplexCarrier n A → S ⊆ A →
        ∃ u ∈ S, σ_S z ∈ zhSimplexCarrier (n + 1) (A.image (fc1iRepVert u))) ∧
      (∀ (B : Finset (Fin (n + 1))) (w : Fin (n + 1) → ℝ),
        w ∈ zhSimplexCarrier (n + 1) B → ¬ (S.image Fin.castSucc ⊆ B) →
        σ_S (π_S w) = w) := by
    intro n S m_S hSne hm_cont hm_le hm_mem kR π_S σ_S
    have hk_pos : (0 : ℝ) < kR := Nat.cast_pos.mpr hSne.card_pos
    have hk_ne : kR ≠ 0 := ne_of_gt hk_pos
    have hk_inv_nonneg : (0 : ℝ) ≤ kR⁻¹ := inv_nonneg.mpr (le_of_lt hk_pos)
    have hCont : Continuous σ_S := by
      rw [continuous_pi_iff]
      refine Fin.lastCases ?_ ?_
      · simp only [σ_S, Fin.snoc_last]
        exact continuous_const.mul hm_cont
      · intro i
        simp only [σ_S, Fin.snoc_castSucc]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]; exact (continuous_apply i).sub hm_cont
        · simp only [hi, ↓reduceIte]; exact continuous_apply i
    have hRightInv : ∀ z : Fin n → ℝ, π_S (σ_S z) = z := by
      intro z
      funext i
      simp only [π_S, σ_S, Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        calc (z i - m_S z) + (kR * m_S z) * kR⁻¹
            = (z i - m_S z) + m_S z * (kR * kR⁻¹) := by ring
          _ = z i := by rw [mul_inv_cancel₀ hk_ne]; ring
      · simp [hi]
    have hSum : ∀ w : Fin (n + 1) → ℝ, (∑ i : Fin n, π_S w i) = ∑ j : Fin (n + 1), w j := by
      intro w
      have hSumS : (∑ i : Fin n, if i ∈ S then kR⁻¹ else (0 : ℝ)) = 1 := by
        rw [← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext x; simp
        rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_ne]
      calc (∑ i : Fin n, π_S w i)
          = (∑ i : Fin n, w i.castSucc) +
            w (Fin.last n) * (∑ i : Fin n, if i ∈ S then kR⁻¹ else 0) := by
              simp only [π_S, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ i : Fin n, w i.castSucc) + w (Fin.last n) := by rw [hSumS, mul_one]
        _ = ∑ j : Fin (n + 1), w j := (Fin.sum_univ_castSucc w).symm
    have hSumSig : ∀ z : Fin n → ℝ, (∑ j : Fin (n + 1), σ_S z j) = ∑ i : Fin n, z i := by
      intro z; rw [← hSum (σ_S z), hRightInv z]
    refine ⟨hCont, hRightInv, ?_, ?_, ?_, ?_, ?_⟩
    · intro A w ⟨hw0, hw1, hwsupp⟩
      have hw_last : w (Fin.last n) = 0 := by
        apply hwsupp (Fin.last n)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp [π_S]; rw [hw_last, zero_mul, add_zero]; exact hw0 i.castSucc
      · rw [hSum w, hw1]
      · dsimp [π_S]; rw [hw_last, zero_mul, add_zero]
        apply hwsupp i.castSucc
        rw [Finset.mem_image]
        rintro ⟨x, hxA, hxEq⟩
        exact hi (Fin.castSucc_inj.mp hxEq ▸ hxA)
    · intro A u w hSA huS ⟨hw0, hw1, hwsupp⟩
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp [π_S]
        refine add_nonneg (hw0 i.castSucc) (mul_nonneg (hw0 (Fin.last n)) ?_)
        split_ifs <;> linarith
      · rw [hSum w, hw1]
      · have hiS : i ∉ S := fun h => hi (hSA h)
        have hi_cast : i.castSucc ∉ A.image (fc1iRepVert u) := by
          rw [Finset.mem_image]
          rintro ⟨x, hxA, hxEq⟩
          dsimp [fc1iRepVert] at hxEq
          split_ifs at hxEq with hxu
          · exact Fin.castSucc_ne_last i hxEq.symm
          · exact hi (Fin.castSucc_inj.mp hxEq ▸ hxA)
        dsimp [π_S]
        rw [hwsupp i.castSucc hi_cast, if_neg hiS, mul_zero, add_zero]
    · intro A z ⟨hz0, hz1, hzsupp⟩ hnotSub
      obtain ⟨i₀, hi₀S, hi₀A⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨i_m, _, hm_eq⟩ := hm_mem z
      have hm_nonneg : 0 ≤ m_S z := hm_eq ▸ hz0 i_m
      have hm_le0 : m_S z ≤ 0 := by
        have hle := hm_le z i₀ hi₀S
        rw [hzsupp i₀ hi₀A] at hle; exact hle
      have hm0 : m_S z = 0 := le_antisymm hm_le0 hm_nonneg
      refine ⟨?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_
        · simp [σ_S, hm0]
        · intro i; simp [σ_S, hm0, hz0 i]
      · rw [hSumSig z, hz1]
      · refine Fin.lastCases ?_ ?_
        · intro _; simp [σ_S, hm0]
        · intro i hi_not
          have hiA : i ∉ A := fun h => hi_not (Finset.mem_image_of_mem _ h)
          simp [σ_S, hm0, hzsupp i hiA]
    · intro A z ⟨hz0, hz1, hzsupp⟩ hSA
      obtain ⟨u, huS, hm_eq⟩ := hm_mem z
      have hm_nonneg : 0 ≤ m_S z := hm_eq ▸ hz0 u
      refine ⟨u, huS, ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_
        · simp only [σ_S, Fin.snoc_last]; exact mul_nonneg (le_of_lt hk_pos) hm_nonneg
        · intro i
          simp only [σ_S, Fin.snoc_castSucc]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]; linarith [hm_le z i hi]
          · simp only [hi, ↓reduceIte]; exact hz0 i
      · rw [hSumSig z, hz1]
      · refine Fin.lastCases ?_ ?_
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨u, hSA huS, by simp [fc1iRepVert]⟩
        · intro i hi_not
          simp only [σ_S, Fin.snoc_castSucc]
          by_cases hiu : i = u
          · subst hiu; simp [huS, hm_eq]
          · have hiA : i ∉ A := by
              intro hA; apply hi_not
              exact Finset.mem_image.mpr ⟨i, hA, by simp [fc1iRepVert, hiu]⟩
            have hiS : i ∉ S := fun h => hiA (hSA h)
            simp [hiS, hzsupp i hiA]
    · intro B w ⟨hw0, _hw1, hwsupp⟩ hnotSub
      have hmiss : ∃ u ∈ S, u.castSucc ∉ B := by
        obtain ⟨x, hxImg, hxB⟩ := Finset.not_subset.mp hnotSub
        rcases Finset.mem_image.mp hxImg with ⟨u, huS, rfl⟩
        exact ⟨u, huS, hxB⟩
      obtain ⟨u_miss, hu_missS, hu_missB⟩ := hmiss
      have hw_miss : w u_miss.castSucc = 0 := hwsupp u_miss.castSucc hu_missB
      have hm_ub : m_S (π_S w) ≤ w (Fin.last n) * kR⁻¹ := by
        calc m_S (π_S w) ≤ π_S w u_miss := hm_le (π_S w) u_miss hu_missS
          _ = w (Fin.last n) * kR⁻¹ := by simp [π_S, hw_miss, hu_missS]
      obtain ⟨v_min, hv_minS, hm_vb⟩ := hm_mem (π_S w)
      have hm_lb : w (Fin.last n) * kR⁻¹ ≤ m_S (π_S w) := by
        rw [hm_vb]
        dsimp [π_S]
        rw [if_pos hv_minS]
        linarith [hw0 v_min.castSucc]
      have hm_val : m_S (π_S w) = w (Fin.last n) * kR⁻¹ := le_antisymm hm_ub hm_lb
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [σ_S, Fin.snoc_last, hm_val]
        calc kR * (w (Fin.last n) * kR⁻¹)
            = w (Fin.last n) * (kR * kR⁻¹) := by ring
          _ = w (Fin.last n) := by rw [mul_inv_cancel₀ hk_ne, mul_one]
      · intro i
        simp only [σ_S, Fin.snoc_castSucc, hm_val, π_S]
        by_cases hi : i ∈ S <;> simp [hi]

  
  have hCountFlat : ∀ {α β : Type} (l : List α) (emit : α → List β) (P : β → Bool),
      ((l.flatMap emit).filter P).length = (l.map (fun x => ((emit x).filter P).length)).sum := by
    intro α β l emit P
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

  have hSumBool : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
    intro α l p
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x <;> simp [Nat.add_comm]

  have hSumUnique : ∀ {α : Type} [DecidableEq α] (l : List α) (x₀ : α) (k : ℕ),
      l.Nodup → x₀ ∈ l → (l.map (fun x => if x = x₀ then k else 0)).sum = k := by
    intro α _ l x₀ k hl hx₀
    induction l with
    | nil => cases hx₀
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rcases List.mem_cons.mp hx₀ with hxx₀ | hmem
      · subst x
        simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        have hzero : (xs.map (fun y => if y = x₀ then k else 0)).sum = 0 := by
          apply List.sum_eq_zero
          intro m hm
          rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
          have hne : y ≠ x₀ := fun h => hl.1 (h ▸ hy)
          simp [hne]
        omega
      · have hne : x ≠ x₀ := fun h => hl.1 (h ▸ hmem)
        simp [List.map_cons, List.sum_cons, hne, ih hl.2 hmem]

  have hFlatMapFilter : ∀ {α β : Type} (l : List α) (p : α → Bool) (f : α → List β),
      (l.filter p).flatMap f = l.flatMap (fun x => if p x then f x else []) := by
    intro α β l p f
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      cases p x <;> simp [ih]

  have hFlatMapSingle : ∀ {α β : Type} [DecidableEq α] (l : List α) (x₀ : α) (L₀ : List β),
      l.Nodup → x₀ ∈ l → l.flatMap (fun x => if x = x₀ then L₀ else []) = L₀ := by
    intro α β _ l x₀ L₀ hl hx₀
    induction l with
    | nil => cases hx₀
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rcases List.mem_cons.mp hx₀ with hxx₀ | hmem
      · subst x
        simp only [List.flatMap_cons, ↓reduceIte]
        have hnil : xs.flatMap (fun y => if y = x₀ then L₀ else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro y hy
          have hne : y ≠ x₀ := fun h => hl.1 (h ▸ hy)
          simp [hne]
        rw [hnil, List.append_nil]
      · have hne : x ≠ x₀ := fun h => hl.1 (h ▸ hmem)
        simp [List.map_cons, List.flatMap_cons, hne, ih hl.2 hmem]

  have hCastPreimage : ∀ {n : ℕ} (F' : Finset (Fin (n + 1))), Fin.last n ∉ F' →
      ∃ f : Finset (Fin n), F' = f.image Fin.castSucc ∧ f.card = F'.card := by
    intro n F' hlast
    let f : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ F')
    have hEq : F' = f.image Fin.castSucc := by
      ext z
      refine Fin.lastCases ?_ ?_ z
      · simp only [hlast, false_iff, Finset.mem_image]
        rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
      · intro i
        simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi; exact ⟨i, hi, rfl⟩
        · rintro ⟨x, hx, hEq'⟩; exact Fin.castSucc_inj.mp hEq' ▸ hx
    refine ⟨f, hEq, ?_⟩
    rw [hEq, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

  have hInsertLastPreimage : ∀ {n : ℕ} (F' : Finset (Fin (n + 1))),
      Fin.last n ∈ F' → F'.card = 3 →
      ∃ E : Finset (Fin n), E.card = 2 ∧ F' = insert (Fin.last n) (E.image Fin.castSucc) := by
    intro n F' hlast hcard3
    have hnot : Fin.last n ∉ F'.erase (Fin.last n) := Finset.notMem_erase _ _
    obtain ⟨E, hE_eq, hE_card⟩ := hCastPreimage (F'.erase (Fin.last n)) hnot
    have hcard_er : (F'.erase (Fin.last n)).card = 2 := by
      have := Finset.card_erase_of_mem hlast; omega
    refine ⟨E, hE_card.trans hcard_er, ?_⟩
    rw [← hE_eq, Finset.insert_erase hlast]

  
  have hPart1 :
      (∀ (n m : ℕ) (tris : List (Finset (Fin n))) (g : Fin n → Fin m), Function.Injective g →
        let tris' := tris.map (fun f => f.image g)
        ((IsClosedCombSurf2 n tris ∧ IsSimpleGraphConn (surf2Verts n tris) tris ∧
          ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
          IsClosedCombSurf2 m tris' ∧ IsSimpleGraphConn (surf2Verts m tris') tris' ∧
          ((surf2Verts m tris').card : ℤ) - ((surf2Edges m tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
        (IsCombDisk2 n tris → IsCombDisk2 m tris' ∧
          ∀ e' : Finset (Fin m), e' ∈ surf2BdryEdges m tris' ↔ ∃ e ∈ surf2BdryEdges n tris, e' = e.image g)) →
      (∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y z : Fin n),
        x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset (Fin n)) ∈ tris →
        let tris' := tris.flatMap (fun f =>
          if f = ({x, y, z} : Finset (Fin n)) then
            [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
          else [f.image Fin.castSucc])
        ((IsClosedCombSurf2 n tris ∧ IsSimpleGraphConn (surf2Verts n tris) tris ∧
          ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
          IsClosedCombSurf2 (n + 1) tris' ∧ IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧
          ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) + (tris'.length : ℤ) = 2) ∧
        (IsCombDisk2 n tris → IsCombDisk2 (n + 1) tris' ∧
          ∀ e' : Finset (Fin (n + 1)), e' ∈ surf2BdryEdges (n + 1) tris' ↔
            ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc)) →
      ∀ (M : ZHCombMan3) (t₀_M : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        IsFC1CombMan3 M → t₀_M ∈ M.tets →
        let M' : ZHCombMan3 := {
          n := M.n + 1
          tets := M.tets.flatMap (fun t =>
            if zhTetFinset t = zhTetFinset t₀_M then
              [fc1iMapTet4 (fc1iRepVert t.1) t,
               fc1iMapTet4 (fc1iRepVert t.2.1) t,
               fc1iMapTet4 (fc1iRepVert t.2.2.1) t,
               fc1iMapTet4 (fc1iRepVert t.2.2.2) t]
            else
              [fc1iMapTet4 Fin.castSucc t]) }
        let π₄ : (Fin (M.n + 1) → ℝ) → (Fin M.n → ℝ) :=
          fun w i => w i.castSucc + w (Fin.last M.n) * (if i ∈ zhTetFinset t₀_M then (1 / 4 : ℝ) else 0)
        IsFC1CombMan3 M' ∧
        (∃ σ₄ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
          Continuous σ₄ ∧
          Set.MapsTo π₄ M'.carrier M.carrier ∧
          Set.MapsTo σ₄ M.carrier M'.carrier ∧
          (∀ w ∈ M'.carrier, σ₄ (π₄ w) = w) ∧
          (∀ z : Fin M.n → ℝ, π₄ (σ₄ z) = z)) ∧
        (∀ w ∈ M'.carrier, π₄ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier) := by
    intro hRelabel hTriSub M t₀_M hFC1 ht₀_M M' π₄
    obtain ⟨hC1_M, hC2_M, hC3_M, hC4_M, hC5_M, hC6_M, hC7_M⟩ := hFC1
    have hNodup_M : M.tets.Nodup := List.Nodup.of_map zhTetFinset hC2_M
    let S₀ : Finset (Fin M.n) := zhTetFinset t₀_M
    have hCard_S₀ : S₀.card = 4 := hC3_M t₀_M ht₀_M
    obtain ⟨hu01, hu02, hu03, hu12, hu13, hu23⟩ := hDistinct4 hCard_S₀
    have hEqT0 : ∀ t ∈ M.tets, zhTetFinset t = S₀ ↔ t = t₀_M := by
      intro t ht
      constructor
      · intro hEq
        exact (List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t ht t₀_M ht₀_M hEq
      · rintro rfl; rfl
    let emit4 : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
        List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
      fun t =>
        if zhTetFinset t = S₀ then
          [fc1iMapTet4 (fc1iRepVert t.1) t,
           fc1iMapTet4 (fc1iRepVert t.2.1) t,
           fc1iMapTet4 (fc1iRepVert t.2.2.1) t,
           fc1iMapTet4 (fc1iRepVert t.2.2.2) t]
        else
          [fc1iMapTet4 Fin.castSucc t]
    have hM'_tets : M'.tets = M.tets.flatMap emit4 := rfl
    have hMemChild4 : ∀ {t' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)},
        t' ∈ M'.tets ↔
        ((∃ u ∈ S₀, t' = fc1iMapTet4 (fc1iRepVert u) t₀_M) ∨
         (∃ t ∈ M.tets, t ≠ t₀_M ∧ t' = fc1iMapTet4 Fin.castSucc t)) := by
      intro t'
      rw [hM'_tets, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, ht'⟩
        by_cases hEq : zhTetFinset t = S₀
        · have htt₀ : t = t₀_M := (hEqT0 t ht).mp hEq
          subst t
          dsimp [emit4] at ht'; rw [if_pos rfl] at ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
          left
          rcases ht' with rfl | rfl | rfl | rfl
          · exact ⟨t₀_M.1, by simp [S₀, zhTetFinset], rfl⟩
          · exact ⟨t₀_M.2.1, by simp [S₀, zhTetFinset], rfl⟩
          · exact ⟨t₀_M.2.2.1, by simp [S₀, zhTetFinset], rfl⟩
          · exact ⟨t₀_M.2.2.2, by simp [S₀, zhTetFinset], rfl⟩
        · have hne : t ≠ t₀_M := fun h => hEq (h ▸ rfl)
          dsimp [emit4] at ht'; rw [if_neg hEq] at ht'
          simp only [List.mem_singleton] at ht'
          exact Or.inr ⟨t, ht, hne, ht'⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨t, ht, hne, rfl⟩)
        · refine ⟨t₀_M, ht₀_M, ?_⟩
          dsimp [emit4]; rw [if_pos rfl]
          simp only [S₀, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp
        · refine ⟨t, ht, ?_⟩
          have hEq : zhTetFinset t ≠ S₀ := fun h => hne ((hEqT0 t ht).mp h)
          dsimp [emit4]; rw [if_neg hEq]; simp

    have hNoAll4 : ∀ t' ∈ M'.tets, ¬ (S₀.image Fin.castSucc ⊆ zhTetFinset t') := by
      intro t' ht' hsub
      rcases hMemChild4.mp ht' with ⟨u, hu, rfl⟩ | ⟨t, ht, hne, rfl⟩
      · have hu_in : u.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M) :=
          hsub (Finset.mem_image_of_mem _ hu)
        rw [hTetMap] at hu_in
        rcases Finset.mem_image.mp hu_in with ⟨x, _, hx⟩
        exact (hRange_rep u u.castSucc).mp ⟨x, hx⟩ rfl
      · rw [hTetMap, Finset.image_subset_image_iff (Fin.castSucc_injective M.n)] at hsub
        have hEqSet : S₀ = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hC3_M t ht, hCard_S₀])
        exact hne ((hEqT0 t ht).mp hEqSet.symm)

    
    have hC1 : M'.tets ≠ [] := by
      intro hnil
      have hmem : fc1iMapTet4 (fc1iRepVert t₀_M.1) t₀_M ∈ M'.tets :=
        hMemChild4.mpr (Or.inl ⟨t₀_M.1, by simp [S₀, zhTetFinset], rfl⟩)
      rw [hnil] at hmem; cases hmem

    have hC3 : ∀ t' ∈ M'.tets, (zhTetFinset t').card = 4 := by
      intro t' ht'
      rcases hMemChild4.mp ht' with ⟨u, _, rfl⟩ | ⟨t, ht, _, rfl⟩
      · rw [hTetMap, Finset.card_image_of_injective _ (hInj_rep u), hCard_S₀]
      · rw [hTetMap, Finset.card_image_of_injective _ (Fin.castSucc_injective M.n), hC3_M t ht]

    have hC4 : ∀ v' : Fin M'.n, ∃ t' ∈ M'.tets, v' ∈ zhTetFinset t' := by
      refine Fin.lastCases ?_ ?_
      · refine ⟨fc1iMapTet4 (fc1iRepVert t₀_M.1) t₀_M,
          hMemChild4.mpr (Or.inl ⟨t₀_M.1, by simp [S₀, zhTetFinset], rfl⟩), ?_⟩
        rw [hTetMap]
        exact Finset.mem_image.mpr ⟨t₀_M.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
      · intro v
        obtain ⟨t, ht, hvt⟩ := hC4_M v
        by_cases hEq : t = t₀_M
        · subst t
          by_cases hv0 : v = t₀_M.1
          · subst v
            refine ⟨fc1iMapTet4 (fc1iRepVert t₀_M.2.1) t₀_M,
              hMemChild4.mpr (Or.inl ⟨t₀_M.2.1, by simp [S₀, zhTetFinset], rfl⟩), ?_⟩
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨t₀_M.1, by simp [zhTetFinset], by simp [fc1iRepVert, hu01]⟩
          · refine ⟨fc1iMapTet4 (fc1iRepVert t₀_M.1) t₀_M,
              hMemChild4.mpr (Or.inl ⟨t₀_M.1, by simp [S₀, zhTetFinset], rfl⟩), ?_⟩
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨v, hvt, by simp [fc1iRepVert, hv0]⟩
        · refine ⟨fc1iMapTet4 Fin.castSucc t, hMemChild4.mpr (Or.inr ⟨t, ht, hEq, rfl⟩), ?_⟩
          rw [hTetMap]; exact Finset.mem_image_of_mem _ hvt

    have hC2 : (M'.tets.map zhTetFinset).Nodup := by
      rw [hM'_tets, List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases hEq : zhTetFinset t = S₀
        · have htt₀ : t = t₀_M := (hEqT0 t ht).mp hEq
          subst t
          dsimp [emit4]; rw [if_pos rfl]
          have hSep : ∀ {u v : Fin M.n}, u ∈ S₀ → v ∈ S₀ → u ≠ v →
              zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M) ≠
                zhTetFinset (fc1iMapTet4 (fc1iRepVert v) t₀_M) := by
            intro u v _hu hv huv hSetEq
            have hv_in : u.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert v) t₀_M) := by
              rw [hTetMap]
              exact Finset.mem_image.mpr ⟨u, _hu, by simp [fc1iRepVert, huv]⟩
            rw [← hSetEq, hTetMap] at hv_in
            rcases Finset.mem_image.mp hv_in with ⟨x, _, hx⟩
            exact (hRange_rep u u.castSucc).mp ⟨x, hx⟩ rfl
          have h0 : t₀_M.1 ∈ S₀ := by simp [S₀, zhTetFinset]
          have h1 : t₀_M.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
          have h2 : t₀_M.2.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
          have h3 : t₀_M.2.2.2 ∈ S₀ := by simp [S₀, zhTetFinset]
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨⟨hSep h0 h1 hu01, hSep h0 h2 hu02, hSep h0 h3 hu03⟩,
            ⟨hSep h1 h2 hu12, hSep h1 h3 hu13⟩,
            hSep h2 h3 hu23, not_false, List.nodup_nil⟩
        · dsimp [emit4]; rw [if_neg hEq]; exact List.nodup_singleton _
      · refine hNodup_M.pairwise_of_forall_ne ?_
        intro t₁ ht₁ t₂ ht₂ hne12 s hmem1 hmem2
        by_cases hEq1 : zhTetFinset t₁ = S₀ <;> by_cases hEq2 : zhTetFinset t₂ = S₀
        · exact hne12 (((hEqT0 t₁ ht₁).mp hEq1).trans ((hEqT0 t₂ ht₂).mp hEq2).symm)
        · dsimp [emit4] at hmem1 hmem2
          rw [if_pos hEq1] at hmem1; rw [if_neg hEq2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
          have hlast_in : Fin.last M.n ∈ s := by
            rcases hmem1 with rfl | rfl | rfl | rfl <;> rw [hTetMap]
            · exact Finset.mem_image.mpr ⟨t₁.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨t₁.2.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨t₁.2.2.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨t₁.2.2.2, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
          rw [hmem2, hTetMap] at hlast_in
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        · dsimp [emit4] at hmem1 hmem2
          rw [if_neg hEq1] at hmem1; rw [if_pos hEq2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
          have hlast_in : Fin.last M.n ∈ s := by
            rcases hmem2 with rfl | rfl | rfl | rfl <;> rw [hTetMap]
            · exact Finset.mem_image.mpr ⟨t₂.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨t₂.2.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨t₂.2.2.1, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨t₂.2.2.2, by simp [zhTetFinset], by simp [fc1iRepVert]⟩
          rw [hmem1, hTetMap] at hlast_in
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        · dsimp [emit4] at hmem1 hmem2
          rw [if_neg hEq1] at hmem1; rw [if_neg hEq2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmem1 hmem2
          rw [hmem1, hTetMap, hTetMap] at hmem2
          have hSetEq := Finset.image_injective (Fin.castSucc_injective M.n) hmem2
          exact hne12 ((List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t₁ ht₁ t₂ ht₂ hSetEq)

    
    have hCountCast4 : ∀ f : Finset (Fin M.n), f.card = 3 →
        (M'.tets.filter (fun t' => decide (f.image Fin.castSucc ⊆ zhTetFinset t'))).length =
          (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      intro f hf3
      rw [hM'_tets, hCountFlat, ← hSumBool]
      congr 1
      apply List.map_congr_left
      intro t ht
      by_cases hEq : zhTetFinset t = S₀
      · have htt₀ : t = t₀_M := (hEqT0 t ht).mp hEq
        subst t
        dsimp [emit4]; rw [if_pos rfl]
        have hSubRep : ∀ u ∈ S₀,
            decide (f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M)) =
              decide (f ⊆ S₀ ∧ u ∉ f) := by
          intro u hu
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hTetMap, hRepImage u S₀ hu]
          constructor
          · intro hsub
            refine ⟨fun x hxf => ?_, fun huf => ?_⟩
            · have hx_in := hsub (Finset.mem_image_of_mem _ hxf)
              rcases Finset.mem_insert.mp hx_in with hlast | hx_im
              · exact False.elim (Fin.castSucc_ne_last x hlast)
              · rcases Finset.mem_image.mp hx_im with ⟨y, hy, hyEq⟩
                exact Fin.castSucc_inj.mp hyEq ▸ (Finset.mem_sdiff.mp hy).1
            · have hu_in := hsub (Finset.mem_image_of_mem _ huf)
              rcases Finset.mem_insert.mp hu_in with hlast | hu_im
              · exact Fin.castSucc_ne_last u hlast
              · rcases Finset.mem_image.mp hu_im with ⟨y, hy, hyEq⟩
                exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr (Fin.castSucc_inj.mp hyEq))
          · rintro ⟨hfS₀, hunf⟩ z hz
            rcases Finset.mem_image.mp hz with ⟨x, hxf, rfl⟩
            apply Finset.mem_insert_of_mem
            refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hfS₀ hxf, ?_⟩)
            exact Finset.notMem_singleton.mpr (fun hxu => hunf (hxu ▸ hxf))
        have h0 : t₀_M.1 ∈ S₀ := by simp [S₀, zhTetFinset]
        have h1 : t₀_M.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
        have h2 : t₀_M.2.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
        have h3 : t₀_M.2.2.2 ∈ S₀ := by simp [S₀, zhTetFinset]
        simp only [List.filter_cons, List.filter_nil, hSubRep _ h0, hSubRep _ h1,
          hSubRep _ h2, hSubRep _ h3]
        by_cases hfS₀ : f ⊆ S₀
        · have hcard_sdiff : (S₀ \ f).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card hfS₀
            omega
          obtain ⟨u_star, hu_star⟩ := Finset.card_eq_one.mp hcard_sdiff
          have hu_in_S₀ : u_star ∈ S₀ :=
            (Finset.mem_sdiff.mp (hu_star ▸ Finset.mem_singleton_self u_star)).1
          have hmem_iff : ∀ u ∈ S₀, u ∉ f ↔ u = u_star := by
            intro u hu
            constructor
            · intro hunf
              have : u ∈ S₀ \ f := Finset.mem_sdiff.mpr ⟨hu, hunf⟩
              rwa [hu_star, Finset.mem_singleton] at this
            · intro hu_eq
              rw [hu_eq]
              exact (Finset.mem_sdiff.mp (hu_star ▸ Finset.mem_singleton_self u_star)).2
          have hfS₀' : f ⊆ zhTetFinset t₀_M := hfS₀
          simp only [S₀, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in_S₀
          rcases hu_in_S₀ with hst | hst | hst | hst <;> rw [hst] at hmem_iff
          · simp [hfS₀, hfS₀', (hmem_iff _ h0), (hmem_iff _ h1), (hmem_iff _ h2), (hmem_iff _ h3),
              hu01.symm, hu02.symm, hu03.symm]
          · simp [hfS₀, hfS₀', (hmem_iff _ h0), (hmem_iff _ h1), (hmem_iff _ h2), (hmem_iff _ h3),
              hu01, hu12.symm, hu13.symm]
          · simp [hfS₀, hfS₀', (hmem_iff _ h0), (hmem_iff _ h1), (hmem_iff _ h2), (hmem_iff _ h3),
              hu02, hu12, hu23.symm]
          · simp [hfS₀, hfS₀', (hmem_iff _ h0), (hmem_iff _ h1), (hmem_iff _ h2), (hmem_iff _ h3),
              hu03, hu13, hu23]
        · have hfS₀' : ¬ (f ⊆ zhTetFinset t₀_M) := hfS₀
          simp [hfS₀, hfS₀']
      · dsimp [emit4]; rw [if_neg hEq]
        simp only [List.filter_cons, List.filter_nil, hTetMap,
          Finset.image_subset_image_iff (Fin.castSucc_injective M.n)]
        by_cases hsub : f ⊆ zhTetFinset t <;> simp [hsub]

    have hCountLast4 : ∀ E : Finset (Fin M.n), E.card = 2 → E ⊆ S₀ →
        (M'.tets.filter (fun t' =>
          decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t'))).length = 2 := by
      intro E hE2 hES₀
      let F' := insert (Fin.last M.n) (E.image Fin.castSucc)
      rw [hM'_tets, hCountFlat]
      have hMapEq : M.tets.map (fun t =>
            ((emit4 t).filter (fun t' => decide (F' ⊆ zhTetFinset t'))).length) =
          M.tets.map (fun t => if t = t₀_M then 2 else 0) := by
        apply List.map_congr_left
        intro t ht
        by_cases htt₀ : t = t₀_M
        · subst t
          dsimp [emit4]; rw [if_pos rfl, if_pos rfl]
          have hSubE : ∀ u ∈ S₀,
              decide (F' ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M)) = decide (u ∉ E) := by
            intro u hu
            rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hTetMap, hRepImage u S₀ hu]
            constructor
            · intro hsub huE
              have hu_in := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huE))
              rcases Finset.mem_insert.mp hu_in with hlast | hu_im
              · exact Fin.castSucc_ne_last u hlast
              · rcases Finset.mem_image.mp hu_im with ⟨y, hy, hyEq⟩
                exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr (Fin.castSucc_inj.mp hyEq))
            · intro hunE z hz
              rcases Finset.mem_insert.mp hz with rfl | hz_im
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_image.mp hz_im with ⟨x, hxE, rfl⟩
                apply Finset.mem_insert_of_mem
                refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hES₀ hxE, ?_⟩)
                exact Finset.notMem_singleton.mpr (fun hxu => hunE (hxu ▸ hxE))
          have h0 : t₀_M.1 ∈ S₀ := by simp [S₀, zhTetFinset]
          have h1 : t₀_M.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
          have h2 : t₀_M.2.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
          have h3 : t₀_M.2.2.2 ∈ S₀ := by simp [S₀, zhTetFinset]
          have hcard_rem : (S₀ \ E).card = 2 := by
            have := Finset.card_sdiff_add_card_eq_card hES₀
            omega
          let L4 : List (Fin M.n) := [t₀_M.1, t₀_M.2.1, t₀_M.2.2.1, t₀_M.2.2.2]
          have hL4_nd : L4.Nodup := by
            simp [L4, hu01, hu02, hu03, hu12, hu13, hu23]
          have hL4_set : (L4.filter (fun u => decide (u ∉ E))).toFinset = S₀ \ E := by
            ext x
            simp [L4, S₀, zhTetFinset]
          have hLen2 : (L4.filter (fun u => decide (u ∉ E))).length = 2 := by
            rw [← List.toFinset_card_of_nodup (hL4_nd.filter _), hL4_set, hcard_rem]
          change ((L4.map (fun u => fc1iMapTet4 (fc1iRepVert u) t₀_M)).filter
            (fun t' => decide (F' ⊆ zhTetFinset t'))).length = 2
          rw [List.filter_map, List.length_map, ← hLen2]
          congr 1
          apply List.filter_congr
          intro u hu
          have huS₀ : u ∈ S₀ := by simpa [L4, S₀, zhTetFinset] using hu
          exact hSubE u huS₀
        · have hEq : zhTetFinset t ≠ S₀ := fun h => htt₀ ((hEqT0 t ht).mp h)
          dsimp [emit4]; rw [if_neg hEq, if_neg htt₀]
          have hnot : ¬ (F' ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
            intro hsub
            have hlast := hsub (Finset.mem_insert_self _ _)
            rw [hTetMap] at hlast
            rcases Finset.mem_image.mp hlast with ⟨x, _, hx⟩
            exact Fin.castSucc_ne_last x hx
          simp [hnot]
      rw [hMapEq]
      exact hSumUnique M.tets t₀_M 2 hNodup_M ht₀_M

    have hC5 : ∀ F' : Finset (Fin M'.n), F'.card = 3 → (∃ t' ∈ M'.tets, F' ⊆ zhTetFinset t') →
        (M'.tets.filter (fun t' => decide (F' ⊆ zhTetFinset t'))).length = 1 ∨
        (M'.tets.filter (fun t' => decide (F' ⊆ zhTetFinset t'))).length = 2 := by
      intro F' hF'3 ⟨t', ht', hF'sub⟩
      by_cases hlast : Fin.last M.n ∈ F'
      · obtain ⟨E, hE2, rfl⟩ := hInsertLastPreimage F' hlast hF'3
        have hES₀ : E ⊆ S₀ := by
          rcases hMemChild4.mp ht' with ⟨u, hu, rfl⟩ | ⟨t, _, _, rfl⟩
          · intro x hxE
            have hx_in := hF'sub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxE))
            rw [hTetMap, hRepImage u S₀ hu] at hx_in
            rcases Finset.mem_insert.mp hx_in with hlast' | hx_im
            · exact False.elim (Fin.castSucc_ne_last x hlast')
            · rcases Finset.mem_image.mp hx_im with ⟨y, hy, hyEq⟩
              exact Fin.castSucc_inj.mp hyEq ▸ (Finset.mem_sdiff.mp hy).1
          · exfalso
            have hl := hF'sub (Finset.mem_insert_self _ _)
            rw [hTetMap] at hl
            rcases Finset.mem_image.mp hl with ⟨x, _, hx⟩
            exact Fin.castSucc_ne_last x hx
        exact Or.inr (hCountLast4 E hE2 hES₀)
      · obtain ⟨f, rfl, hf3⟩ := hCastPreimage F' hlast
        have hf3' : f.card = 3 := hf3.trans hF'3
        rw [hCountCast4 f hf3']
        have hpos : 0 < (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
          rw [← hCountCast4 f hf3', List.length_pos_iff_exists_mem]
          exact ⟨t', List.mem_filter.mpr ⟨ht', decide_eq_true hF'sub⟩⟩
        obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hpos
        rw [List.mem_filter, decide_eq_true_eq] at ht
        exact hC5_M f hf3' ⟨t, ht.1, ht.2⟩

    have hBdryIff_4 : ∀ F' : Finset (Fin (M.n + 1)),
        M'.isBdryFace F' ↔ ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ F' = f.image Fin.castSucc := by
      intro F'
      constructor
      · rintro ⟨hF'3, hlen1⟩
        by_cases hlast : Fin.last M.n ∈ F'
        · exfalso
          have hne : M'.tets.filter (fun t' => decide (F' ⊆ zhTetFinset t')) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          obtain ⟨t', ht'⟩ := List.exists_mem_of_ne_nil _ hne
          rw [List.mem_filter, decide_eq_true_eq] at ht'
          obtain ⟨E, hE2, rfl⟩ := hInsertLastPreimage F' hlast hF'3
          have hES₀ : E ⊆ S₀ := by
            rcases hMemChild4.mp ht'.1 with ⟨u, hu, rfl⟩ | ⟨t, _, _, rfl⟩
            · intro x hxE
              have hx_in := ht'.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxE))
              rw [hTetMap, hRepImage u S₀ hu] at hx_in
              rcases Finset.mem_insert.mp hx_in with hlast' | hx_im
              · exact False.elim (Fin.castSucc_ne_last x hlast')
              · rcases Finset.mem_image.mp hx_im with ⟨y, hy, hyEq⟩
                exact Fin.castSucc_inj.mp hyEq ▸ (Finset.mem_sdiff.mp hy).1
            · exfalso
              have hl := ht'.2 (Finset.mem_insert_self _ _)
              rw [hTetMap] at hl
              rcases Finset.mem_image.mp hl with ⟨x, _, hx⟩
              exact Fin.castSucc_ne_last x hx
          have hlen2 := hCountLast4 E hE2 hES₀
          rw [hlen2] at hlen1
          cases hlen1
        · obtain ⟨f, rfl, hf3⟩ := hCastPreimage F' hlast
          have hf3' : f.card = 3 := hf3.trans hF'3
          rw [hCountCast4 f hf3'] at hlen1
          exact ⟨f, ⟨hf3', hlen1⟩, rfl⟩
      · rintro ⟨f, ⟨hf3, hlen1⟩, rfl⟩
        refine ⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n), hf3], ?_⟩
        rw [hCountCast4 f hf3, hlen1]

    
    have hC6 : ∀ t'₁ ∈ M'.tets, ∀ t'₂ ∈ M'.tets, t'₁ ≠ t'₂ → ∀ p q r : Fin M'.n,
        ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true) := by
      intro t'₁ ht'₁ t'₂ ht'₂ hne12 p q r ⟨hp1, hp2⟩
      obtain ⟨_, _, _, hsub1⟩ := hOriSub (hC3 t'₁ ht'₁) hp1
      obtain ⟨_, _, _, hsub2⟩ := hOriSub (hC3 t'₂ ht'₂) hp2
      have hLiftCast : ∀ {t' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)}
          {x y z : Fin M.n},
          zhTetHasOrientedFace t' x.castSucc y.castSucc z.castSucc = true →
          (({x.castSucc, y.castSucc, z.castSucc} : Finset (Fin (M.n + 1))) ⊆ zhTetFinset t') →
          (∀ u ∈ S₀, t' = fc1iMapTet4 (fc1iRepVert u) t₀_M →
            zhTetHasOrientedFace t₀_M x y z = true) ∧
          (∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n, t' = fc1iMapTet4 Fin.castSucc t →
            zhTetHasOrientedFace t x y z = true) := by
        intro t' x y z hori hsub
        refine ⟨fun u _hu hEq => ?_, fun t hEq => ?_⟩
        · subst hEq
          rw [hTetMap] at hsub
          have hne_u : ∀ w : Fin M.n, w.castSucc ∈ S₀.image (fc1iRepVert u) →
              fc1iRepVert u w = w.castSucc := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨w', _, hw'⟩
            have hwu : w ≠ u := fun h =>
              (hRange_rep u u.castSucc).mp ⟨w', h ▸ hw'⟩ rfl
            simp [fc1iRepVert, hwu]
          have hx_eq := hne_u x (hsub (by simp))
          have hy_eq := hne_u y (hsub (by simp))
          have hz_eq := hne_u z (hsub (by simp))
          rw [← hx_eq, ← hy_eq, ← hz_eq, hOriMap (hInj_rep u)] at hori
          exact hori
        · subst hEq
          rw [hOriMap (Fin.castSucc_injective M.n)] at hori
          exact hori
      have hNoLastInCast : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n},
          ({p, q, r} : Finset (Fin (M.n + 1))) ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t) →
          ∃ x y z : Fin M.n, p = x.castSucc ∧ q = y.castSucc ∧ r = z.castSucc := by
        intro t hsub
        rw [hTetMap] at hsub
        have hp_in : p ∈ (zhTetFinset t).image Fin.castSucc := hsub (by simp)
        have hq_in : q ∈ (zhTetFinset t).image Fin.castSucc := hsub (by simp)
        have hr_in : r ∈ (zhTetFinset t).image Fin.castSucc := hsub (by simp)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hp_in
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hq_in
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hr_in
        exact ⟨x, y, z, hx.symm, hy.symm, hz.symm⟩
      rcases hMemChild4.mp ht'₁ with ⟨u₁, hu₁, rfl⟩ | ⟨t₁, ht₁, hne1, rfl⟩ <;>
      rcases hMemChild4.mp ht'₂ with ⟨u₂, hu₂, rfl⟩ | ⟨t₂, ht₂, hne2, rfl⟩
      · have hu12_ne : u₁ ≠ u₂ := fun h => hne12 (by rw [h])
        exact hSameParentOrient t₀_M hCard_S₀ u₁ u₂ hu₁ hu₂ hu12_ne p q r ⟨hp1, hp2⟩
      · obtain ⟨x, y, z, rfl, rfl, rfl⟩ := hNoLastInCast hsub2
        have ho1 := (hLiftCast hp1 hsub1).1 u₁ hu₁ rfl
        have ho2 := (hLiftCast hp2 hsub2).2 t₂ rfl
        exact hC6_M t₀_M ht₀_M t₂ ht₂ hne2.symm x y z ⟨ho1, ho2⟩
      · obtain ⟨x, y, z, rfl, rfl, rfl⟩ := hNoLastInCast hsub1
        have ho1 := (hLiftCast hp1 hsub1).2 t₁ rfl
        have ho2 := (hLiftCast hp2 hsub2).1 u₂ hu₂ rfl
        exact hC6_M t₁ ht₁ t₀_M ht₀_M hne1 x y z ⟨ho1, ho2⟩
      · obtain ⟨x, y, z, rfl, rfl, rfl⟩ := hNoLastInCast hsub1
        have ho1 := (hLiftCast hp1 hsub1).2 t₁ rfl
        have ho2 := (hLiftCast hp2 hsub2).2 t₂ rfl
        have ht12 : t₁ ≠ t₂ := fun h => hne12 (by rw [h])
        exact hC6_M t₁ ht₁ t₂ ht₂ ht12 x y z ⟨ho1, ho2⟩

    
    let m₄ : (Fin M.n → ℝ) → ℝ :=
      fun z => min (min (z t₀_M.1) (z t₀_M.2.1)) (min (z t₀_M.2.2.1) (z t₀_M.2.2.2))
    have hm₄_cont : Continuous m₄ :=
      ((continuous_apply t₀_M.1).min (continuous_apply t₀_M.2.1)).min
        ((continuous_apply t₀_M.2.2.1).min (continuous_apply t₀_M.2.2.2))
    have hm₄_le : ∀ z : Fin M.n → ℝ, ∀ i ∈ S₀, m₄ z ≤ z i := by
      intro z i hi
      simp only [S₀, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hm₄_mem : ∀ z : Fin M.n → ℝ, ∃ i ∈ S₀, m₄ z = z i := by
      intro z
      dsimp [m₄]
      rcases min_choice (min (z t₀_M.1) (z t₀_M.2.1)) (min (z t₀_M.2.2.1) (z t₀_M.2.2.2)) with hL | hR
      · rcases min_choice (z t₀_M.1) (z t₀_M.2.1) with h0 | h1
        · exact ⟨t₀_M.1, by simp [S₀, zhTetFinset], hL.trans h0⟩
        · exact ⟨t₀_M.2.1, by simp [S₀, zhTetFinset], hL.trans h1⟩
      · rcases min_choice (z t₀_M.2.2.1) (z t₀_M.2.2.2) with h2 | h3
        · exact ⟨t₀_M.2.2.1, by simp [S₀, zhTetFinset], hR.trans h2⟩
        · exact ⟨t₀_M.2.2.2, by simp [S₀, zhTetFinset], hR.trans h3⟩
    have hS₀_ne : S₀.Nonempty := ⟨t₀_M.1, by simp [S₀, zhTetFinset]⟩
    obtain ⟨hCont_σ₄, hRightInv_σ₄_raw, hPushCast_4, hPushRep_4, hLiftOut_4, hLiftIn_4, hLeftInv_4_raw⟩ :=
      hSectionEngine S₀ m₄ hS₀_ne hm₄_cont hm₄_le hm₄_mem
    let σ₄ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ) :=
      fun z => Fin.snoc (fun i => if i ∈ S₀ then z i - m₄ z else z i) ((S₀.card : ℝ) * m₄ z)
    have hπ₄_eq : (fun w i => w i.castSucc + w (Fin.last M.n) *
        (if i ∈ S₀ then ((S₀.card : ℝ))⁻¹ else 0)) = π₄ := by
      funext w i
      rw [hCard_S₀]
      norm_num [π₄, S₀]
    have hRightInv_σ₄ : ∀ z : Fin M.n → ℝ, π₄ (σ₄ z) = z := by
      rw [← hπ₄_eq]; exact hRightInv_σ₄_raw
    have hMaps_π₄ : Set.MapsTo π₄ M'.carrier M.carrier := by
      rintro w ⟨t', ht', hw⟩
      rw [← hπ₄_eq]
      rcases hMemChild4.mp ht' with ⟨u, hu, rfl⟩ | ⟨t, ht, _, rfl⟩
      · rw [hTetMap] at hw
        exact ⟨t₀_M, ht₀_M, hPushRep_4 S₀ u w Finset.Subset.rfl hu hw⟩
      · rw [hTetMap] at hw
        exact ⟨t, ht, hPushCast_4 (zhTetFinset t) w hw⟩
    have hMaps_σ₄ : Set.MapsTo σ₄ M.carrier M'.carrier := by
      rintro z ⟨t, ht, hz⟩
      by_cases htt₀ : t = t₀_M
      · subst t
        obtain ⟨u, hu, hsig⟩ := hLiftIn_4 S₀ z hz Finset.Subset.rfl
        refine ⟨fc1iMapTet4 (fc1iRepVert u) t₀_M, hMemChild4.mpr (Or.inl ⟨u, hu, rfl⟩), ?_⟩
        rwa [hTetMap]
      · have hnotSub : ¬ (S₀ ⊆ zhTetFinset t) := by
          intro hsub
          have hEqSet : S₀ = zhTetFinset t :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hC3_M t ht, hCard_S₀])
          exact htt₀ ((hEqT0 t ht).mp hEqSet.symm)
        refine ⟨fc1iMapTet4 Fin.castSucc t, hMemChild4.mpr (Or.inr ⟨t, ht, htt₀, rfl⟩), ?_⟩
        rw [hTetMap]
        exact hLiftOut_4 (zhTetFinset t) z hz hnotSub
    have hLeftInv_σ₄ : ∀ w ∈ M'.carrier, σ₄ (π₄ w) = w := by
      rintro w ⟨t', ht', hw⟩
      rw [← hπ₄_eq]
      exact hLeftInv_4_raw (zhTetFinset t') w hw (hNoAll4 t' ht')
    have hBdryCarr_4 : ∀ w ∈ M'.carrier, π₄ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier := by
      intro w hw_carr
      constructor
      · rintro ⟨f, hf, hπw⟩
        have hnotSub : ¬ (S₀ ⊆ f) := by
          intro hsub
          have := Finset.card_le_card hsub
          rw [hCard_S₀, hf.1] at this; omega
        have hsig_in : σ₄ (π₄ w) ∈ zhSimplexCarrier (M.n + 1) (f.image Fin.castSucc) :=
          hLiftOut_4 f (π₄ w) hπw hnotSub
        rw [hLeftInv_σ₄ w hw_carr] at hsig_in
        exact ⟨f.image Fin.castSucc, (hBdryIff_4 _).mpr ⟨f, hf, rfl⟩, hsig_in⟩
      · rintro ⟨F', hF', hwF'⟩
        obtain ⟨f, hf, rfl⟩ := (hBdryIff_4 F').mp hF'
        rw [← hπ₄_eq]
        exact ⟨f, hf, hPushCast_4 f w hwF'⟩

    
    have hC7 : ∀ v' : Fin M'.n,
        let lkTris' := (M'.tets.filter (fun t' => decide (v' ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v'})
        ((∀ F' : Finset (Fin M'.n), M'.isBdryFace F' → v' ∉ F') →
          IsClosedCombSurf2 M'.n lkTris' ∧
          IsSimpleGraphConn (surf2Verts M'.n lkTris') lkTris' ∧
          ((surf2Verts M'.n lkTris').card : ℤ) - ((surf2Edges M'.n lkTris').card : ℤ) +
            (lkTris'.length : ℤ) = 2) ∧
        ((∃ F' : Finset (Fin M'.n), M'.isBdryFace F' ∧ v' ∈ F') →
          IsCombDisk2 M'.n lkTris' ∧
          (∀ e' : Finset (Fin M'.n),
            e' ∈ surf2BdryEdges M'.n lkTris' ↔ (e'.card = 2 ∧ v' ∉ e' ∧ M'.isBdryFace (insert v' e'))) ∧
          M'.closedStar v' ∩ M'.bdryCarrier =
            {w : Fin M'.n → ℝ | ∃ F' : Finset (Fin M'.n),
              M'.isBdryFace F' ∧ v' ∈ F' ∧ w ∈ zhSimplexCarrier M'.n F'}) := by
      refine Fin.lastCases ?_ ?_
      · have hNoBdryLast : ¬ ∃ F' : Finset (Fin M'.n), M'.isBdryFace F' ∧ Fin.last M.n ∈ F' := by
          rintro ⟨F', hF', hmem⟩
          obtain ⟨f, _, rfl⟩ := (hBdryIff_4 F').mp hF'
          rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        refine ⟨fun _ => ?_, fun hEx => False.elim (hNoBdryLast hEx)⟩
        let g4 : Fin 4 → Fin (M.n + 1) :=
          ![t₀_M.1.castSucc, t₀_M.2.1.castSucc, t₀_M.2.2.1.castSucc, t₀_M.2.2.2.castSucc]
        have hg4 : Function.Injective g4 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [g4] at hij
          all_goals
            first
            | rfl
            | (exfalso; have h := Fin.castSucc_inj.mp hij
               first | exact hu01 h | exact hu02 h | exact hu03 h
                     | exact hu12 h | exact hu13 h | exact hu23 h
                     | exact hu01 h.symm | exact hu02 h.symm | exact hu03 h.symm
                     | exact hu12 h.symm | exact hu13 h.symm | exact hu23 h.symm)
        have hFltLast : M'.tets.filter (fun t' => decide (Fin.last M.n ∈ zhTetFinset t')) =
            [fc1iMapTet4 (fc1iRepVert t₀_M.1) t₀_M,
             fc1iMapTet4 (fc1iRepVert t₀_M.2.1) t₀_M,
             fc1iMapTet4 (fc1iRepVert t₀_M.2.2.1) t₀_M,
             fc1iMapTet4 (fc1iRepVert t₀_M.2.2.2) t₀_M] := by
          rw [hM'_tets, List.filter_flatMap]
          have hCongr : M.tets.flatMap (fun t =>
                (emit4 t).filter (fun t' => decide (Fin.last M.n ∈ zhTetFinset t'))) =
              M.tets.flatMap (fun t => if t = t₀_M then
                [fc1iMapTet4 (fc1iRepVert t₀_M.1) t₀_M,
                 fc1iMapTet4 (fc1iRepVert t₀_M.2.1) t₀_M,
                 fc1iMapTet4 (fc1iRepVert t₀_M.2.2.1) t₀_M,
                 fc1iMapTet4 (fc1iRepVert t₀_M.2.2.2) t₀_M] else []) := by
            apply List.flatMap_congr
            intro t ht
            by_cases htt₀ : t = t₀_M
            · subst t
              dsimp [emit4]; rw [if_pos rfl, if_pos rfl]
              have hIn : ∀ u ∈ S₀,
                  Fin.last M.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M) := by
                intro u hu; rw [hTetMap]
                exact Finset.mem_image.mpr ⟨u, hu, by simp [fc1iRepVert]⟩
              have h0 : t₀_M.1 ∈ S₀ := by simp [S₀, zhTetFinset]
              have h1 : t₀_M.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
              have h2 : t₀_M.2.2.1 ∈ S₀ := by simp [S₀, zhTetFinset]
              have h3 : t₀_M.2.2.2 ∈ S₀ := by simp [S₀, zhTetFinset]
              simp [hIn _ h0, hIn _ h1, hIn _ h2, hIn _ h3]
            · have hEq : zhTetFinset t ≠ S₀ := fun h => htt₀ ((hEqT0 t ht).mp h)
              dsimp [emit4]; rw [if_neg hEq, if_neg htt₀]
              have hNot : Fin.last M.n ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                rw [hTetMap, Finset.mem_image]
                rintro ⟨x, _, hx⟩
                exact Fin.castSucc_ne_last x hx
              simp [hNot]
          rw [hCongr]
          exact hFlatMapSingle M.tets t₀_M _ hNodup_M ht₀_M
        have hLkEq : (M'.tets.filter (fun t' => decide (Fin.last M.n ∈ zhTetFinset t'))).map
              (fun t' => zhTetFinset t' \ {Fin.last M.n}) =
            T4.map (fun f => f.image g4) := by
          rw [hFltLast]
          dsimp [T4]
          simp only [List.map_cons, List.map_nil]
          refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))
          · ext z; rw [hTetMap]
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_insert, zhTetFinset]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hne⟩
              rcases hx with rfl | rfl | rfl | rfl
              · simp [fc1iRepVert] at hne
              · exact ⟨1, Or.inl rfl, by simp [fc1iRepVert, hu01.symm, g4]⟩
              · exact ⟨2, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu02.symm, g4]⟩
              · exact ⟨3, Or.inr (Or.inr rfl), by simp [fc1iRepVert, hu03.symm, g4]⟩
            · rintro ⟨k, hk, rfl⟩
              rcases hk with rfl | rfl | rfl
              · exact ⟨⟨t₀_M.2.1, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu01.symm, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.2.1, Or.inr (Or.inr (Or.inl rfl)), by simp [fc1iRepVert, hu02.symm, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.2.2, Or.inr (Or.inr (Or.inr rfl)), by simp [fc1iRepVert, hu03.symm, g4]⟩,
                  Fin.castSucc_ne_last _⟩
          · ext z; rw [hTetMap]
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_insert, zhTetFinset]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hne⟩
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨0, Or.inl rfl, by simp [fc1iRepVert, hu01, g4]⟩
              · simp [fc1iRepVert] at hne
              · exact ⟨2, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu12.symm, g4]⟩
              · exact ⟨3, Or.inr (Or.inr rfl), by simp [fc1iRepVert, hu13.symm, g4]⟩
            · rintro ⟨k, hk, rfl⟩
              rcases hk with rfl | rfl | rfl
              · exact ⟨⟨t₀_M.1, Or.inl rfl, by simp [fc1iRepVert, hu01, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.2.1, Or.inr (Or.inr (Or.inl rfl)), by simp [fc1iRepVert, hu12.symm, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.2.2, Or.inr (Or.inr (Or.inr rfl)), by simp [fc1iRepVert, hu13.symm, g4]⟩,
                  Fin.castSucc_ne_last _⟩
          · ext z; rw [hTetMap]
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_insert, zhTetFinset]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hne⟩
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨0, Or.inl rfl, by simp [fc1iRepVert, hu02, g4]⟩
              · exact ⟨1, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu12, g4]⟩
              · simp [fc1iRepVert] at hne
              · exact ⟨3, Or.inr (Or.inr rfl), by simp [fc1iRepVert, hu23.symm, g4]⟩
            · rintro ⟨k, hk, rfl⟩
              rcases hk with rfl | rfl | rfl
              · exact ⟨⟨t₀_M.1, Or.inl rfl, by simp [fc1iRepVert, hu02, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.1, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu12, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.2.2, Or.inr (Or.inr (Or.inr rfl)), by simp [fc1iRepVert, hu23.symm, g4]⟩,
                  Fin.castSucc_ne_last _⟩
          · ext z; rw [hTetMap]
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_insert, zhTetFinset]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hne⟩
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨0, Or.inl rfl, by simp [fc1iRepVert, hu03, g4]⟩
              · exact ⟨1, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu13, g4]⟩
              · exact ⟨2, Or.inr (Or.inr rfl), by simp [fc1iRepVert, hu23, g4]⟩
              · simp [fc1iRepVert] at hne
            · rintro ⟨k, hk, rfl⟩
              rcases hk with rfl | rfl | rfl
              · exact ⟨⟨t₀_M.1, Or.inl rfl, by simp [fc1iRepVert, hu03, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.1, Or.inr (Or.inl rfl), by simp [fc1iRepVert, hu13, g4]⟩,
                  Fin.castSucc_ne_last _⟩
              · exact ⟨⟨t₀_M.2.2.1, Or.inr (Or.inr (Or.inl rfl)), by simp [fc1iRepVert, hu23, g4]⟩,
                  Fin.castSucc_ne_last _⟩
        change IsClosedCombSurf2 (M.n + 1) _ ∧ _ ∧ _
        rw [hLkEq]
        exact (hRelabel 4 (M.n + 1) T4 g4 hg4).1 hSphT4
      · intro v
        have hBdryVert4 : (∃ F' : Finset (Fin (M.n + 1)), M'.isBdryFace F' ∧ v.castSucc ∈ F') ↔
            (∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) := by
          constructor
          · rintro ⟨F', hF', hv'⟩
            obtain ⟨f, hf, rfl⟩ := (hBdryIff_4 F').mp hF'
            rcases Finset.mem_image.mp hv' with ⟨x, hxf, hx⟩
            exact ⟨f, hf, Fin.castSucc_inj.mp hx ▸ hxf⟩
          · rintro ⟨f, hf, hvf⟩
            exact ⟨f.image Fin.castSucc, (hBdryIff_4 _).mpr ⟨f, hf, rfl⟩,
              Finset.mem_image_of_mem _ hvf⟩
        let lkM := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        let lkM' := (M'.tets.filter (fun t' => decide (v.castSucc ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v.castSucc})
        have hLinkTop4 : ((∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
              IsClosedCombSurf2 (M.n + 1) lkM' ∧
              IsSimpleGraphConn (surf2Verts (M.n + 1) lkM') lkM' ∧
              ((surf2Verts (M.n + 1) lkM').card : ℤ) - ((surf2Edges (M.n + 1) lkM').card : ℤ) +
                (lkM'.length : ℤ) = 2) ∧
            ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) →
              IsCombDisk2 (M.n + 1) lkM') := by
          by_cases hvS₀ : v ∈ S₀
          · have hSlotLink : ∀ (x y z : Fin M.n),
                x ≠ y → x ≠ z → y ≠ z → v ≠ x → v ≠ y → v ≠ z →
                S₀ \ {v} = {x, y, z} →
                ((emit4 t₀_M).filter (fun t' => decide (v.castSucc ∈ zhTetFinset t'))).map
                  (fun t' => zhTetFinset t' \ {v.castSucc}) =
                [(S₀ \ {v}).image (fc1iRepVert x),
                 (S₀ \ {v}).image (fc1iRepVert y),
                 (S₀ \ {v}).image (fc1iRepVert z)] →
                lkM' = lkM.flatMap (fun f =>
                  if f = ({x, y, z} : Finset (Fin M.n)) then
                    [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
                  else [f.image Fin.castSucc]) := by
              intro x y z _hxy _hxz _hyz _hvx _hvy _hvz hS₀_sdiff hEmitT0
              dsimp [lkM', lkM]
              rw [hM'_tets, List.filter_flatMap, List.map_flatMap, List.flatMap_map, hFlatMapFilter]
              apply List.flatMap_congr
              intro t ht
              by_cases htt₀ : t = t₀_M
              · subst t
                have hv_in : decide (v ∈ S₀) = true := decide_eq_true hvS₀
                simp only [S₀] at hv_in hEmitT0 hS₀_sdiff
                rw [hv_in, if_pos rfl, hEmitT0, hS₀_sdiff, if_pos rfl]
              · have hEq : zhTetFinset t ≠ S₀ := fun h => htt₀ ((hEqT0 t ht).mp h)
                dsimp [emit4]; rw [if_neg hEq]
                by_cases hvt : v ∈ zhTetFinset t
                · have hv_cast : v.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                    rw [hTetMap]; exact Finset.mem_image_of_mem _ hvt
                  have hne_xyz : zhTetFinset t \ {v} ≠ {x, y, z} := by
                    intro hEqDiff
                    apply hEq
                    have hIns1 : insert v (zhTetFinset t \ {v}) = zhTetFinset t := by
                      ext z; by_cases hzv : z = v <;> simp [hzv, hvt]
                    have hIns2 : insert v (S₀ \ {v}) = S₀ := by
                      ext z; by_cases hzv : z = v <;> simp [hzv, hvS₀]
                    rw [← hIns1, hEqDiff, ← hS₀_sdiff, hIns2]
                  simp [hvt, hv_cast, hTetMap, hCastSdiff, hne_xyz]
                · have hv_cast : v.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                    rw [hTetMap, Finset.mem_image]
                    rintro ⟨w, hwt, hwEq⟩
                    exact hvt (Fin.castSucc_inj.mp hwEq ▸ hwt)
                  simp [hvt, hv_cast]
            have hMemIn : ∀ u : Fin M.n,
                v.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M) ↔ (v ∈ S₀ ∧ u ≠ v) := by
              intro u; rw [hTetMap, Finset.mem_image]
              constructor
              · rintro ⟨w, _hw, hwEq⟩
                have huv : u ≠ v := fun h =>
                  (hRange_rep u u.castSucc).mp ⟨w, h ▸ hwEq⟩ rfl
                exact ⟨hvS₀, huv⟩
              · rintro ⟨hv, huv⟩
                exact ⟨v, hv, by simp [fc1iRepVert, huv.symm]⟩
            have hApplyTri : ∀ (x y z : Fin M.n),
                x ≠ y → x ≠ z → y ≠ z → v ≠ x → v ≠ y → v ≠ z →
                S₀ \ {v} = {x, y, z} →
                ((emit4 t₀_M).filter (fun t' => decide (v.castSucc ∈ zhTetFinset t'))).map
                  (fun t' => zhTetFinset t' \ {v.castSucc}) =
                [(S₀ \ {v}).image (fc1iRepVert x),
                 (S₀ \ {v}).image (fc1iRepVert y),
                 (S₀ \ {v}).image (fc1iRepVert z)] →
                ((∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
                  IsClosedCombSurf2 (M.n + 1) lkM' ∧
                  IsSimpleGraphConn (surf2Verts (M.n + 1) lkM') lkM' ∧
                  ((surf2Verts (M.n + 1) lkM').card : ℤ) - ((surf2Edges (M.n + 1) lkM').card : ℤ) +
                    (lkM'.length : ℤ) = 2) ∧
                ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) →
                  IsCombDisk2 (M.n + 1) lkM') := by
              intro x y z hxy hxz hyz hvx hvy hvz hS₀_sdiff hEmitT0
              have hMemLk : ({x, y, z} : Finset (Fin M.n)) ∈ lkM := by
                rw [← hS₀_sdiff]
                exact List.mem_map.mpr ⟨t₀_M, List.mem_filter.mpr ⟨ht₀_M, decide_eq_true hvS₀⟩, rfl⟩
              have hEqList := hSlotLink x y z hxy hxz hyz hvx hvy hvz hS₀_sdiff hEmitT0
              have hSub := hTriSub M.n lkM x y z hxy hxz hyz hMemLk
              rw [hEqList]
              exact ⟨fun hInt => hSub.1 ((hC7_M v).1 hInt),
                fun hBdry => (hSub.2 ((hC7_M v).2 hBdry).1).1⟩
            have hS₀_def : S₀ = {t₀_M.1, t₀_M.2.1, t₀_M.2.2.1, t₀_M.2.2.2} := rfl
            have hv_cases : v = t₀_M.1 ∨ v = t₀_M.2.1 ∨ v = t₀_M.2.2.1 ∨ v = t₀_M.2.2.2 := by
              simpa [hS₀_def] using hvS₀
            rcases hv_cases with rfl | rfl | rfl | rfl
            · refine hApplyTri t₀_M.2.1 t₀_M.2.2.1 t₀_M.2.2.2 hu12 hu13 hu23 hu01 hu02 hu03 ?_ ?_
              · ext w; simp only [hS₀_def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                  · exact False.elim (hne rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hu01.symm⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu02.symm⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu03.symm⟩
              · dsimp [emit4]; rw [if_pos rfl]
                simp only [List.filter_cons, List.filter_nil, hMemIn, hvS₀, true_and,
                  decide_eq_true_eq, hu01.symm, hu02.symm, hu03.symm, ne_eq, not_true_eq_false,
                  not_false_eq_true, ↓reduceIte]
                simp only [List.map_cons, List.map_nil, hTetMap,
                  hRepSdiff _ _ _ hu01.symm, hRepSdiff _ _ _ hu02.symm, hRepSdiff _ _ _ hu03.symm, S₀]
            · refine hApplyTri t₀_M.1 t₀_M.2.2.1 t₀_M.2.2.2 hu02 hu03 hu23 hu01.symm hu12 hu13 ?_ ?_
              · ext w; simp only [hS₀_def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                  · exact Or.inl rfl
                  · exact False.elim (hne rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inl rfl, hu01⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu12.symm⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu13.symm⟩
              · dsimp [emit4]; rw [if_pos rfl]
                simp only [List.filter_cons, List.filter_nil, hMemIn, hvS₀, true_and,
                  decide_eq_true_eq, hu01, hu12.symm, hu13.symm, ne_eq, not_true_eq_false,
                  not_false_eq_true, ↓reduceIte]
                simp only [List.map_cons, List.map_nil, hTetMap,
                  hRepSdiff _ _ _ hu01, hRepSdiff _ _ _ hu12.symm, hRepSdiff _ _ _ hu13.symm, S₀]
            · refine hApplyTri t₀_M.1 t₀_M.2.1 t₀_M.2.2.2 hu01 hu03 hu13 hu02.symm hu12.symm hu23 ?_ ?_
              · ext w; simp only [hS₀_def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact False.elim (hne rfl)
                  · exact Or.inr (Or.inr rfl)
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inl rfl, hu02⟩
                  · exact ⟨Or.inr (Or.inl rfl), hu12⟩
                  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hu23.symm⟩
              · dsimp [emit4]; rw [if_pos rfl]
                simp only [List.filter_cons, List.filter_nil, hMemIn, hvS₀, true_and,
                  decide_eq_true_eq, hu02, hu12, hu23.symm, ne_eq, not_true_eq_false,
                  not_false_eq_true, ↓reduceIte]
                simp only [List.map_cons, List.map_nil, hTetMap,
                  hRepSdiff _ _ _ hu02, hRepSdiff _ _ _ hu12, hRepSdiff _ _ _ hu23.symm, S₀]
            · refine hApplyTri t₀_M.1 t₀_M.2.1 t₀_M.2.2.1 hu01 hu02 hu12 hu03.symm hu13.symm hu23.symm ?_ ?_
              · ext w; simp only [hS₀_def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact False.elim (hne rfl)
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inl rfl, hu03⟩
                  · exact ⟨Or.inr (Or.inl rfl), hu13⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu23⟩
              · dsimp [emit4]; rw [if_pos rfl]
                simp only [List.filter_cons, List.filter_nil, hMemIn, hvS₀, true_and,
                  decide_eq_true_eq, hu03, hu13, hu23, ne_eq, not_true_eq_false,
                  not_false_eq_true, ↓reduceIte]
                simp only [List.map_cons, List.map_nil, hTetMap,
                  hRepSdiff _ _ _ hu03, hRepSdiff _ _ _ hu13, hRepSdiff _ _ _ hu23, S₀]
          · have hLkUntouched : lkM' = lkM.map (fun f => f.image Fin.castSucc) := by
              dsimp [lkM', lkM]
              rw [hM'_tets, List.filter_flatMap, List.map_flatMap, List.map_map]
              have hCongr : M.tets.flatMap (fun x =>
                    List.map (fun t' => zhTetFinset t' \ {v.castSucc})
                      (List.filter (fun t' => decide (v.castSucc ∈ zhTetFinset t')) (emit4 x))) =
                  M.tets.flatMap (fun x =>
                    if decide (v ∈ zhTetFinset x) then
                      [(zhTetFinset x \ {v}).image Fin.castSucc]
                    else []) := by
                apply List.flatMap_congr
                intro t ht
                by_cases htt₀ : t = t₀_M
                · subst t
                  have hvNot : ∀ u : Fin M.n,
                      v.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀_M) := by
                    intro u hu_in; rw [hTetMap] at hu_in
                    rcases Finset.mem_image.mp hu_in with ⟨x, hxS₀, hxEq⟩
                    dsimp [fc1iRepVert] at hxEq
                    split_ifs at hxEq with hxu
                    · exact Fin.castSucc_ne_last v hxEq.symm
                    · exact hvS₀ (Fin.castSucc_inj.mp hxEq ▸ hxS₀)
                  dsimp [emit4]; rw [if_pos rfl]
                  have hvS₀' : v ∉ zhTetFinset t₀_M := hvS₀
                  simp [hvNot, hvS₀']
                · have hEq : zhTetFinset t ≠ S₀ := fun h => htt₀ ((hEqT0 t ht).mp h)
                  dsimp [emit4]; rw [if_neg hEq]
                  by_cases hvt : v ∈ zhTetFinset t
                  · have hv_cast : v.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                      rw [hTetMap]; exact Finset.mem_image_of_mem _ hvt
                    simp [hvt, hv_cast, hTetMap, hCastSdiff]
                  · have hv_cast : v.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                      rw [hTetMap, Finset.mem_image]
                      rintro ⟨w, hwt, hwEq⟩
                      exact hvt (Fin.castSucc_inj.mp hwEq ▸ hwt)
                    simp [hvt, hv_cast]
              rw [hCongr, ← hFlatMapFilter]
              induction (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))) with
              | nil => rfl
              | cons x xs ih => simp [ih, Function.comp_apply]
            have hRel := hRelabel M.n (M.n + 1) lkM Fin.castSucc (Fin.castSucc_injective M.n)
            rw [hLkUntouched]
            exact ⟨fun hInt => hRel.1 ((hC7_M v).1 hInt),
              fun hBdry => (hRel.2 ((hC7_M v).2 hBdry).1).1⟩
        refine ⟨?_, ?_⟩
        · intro hNoBdry'
          have hNoBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f := by
            intro f hf hvf
            exact hNoBdry' (f.image Fin.castSucc) ((hBdryIff_4 _).mpr ⟨f, hf, rfl⟩)
              (Finset.mem_image_of_mem _ hvf)
          exact hLinkTop4.1 hNoBdry
        · intro hExBdry'
          have hExBdry : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f :=
            hBdryVert4.mp hExBdry'
          refine ⟨hLinkTop4.2 hExBdry, fun e' => hUnivC7b2 M' v.castSucc e', ?_⟩
          ext w
          constructor
          · rintro ⟨⟨t', ht', hvt', hw_t'⟩, hw_bdry'⟩
            have hw_carr : w ∈ M'.carrier := ⟨t', ht', hw_t'⟩
            have hπ_star : π₄ w ∈ M.closedStar v := by
              rw [← hπ₄_eq]
              rcases hMemChild4.mp ht' with ⟨u, hu, rfl⟩ | ⟨t, ht, _, rfl⟩
              · rw [hTetMap] at hvt' hw_t'
                rcases Finset.mem_image.mp hvt' with ⟨x, hxS₀, hxEq⟩
                have hvu : v ≠ u := fun h =>
                  (hRange_rep u u.castSucc).mp ⟨x, h ▸ hxEq⟩ rfl
                have hxv : x = v := by
                  dsimp [fc1iRepVert] at hxEq
                  split_ifs at hxEq with hxu
                  · exact False.elim (Fin.castSucc_ne_last v hxEq.symm)
                  · exact Fin.castSucc_inj.mp hxEq
                exact ⟨t₀_M, ht₀_M, hxv ▸ hxS₀, hPushRep_4 S₀ u w Finset.Subset.rfl hu hw_t'⟩
              · rw [hTetMap] at hvt' hw_t'
                rcases Finset.mem_image.mp hvt' with ⟨x, hxt, hxEq⟩
                exact ⟨t, ht, Fin.castSucc_inj.mp hxEq ▸ hxt, hPushCast_4 (zhTetFinset t) w hw_t'⟩
            have hπ_bdry : π₄ w ∈ M.bdryCarrier := (hBdryCarr_4 w hw_carr).mpr hw_bdry'
            have hπ_inter : π₄ w ∈ M.closedStar v ∩ M.bdryCarrier := ⟨hπ_star, hπ_bdry⟩
            rw [((hC7_M v).2 hExBdry).2.2] at hπ_inter
            rcases hπ_inter with ⟨f, hf, hvf, hπ_f⟩
            have hnotSub : ¬ (S₀ ⊆ f) := by
              intro hsub
              have := Finset.card_le_card hsub
              rw [hCard_S₀, hf.1] at this; omega
            have hsig_f : σ₄ (π₄ w) ∈ zhSimplexCarrier (M.n + 1) (f.image Fin.castSucc) :=
              hLiftOut_4 f (π₄ w) hπ_f hnotSub
            rw [hLeftInv_σ₄ w hw_carr] at hsig_f
            exact ⟨f.image Fin.castSucc, (hBdryIff_4 _).mpr ⟨f, hf, rfl⟩,
              Finset.mem_image_of_mem _ hvf, hsig_f⟩
          · rintro ⟨F', hF', hvF', hwF'⟩
            exact hUnivC7b3_sup M' v.castSucc F' w hF' hvF' hwF'

    exact ⟨⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩,
      ⟨σ₄, hCont_σ₄, hMaps_π₄, hMaps_σ₄, hLeftInv_σ₄, hRightInv_σ₄⟩, hBdryCarr_4⟩

  
  have hPart2 :
      ∀ (M : ZHCombMan3) (a b c : Fin M.n),
        IsFC1CombMan3 M → a ≠ b → b ≠ c → c ≠ a →
        (∃ t ∈ M.tets, ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) →
        let M' := fc1spgStellarTri M a b c
        let π₃ := fc1spgPiStep a b c
        IsFC1CombMan3 M' ∧
        (∃ σ₃ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
          Continuous σ₃ ∧
          Set.MapsTo π₃ M'.carrier M.carrier ∧
          Set.MapsTo σ₃ M.carrier M'.carrier ∧
          (∀ w ∈ M'.carrier, σ₃ (π₃ w) = w) ∧
          (∀ z : Fin M.n → ℝ, π₃ (σ₃ z) = z)) ∧
        (∀ w ∈ M'.carrier, π₃ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier) := by
    intro M a b c hFC1 hab hbc hca hExTet
    let M' : ZHCombMan3 := {
      n := M.n + 1
      tets := M.tets.flatMap (fun t =>
        if ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t then
          [zhRefMapTet4 (fc1spgSubstVert a) t,
           zhRefMapTet4 (fc1spgSubstVert b) t,
           zhRefMapTet4 (fc1spgSubstVert c) t]
        else
          [zhRefMapTet4 Fin.castSucc t]) }
    let π₃ := fc1spgPiStep a b c
    change IsFC1CombMan3 M' ∧
      (∃ σ₃ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ),
        Continuous σ₃ ∧
        Set.MapsTo π₃ M'.carrier M.carrier ∧
        Set.MapsTo σ₃ M.carrier M'.carrier ∧
        (∀ w ∈ M'.carrier, σ₃ (π₃ w) = w) ∧
        (∀ z : Fin M.n → ℝ, π₃ (σ₃ z) = z)) ∧
      (∀ w ∈ M'.carrier, π₃ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier)
    rcases hFC1 with ⟨hC1_M, hC2_M, hC3_M, hC4_M, hC5_M, hC6_M, hC7_M⟩
    have hFC1_M : IsFC1CombMan3 M := ⟨hC1_M, hC2_M, hC3_M, hC4_M, hC5_M, hC6_M, hC7_M⟩
    have hNodup_M : M.tets.Nodup := List.Nodup.of_map zhTetFinset hC2_M
    have hac : a ≠ c := hca.symm
    let F₀ : Finset (Fin M.n) := {a, b, c}
    have haF₀ : a ∈ F₀ := by simp [F₀]
    have hbF₀ : b ∈ F₀ := by simp [F₀]
    have hcF₀ : c ∈ F₀ := by simp [F₀]
    have hCard_F₀ : F₀.card = 3 := by
      dsimp [F₀]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]),
          Finset.card_singleton]
    let emit3 : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
        List (Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)) :=
      fun t =>
        if F₀ ⊆ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert a) t,
           fc1iMapTet4 (fc1iRepVert b) t,
           fc1iMapTet4 (fc1iRepVert c) t]
        else
          [fc1iMapTet4 Fin.castSucc t]
    have hM'_tets : M'.tets = M.tets.flatMap emit3 := rfl
    have hOppVert : ∀ t ∈ M.tets, F₀ ⊆ zhTetFinset t →
        ∃ d : Fin M.n, d ∉ F₀ ∧ zhTetFinset t = insert d F₀ := by
      intro t ht hsub
      have hcard_sd : (zhTetFinset t \ F₀).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub
        rw [hC3_M t ht, hCard_F₀] at this; omega
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard_sd
      have hd_mem : d ∈ zhTetFinset t \ F₀ := hd ▸ Finset.mem_singleton_self d
      obtain ⟨hdt, hdnF₀⟩ := Finset.mem_sdiff.mp hd_mem
      refine ⟨d, hdnF₀, ?_⟩
      ext x
      simp only [Finset.mem_insert]
      constructor
      · intro hxt
        by_cases hxF₀ : x ∈ F₀
        · exact Or.inr hxF₀
        · have hx_sd : x ∈ zhTetFinset t \ F₀ := Finset.mem_sdiff.mpr ⟨hxt, hxF₀⟩
          rw [hd, Finset.mem_singleton] at hx_sd
          exact Or.inl hx_sd
      · rintro (rfl | hxF₀)
        · exact hdt
        · exact hsub hxF₀
    have hMemChild3 : ∀ {t' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)},
        t' ∈ M'.tets ↔
        ((∃ t ∈ M.tets, F₀ ⊆ zhTetFinset t ∧ ∃ u ∈ F₀, t' = fc1iMapTet4 (fc1iRepVert u) t) ∨
         (∃ t ∈ M.tets, ¬ (F₀ ⊆ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t)) := by
      intro t'
      rw [hM'_tets, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, ht'⟩
        by_cases hsub : F₀ ⊆ zhTetFinset t
        · dsimp [emit3] at ht'; rw [if_pos hsub] at ht'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
          left
          rcases ht' with rfl | rfl | rfl
          · exact ⟨t, ht, hsub, a, haF₀, rfl⟩
          · exact ⟨t, ht, hsub, b, hbF₀, rfl⟩
          · exact ⟨t, ht, hsub, c, hcF₀, rfl⟩
        · dsimp [emit3] at ht'; rw [if_neg hsub] at ht'
          simp only [List.mem_singleton] at ht'
          exact Or.inr ⟨t, ht, hsub, ht'⟩
      · rintro (⟨t, ht, hsub, u, hu, rfl⟩ | ⟨t, ht, hnotSub, rfl⟩)
        · refine ⟨t, ht, ?_⟩
          dsimp [emit3]; rw [if_pos hsub]
          simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> simp
        · refine ⟨t, ht, ?_⟩
          dsimp [emit3]; rw [if_neg hnotSub]; simp

    have hNoAll3 : ∀ t' ∈ M'.tets, ¬ (F₀.image Fin.castSucc ⊆ zhTetFinset t') := by
      intro t' ht' hsub
      rcases hMemChild3.mp ht' with ⟨t, _, _, u, hu, rfl⟩ | ⟨t, _, hnotSub, rfl⟩
      · rw [hTetMap] at hsub
        have hu_in : u.castSucc ∈ (zhTetFinset t).image (fc1iRepVert u) :=
          hsub (Finset.mem_image_of_mem _ hu)
        rcases Finset.mem_image.mp hu_in with ⟨x, _, hx⟩
        exact (hRange_rep u u.castSucc).mp ⟨x, hx⟩ rfl
      · rw [hTetMap, Finset.image_subset_image_iff (Fin.castSucc_injective M.n)] at hsub
        exact hnotSub hsub

    
    have hC1 : M'.tets ≠ [] := by
      intro hnil
      obtain ⟨t₀, ht₀, hsub₀⟩ := hExTet
      have hmem : fc1iMapTet4 (fc1iRepVert a) t₀ ∈ M'.tets :=
        hMemChild3.mpr (Or.inl ⟨t₀, ht₀, hsub₀, a, haF₀, rfl⟩)
      rw [hnil] at hmem; cases hmem

    have hC3 : ∀ t' ∈ M'.tets, (zhTetFinset t').card = 4 := by
      intro t' ht'
      rcases hMemChild3.mp ht' with ⟨t, ht, _, u, _, rfl⟩ | ⟨t, ht, _, rfl⟩
      · rw [hTetMap, Finset.card_image_of_injective _ (hInj_rep u)]
        exact hC3_M t ht
      · rw [hTetMap, Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)]
        exact hC3_M t ht

    have hC4 : ∀ v' : Fin M'.n, ∃ t' ∈ M'.tets, v' ∈ zhTetFinset t' := by
      intro v'
      refine Fin.lastCases ?_ ?_ v'
      · obtain ⟨t₀, ht₀, hsub₀⟩ := hExTet
        refine ⟨fc1iMapTet4 (fc1iRepVert a) t₀,
          hMemChild3.mpr (Or.inl ⟨t₀, ht₀, hsub₀, a, haF₀, rfl⟩), ?_⟩
        rw [hTetMap]
        exact Finset.mem_image.mpr ⟨a, hsub₀ haF₀, by simp [fc1iRepVert]⟩
      · intro v
        obtain ⟨t, ht, hvt⟩ := hC4_M v
        by_cases hsub : F₀ ⊆ zhTetFinset t
        · by_cases hva : v = a
          · subst v
            refine ⟨fc1iMapTet4 (fc1iRepVert b) t,
              hMemChild3.mpr (Or.inl ⟨t, ht, hsub, b, hbF₀, rfl⟩), ?_⟩
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨a, hvt, by simp [fc1iRepVert, hab]⟩
          · refine ⟨fc1iMapTet4 (fc1iRepVert a) t,
              hMemChild3.mpr (Or.inl ⟨t, ht, hsub, a, haF₀, rfl⟩), ?_⟩
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨v, hvt, by simp [fc1iRepVert, hva]⟩
        · refine ⟨fc1iMapTet4 Fin.castSucc t, hMemChild3.mpr (Or.inr ⟨t, ht, hsub, rfl⟩), ?_⟩
          rw [hTetMap]
          exact Finset.mem_image_of_mem _ hvt

    have hC2 : (M'.tets.map zhTetFinset).Nodup := by
      rw [hM'_tets, List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases hsub : F₀ ⊆ zhTetFinset t
        · dsimp [emit3]; rw [if_pos hsub]
          have hSep : ∀ {u v : Fin M.n}, v ∈ zhTetFinset t → u ≠ v →
              zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) ≠
                zhTetFinset (fc1iMapTet4 (fc1iRepVert v) t) := by
            intro u v hvt huv hSetEq
            have hv_in : v.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) := by
              rw [hTetMap]
              exact Finset.mem_image.mpr ⟨v, hvt, by simp [fc1iRepVert, huv.symm]⟩
            rw [hSetEq, hTetMap] at hv_in
            rcases Finset.mem_image.mp hv_in with ⟨x, _, hx⟩
            exact (hRange_rep v v.castSucc).mp ⟨x, hx⟩ rfl
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨⟨hSep (hsub hbF₀) hab, hSep (hsub hcF₀) hac⟩,
            hSep (hsub hcF₀) hbc, not_false, List.nodup_nil⟩
        · dsimp [emit3]; rw [if_neg hsub]; exact List.nodup_singleton _
      · refine hNodup_M.pairwise_of_forall_ne ?_
        intro t₁ ht₁ t₂ ht₂ hne12 s hmem1 hmem2
        by_cases hsub1 : F₀ ⊆ zhTetFinset t₁ <;> by_cases hsub2 : F₀ ⊆ zhTetFinset t₂
        · obtain ⟨d₁, hd₁nF₀, ht₁eq⟩ := hOppVert t₁ ht₁ hsub1
          obtain ⟨d₂, hd₂nF₀, ht₂eq⟩ := hOppVert t₂ ht₂ hsub2
          have hd12 : d₁ ≠ d₂ := by
            intro hdEq
            have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
              rw [ht₁eq, ht₂eq, hdEq]
            exact hne12 ((List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t₁ ht₁ t₂ ht₂ hSetEq)
          dsimp [emit3] at hmem1 hmem2
          rw [if_pos hsub1] at hmem1; rw [if_pos hsub2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
          have hd₁_in_s : d₁.castSucc ∈ s := by
            rcases hmem1 with rfl | rfl | rfl <;> rw [hTetMap, ht₁eq]
            · exact Finset.mem_image.mpr ⟨d₁, Finset.mem_insert_self _ _,
                by simp [fc1iRepVert, show d₁ ≠ a from fun h => hd₁nF₀ (h ▸ haF₀)]⟩
            · exact Finset.mem_image.mpr ⟨d₁, Finset.mem_insert_self _ _,
                by simp [fc1iRepVert, show d₁ ≠ b from fun h => hd₁nF₀ (h ▸ hbF₀)]⟩
            · exact Finset.mem_image.mpr ⟨d₁, Finset.mem_insert_self _ _,
                by simp [fc1iRepVert, show d₁ ≠ c from fun h => hd₁nF₀ (h ▸ hcF₀)]⟩
          have hd₁_not_2 : ∀ u ∈ F₀, d₁.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₂) := by
            intro u _ hd_in
            rw [hTetMap, ht₂eq] at hd_in
            rcases Finset.mem_image.mp hd_in with ⟨x, hx, hxEq⟩
            dsimp [fc1iRepVert] at hxEq
            split_ifs at hxEq with hxu
            · exact Fin.castSucc_ne_last d₁ hxEq.symm
            · have hxd₁ : x = d₁ := Fin.castSucc_inj.mp hxEq
              subst x
              rcases Finset.mem_insert.mp hx with hdEq | hdF₀
              · exact hd12 hdEq
              · exact hd₁nF₀ hdF₀
          rcases hmem2 with rfl | rfl | rfl
          · exact hd₁_not_2 a haF₀ hd₁_in_s
          · exact hd₁_not_2 b hbF₀ hd₁_in_s
          · exact hd₁_not_2 c hcF₀ hd₁_in_s
        · dsimp [emit3] at hmem1 hmem2
          rw [if_pos hsub1] at hmem1; rw [if_neg hsub2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
          have hlast_in : Fin.last M.n ∈ s := by
            rcases hmem1 with rfl | rfl | rfl <;> rw [hTetMap]
            · exact Finset.mem_image.mpr ⟨a, hsub1 haF₀, by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨b, hsub1 hbF₀, by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨c, hsub1 hcF₀, by simp [fc1iRepVert]⟩
          rw [hmem2, hTetMap] at hlast_in
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        · dsimp [emit3] at hmem1 hmem2
          rw [if_neg hsub1] at hmem1; rw [if_pos hsub2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
          have hlast_in : Fin.last M.n ∈ s := by
            rcases hmem2 with rfl | rfl | rfl <;> rw [hTetMap]
            · exact Finset.mem_image.mpr ⟨a, hsub2 haF₀, by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨b, hsub2 hbF₀, by simp [fc1iRepVert]⟩
            · exact Finset.mem_image.mpr ⟨c, hsub2 hcF₀, by simp [fc1iRepVert]⟩
          rw [hmem1, hTetMap] at hlast_in
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        · dsimp [emit3] at hmem1 hmem2
          rw [if_neg hsub1] at hmem1; rw [if_neg hsub2] at hmem2
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hmem1 hmem2
          rw [hmem1, hTetMap, hTetMap] at hmem2
          have hSetEq := Finset.image_injective (Fin.castSucc_injective M.n) hmem2
          exact hne12 ((List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t₁ ht₁ t₂ ht₂ hSetEq)

    
    have hCountCastF₀ :
        (M'.tets.filter (fun t' => decide (F₀.image Fin.castSucc ⊆ zhTetFinset t'))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t' ht'
      simp [hNoAll3 t' ht']

    have hCountCastNe : ∀ f : Finset (Fin M.n), f.card = 3 → f ≠ F₀ →
        (M'.tets.filter (fun t' => decide (f.image Fin.castSucc ⊆ zhTetFinset t'))).length =
          (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      intro f hf3 hf_ne
      rw [hM'_tets, hCountFlat, ← hSumBool]
      congr 1
      apply List.map_congr_left
      intro t ht
      by_cases hsub : F₀ ⊆ zhTetFinset t
      · dsimp [emit3]; rw [if_pos hsub]
        have hSubRep : ∀ u ∈ F₀,
            decide (f.image Fin.castSucc ⊆ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)) =
              decide (f ⊆ zhTetFinset t ∧ u ∉ f) := by
          intro u hu
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hTetMap,
            hRepImage u (zhTetFinset t) (hsub hu)]
          constructor
          · intro hsub'
            refine ⟨fun x hxf => ?_, fun huf => ?_⟩
            · have hx_in := hsub' (Finset.mem_image_of_mem _ hxf)
              rcases Finset.mem_insert.mp hx_in with hlast | hx_im
              · exact False.elim (Fin.castSucc_ne_last x hlast)
              · rcases Finset.mem_image.mp hx_im with ⟨y, hy, hyEq⟩
                exact Fin.castSucc_inj.mp hyEq ▸ (Finset.mem_sdiff.mp hy).1
            · have hu_in := hsub' (Finset.mem_image_of_mem _ huf)
              rcases Finset.mem_insert.mp hu_in with hlast | hu_im
              · exact Fin.castSucc_ne_last u hlast
              · rcases Finset.mem_image.mp hu_im with ⟨y, hy, hyEq⟩
                exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr (Fin.castSucc_inj.mp hyEq))
          · rintro ⟨hft, hunf⟩ z hz
            rcases Finset.mem_image.mp hz with ⟨x, hxf, rfl⟩
            apply Finset.mem_insert_of_mem
            refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hft hxf, ?_⟩)
            exact Finset.notMem_singleton.mpr (fun hxu => hunf (hxu ▸ hxf))
        simp only [List.filter_cons, List.filter_nil, hSubRep a haF₀, hSubRep b hbF₀, hSubRep c hcF₀]
        by_cases hft : f ⊆ zhTetFinset t
        · obtain ⟨d, hdnF₀, hteq⟩ := hOppVert t ht hsub
          have hdf : d ∈ f := by
            by_contra hdn_f
            have hf_sub_F₀ : f ⊆ F₀ := by
              intro x hxf
              have hxt : x ∈ insert d F₀ := hteq ▸ hft hxf
              rcases Finset.mem_insert.mp hxt with rfl | hxF₀
              · exact False.elim (hdn_f hxf)
              · exact hxF₀
            exact hf_ne (Finset.eq_of_subset_of_card_le hf_sub_F₀ (by rw [hf3, hCard_F₀]))
          have her_sub : f.erase d ⊆ F₀ := by
            intro x hx
            obtain ⟨hxd, hxf⟩ := Finset.mem_erase.mp hx
            have hxt : x ∈ insert d F₀ := hteq ▸ hft hxf
            rcases Finset.mem_insert.mp hxt with hEq | hxF₀
            · exact False.elim (hxd hEq)
            · exact hxF₀
          have her_card : (f.erase d).card = 2 := by
            have := Finset.card_erase_of_mem hdf; omega
          have hcard_sd : (F₀ \ f.erase d).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card her_sub
            rw [her_card, hCard_F₀] at this; omega
          obtain ⟨u_star, hu_star⟩ := Finset.card_eq_one.mp hcard_sd
          have hu_in_F₀ : u_star ∈ F₀ :=
            (Finset.mem_sdiff.mp (hu_star ▸ Finset.mem_singleton_self u_star)).1
          have hmem_iff : ∀ u ∈ F₀, u ∉ f ↔ u = u_star := by
            intro u hu
            have hud : u ≠ d := fun h => hdnF₀ (h ▸ hu)
            constructor
            · intro hunf
              have hun_er : u ∉ f.erase d := fun h => hunf (Finset.mem_of_mem_erase h)
              have : u ∈ F₀ \ f.erase d := Finset.mem_sdiff.mpr ⟨hu, hun_er⟩
              rwa [hu_star, Finset.mem_singleton] at this
            · intro hu_eq huf
              rw [hu_eq] at huf hud
              have hmem_er : u_star ∈ f.erase d := Finset.mem_erase.mpr ⟨hud, huf⟩
              exact (Finset.mem_sdiff.mp (hu_star ▸ Finset.mem_singleton_self u_star)).2 hmem_er
          simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu_in_F₀
          rcases hu_in_F₀ with hst | hst | hst <;> rw [hst] at hmem_iff
          · simp [hft, (hmem_iff a haF₀), (hmem_iff b hbF₀), (hmem_iff c hcF₀), hab.symm, hac.symm]
          · simp [hft, (hmem_iff a haF₀), (hmem_iff b hbF₀), (hmem_iff c hcF₀), hab, hbc.symm]
          · simp [hft, (hmem_iff a haF₀), (hmem_iff b hbF₀), (hmem_iff c hcF₀), hac, hbc]
        · simp [hft]
      · dsimp [emit3]; rw [if_neg hsub]
        simp only [List.filter_cons, List.filter_nil, hTetMap,
          Finset.image_subset_image_iff (Fin.castSucc_injective M.n)]
        by_cases hft : f ⊆ zhTetFinset t <;> simp [hft]

    have hSubInsertLast : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
        (u : Fin M.n) (E : Finset (Fin M.n)), u ∈ zhTetFinset t →
        ((insert (Fin.last M.n) (E.image Fin.castSucc) ⊆
          zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)) ↔
          (E ⊆ zhTetFinset t ∧ u ∉ E)) := by
      intro t u E hut
      rw [hTetMap, hRepImage u (zhTetFinset t) hut]
      constructor
      · intro hsub
        refine ⟨fun x hxE => ?_, fun huE => ?_⟩
        · have hx_in : x.castSucc ∈ insert (Fin.last M.n) ((zhTetFinset t \ {u}).image Fin.castSucc) :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxE))
          rcases Finset.mem_insert.mp hx_in with hlast | hx_im
          · exact False.elim (Fin.castSucc_ne_last x hlast)
          · rcases Finset.mem_image.mp hx_im with ⟨y, hy, hyEq⟩
            exact Fin.castSucc_inj.mp hyEq ▸ (Finset.mem_sdiff.mp hy).1
        · have hu_in : u.castSucc ∈ insert (Fin.last M.n) ((zhTetFinset t \ {u}).image Fin.castSucc) :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huE))
          rcases Finset.mem_insert.mp hu_in with hlast | hu_im
          · exact Fin.castSucc_ne_last u hlast
          · rcases Finset.mem_image.mp hu_im with ⟨y, hy, hyEq⟩
            exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr (Fin.castSucc_inj.mp hyEq))
      · rintro ⟨hEt, hunE⟩ z hz
        rcases Finset.mem_insert.mp hz with rfl | hz_im
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_image.mp hz_im with ⟨x, hxE, rfl⟩
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hEt hxE, ?_⟩)
          exact Finset.notMem_singleton.mpr (fun hxu => hunE (hxu ▸ hxE))

    have hCountLastInF₀ : ∀ E : Finset (Fin M.n), E.card = 2 → E ⊆ F₀ →
        (M'.tets.filter (fun t' =>
          decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t'))).length =
          (M.tets.filter (fun t => decide (F₀ ⊆ zhTetFinset t))).length := by
      intro E hE2 hEF₀
      have hcard_sd : (F₀ \ E).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hEF₀
        rw [hE2, hCard_F₀] at this; omega
      obtain ⟨u_star, hu_star⟩ := Finset.card_eq_one.mp hcard_sd
      have hu_in_F₀ : u_star ∈ F₀ :=
        (Finset.mem_sdiff.mp (hu_star ▸ Finset.mem_singleton_self u_star)).1
      have hmem_iff : ∀ u ∈ F₀, u ∉ E ↔ u = u_star := by
        intro u hu
        constructor
        · intro hunE
          have : u ∈ F₀ \ E := Finset.mem_sdiff.mpr ⟨hu, hunE⟩
          rwa [hu_star, Finset.mem_singleton] at this
        · intro hu_eq
          rw [hu_eq]
          exact (Finset.mem_sdiff.mp (hu_star ▸ Finset.mem_singleton_self u_star)).2
      rw [hM'_tets, hCountFlat, ← hSumBool]
      congr 1
      apply List.map_congr_left
      intro t ht
      by_cases hsub : F₀ ⊆ zhTetFinset t
      · dsimp [emit3]; rw [if_pos hsub]
        have hEt : E ⊆ zhTetFinset t := Finset.Subset.trans hEF₀ hsub
        have hEqU : ∀ u ∈ F₀,
            decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆
              zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)) = decide (u = u_star) := by
          intro u hu
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hSubInsertLast t u E (hsub hu)]
          exact ⟨fun h => (hmem_iff u hu).mp h.2, fun h => ⟨hEt, (hmem_iff u hu).mpr h⟩⟩
        have hsub' : ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t := hsub
        simp only [List.filter_cons, List.filter_nil, hEqU a haF₀, hEqU b hbF₀, hEqU c hcF₀]
        simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu_in_F₀
        rcases hu_in_F₀ with hst | hst | hst <;> rw [hst]
        · simp [hsub, hsub', hab.symm, hac.symm]
        · simp [hsub, hsub', hab, hbc.symm]
        · simp [hsub, hsub', hac, hbc]
      · dsimp [emit3]; rw [if_neg hsub]
        have hnot : ¬ (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆
            zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
          intro hsub'
          rw [hTetMap] at hsub'
          have hlast_in : Fin.last M.n ∈ (zhTetFinset t).image Fin.castSucc :=
            hsub' (Finset.mem_insert_self _ _)
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        have hsub' : ¬ (({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) := hsub
        simp [hnot, hsub, hsub']

    have hCountLastOutF₀ : ∀ E : Finset (Fin M.n), E.card = 2 → ¬ (E ⊆ F₀) →
        (∃ t' ∈ M'.tets, insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t') →
        (M'.tets.filter (fun t' =>
          decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t'))).length = 2 := by
      intro E hE2 hnotEF₀ ⟨t'₀, ht'₀, hsub'₀⟩
      rcases hMemChild3.mp ht'₀ with ⟨t₀, ht₀, hsub₀, u₀, hu₀, rfl⟩ | ⟨t₀, _, _, rfl⟩
      · obtain ⟨hEt₀, _⟩ := (hSubInsertLast t₀ u₀ E (hsub₀ hu₀)).mp hsub'₀
        obtain ⟨d₀, hd₀nF₀, ht₀eq⟩ := hOppVert t₀ ht₀ hsub₀
        have hd₀E : d₀ ∈ E := by
          by_contra hdnE
          apply hnotEF₀
          intro x hxE
          have hxt₀ : x ∈ insert d₀ F₀ := ht₀eq ▸ hEt₀ hxE
          rcases Finset.mem_insert.mp hxt₀ with rfl | hxF₀
          · exact False.elim (hdnE hxE)
          · exact hxF₀
        have her_card : (E.erase d₀).card = 1 := by
          have := Finset.card_erase_of_mem hd₀E; omega
        obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp her_card
        have hy₀_mem : y₀ ∈ E.erase d₀ := hy₀_eq ▸ Finset.mem_singleton_self y₀
        obtain ⟨hy₀_ne_d₀, hy₀E⟩ := Finset.mem_erase.mp hy₀_mem
        have hy₀F₀ : y₀ ∈ F₀ := by
          have hyt₀ : y₀ ∈ insert d₀ F₀ := ht₀eq ▸ hEt₀ hy₀E
          rcases Finset.mem_insert.mp hyt₀ with hEq | hyF₀
          · exact False.elim (hy₀_ne_d₀ hEq)
          · exact hyF₀
        have hE_def : E = {d₀, y₀} := by
          rw [← Finset.insert_erase hd₀E, hy₀_eq]
        rw [hM'_tets, hCountFlat]
        have hMapEq : M.tets.map (fun t =>
              ((emit3 t).filter (fun t' =>
                decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t'))).length) =
            M.tets.map (fun t => if t = t₀ then 2 else 0) := by
          apply List.map_congr_left
          intro t ht
          by_cases htt₀ : t = t₀
          · subst t
            dsimp [emit3]; rw [if_pos hsub₀, if_pos rfl]
            have hEqU : ∀ u ∈ F₀,
                decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆
                  zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t₀)) = decide (u ≠ y₀) := by
              intro u hu
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hSubInsertLast t₀ u E (hsub₀ hu)]
              have hud₀ : u ≠ d₀ := fun h => hd₀nF₀ (h ▸ hu)
              constructor
              · intro h huy₀
                exact h.2 (huy₀ ▸ hy₀E)
              · intro huy₀
                refine ⟨hEt₀, ?_⟩
                rw [hE_def]
                simp [hud₀, huy₀]
            simp only [List.filter_cons, List.filter_nil, hEqU a haF₀, hEqU b hbF₀, hEqU c hcF₀]
            simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hy₀F₀
            rcases hy₀F₀ with rfl | rfl | rfl
            · simp [hab.symm, hac.symm]
            · simp [hab, hbc.symm]
            · simp [hac, hbc]
          · rw [if_neg htt₀]
            by_cases hsub_t : F₀ ⊆ zhTetFinset t
            · dsimp [emit3]; rw [if_pos hsub_t]
              have hnot_t : ¬ (E ⊆ zhTetFinset t) := by
                intro hEt
                have hins_sub : insert d₀ F₀ ⊆ zhTetFinset t := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hxF₀
                  · exact hEt hd₀E
                  · exact hsub_t hxF₀
                rw [← ht₀eq] at hins_sub
                have hSetEq : zhTetFinset t₀ = zhTetFinset t :=
                  Finset.eq_of_subset_of_card_le hins_sub (by rw [hC3_M t ht, hC3_M t₀ ht₀])
                exact htt₀ ((List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t ht t₀ ht₀ hSetEq.symm)
              have hnotU : ∀ u ∈ F₀,
                  ¬ (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆
                    zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t)) := by
                intro u hu hsub'
                exact hnot_t ((hSubInsertLast t u E (hsub_t hu)).mp hsub').1
              simp [hnotU a haF₀, hnotU b hbF₀, hnotU c hcF₀]
            · dsimp [emit3]; rw [if_neg hsub_t]
              have hnot : ¬ (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆
                  zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
                intro hsub'
                rw [hTetMap] at hsub'
                have hlast_in : Fin.last M.n ∈ (zhTetFinset t).image Fin.castSucc :=
                  hsub' (Finset.mem_insert_self _ _)
                rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
                exact Fin.castSucc_ne_last x hx
              simp [hnot]
        rw [hMapEq]
        exact hSumUnique M.tets t₀ 2 hNodup_M ht₀
      · rw [hTetMap] at hsub'₀
        have hlast_in : Fin.last M.n ∈ (zhTetFinset t₀).image Fin.castSucc :=
          hsub'₀ (Finset.mem_insert_self _ _)
        rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
        exact False.elim (Fin.castSucc_ne_last x hx)

    have hC5 : ∀ F' : Finset (Fin M'.n), F'.card = 3 → (∃ t' ∈ M'.tets, F' ⊆ zhTetFinset t') →
        (M'.tets.filter (fun t' => decide (F' ⊆ zhTetFinset t'))).length = 1 ∨
        (M'.tets.filter (fun t' => decide (F' ⊆ zhTetFinset t'))).length = 2 := by
      intro F' hF'3 ⟨t'₀, ht'₀, hsub'₀⟩
      by_cases hlast : Fin.last M.n ∈ F'
      · obtain ⟨E, hE2, rfl⟩ := hInsertLastPreimage F' hlast hF'3
        by_cases hEF₀ : E ⊆ F₀
        · rw [hCountLastInF₀ E hE2 hEF₀]
          exact hC5_M F₀ hCard_F₀ hExTet
        · exact Or.inr (hCountLastOutF₀ E hE2 hEF₀ ⟨t'₀, ht'₀, hsub'₀⟩)
      · obtain ⟨f, rfl, hf_card⟩ := hCastPreimage F' hlast
        have hf3 : f.card = 3 := hf_card.trans hF'3
        have hf_ne : f ≠ F₀ := fun h => hNoAll3 t'₀ ht'₀ (h ▸ hsub'₀)
        have hex_f : ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
          rcases hMemChild3.mp ht'₀ with ⟨t, ht, _, u, _, rfl⟩ | ⟨t, ht, _, rfl⟩
          · refine ⟨t, ht, fun x hxf => ?_⟩
            rw [hTetMap] at hsub'₀
            have hx_in : x.castSucc ∈ (zhTetFinset t).image (fc1iRepVert u) :=
              hsub'₀ (Finset.mem_image_of_mem _ hxf)
            rcases Finset.mem_image.mp hx_in with ⟨y, hyt, hyEq⟩
            dsimp [fc1iRepVert] at hyEq
            split_ifs at hyEq with hyu
            · exact False.elim (Fin.castSucc_ne_last x hyEq.symm)
            · exact Fin.castSucc_inj.mp hyEq ▸ hyt
          · rw [hTetMap, Finset.image_subset_image_iff (Fin.castSucc_injective M.n)] at hsub'₀
            exact ⟨t, ht, hsub'₀⟩
        rw [hCountCastNe f hf3 hf_ne]
        exact hC5_M f hf3 hex_f

    have hBdryIff_3 : ∀ F' : Finset (Fin M'.n),
        M'.isBdryFace F' ↔
          ((∃ f : Finset (Fin M.n), f ≠ F₀ ∧ M.isBdryFace f ∧ F' = f.image Fin.castSucc) ∨
           (M.isBdryFace F₀ ∧ ∃ u ∈ F₀, F' = F₀.image (fc1iRepVert u))) := by
      intro F'
      constructor
      · rintro ⟨hF'3, hlen1⟩
        by_cases hlast : Fin.last M.n ∈ F'
        · obtain ⟨E, hE2, rfl⟩ := hInsertLastPreimage F' hlast hF'3
          have hex_t' : ∃ t' ∈ M'.tets,
              insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t' := by
            have hne_nil : M'.tets.filter (fun t' =>
                decide (insert (Fin.last M.n) (E.image Fin.castSucc) ⊆ zhTetFinset t')) ≠ [] := by
              intro hnil; rw [hnil] at hlen1; cases hlen1
            obtain ⟨t', ht'⟩ := List.exists_mem_of_ne_nil _ hne_nil
            rw [List.mem_filter, decide_eq_true_eq] at ht'
            exact ⟨t', ht'.1, ht'.2⟩
          have hEF₀ : E ⊆ F₀ := by
            by_contra hnotEF₀
            have hlen2 := hCountLastOutF₀ E hE2 hnotEF₀ hex_t'
            rw [hlen2] at hlen1
            cases hlen1
          have hlen_F₀ : (M.tets.filter (fun t => decide (F₀ ⊆ zhTetFinset t))).length = 1 := by
            rw [← hCountLastInF₀ E hE2 hEF₀]; exact hlen1
          have hcard_sd : (F₀ \ E).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card hEF₀
            rw [hE2, hCard_F₀] at this; omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_sd
          have hu_mem : u ∈ F₀ \ E := hu_eq ▸ Finset.mem_singleton_self u
          obtain ⟨huF₀, _⟩ := Finset.mem_sdiff.mp hu_mem
          have hE_eq : E = F₀ \ {u} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · intro hxE
              refine ⟨hEF₀ hxE, fun hxu => ?_⟩
              rw [hxu] at hxE
              exact (Finset.mem_sdiff.mp hu_mem).2 hxE
            · rintro ⟨hxF₀, hxu⟩
              by_contra hxnE
              have hx_sd : x ∈ F₀ \ E := Finset.mem_sdiff.mpr ⟨hxF₀, hxnE⟩
              rw [hu_eq, Finset.mem_singleton] at hx_sd
              exact hxu hx_sd
          refine Or.inr ⟨⟨hCard_F₀, hlen_F₀⟩, u, huF₀, ?_⟩
          rw [hRepImage u F₀ huF₀, hE_eq]
        · obtain ⟨f, rfl, hf_card⟩ := hCastPreimage F' hlast
          have hf3 : f.card = 3 := hf_card.trans hF'3
          have hf_ne : f ≠ F₀ := by
            intro hEq
            rw [hEq, hCountCastF₀] at hlen1
            omega
          rw [hCountCastNe f hf3 hf_ne] at hlen1
          exact Or.inl ⟨f, hf_ne, ⟨hf3, hlen1⟩, rfl⟩
      · rintro (⟨f, hf_ne, ⟨hf3, hlen1⟩, rfl⟩ | ⟨⟨_, hlen1⟩, u, huF₀, rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n)]
            exact hf3
          · rw [hCountCastNe f hf3 hf_ne]
            exact hlen1
        · refine ⟨?_, ?_⟩
          · rw [Finset.card_image_of_injective _ (hInj_rep u)]
            exact hCard_F₀
          · rw [hRepImage u F₀ huF₀]
            have hsd_card : (F₀ \ {u}).card = 2 := by
              have hsub_u : ({u} : Finset (Fin M.n)) ⊆ F₀ := Finset.singleton_subset_iff.mpr huF₀
              have := Finset.card_sdiff_add_card_eq_card hsub_u
              rw [Finset.card_singleton, hCard_F₀] at this; omega
            rw [hCountLastInF₀ (F₀ \ {u}) hsd_card Finset.sdiff_subset]
            exact hlen1

    
    have hC6 : ∀ t'₁ ∈ M'.tets, ∀ t'₂ ∈ M'.tets, t'₁ ≠ t'₂ →
        ∀ p q r : Fin M'.n,
          ¬ (zhTetHasOrientedFace t'₁ p q r = true ∧ zhTetHasOrientedFace t'₂ p q r = true) := by
      intro t'₁ ht'₁ t'₂ ht'₂ hne12 p q r ⟨hp1, hp2⟩
      obtain ⟨hpq, hqr, hpr, hsub1⟩ := hOriSub (hC3 t'₁ ht'₁) hp1
      obtain ⟨_, _, _, hsub2⟩ := hOriSub (hC3 t'₂ ht'₂) hp2
      have hCard_pqr : ({p, q, r} : Finset (Fin (M.n + 1))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]),
            Finset.card_insert_of_notMem (by simp [hqr]),
            Finset.card_singleton]
      by_cases hlast_pqr : Fin.last M.n ∈ ({p, q, r} : Finset (Fin (M.n + 1)))
      · have hNotCast : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n},
            ¬ (({p, q, r} : Finset (Fin (M.n + 1))) ⊆ zhTetFinset (fc1iMapTet4 Fin.castSucc t)) := by
          intro t hsub
          rw [hTetMap] at hsub
          have hlast_in : Fin.last M.n ∈ (zhTetFinset t).image Fin.castSucc := hsub hlast_pqr
          rcases Finset.mem_image.mp hlast_in with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        rcases hMemChild3.mp ht'₁ with ⟨t₁, ht₁, hsub_t₁, u₁, hu₁, rfl⟩ | ⟨t₁, _, _, rfl⟩
        · rcases hMemChild3.mp ht'₂ with ⟨t₂, ht₂, hsub_t₂, u₂, hu₂, rfl⟩ | ⟨t₂, _, _, rfl⟩
          · by_cases ht12 : t₁ = t₂
            · subst t₂
              have hu12_ne : u₁ ≠ u₂ := fun h => hne12 (by rw [h])
              exact hSameParentOrient t₁ (hC3_M t₁ ht₁) u₁ u₂
                (hsub_t₁ hu₁) (hsub_t₁ hu₂) hu12_ne p q r ⟨hp1, hp2⟩
            · obtain ⟨d₁, hd₁nF₀, ht₁eq⟩ := hOppVert t₁ ht₁ hsub_t₁
              obtain ⟨d₂, hd₂nF₀, ht₂eq⟩ := hOppVert t₂ ht₂ hsub_t₂
              have hd12 : d₁ ≠ d₂ := by
                intro hdEq
                have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
                  rw [ht₁eq, ht₂eq, hdEq]
                exact ht12 ((List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t₁ ht₁ t₂ ht₂ hSetEq)
              have hu_eq : u₁ = u₂ := by
                by_contra hu12_ne
                have hpqr_sub : ({p, q, r} : Finset (Fin (M.n + 1))) ⊆
                    insert (Fin.last M.n) (((F₀ \ {u₁}) \ {u₂}).image Fin.castSucc) := by
                  intro w
                  refine Fin.lastCases ?_ ?_ w
                  · intro _; exact Finset.mem_insert_self _ _
                  · intro z hw
                    have hz1 : z.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u₁) t₁) :=
                      hsub1 hw
                    have hz2 : z.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u₂) t₂) :=
                      hsub2 hw
                    rw [hTetMap, hRepImage u₁ (zhTetFinset t₁) (hsub_t₁ hu₁)] at hz1
                    rw [hTetMap, hRepImage u₂ (zhTetFinset t₂) (hsub_t₂ hu₂)] at hz2
                    have hzu₁ : z ∈ zhTetFinset t₁ \ {u₁} := by
                      rcases Finset.mem_insert.mp hz1 with hlast | hz_im
                      · exact False.elim (Fin.castSucc_ne_last z hlast)
                      · rcases Finset.mem_image.mp hz_im with ⟨y, hy, hyEq⟩
                        exact Fin.castSucc_inj.mp hyEq ▸ hy
                    have hzu₂ : z ∈ zhTetFinset t₂ \ {u₂} := by
                      rcases Finset.mem_insert.mp hz2 with hlast | hz_im
                      · exact False.elim (Fin.castSucc_ne_last z hlast)
                      · rcases Finset.mem_image.mp hz_im with ⟨y, hy, hyEq⟩
                        exact Fin.castSucc_inj.mp hyEq ▸ hy
                    obtain ⟨hzt₁, hzne1⟩ := Finset.mem_sdiff.mp hzu₁
                    obtain ⟨hzt₂, hzne2⟩ := Finset.mem_sdiff.mp hzu₂
                    have hzF₀ : z ∈ F₀ := by
                      rw [ht₁eq] at hzt₁; rw [ht₂eq] at hzt₂
                      rcases Finset.mem_insert.mp hzt₁ with rfl | hzF₀
                      · rcases Finset.mem_insert.mp hzt₂ with hdEq | hdF₀
                        · exact False.elim (hd12 hdEq)
                        · exact False.elim (hd₁nF₀ hdF₀)
                      · exact hzF₀
                    apply Finset.mem_insert_of_mem
                    exact Finset.mem_image_of_mem _
                      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzF₀, hzne1⟩, hzne2⟩)
                have hcard1 : (F₀ \ {u₁}).card = 2 := by
                  have hsub_u1 : ({u₁} : Finset (Fin M.n)) ⊆ F₀ := Finset.singleton_subset_iff.mpr hu₁
                  have := Finset.card_sdiff_add_card_eq_card hsub_u1
                  rw [Finset.card_singleton, hCard_F₀] at this; omega
                have hcard2 : ((F₀ \ {u₁}) \ {u₂}).card = 1 := by
                  have hsub_u2 : ({u₂} : Finset (Fin M.n)) ⊆ F₀ \ {u₁} :=
                    Finset.singleton_subset_iff.mpr
                      (Finset.mem_sdiff.mpr ⟨hu₂, Finset.notMem_singleton.mpr (Ne.symm hu12_ne)⟩)
                  have := Finset.card_sdiff_add_card_eq_card hsub_u2
                  rw [Finset.card_singleton, hcard1] at this; omega
                have hcard_im : (((F₀ \ {u₁}) \ {u₂}).image Fin.castSucc).card = 1 := by
                  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective M.n), hcard2]
                have hle1 := Finset.card_le_card hpqr_sub
                have hle2 := Finset.card_insert_le (Fin.last M.n)
                  (((F₀ \ {u₁}) \ {u₂}).image Fin.castSucc)
                rw [hCard_pqr] at hle1; rw [hcard_im] at hle2; omega
              subst u₂
              rw [hTetMap] at hsub1
              have hp_in : p ∈ (zhTetFinset t₁).image (fc1iRepVert u₁) := hsub1 (by simp)
              have hq_in : q ∈ (zhTetFinset t₁).image (fc1iRepVert u₁) := hsub1 (by simp)
              have hr_in : r ∈ (zhTetFinset t₁).image (fc1iRepVert u₁) := hsub1 (by simp)
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_in
              obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq_in
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr_in
              rw [hOriMap (hInj_rep u₁)] at hp1 hp2
              exact hC6_M t₁ ht₁ t₂ ht₂ ht12 x y z ⟨hp1, hp2⟩
          · exact hNotCast hsub2
        · exact hNotCast hsub1
      · obtain ⟨f_pqr, hf_eq, _⟩ := hCastPreimage ({p, q, r}) hlast_pqr
        have hp_im : p ∈ f_pqr.image Fin.castSucc := hf_eq ▸ (by simp)
        have hq_im : q ∈ f_pqr.image Fin.castSucc := hf_eq ▸ (by simp)
        have hr_im : r ∈ f_pqr.image Fin.castSucc := hf_eq ▸ (by simp)
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_im
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq_im
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr_im
        have hLiftChild3 : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n}
            {t' : Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1) × Fin (M.n + 1)},
            zhTetHasOrientedFace t' x.castSucc y.castSucc z.castSucc = true →
            ({x.castSucc, y.castSucc, z.castSucc} : Finset (Fin (M.n + 1))) ⊆ zhTetFinset t' →
            ((∃ u ∈ F₀, t' = fc1iMapTet4 (fc1iRepVert u) t) ∨ t' = fc1iMapTet4 Fin.castSucc t) →
            zhTetHasOrientedFace t x y z = true := by
          intro t t' hori hsub hkind
          rcases hkind with ⟨u, _, rfl⟩ | rfl
          · rw [hTetMap] at hsub
            have hx_in : x.castSucc ∈ (zhTetFinset t).image (fc1iRepVert u) := hsub (by simp)
            have hy_in : y.castSucc ∈ (zhTetFinset t).image (fc1iRepVert u) := hsub (by simp)
            have hz_in : z.castSucc ∈ (zhTetFinset t).image (fc1iRepVert u) := hsub (by simp)
            rcases Finset.mem_image.mp hx_in with ⟨x', _, hx'⟩
            rcases Finset.mem_image.mp hy_in with ⟨y', _, hy'⟩
            rcases Finset.mem_image.mp hz_in with ⟨z', _, hz'⟩
            have hxu : x ≠ u := fun h => (hRange_rep u u.castSucc).mp ⟨x', h ▸ hx'⟩ rfl
            have hyu : y ≠ u := fun h => (hRange_rep u u.castSucc).mp ⟨y', h ▸ hy'⟩ rfl
            have hzu : z ≠ u := fun h => (hRange_rep u u.castSucc).mp ⟨z', h ▸ hz'⟩ rfl
            have hrx : fc1iRepVert u x = x.castSucc := by simp [fc1iRepVert, hxu]
            have hry : fc1iRepVert u y = y.castSucc := by simp [fc1iRepVert, hyu]
            have hrz : fc1iRepVert u z = z.castSucc := by simp [fc1iRepVert, hzu]
            rw [← hrx, ← hry, ← hrz, hOriMap (hInj_rep u)] at hori
            exact hori
          · rw [hOriMap (Fin.castSucc_injective M.n)] at hori
            exact hori
        rcases hMemChild3.mp ht'₁ with ⟨t₁, ht₁, hsub_t₁, u₁, hu₁, rfl⟩ | ⟨t₁, ht₁, hnot1, rfl⟩ <;>
        rcases hMemChild3.mp ht'₂ with ⟨t₂, ht₂, hsub_t₂, u₂, hu₂, rfl⟩ | ⟨t₂, ht₂, hnot2, rfl⟩
        · by_cases ht12 : t₁ = t₂
          · subst t₂
            have hu12_ne : u₁ ≠ u₂ := fun h => hne12 (by rw [h])
            exact hSameParentOrient t₁ (hC3_M t₁ ht₁) u₁ u₂
              (hsub_t₁ hu₁) (hsub_t₁ hu₂) hu12_ne x.castSucc y.castSucc z.castSucc ⟨hp1, hp2⟩
          · exact hC6_M t₁ ht₁ t₂ ht₂ ht12 x y z
              ⟨hLiftChild3 hp1 hsub1 (Or.inl ⟨u₁, hu₁, rfl⟩),
               hLiftChild3 hp2 hsub2 (Or.inl ⟨u₂, hu₂, rfl⟩)⟩
        · have ht12 : t₁ ≠ t₂ := fun h => hnot2 (h ▸ hsub_t₁)
          exact hC6_M t₁ ht₁ t₂ ht₂ ht12 x y z
            ⟨hLiftChild3 hp1 hsub1 (Or.inl ⟨u₁, hu₁, rfl⟩),
             hLiftChild3 hp2 hsub2 (Or.inr rfl)⟩
        · have ht12 : t₁ ≠ t₂ := fun h => hnot1 (h.symm ▸ hsub_t₂)
          exact hC6_M t₁ ht₁ t₂ ht₂ ht12 x y z
            ⟨hLiftChild3 hp1 hsub1 (Or.inr rfl),
             hLiftChild3 hp2 hsub2 (Or.inl ⟨u₂, hu₂, rfl⟩)⟩
        · have ht12 : t₁ ≠ t₂ := fun h => hne12 (by rw [h])
          exact hC6_M t₁ ht₁ t₂ ht₂ ht12 x y z
            ⟨hLiftChild3 hp1 hsub1 (Or.inr rfl),
             hLiftChild3 hp2 hsub2 (Or.inr rfl)⟩

    
    let m₃ : (Fin M.n → ℝ) → ℝ := fun z => min (z a) (min (z b) (z c))
    have hm₃_cont : Continuous m₃ :=
      (continuous_apply a).min ((continuous_apply b).min (continuous_apply c))
    have hm₃_le : ∀ z : Fin M.n → ℝ, ∀ i ∈ F₀, m₃ z ≤ z i := by
      intro z i hi
      simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hm₃_mem : ∀ z : Fin M.n → ℝ, ∃ i ∈ F₀, m₃ z = z i := by
      intro z
      dsimp [m₃]
      rcases min_choice (z a) (min (z b) (z c)) with ha_min | hbc_min
      · exact ⟨a, haF₀, ha_min⟩
      · rcases min_choice (z b) (z c) with hb_min | hc_min
        · exact ⟨b, hbF₀, hbc_min.trans hb_min⟩
        · exact ⟨c, hcF₀, hbc_min.trans hc_min⟩
    have hF₀_ne : F₀.Nonempty := ⟨a, haF₀⟩
    obtain ⟨hCont_σ₃, hRightInv_σ₃_raw, hPushCast_3, hPushRep_3, hLiftOut_3, hLiftIn_3, hLeftInv_3_raw⟩ :=
      hSectionEngine F₀ m₃ hF₀_ne hm₃_cont hm₃_le hm₃_mem
    let σ₃ : (Fin M.n → ℝ) → (Fin (M.n + 1) → ℝ) :=
      fun z => Fin.snoc (fun i => if i ∈ F₀ then z i - m₃ z else z i) ((F₀.card : ℝ) * m₃ z)
    have hπ₃_eq : (fun w i => w i.castSucc + w (Fin.last M.n) *
        (if i ∈ F₀ then ((F₀.card : ℝ))⁻¹ else 0)) = ⇑π₃ := by
      funext w i
      change w i.castSucc + w (Fin.last M.n) * (if i ∈ F₀ then ((F₀.card : ℝ))⁻¹ else 0) =
        (fc1spgPiStep a b c).toFun w i
      dsimp only [fc1spgPiStep]
      rw [hCard_F₀]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hsum : ∑ v : Fin M.n, w v.castSucc * (Pi.single v (1 : ℝ) : Fin M.n → ℝ) i = w i.castSucc := by
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_apply]
        · intro v _ hvi; simp [Pi.single_apply, hvi.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hsum]
      congr 1
      have hmemF₀ : i ∈ F₀ ↔ i = a ∨ i = b ∨ i = c := by simp [F₀]
      rw [if_congr hmemF₀ rfl rfl]
      by_cases hia : i = a
      · subst i; simp [Pi.single_apply, hab, hac]
      · by_cases hib : i = b
        · subst i; simp [Pi.single_apply, hab.symm, hbc]
        · by_cases hic : i = c
          · subst i; simp [Pi.single_apply, hac.symm, hbc.symm]
          · simp [hia, hib, hic, Pi.single_apply]
    have hRightInv_σ₃ : ∀ z : Fin M.n → ℝ, π₃ (σ₃ z) = z := by
      rw [← hπ₃_eq]; exact hRightInv_σ₃_raw
    have hMaps_π₃ : Set.MapsTo π₃ M'.carrier M.carrier := by
      rintro w ⟨t', ht', hw⟩
      rw [← hπ₃_eq]
      rcases hMemChild3.mp ht' with ⟨t, ht, hsub, u, hu, rfl⟩ | ⟨t, ht, _, rfl⟩
      · rw [hTetMap] at hw
        exact ⟨t, ht, hPushRep_3 (zhTetFinset t) u w hsub hu hw⟩
      · rw [hTetMap] at hw
        exact ⟨t, ht, hPushCast_3 (zhTetFinset t) w hw⟩
    have hMaps_σ₃ : Set.MapsTo σ₃ M.carrier M'.carrier := by
      rintro z ⟨t, ht, hz⟩
      by_cases hsub : F₀ ⊆ zhTetFinset t
      · obtain ⟨u, hu, hsig⟩ := hLiftIn_3 (zhTetFinset t) z hz hsub
        refine ⟨fc1iMapTet4 (fc1iRepVert u) t, hMemChild3.mpr (Or.inl ⟨t, ht, hsub, u, hu, rfl⟩), ?_⟩
        change σ₃ z ∈ zhSimplexCarrier (M.n + 1) (zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t))
        rwa [hTetMap]
      · refine ⟨fc1iMapTet4 Fin.castSucc t, hMemChild3.mpr (Or.inr ⟨t, ht, hsub, rfl⟩), ?_⟩
        change σ₃ z ∈ zhSimplexCarrier (M.n + 1) (zhTetFinset (fc1iMapTet4 Fin.castSucc t))
        rw [hTetMap]
        exact hLiftOut_3 (zhTetFinset t) z hz hsub
    have hLeftInv_σ₃ : ∀ w ∈ M'.carrier, σ₃ (π₃ w) = w := by
      rintro w ⟨t', ht', hw⟩
      rw [← hπ₃_eq]
      exact hLeftInv_3_raw (zhTetFinset t') w hw (hNoAll3 t' ht')
    have hBdryCarr_3 : ∀ w ∈ M'.carrier, π₃ w ∈ M.bdryCarrier ↔ w ∈ M'.bdryCarrier := by
      intro w hw_carr
      constructor
      · rintro ⟨f, hf, hπw⟩
        by_cases hfF₀ : f = F₀
        · subst f
          obtain ⟨u, hu, hsig⟩ := hLiftIn_3 F₀ (π₃ w) hπw Finset.Subset.rfl
          have hsig' : σ₃ (π₃ w) ∈ zhSimplexCarrier (M.n + 1) (F₀.image (fc1iRepVert u)) := hsig
          rw [hLeftInv_σ₃ w hw_carr] at hsig'
          exact ⟨F₀.image (fc1iRepVert u), (hBdryIff_3 _).mpr (Or.inr ⟨hf, u, hu, rfl⟩), hsig'⟩
        · have hnotSub : ¬ (F₀ ⊆ f) := by
            intro hsub
            exact hfF₀ (Finset.eq_of_subset_of_card_le hsub (by rw [hf.1, hCard_F₀])).symm
          have hsig : σ₃ (π₃ w) ∈ zhSimplexCarrier (M.n + 1) (f.image Fin.castSucc) :=
            hLiftOut_3 f (π₃ w) hπw hnotSub
          rw [hLeftInv_σ₃ w hw_carr] at hsig
          exact ⟨f.image Fin.castSucc, (hBdryIff_3 _).mpr (Or.inl ⟨f, hfF₀, hf, rfl⟩), hsig⟩
      · rintro ⟨F', hF', hwF'⟩
        rw [← hπ₃_eq]
        rcases (hBdryIff_3 F').mp hF' with ⟨f, _, hf, rfl⟩ | ⟨hf₀, u, hu, rfl⟩
        · exact ⟨f, hf, hPushCast_3 f w hwF'⟩
        · exact ⟨F₀, hf₀, hPushRep_3 F₀ u w Finset.Subset.rfl hu hwF'⟩

    
    have hC7 : ∀ v' : Fin M'.n,
        let lkTris' := (M'.tets.filter (fun t' => decide (v' ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v'})
        ((∀ F' : Finset (Fin M'.n), M'.isBdryFace F' → v' ∉ F') →
          IsClosedCombSurf2 M'.n lkTris' ∧
          IsSimpleGraphConn (surf2Verts M'.n lkTris') lkTris' ∧
          ((surf2Verts M'.n lkTris').card : ℤ) - ((surf2Edges M'.n lkTris').card : ℤ) +
            (lkTris'.length : ℤ) = 2) ∧
        ((∃ F' : Finset (Fin M'.n), M'.isBdryFace F' ∧ v' ∈ F') →
          IsCombDisk2 M'.n lkTris' ∧
          (∀ e' : Finset (Fin M'.n),
            e' ∈ surf2BdryEdges M'.n lkTris' ↔
              (e'.card = 2 ∧ v' ∉ e' ∧ M'.isBdryFace (insert v' e'))) ∧
          M'.closedStar v' ∩ M'.bdryCarrier =
            {w : Fin M'.n → ℝ | ∃ F' : Finset (Fin M'.n),
              M'.isBdryFace F' ∧ v' ∈ F' ∧ w ∈ zhSimplexCarrier M'.n F'}) := by
      intro v'
      refine Fin.lastCases ?_ ?_ v'
      · 
        let lkLast : List (Finset (Fin (M.n + 1))) :=
          (M'.tets.filter (fun t' => decide (Fin.last M.n ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {Fin.last M.n})
        let L_F₀ := M.tets.filter (fun t => decide (F₀ ⊆ zhTetFinset t))
        have hNodup_LF₀ : L_F₀.Nodup := hNodup_M.filter _
        have hInsertLastSdiff : ∀ (A : Finset (Fin M.n)),
            insert (Fin.last M.n) (A.image Fin.castSucc) \ {Fin.last M.n} =
              A.image Fin.castSucc := by
          intro A
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
          constructor
          · rintro ⟨rfl | ⟨x, hxA, rfl⟩, hne⟩
            · exact False.elim (hne rfl)
            · exact ⟨x, hxA, rfl⟩
          · rintro ⟨x, hxA, rfl⟩
            exact ⟨Or.inr ⟨x, hxA, rfl⟩, Fin.castSucc_ne_last x⟩
        have hLkLast_eq : lkLast = L_F₀.flatMap (fun t =>
            [(zhTetFinset t \ {a}).image Fin.castSucc,
             (zhTetFinset t \ {b}).image Fin.castSucc,
             (zhTetFinset t \ {c}).image Fin.castSucc]) := by
          dsimp [lkLast, L_F₀]
          rw [hM'_tets, List.filter_flatMap, List.map_flatMap, hFlatMapFilter]
          apply List.flatMap_congr
          intro t ht
          by_cases hsub : F₀ ⊆ zhTetFinset t
          · have hMemLast : ∀ u ∈ F₀,
                Fin.last M.n ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) := by
              intro u hu
              rw [hTetMap, hRepImage u (zhTetFinset t) (hsub hu)]
              exact Finset.mem_insert_self _ _
            have hSdLast : ∀ u ∈ F₀,
                zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) \ {Fin.last M.n} =
                  (zhTetFinset t \ {u}).image Fin.castSucc := by
              intro u hu
              rw [hTetMap, hRepImage u (zhTetFinset t) (hsub hu), hInsertLastSdiff]
            have hsub' : ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t := hsub
            dsimp [emit3]; rw [if_pos hsub]
            simp [hsub, hsub', hMemLast a haF₀, hMemLast b hbF₀, hMemLast c hcF₀,
              hSdLast a haF₀, hSdLast b hbF₀, hSdLast c hcF₀]
          · have hNotLast : Fin.last M.n ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
              rw [hTetMap, Finset.mem_image]
              rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
            have hsub' : ¬ (({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t) := hsub
            dsimp [emit3]; rw [if_neg hsub]
            simp [hsub, hsub', hNotLast]
        have hSdiffOpp : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} {d : Fin M.n},
            d ∉ F₀ → zhTetFinset t = insert d F₀ →
            [(zhTetFinset t \ {a}).image Fin.castSucc,
             (zhTetFinset t \ {b}).image Fin.castSucc,
             (zhTetFinset t \ {c}).image Fin.castSucc] =
            [insert d.castSucc {b.castSucc, c.castSucc},
             insert d.castSucc {a.castSucc, c.castSucc},
             insert d.castSucc {a.castSucc, b.castSucc}] := by
          intro t d hd hteq
          have hda : d ≠ a := fun h => hd (h ▸ haF₀)
          have hdb : d ≠ b := fun h => hd (h ▸ hbF₀)
          have hdc : d ≠ c := fun h => hd (h ▸ hcF₀)
          have h1 : zhTetFinset t \ {a} = insert d {b, c} := by
            ext w; rw [hteq]
            simp only [F₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact False.elim (hne rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, hda⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hab.symm⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hac.symm⟩
          have h2 : zhTetFinset t \ {b} = insert d {a, c} := by
            ext w; rw [hteq]
            simp only [F₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact False.elim (hne rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, hdb⟩
              · exact ⟨Or.inr (Or.inl rfl), hab⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hbc.symm⟩
          have h3 : zhTetFinset t \ {c} = insert d {a, b} := by
            ext w; rw [hteq]
            simp only [F₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact False.elim (hne rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, hdc⟩
              · exact ⟨Or.inr (Or.inl rfl), hac⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbc⟩
          rw [h1, h2, h3]
          simp [Finset.image_insert, Finset.image_singleton]
        refine ⟨?_, ?_⟩
        · intro hNoBdry'
          have hNotBdryF₀ : ¬ M.isBdryFace F₀ := by
            intro hf₀
            exact hNoBdry' (F₀.image (fc1iRepVert a))
              ((hBdryIff_3 _).mpr (Or.inr ⟨hf₀, a, haF₀, rfl⟩))
              (Finset.mem_image.mpr ⟨a, haF₀, by simp [fc1iRepVert]⟩)
          have hLen2 : L_F₀.length = 2 := by
            rcases hC5_M F₀ hCard_F₀ hExTet with h1 | h2
            · exact False.elim (hNotBdryF₀ ⟨hCard_F₀, h1⟩)
            · exact h2
          rcases hLF₀_eq : L_F₀ with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
          · simp [hLF₀_eq] at hLen2
          · simp [hLF₀_eq] at hLen2
          · rw [hLF₀_eq] at hNodup_LF₀
            have ht12_ne : t₁ ≠ t₂ := by
              rw [List.nodup_cons, List.mem_singleton] at hNodup_LF₀
              exact hNodup_LF₀.1
            have ht₁_mem : t₁ ∈ L_F₀ := by rw [hLF₀_eq]; simp
            have ht₂_mem : t₂ ∈ L_F₀ := by rw [hLF₀_eq]; simp
            obtain ⟨ht₁, hsub1⟩ : t₁ ∈ M.tets ∧ F₀ ⊆ zhTetFinset t₁ := by
              simpa [L_F₀, F₀] using ht₁_mem
            obtain ⟨ht₂, hsub2⟩ : t₂ ∈ M.tets ∧ F₀ ⊆ zhTetFinset t₂ := by
              simpa [L_F₀, F₀] using ht₂_mem
            obtain ⟨d₁, hd₁nF₀, ht₁eq⟩ := hOppVert t₁ ht₁ hsub1
            obtain ⟨d₂, hd₂nF₀, ht₂eq⟩ := hOppVert t₂ ht₂ hsub2
            have hd12 : d₁ ≠ d₂ := by
              intro hdEq
              have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by rw [ht₁eq, ht₂eq, hdEq]
              exact ht12_ne ((List.nodup_map_iff_inj_on hNodup_M).mp hC2_M t₁ ht₁ t₂ ht₂ hSetEq)
            have hd12_cast : d₁.castSucc ≠ d₂.castSucc := fun h => hd12 (Fin.castSucc_inj.mp h)
            let C : List (Finset (Fin (M.n + 1))) :=
              [{b.castSucc, c.castSucc}, {a.castSucc, c.castSucc}, {a.castSucc, b.castSucc}]
            have hC_ne : C ≠ [] := by simp [C]
            have hC_nodup : C.Nodup := by
              dsimp [C]
              rw [List.nodup_cons, List.nodup_cons]
              refine ⟨?_, ?_, List.nodup_singleton _⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                refine ⟨fun hEq => ?_, fun hEq => ?_⟩
                · have hb_in : b.castSucc ∈ ({a.castSucc, c.castSucc} : Finset _) :=
                    hEq ▸ (by simp)
                  simp [Fin.castSucc_inj, hab.symm, hbc] at hb_in
                · have hc_in : c.castSucc ∈ ({a.castSucc, b.castSucc} : Finset _) :=
                    hEq ▸ (by simp)
                  simp [Fin.castSucc_inj, hac.symm, hbc.symm] at hc_in
              · simp only [List.mem_singleton]
                intro hEq
                have hc_in : c.castSucc ∈ ({a.castSucc, b.castSucc} : Finset _) :=
                  hEq ▸ (by simp)
                simp [Fin.castSucc_inj, hac.symm, hbc.symm] at hc_in
            have hC_edges : ∀ s ∈ C, s.card = 2 ∧ d₁.castSucc ∉ s ∧ d₂.castSucc ∉ s := by
              intro s hs
              simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hs
              have hd₁a : d₁ ≠ a := fun h => hd₁nF₀ (h ▸ haF₀)
              have hd₁b : d₁ ≠ b := fun h => hd₁nF₀ (h ▸ hbF₀)
              have hd₁c : d₁ ≠ c := fun h => hd₁nF₀ (h ▸ hcF₀)
              have hd₂a : d₂ ≠ a := fun h => hd₂nF₀ (h ▸ haF₀)
              have hd₂b : d₂ ≠ b := fun h => hd₂nF₀ (h ▸ hbF₀)
              have hd₂c : d₂ ≠ c := fun h => hd₂nF₀ (h ▸ hcF₀)
              rcases hs with rfl | rfl | rfl
              · refine ⟨?_, by simp [Fin.castSucc_inj, hd₁b, hd₁c],
                  by simp [Fin.castSucc_inj, hd₂b, hd₂c]⟩
                rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_inj, hbc]),
                    Finset.card_singleton]
              · refine ⟨?_, by simp [Fin.castSucc_inj, hd₁a, hd₁c],
                  by simp [Fin.castSucc_inj, hd₂a, hd₂c]⟩
                rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_inj, hac]),
                    Finset.card_singleton]
              · refine ⟨?_, by simp [Fin.castSucc_inj, hd₁a, hd₁b],
                  by simp [Fin.castSucc_inj, hd₂a, hd₂b]⟩
                rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_inj, hab]),
                    Finset.card_singleton]
            let V_C : Finset (Fin (M.n + 1)) :=
              Finset.univ.filter (fun u => ∃ s ∈ C, u ∈ s)
            have hVC_eq : V_C = {a.castSucc, b.castSucc, c.castSucc} := by
              ext u
              simp only [V_C, C, Finset.mem_filter, Finset.mem_univ, true_and,
                List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨s, rfl | rfl | rfl, hu⟩
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨{a.castSucc, c.castSucc}, Or.inr (Or.inl rfl), by simp⟩
                · exact ⟨{b.castSucc, c.castSucc}, Or.inl rfl, by simp⟩
                · exact ⟨{b.castSucc, c.castSucc}, Or.inl rfl, by simp⟩
            have hVC_conn : IsSimpleGraphConn V_C C := by
              refine ⟨⟨a.castSucc, by rw [hVC_eq]; simp⟩, fun u hu v hv => ?_⟩
              rw [hVC_eq] at hu hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact .refl
              · exact .single ⟨{a.castSucc, b.castSucc}, by simp [C], by simp, by simp⟩
              · exact .single ⟨{a.castSucc, c.castSucc}, by simp [C], by simp, by simp⟩
              · exact .single ⟨{a.castSucc, b.castSucc}, by simp [C], by simp, by simp⟩
              · exact .refl
              · exact .single ⟨{b.castSucc, c.castSucc}, by simp [C], by simp, by simp⟩
              · exact .single ⟨{a.castSucc, c.castSucc}, by simp [C], by simp, by simp⟩
              · exact .single ⟨{b.castSucc, c.castSucc}, by simp [C], by simp, by simp⟩
              · exact .refl
            have hVC_deg2 : ∀ u ∈ V_C, (C.filter (fun s => decide (u ∈ s))).length = 2 := by
              intro u hu
              rw [hVC_eq] at hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · simp [C, Fin.castSucc_inj, hab, hac]
              · simp [C, Fin.castSucc_inj, hab.symm, hbc]
              · simp [C, Fin.castSucc_inj, hac.symm, hbc.symm]
            have hSuspRes := hSusp (M.n + 1) d₁.castSucc d₂.castSucc C
              hd12_cast hC_ne hC_nodup hC_edges hVC_conn hVC_deg2
            have hPerm : List.Perm
                (C.flatMap (fun s => [insert d₁.castSucc s, insert d₂.castSucc s]))
                lkLast := by
              rw [hLkLast_eq, hLF₀_eq]
              simp only [C, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                hSdiffOpp hd₁nF₀ ht₁eq, hSdiffOpp hd₂nF₀ ht₂eq, List.cons_append, List.nil_append]
              let x₁ : Finset (Fin (M.n + 1)) := insert d₁.castSucc {b.castSucc, c.castSucc}
              let x₂ : Finset (Fin (M.n + 1)) := insert d₁.castSucc {a.castSucc, c.castSucc}
              let x₃ : Finset (Fin (M.n + 1)) := insert d₁.castSucc {a.castSucc, b.castSucc}
              let y₁ : Finset (Fin (M.n + 1)) := insert d₂.castSucc {b.castSucc, c.castSucc}
              let y₂ : Finset (Fin (M.n + 1)) := insert d₂.castSucc {a.castSucc, c.castSucc}
              let y₃ : Finset (Fin (M.n + 1)) := insert d₂.castSucc {a.castSucc, b.castSucc}
              change List.Perm [x₁, y₁, x₂, y₂, x₃, y₃] [x₁, x₂, x₃, y₁, y₂, y₃]
              refine List.Perm.cons x₁ ?_
              refine (List.Perm.swap x₂ y₁ [y₂, x₃, y₃]).trans ?_
              refine List.Perm.cons x₂ ?_
              exact (List.Perm.cons y₁ (List.Perm.swap x₃ y₂ [y₃])).trans
                (List.Perm.swap x₃ y₁ [y₂, y₃])
            exact hPermSphere hPerm hSuspRes
          · simp [hLF₀_eq] at hLen2
        · intro hExBdry'
          have hf₀ : M.isBdryFace F₀ := by
            rcases hExBdry' with ⟨F', hF', hlast_F'⟩
            rcases (hBdryIff_3 F').mp hF' with ⟨f, _, _, rfl⟩ | ⟨hf₀, _⟩
            · rcases Finset.mem_image.mp hlast_F' with ⟨x, _, hx⟩
              exact False.elim (Fin.castSucc_ne_last x hx)
            · exact hf₀
          have hLen1 : L_F₀.length = 1 := hf₀.2
          have hDiskLast : IsCombDisk2 (M.n + 1) lkLast := by
            rcases hLF₀_eq : L_F₀ with _ | ⟨t₁, _ | _⟩
            · simp [hLF₀_eq] at hLen1
            · have ht₁_mem : t₁ ∈ L_F₀ := by rw [hLF₀_eq]; simp
              obtain ⟨ht₁, hsub1⟩ : t₁ ∈ M.tets ∧ F₀ ⊆ zhTetFinset t₁ := by
                simpa [L_F₀, F₀] using ht₁_mem
              obtain ⟨d₁, hd₁nF₀, ht₁eq⟩ := hOppVert t₁ ht₁ hsub1
              have hd₁a : d₁ ≠ a := fun h => hd₁nF₀ (h ▸ haF₀)
              have hd₁b : d₁ ≠ b := fun h => hd₁nF₀ (h ▸ hbF₀)
              have hd₁c : d₁ ≠ c := fun h => hd₁nF₀ (h ▸ hcF₀)
              let g4 : Fin 4 → Fin (M.n + 1) :=
                ![a.castSucc, b.castSucc, c.castSucc, d₁.castSucc]
              have hg4_inj : Function.Injective g4 := by
                intro i j hij
                fin_cases i <;> fin_cases j <;>
                  simp [g4, Fin.castSucc_inj, hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
                    hd₁a, hd₁b, hd₁c, hd₁a.symm, hd₁b.symm, hd₁c.symm] at hij ⊢
              have hLkEqD3 : lkLast = D3_4.map (fun f => f.image g4) := by
                rw [hLkLast_eq, hLF₀_eq]
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  hSdiffOpp hd₁nF₀ ht₁eq, D3_4, List.map_cons, List.map_nil]
                have hEq1 : insert d₁.castSucc {b.castSucc, c.castSucc} =
                    ({1, 2, 3} : Finset (Fin 4)).image g4 := by
                  ext w
                  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, g4]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨3, by decide, rfl⟩
                    · exact ⟨1, by decide, rfl⟩
                    · exact ⟨2, by decide, rfl⟩
                  · rintro ⟨k, hk, rfl⟩
                    fin_cases k <;> simp at hk ⊢
                have hEq2 : insert d₁.castSucc {a.castSucc, c.castSucc} =
                    ({0, 2, 3} : Finset (Fin 4)).image g4 := by
                  ext w
                  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, g4]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨3, by decide, rfl⟩
                    · exact ⟨0, by decide, rfl⟩
                    · exact ⟨2, by decide, rfl⟩
                  · rintro ⟨k, hk, rfl⟩
                    fin_cases k <;> simp at hk ⊢
                have hEq3 : insert d₁.castSucc {a.castSucc, b.castSucc} =
                    ({0, 1, 3} : Finset (Fin 4)).image g4 := by
                  ext w
                  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, g4]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨3, by decide, rfl⟩
                    · exact ⟨0, by decide, rfl⟩
                    · exact ⟨1, by decide, rfl⟩
                  · rintro ⟨k, hk, rfl⟩
                    fin_cases k <;> simp at hk ⊢
                rw [hEq1, hEq2, hEq3]
              rw [hLkEqD3]
              exact ((hRelabel 4 (M.n + 1) D3_4 g4 hg4_inj).2 hDisk4).1
            · simp [hLF₀_eq] at hLen1
          refine ⟨hDiskLast, fun e' => hUnivC7b2 M' (Fin.last M.n) e', ?_⟩
          ext w
          constructor
          · rintro ⟨⟨t', ht', hlast_t', hw_t'⟩, hw_bdry'⟩
            have hw_carr : w ∈ M'.carrier := ⟨t', ht', hw_t'⟩
            rcases hLF₀_eq : L_F₀ with _ | ⟨t₁, _ | _⟩
            · simp [hLF₀_eq] at hLen1
            · have ht₁_mem : t₁ ∈ L_F₀ := by rw [hLF₀_eq]; simp
              obtain ⟨ht₁, hsub1⟩ : t₁ ∈ M.tets ∧ F₀ ⊆ zhTetFinset t₁ := by
                simpa [L_F₀, F₀] using ht₁_mem
              obtain ⟨d₁, hd₁nF₀, ht₁eq⟩ := hOppVert t₁ ht₁ hsub1
              have hπ_t₁ : π₃ w ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := by
                rcases hMemChild3.mp ht' with ⟨t, ht, hsub_t, u₀, hu₀, rfl⟩ | ⟨t, _, _, rfl⟩
                · have ht_mem_L : t ∈ L_F₀ := by
                    simp [L_F₀, ht, hsub_t]
                  rw [hLF₀_eq, List.mem_singleton] at ht_mem_L
                  subst t
                  rw [← hπ₃_eq]
                  rw [hTetMap] at hw_t'
                  exact hPushRep_3 (zhTetFinset t₁) u₀ w hsub1 hu₀ hw_t'
                · rw [hTetMap] at hlast_t'
                  rcases Finset.mem_image.mp hlast_t' with ⟨x, _, hx⟩
                  exact False.elim (Fin.castSucc_ne_last x hx)
              have hπ_bdry : π₃ w ∈ M.bdryCarrier := (hBdryCarr_3 w hw_carr).mpr hw_bdry'
              rcases hπ_bdry with ⟨f_b, hf_b, hπ_fb⟩
              have hd₁_zero : (π₃ w) d₁ = 0 := by
                by_contra hd₁_nz
                have hd₁_fb : d₁ ∈ f_b := by
                  by_contra hd₁_not
                  exact hd₁_nz (hπ_fb.2.2 d₁ hd₁_not)
                have hAllBdry : ∀ v ∈ zhTetFinset t₁,
                    ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f := by
                  intro v hv
                  rw [ht₁eq] at hv
                  rcases Finset.mem_insert.mp hv with rfl | hvF₀
                  · exact ⟨f_b, hf_b, hd₁_fb⟩
                  · exact ⟨F₀, hf₀, hvF₀⟩
                have hCardLe3 := (hFull M hFC1_M t₁ ht₁ (zhTetFinset t₁)
                  Finset.Subset.rfl ⟨a, hsub1 haF₀⟩ hAllBdry).1
                rw [hC3_M t₁ ht₁] at hCardLe3
                omega
              have hπ_F₀ : π₃ w ∈ zhSimplexCarrier M.n F₀ := by
                refine ⟨hπ_t₁.1, hπ_t₁.2.1, fun i hi => ?_⟩
                by_cases hid₁ : i = d₁
                · subst i; exact hd₁_zero
                · apply hπ_t₁.2.2 i
                  rw [ht₁eq]
                  simp [hid₁, hi]
              obtain ⟨u, hu, hsig⟩ := hLiftIn_3 F₀ (π₃ w) hπ_F₀ Finset.Subset.rfl
              have hsig' : σ₃ (π₃ w) ∈ zhSimplexCarrier (M.n + 1) (F₀.image (fc1iRepVert u)) := hsig
              rw [hLeftInv_σ₃ w hw_carr] at hsig'
              exact ⟨F₀.image (fc1iRepVert u),
                (hBdryIff_3 _).mpr (Or.inr ⟨hf₀, u, hu, rfl⟩),
                Finset.mem_image.mpr ⟨u, hu, by simp [fc1iRepVert]⟩, hsig'⟩
            · simp [hLF₀_eq] at hLen1
          · rintro ⟨F', hF', hlast_F', hwF'⟩
            exact hUnivC7b3_sup M' (Fin.last M.n) F' w hF' hlast_F' hwF'
      · 
        intro v
        let lkM := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        let lkM' := (M'.tets.filter (fun t' => decide (v.castSucc ∈ zhTetFinset t'))).map
          (fun t' => zhTetFinset t' \ {v.castSucc})
        have hBdryVert3 : (∃ F' : Finset (Fin M'.n), M'.isBdryFace F' ∧ v.castSucc ∈ F') ↔
            (∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) := by
          constructor
          · rintro ⟨F', hF', hvF'⟩
            rcases (hBdryIff_3 F').mp hF' with ⟨f, _, hf, rfl⟩ | ⟨hf₀, u, _, rfl⟩
            · rcases Finset.mem_image.mp hvF' with ⟨x, hxf, hxEq⟩
              exact ⟨f, hf, Fin.castSucc_inj.mp hxEq ▸ hxf⟩
            · rcases Finset.mem_image.mp hvF' with ⟨x, hxF₀, hxEq⟩
              dsimp [fc1iRepVert] at hxEq
              split_ifs at hxEq with hxu
              · exact False.elim (Fin.castSucc_ne_last v hxEq.symm)
              · exact ⟨F₀, hf₀, Fin.castSucc_inj.mp hxEq ▸ hxF₀⟩
          · rintro ⟨f, hf, hvf⟩
            by_cases hfF₀ : f = F₀
            · subst f
              by_cases hva : v = a
              · subst v
                refine ⟨F₀.image (fc1iRepVert b),
                  (hBdryIff_3 _).mpr (Or.inr ⟨hf, b, hbF₀, rfl⟩), ?_⟩
                exact Finset.mem_image.mpr ⟨a, haF₀, by simp [fc1iRepVert, hab]⟩
              · refine ⟨F₀.image (fc1iRepVert a),
                  (hBdryIff_3 _).mpr (Or.inr ⟨hf, a, haF₀, rfl⟩), ?_⟩
                exact Finset.mem_image.mpr ⟨v, hvf, by simp [fc1iRepVert, hva]⟩
            · exact ⟨f.image Fin.castSucc,
                (hBdryIff_3 _).mpr (Or.inl ⟨f, hfF₀, hf, rfl⟩),
                Finset.mem_image_of_mem _ hvf⟩

        have hLinkTop3 :
            ((∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
              IsClosedCombSurf2 M'.n lkM' ∧
              IsSimpleGraphConn (surf2Verts M'.n lkM') lkM' ∧
              ((surf2Verts M'.n lkM').card : ℤ) - ((surf2Edges M'.n lkM').card : ℤ) +
                (lkM'.length : ℤ) = 2) ∧
            ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) →
              IsCombDisk2 M'.n lkM') := by
          by_cases hvF₀ : v ∈ F₀
          · have hApplyVertInF₀ : ∀ (x y : Fin M.n),
                x ≠ y → v ≠ x → v ≠ y → F₀ = {v, y, x} →
                (∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
                  F₀ ⊆ zhTetFinset t →
                  List.map (fun t' => zhTetFinset t' \ {v.castSucc})
                    (List.filter (fun t' => decide (v.castSucc ∈ zhTetFinset t')) (emit3 t)) =
                  [(zhTetFinset t \ {v}).image (fc1iRepVert y),
                   (zhTetFinset t \ {v}).image (fc1iRepVert x)]) →
                ((∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
                  IsClosedCombSurf2 M'.n lkM' ∧
                  IsSimpleGraphConn (surf2Verts M'.n lkM') lkM' ∧
                  ((surf2Verts M'.n lkM').card : ℤ) - ((surf2Edges M'.n lkM').card : ℤ) +
                    (lkM'.length : ℤ) = 2) ∧
                ((∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f) →
                  IsCombDisk2 M'.n lkM') := by
              intro x y hxy hvx hvy hF₀_vyx hEmitActive
              have hLkEqEdge : lkM' = lkM.flatMap (fun f =>
                  if x ∈ f ∧ y ∈ f then
                    [f.image (fc1iRepVert y), f.image (fc1iRepVert x)]
                  else [f.image Fin.castSucc]) := by
                dsimp [lkM', lkM]
                rw [hM'_tets, List.filter_flatMap, List.map_flatMap, List.flatMap_map, hFlatMapFilter]
                apply List.flatMap_congr
                intro t ht
                by_cases hsub : F₀ ⊆ zhTetFinset t
                · have hvt : v ∈ zhTetFinset t := hsub hvF₀
                  have hxt : x ∈ zhTetFinset t \ {v} :=
                    Finset.mem_sdiff.mpr ⟨hsub (by rw [hF₀_vyx]; simp),
                      Finset.notMem_singleton.mpr hvx.symm⟩
                  have hyt : y ∈ zhTetFinset t \ {v} :=
                    Finset.mem_sdiff.mpr ⟨hsub (by rw [hF₀_vyx]; simp),
                      Finset.notMem_singleton.mpr hvy.symm⟩
                  rw [hEmitActive t hsub]
                  simp [hvt, hxt, hyt]
                · dsimp [emit3]; rw [if_neg hsub]
                  by_cases hvt : v ∈ zhTetFinset t
                  · have hv_cast : v.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                      rw [hTetMap]; exact Finset.mem_image_of_mem _ hvt
                    have hnot_xy : ¬ (x ∈ zhTetFinset t \ {v} ∧ y ∈ zhTetFinset t \ {v}) := by
                      rintro ⟨hx_sd, hy_sd⟩
                      apply hsub
                      rw [hF₀_vyx]
                      intro w hw
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl | rfl
                      · exact hvt
                      · exact (Finset.mem_sdiff.mp hy_sd).1
                      · exact (Finset.mem_sdiff.mp hx_sd).1
                    simp only [List.filter_cons, List.filter_nil, hv_cast, hvt, decide_true,
                      ↓reduceIte, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, if_neg hnot_xy]
                    simp only [hTetMap, hCastSdiff]
                  · have hv_cast : v.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                      rw [hTetMap, Finset.mem_image]
                      rintro ⟨w, hwt, hwEq⟩
                      exact hvt (Fin.castSucc_inj.mp hwEq ▸ hwt)
                    simp [hvt, hv_cast]
              have hLenLkEdge : (lkM.filter (fun f => decide ({x, y} ⊆ f))).length =
                  (M.tets.filter (fun t => decide (F₀ ⊆ zhTetFinset t))).length := by
                dsimp [lkM]
                rw [List.filter_map, List.length_map, List.filter_filter]
                congr 1
                apply List.filter_congr
                intro t _
                rw [Function.comp_apply, Bool.eq_iff_iff, Bool.and_eq_true,
                  decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
                constructor
                · rintro ⟨hxy_sd, hvt⟩
                  rw [hF₀_vyx]
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact hvt
                  · exact (Finset.mem_sdiff.mp (hxy_sd (by simp))).1
                  · exact (Finset.mem_sdiff.mp (hxy_sd (by simp))).1
                · intro hsub
                  refine ⟨fun w hw => ?_, hsub hvF₀⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact Finset.mem_sdiff.mpr ⟨hsub (by rw [hF₀_vyx]; simp),
                      Finset.notMem_singleton.mpr hvx.symm⟩
                  · exact Finset.mem_sdiff.mpr ⟨hsub (by rw [hF₀_vyx]; simp),
                      Finset.notMem_singleton.mpr hvy.symm⟩
              by_cases hBdryF₀ : M.isBdryFace F₀
              · refine ⟨?_, ?_⟩
                · intro hNoBdry
                  exact False.elim (hNoBdry F₀ hBdryF₀ hvF₀)
                · intro hExBdry
                  obtain ⟨hDiskM, hBdryEdgesM, _⟩ := (hC7_M v).2 hExBdry
                  have hMemBdryEdge : ({x, y} : Finset (Fin M.n)) ∈ surf2BdryEdges M.n lkM := by
                    rw [hBdryEdgesM]
                    have hcard2 : ({x, y} : Finset (Fin M.n)).card = 2 := by
                      rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
                    have hv_not : v ∉ ({x, y} : Finset (Fin M.n)) := by simp [hvx, hvy]
                    have hins_eq : insert v ({x, y} : Finset (Fin M.n)) = F₀ := by
                      rw [hF₀_vyx]
                      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro (rfl | rfl | rfl)
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inr rfl)
                        · exact Or.inr (Or.inl rfl)
                      · rintro (rfl | rfl | rfl)
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inr rfl)
                        · exact Or.inr (Or.inl rfl)
                    rw [hins_eq]
                    exact ⟨hcard2, hv_not, hBdryF₀⟩
                  have hRes := (hBdryEdgeSub M.n lkM x y hxy hMemBdryEdge hDiskM).1
                  change IsCombDisk2 (M.n + 1) lkM'
                  rwa [hLkEqEdge]
              · have hLen2 : (lkM.filter (fun f => decide ({x, y} ⊆ f))).length = 2 := by
                  rw [hLenLkEdge]
                  rcases hC5_M F₀ hCard_F₀ hExTet with h1 | h2
                  · exact False.elim (hBdryF₀ ⟨hCard_F₀, h1⟩)
                  · exact h2
                have hIntRes := hIntEdgeSub M.n lkM x y hxy hLen2
                refine ⟨fun hInt => ?_, fun hExBdry => ?_⟩
                · change IsClosedCombSurf2 (M.n + 1) lkM' ∧
                    IsSimpleGraphConn (surf2Verts (M.n + 1) lkM') lkM' ∧
                    ((surf2Verts (M.n + 1) lkM').card : ℤ) -
                      ((surf2Edges (M.n + 1) lkM').card : ℤ) + (lkM'.length : ℤ) = 2
                  rw [hLkEqEdge]
                  exact hIntRes.1 ((hC7_M v).1 hInt)
                · change IsCombDisk2 (M.n + 1) lkM'
                  rw [hLkEqEdge]
                  exact (hIntRes.2 ((hC7_M v).2 hExBdry).1).1
            have hMemRep : ∀ {t : Fin M.n × Fin M.n × Fin M.n × Fin M.n} (u : Fin M.n),
                v ∈ zhTetFinset t →
                (v.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) ↔ v ≠ u) := by
              intro t u hvt
              rw [hTetMap, Finset.mem_image]
              constructor
              · rintro ⟨x, _, hx⟩ hvu
                exact (hRange_rep u u.castSucc).mp ⟨x, hvu ▸ hx⟩ rfl
              · intro hvu
                exact ⟨v, hvt, by simp [fc1iRepVert, hvu]⟩
            have hvF₀' : v = a ∨ v = b ∨ v = c := by simpa [F₀] using hvF₀
            rcases hvF₀' with hva | hvb | hvc <;> subst v
            · refine hApplyVertInF₀ c b hbc.symm hac hab rfl ?_
              intro t hsub
              have hat : a ∈ zhTetFinset t := hsub haF₀
              dsimp [emit3]; rw [if_pos hsub]
              simp only [List.filter_cons, List.filter_nil, hMemRep a hat, hMemRep b hat,
                hMemRep c hat, decide_eq_true_eq, hab, hac, ne_eq, not_true_eq_false,
                not_false_eq_true, ↓reduceIte]
              simp only [List.map_cons, List.map_nil, hTetMap,
                hRepSdiff _ _ _ hab.symm, hRepSdiff _ _ _ hac.symm]
            · refine hApplyVertInF₀ c a hac.symm hbc hab.symm ?_ ?_
              · ext w; simp only [F₀, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
              · intro t hsub
                have hbt : b ∈ zhTetFinset t := hsub hbF₀
                dsimp [emit3]; rw [if_pos hsub]
                simp only [List.filter_cons, List.filter_nil, hMemRep a hbt, hMemRep b hbt,
                  hMemRep c hbt, decide_eq_true_eq, hab.symm, hbc, ne_eq, not_true_eq_false,
                  not_false_eq_true, ↓reduceIte]
                simp only [List.map_cons, List.map_nil, hTetMap,
                  hRepSdiff _ _ _ hab, hRepSdiff _ _ _ hbc.symm]
            · refine hApplyVertInF₀ b a hab.symm hbc.symm hac.symm ?_ ?_
              · ext w; simp only [F₀, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
              · intro t hsub
                have hct : c ∈ zhTetFinset t := hsub hcF₀
                dsimp [emit3]; rw [if_pos hsub]
                simp only [List.filter_cons, List.filter_nil, hMemRep a hct, hMemRep b hct,
                  hMemRep c hct, decide_eq_true_eq, hac.symm, hbc.symm, ne_eq, not_true_eq_false,
                  not_false_eq_true, ↓reduceIte]
                simp only [List.map_cons, List.map_nil, hTetMap,
                  hRepSdiff _ _ _ hac, hRepSdiff _ _ _ hbc]
          · by_cases hExOpp : ∃ t₀ ∈ M.tets, F₀ ⊆ zhTetFinset t₀ ∧ v ∈ zhTetFinset t₀
            · obtain ⟨t₀, ht₀, hsub₀, hvt₀⟩ := hExOpp
              have htEqIns : ∀ t ∈ M.tets, F₀ ⊆ zhTetFinset t → v ∈ zhTetFinset t →
                  zhTetFinset t = insert v F₀ := by
                intro t ht hsub hvt
                have hins_sub : insert v F₀ ⊆ zhTetFinset t := by
                  intro w hw
                  rcases Finset.mem_insert.mp hw with rfl | hwF₀
                  · exact hvt
                  · exact hsub hwF₀
                have hins_card : (insert v F₀).card = 4 := by
                  rw [Finset.card_insert_of_notMem hvF₀, hCard_F₀]
                exact (Finset.eq_of_subset_of_card_le hins_sub (by rw [hC3_M t ht, hins_card])).symm
              have hSdiffV : insert v F₀ \ {v} = F₀ := by
                ext w
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hwF₀, hne⟩
                  · exact False.elim (hne rfl)
                  · exact hwF₀
                · intro hwF₀
                  exact ⟨Or.inr hwF₀, fun h => hvF₀ (h ▸ hwF₀)⟩
              have hMemLkM : ({a, b, c} : Finset (Fin M.n)) ∈ lkM := by
                dsimp [lkM]
                refine List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hvt₀⟩, ?_⟩
                rw [htEqIns t₀ ht₀ hsub₀ hvt₀, hSdiffV]
              have hLkEqTri : lkM' = lkM.flatMap (fun f =>
                  if f = ({a, b, c} : Finset (Fin M.n)) then
                    [f.image (fc1iRepVert a), f.image (fc1iRepVert b), f.image (fc1iRepVert c)]
                  else [f.image Fin.castSucc]) := by
                dsimp [lkM', lkM]
                rw [hM'_tets, List.filter_flatMap, List.map_flatMap, List.flatMap_map, hFlatMapFilter]
                apply List.flatMap_congr
                intro t ht
                have hva : v ≠ a := fun h => hvF₀ (h ▸ haF₀)
                have hvb : v ≠ b := fun h => hvF₀ (h ▸ hbF₀)
                have hvc : v ≠ c := fun h => hvF₀ (h ▸ hcF₀)
                by_cases hsub : F₀ ⊆ zhTetFinset t
                · dsimp [emit3]; rw [if_pos hsub]
                  by_cases hvt : v ∈ zhTetFinset t
                  · have hvMemU : ∀ u ∈ F₀,
                        v.castSucc ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) := by
                      intro u hu
                      have hvu : v ≠ u := fun h => hvF₀ (h ▸ hu)
                      rw [hTetMap]
                      exact Finset.mem_image.mpr ⟨v, hvt, by simp [fc1iRepVert, hvu]⟩
                    have hsd_eq : zhTetFinset t \ {v} = ({a, b, c} : Finset (Fin M.n)) := by
                      rw [htEqIns t ht hsub hvt, hSdiffV]
                    simp only [List.filter_cons, List.filter_nil, hvMemU a haF₀, hvMemU b hbF₀,
                      hvMemU c hcF₀, decide_true, ↓reduceIte]
                    simp only [List.map_cons, List.map_nil, hTetMap,
                      hRepSdiff _ _ _ hva.symm, hRepSdiff _ _ _ hvb.symm,
                      hRepSdiff _ _ _ hvc.symm, hsd_eq, hvt, decide_true, ↓reduceIte,
                      List.flatMap_cons, List.flatMap_nil, List.append_nil]
                  · have hvNotU : ∀ u ∈ F₀,
                        v.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) := by
                      intro u _ hv_in
                      rw [hTetMap] at hv_in
                      rcases Finset.mem_image.mp hv_in with ⟨x, hxt, hxEq⟩
                      dsimp [fc1iRepVert] at hxEq
                      split_ifs at hxEq with hxu
                      · exact Fin.castSucc_ne_last v hxEq.symm
                      · exact hvt (Fin.castSucc_inj.mp hxEq ▸ hxt)
                    simp [hvt, hvNotU a haF₀, hvNotU b hbF₀, hvNotU c hcF₀]
                · dsimp [emit3]; rw [if_neg hsub]
                  by_cases hvt : v ∈ zhTetFinset t
                  · have hv_cast : v.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                      rw [hTetMap]; exact Finset.mem_image_of_mem _ hvt
                    have hsd_ne : zhTetFinset t \ {v} ≠ ({a, b, c} : Finset (Fin M.n)) := by
                      intro hEq
                      apply hsub
                      change ({a, b, c} : Finset (Fin M.n)) ⊆ zhTetFinset t
                      rw [← hEq]
                      exact Finset.sdiff_subset
                    simp [hvt, hv_cast, hsd_ne, hTetMap, hCastSdiff]
                  · have hv_cast : v.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                      rw [hTetMap, Finset.mem_image]
                      rintro ⟨w, hwt, hwEq⟩
                      exact hvt (Fin.castSucc_inj.mp hwEq ▸ hwt)
                    simp [hvt, hv_cast]
              have hTriRes := hTriSub M.n lkM a b c hab hac hbc hMemLkM
              refine ⟨fun hInt => ?_, fun hExBdry => ?_⟩
              · change IsClosedCombSurf2 (M.n + 1) lkM' ∧
                  IsSimpleGraphConn (surf2Verts (M.n + 1) lkM') lkM' ∧
                  ((surf2Verts (M.n + 1) lkM').card : ℤ) -
                    ((surf2Edges (M.n + 1) lkM').card : ℤ) + (lkM'.length : ℤ) = 2
                rw [hLkEqTri]
                exact hTriRes.1 ((hC7_M v).1 hInt)
              · change IsCombDisk2 (M.n + 1) lkM'
                rw [hLkEqTri]
                exact (hTriRes.2 ((hC7_M v).2 hExBdry).1).1
            · have hLkUntouched : lkM' = lkM.map (fun f => f.image Fin.castSucc) := by
                dsimp [lkM', lkM]
                rw [hM'_tets, List.filter_flatMap, List.map_flatMap, List.map_map]
                have hCongr : M.tets.flatMap (fun x =>
                      List.map (fun t' => zhTetFinset t' \ {v.castSucc})
                        (List.filter (fun t' => decide (v.castSucc ∈ zhTetFinset t')) (emit3 x))) =
                    M.tets.flatMap (fun x =>
                      if decide (v ∈ zhTetFinset x) then
                        [(zhTetFinset x \ {v}).image Fin.castSucc]
                      else []) := by
                  apply List.flatMap_congr
                  intro t ht
                  by_cases hsub : F₀ ⊆ zhTetFinset t
                  · have hvt : v ∉ zhTetFinset t := fun h => hExOpp ⟨t, ht, hsub, h⟩
                    have hvNotU : ∀ u ∈ F₀,
                        v.castSucc ∉ zhTetFinset (fc1iMapTet4 (fc1iRepVert u) t) := by
                      intro u _ hv_in
                      rw [hTetMap] at hv_in
                      rcases Finset.mem_image.mp hv_in with ⟨x, hxt, hxEq⟩
                      dsimp [fc1iRepVert] at hxEq
                      split_ifs at hxEq with hxu
                      · exact Fin.castSucc_ne_last v hxEq.symm
                      · exact hvt (Fin.castSucc_inj.mp hxEq ▸ hxt)
                    dsimp [emit3]; rw [if_pos hsub]
                    simp [hvt, hvNotU a haF₀, hvNotU b hbF₀, hvNotU c hcF₀]
                  · dsimp [emit3]; rw [if_neg hsub]
                    by_cases hvt : v ∈ zhTetFinset t
                    · have hv_cast : v.castSucc ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                        rw [hTetMap]; exact Finset.mem_image_of_mem _ hvt
                      simp [hvt, hv_cast, hTetMap, hCastSdiff]
                    · have hv_cast : v.castSucc ∉ zhTetFinset (fc1iMapTet4 Fin.castSucc t) := by
                        rw [hTetMap, Finset.mem_image]
                        rintro ⟨w, hwt, hwEq⟩
                        exact hvt (Fin.castSucc_inj.mp hwEq ▸ hwt)
                      simp [hvt, hv_cast]
                rw [hCongr, ← hFlatMapFilter]
                induction (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))) with
                | nil => rfl
                | cons x xs ih => simp [ih, Function.comp_apply]
              have hRel := hRelabel M.n M'.n lkM Fin.castSucc (Fin.castSucc_injective M.n)
              rw [hLkUntouched]
              exact ⟨fun hInt => hRel.1 ((hC7_M v).1 hInt),
                fun hBdry => (hRel.2 ((hC7_M v).2 hBdry).1).1⟩

        refine ⟨?_, ?_⟩
        · intro hNoBdry'
          have hNoBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f := by
            intro f hf hvf
            obtain ⟨F', hF', hvF'⟩ := hBdryVert3.mpr ⟨f, hf, hvf⟩
            exact hNoBdry' F' hF' hvF'
          exact hLinkTop3.1 hNoBdry
        · intro hExBdry'
          have hExBdry : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f :=
            hBdryVert3.mp hExBdry'
          refine ⟨hLinkTop3.2 hExBdry, fun e' => hUnivC7b2 M' v.castSucc e', ?_⟩
          ext w
          constructor
          · rintro ⟨⟨t', ht', hvt', hw_t'⟩, hw_bdry'⟩
            have hw_carr : w ∈ M'.carrier := ⟨t', ht', hw_t'⟩
            have hπ_star : π₃ w ∈ M.closedStar v := by
              rw [← hπ₃_eq]
              rcases hMemChild3.mp ht' with ⟨t, ht, hsub, u, hu, rfl⟩ | ⟨t, ht, _, rfl⟩
              · rw [hTetMap] at hvt' hw_t'
                rcases Finset.mem_image.mp hvt' with ⟨x, hxt, hxEq⟩
                dsimp [fc1iRepVert] at hxEq
                split_ifs at hxEq with hxu
                · exact False.elim (Fin.castSucc_ne_last v hxEq.symm)
                · exact ⟨t, ht, Fin.castSucc_inj.mp hxEq ▸ hxt,
                    hPushRep_3 (zhTetFinset t) u w hsub hu hw_t'⟩
              · rw [hTetMap] at hvt' hw_t'
                rcases Finset.mem_image.mp hvt' with ⟨x, hxt, hxEq⟩
                exact ⟨t, ht, Fin.castSucc_inj.mp hxEq ▸ hxt,
                  hPushCast_3 (zhTetFinset t) w hw_t'⟩
            have hπ_bdry : π₃ w ∈ M.bdryCarrier := (hBdryCarr_3 w hw_carr).mpr hw_bdry'
            have hπ_inter : π₃ w ∈ M.closedStar v ∩ M.bdryCarrier := ⟨hπ_star, hπ_bdry⟩
            rw [((hC7_M v).2 hExBdry).2.2] at hπ_inter
            rcases hπ_inter with ⟨f, hf, hvf, hπ_f⟩
            by_cases hfF₀ : f = F₀
            · subst f
              obtain ⟨u, hu, hsig⟩ := hLiftIn_3 F₀ (π₃ w) hπ_f Finset.Subset.rfl
              have hsig' : σ₃ (π₃ w) ∈ zhSimplexCarrier (M.n + 1) (F₀.image (fc1iRepVert u)) := hsig
              rw [hLeftInv_σ₃ w hw_carr] at hsig'
              by_cases huv : u = v
              · subst u
                have hPickOther : ∀ (y z : Fin M.n),
                    y ∈ F₀ → z ∈ F₀ → v ≠ y → v ≠ z → y ≠ z → F₀ = {v, y, z} →
                    ∃ F' : Finset (Fin M'.n),
                      M'.isBdryFace F' ∧ v.castSucc ∈ F' ∧ w ∈ zhSimplexCarrier M'.n F' := by
                  intro y z hyF₀ hzF₀ hvy hvz hyz hF₀_vyz
                  have hZeroYZ : w y.castSucc = 0 ∨ w z.castSucc = 0 := by
                    by_cases hwy : w y.castSucc = 0
                    · exact Or.inl hwy
                    · right
                      by_contra hwz
                      have hy_t' : y.castSucc ∈ zhTetFinset t' := by
                        by_contra hyn
                        exact hwy (hw_t'.2.2 y.castSucc hyn)
                      have hz_t' : z.castSucc ∈ zhTetFinset t' := by
                        by_contra hzn
                        exact hwz (hw_t'.2.2 z.castSucc hzn)
                      apply hNoAll3 t' ht'
                      rw [hF₀_vyz]
                      intro p hp
                      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
                      rcases hp with ⟨q, rfl | rfl | rfl, rfl⟩
                      · exact hvt'
                      · exact hy_t'
                      · exact hz_t'
                  rcases hZeroYZ with hwy | hwz
                  · refine ⟨F₀.image (fc1iRepVert y),
                      (hBdryIff_3 _).mpr (Or.inr ⟨hf, y, hyF₀, rfl⟩),
                      Finset.mem_image.mpr ⟨v, hvf, by simp [fc1iRepVert, hvy]⟩,
                      hsig'.1, hsig'.2.1, fun i hi => ?_⟩
                    by_cases hiy : i = y.castSucc
                    · subst i; exact hwy
                    · apply hsig'.2.2 i
                      intro hi_v
                      apply hi
                      rw [hF₀_vyz] at hi_v ⊢
                      rcases Finset.mem_image.mp hi_v with ⟨q, hq, rfl⟩
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with hqv | hqy | hqz <;> subst q
                      · exact Finset.mem_image.mpr ⟨y, by simp, by simp [fc1iRepVert]⟩
                      · exact False.elim (hiy (by simp [fc1iRepVert, hvy.symm]))
                      · exact Finset.mem_image.mpr ⟨z, by simp,
                          by simp [fc1iRepVert, hvz.symm, hyz.symm]⟩
                  · refine ⟨F₀.image (fc1iRepVert z),
                      (hBdryIff_3 _).mpr (Or.inr ⟨hf, z, hzF₀, rfl⟩),
                      Finset.mem_image.mpr ⟨v, hvf, by simp [fc1iRepVert, hvz]⟩,
                      hsig'.1, hsig'.2.1, fun i hi => ?_⟩
                    by_cases hiz : i = z.castSucc
                    · subst i; exact hwz
                    · apply hsig'.2.2 i
                      intro hi_v
                      apply hi
                      rw [hF₀_vyz] at hi_v ⊢
                      rcases Finset.mem_image.mp hi_v with ⟨q, hq, rfl⟩
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                      rcases hq with hqv | hqy | hqz <;> subst q
                      · exact Finset.mem_image.mpr ⟨z, by simp, by simp [fc1iRepVert]⟩
                      · exact Finset.mem_image.mpr ⟨y, by simp,
                          by simp [fc1iRepVert, hvy.symm, hyz]⟩
                      · exact False.elim (hiz (by simp [fc1iRepVert, hvz.symm]))
                have hvF₀' : v = a ∨ v = b ∨ v = c := by simpa [F₀] using hvf
                rcases hvF₀' with rfl | rfl | rfl
                · exact hPickOther b c hbF₀ hcF₀ hab hac hbc rfl
                · refine hPickOther a c haF₀ hcF₀ hab.symm hbc hac ?_
                  ext p; simp only [F₀, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr rfl)
                  · rintro (rfl | rfl | rfl)
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr rfl)
                · refine hPickOther a b haF₀ hbF₀ hac.symm hbc.symm hab ?_
                  ext p; simp only [F₀, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)
                    · exact Or.inl rfl
                  · rintro (rfl | rfl | rfl)
                    · exact Or.inr (Or.inr rfl)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
              · exact ⟨F₀.image (fc1iRepVert u),
                  (hBdryIff_3 _).mpr (Or.inr ⟨hf, u, hu, rfl⟩),
                  Finset.mem_image.mpr ⟨v, hvf, by simp [fc1iRepVert, Ne.symm huv]⟩, hsig'⟩
            · have hnotSub : ¬ (F₀ ⊆ f) := by
                intro hsub
                exact hfF₀ (Finset.eq_of_subset_of_card_le hsub (by rw [hf.1, hCard_F₀])).symm
              have hsig_f : σ₃ (π₃ w) ∈ zhSimplexCarrier (M.n + 1) (f.image Fin.castSucc) :=
                hLiftOut_3 f (π₃ w) hπ_f hnotSub
              rw [hLeftInv_σ₃ w hw_carr] at hsig_f
              exact ⟨f.image Fin.castSucc,
                (hBdryIff_3 _).mpr (Or.inl ⟨f, hfF₀, hf, rfl⟩),
                Finset.mem_image_of_mem _ hvf, hsig_f⟩
          · rintro ⟨F', hF', hvF', hwF'⟩
            exact hUnivC7b3_sup M' v.castSucc F' w hF' hvF' hwF'

    exact ⟨⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩,
      ⟨σ₃, hCont_σ₃, hMaps_π₃, hMaps_σ₃, hLeftInv_σ₃, hRightInv_σ₃⟩, hBdryCarr_3⟩

  exact ⟨hPart1 hRelabel hTriSub, hPart2⟩

