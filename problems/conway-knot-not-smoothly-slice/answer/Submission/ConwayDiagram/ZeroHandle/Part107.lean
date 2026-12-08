import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_co_periph_circle_slices_and_two_bdry_cycles : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        ∃ (cyc_m cyc_p : List (Fin K.n)),
          let trisX := fc1SurfTris K X₀
          let B_m := surf2BdryCarrier K.n trisX ∩ T_K_m
          let B_p := surf2BdryCarrier K.n trisX ∩ T_K_p
          let E_m := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_m.toFinset)
          let E_p := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_p.toFinset)
          IsCompact B_m ∧
          B_m = {w : Fin K.n → ℝ | ∃ e ∈ E_m, w ∈ simplexCarrier K.n e} ∧
          Set.BijOn y₂_K B_m Set.univ ∧
          B_p = {w : Fin K.n → ℝ | ∃ e ∈ E_p, w ∈ simplexCarrier K.n e} ∧
          Set.BijOn y₂_K B_p Set.univ ∧
          3 ≤ cyc_m.length ∧ cyc_m.Nodup ∧
          3 ≤ cyc_p.length ∧ cyc_p.Nodup ∧
          Disjoint cyc_m.toFinset cyc_p.toFinset ∧
          surf2BdryEdges K.n trisX = E_m ∪ E_p ∧
          (∀ v : Fin K.n, v ∈ cyc_m ↔ ∃ e ∈ E_m, v ∈ e) ∧
          (∀ v : Fin K.n, v ∈ cyc_p ↔ ∃ e ∈ E_p, v ∈ e) ∧
          (∀ k : Fin cyc_m.length,
            ({cyc_m[k.val]'k.isLt,
              cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K.n)) ∈ E_m) ∧
          (∀ k : Fin cyc_p.length,
            ({cyc_p[k.val]'k.isLt,
              cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K.n)) ∈ E_p) ∧
          E_m.card = cyc_m.length ∧
          E_p.card = cyc_p.length :=
by
  classical
  intro hWalk
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
    hInter_X1_M1 hLeft_g1 hImg_T'm hImg_T'p
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
  rcases hSlice with ⟨_, _, _, _, _,
    _, _, hInj_ιK, _,
    hCl_Tm, hCl_Tp, _, hDisj_Tm_Tp, _, _, hBdry_K, hImg_TKm, hImg_TKp, _, _, _,
    hCont_ψ, hCont_y2, _, _, hSlab_Tm, hSlab_Tp, _,
    _, _, _, hLvlX, _, _, hBdryVertIff, hBdryEdgeIff, hBdrySub,
    hhK_ex, _, hVertLkX⟩
  obtain ⟨_, _, _, hhK_tri⟩ := hhK_ex
  let trisX := fc1SurfTris K X₀
  let E_bdry := surf2BdryEdges K.n trisX

  
  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin K.n)}, s₁ ⊆ s₂ →
      simplexCarrier K.n s₁ ⊆ simplexCarrier K.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hsub hs₁))⟩

  have hSimp_inter : ∀ (s₁ s₂ : Finset (Fin K.n)) {w : Fin K.n → ℝ},
      w ∈ simplexCarrier K.n s₁ → w ∈ simplexCarrier K.n s₂ →
      w ∈ simplexCarrier K.n (s₁ ∩ s₂) := by
    intro s₁ s₂ w hw₁ hw₂
    refine ⟨hw₁.1, hw₁.2.1, fun i hi => ?_⟩
    by_cases hi₁ : i ∈ s₁
    · exact hw₂.2.2 i (fun hi₂ => hi (Finset.mem_inter.mpr ⟨hi₁, hi₂⟩))
    · exact hw₁.2.2 i hi₁

  have hSimp_nonempty : ∀ {s : Finset (Fin K.n)} {w : Fin K.n → ℝ},
      w ∈ simplexCarrier K.n s → s.Nonempty := by
    intro s w hw
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    subst hEmp
    have h0 : ∀ i : Fin K.n, w i = 0 := fun i => hw.2.2 i (Finset.notMem_empty i)
    have hsum : (∑ i : Fin K.n, w i) = 0 := Finset.sum_eq_zero (fun i _ => h0 i)
    linarith [hw.2.1]

  have hSimp_single : ∀ {s : Finset (Fin K.n)} {v : Fin K.n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ simplexCarrier K.n s := by
    intro s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · have hne : i ≠ v := by rintro rfl; exact hi hv
      exact Pi.single_eq_of_ne hne 1

  have hClosed_simp : ∀ s : Finset (Fin K.n), IsClosed (simplexCarrier K.n s) := by
    intro s
    have hEq_s : simplexCarrier K.n s =
        (⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
        {w : Fin K.n → ℝ | (∑ i : Fin K.n, w i) = 1} ∩
        (⋂ i : Fin K.n, {w : Fin K.n → ℝ | i ∉ s → w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hEq_s]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ s
    · have hEq_i : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
        ext w; simp [hi]
      rw [hEq_i]
      exact isClosed_univ
    · have hEq_i : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = {w : Fin K.n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hEq_i]
      exact isClosed_eq (continuous_apply i) continuous_const

  have hComp_simp : ∀ s : Finset (Fin K.n), IsCompact (simplexCarrier K.n s) := by
    intro s
    have hBox : IsCompact (Set.univ.pi fun _ : Fin K.n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    refine hBox.of_isClosed_subset (hClosed_simp s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin K.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hPre_simp : ∀ s : Finset (Fin K.n), IsPreconnected (simplexCarrier K.n s) := by
    intro s
    have hConv : Convex ℝ (simplexCarrier K.n s) := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1, hy.2.1]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
        ring
    exact hConv.isPreconnected

  have hComp_K : IsCompact K.carrier := by
    have hEq_carr : K.carrier =
        ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact K.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hClosed_bdryX : IsClosed (surf2BdryCarrier K.n trisX) := by
    have hEq_bdry : surf2BdryCarrier K.n trisX =
        ⋃ e ∈ E_bdry, simplexCarrier K.n e := by
      ext w
      simp [surf2BdryCarrier, E_bdry]
    rw [hEq_bdry]
    exact isClosed_biUnion_finset (fun e _ => hClosed_simp e)

  have hBdry_sub_K : K.bdryCarrier ⊆ K.carrier := by
    intro w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hTm_sub_bdry : T_K_m ⊆ K.bdryCarrier := by
    intro w hw; rw [hBdry_K]; exact Or.inl (Or.inl hw)

  have hTp_sub_bdry : T_K_p ⊆ K.bdryCarrier := by
    intro w hw; rw [hBdry_K]; exact Or.inl (Or.inr hw)

  have hImg_Tm_X1 : ι_K '' T_K_m ⊆ X₁ := by
    rw [hImg_TKm]
    intro z hz
    have hz_u : z ∈ ι₁_ext '' (T'_minus ∪ T'_plus) :=
      Set.image_mono Set.subset_union_left hz
    rw [← hInter_X1_M1] at hz_u
    exact hz_u.1

  have hImg_Tp_X1 : ι_K '' T_K_p ⊆ X₁ := by
    rw [hImg_TKp]
    intro z hz
    have hz_u : z ∈ ι₁_ext '' (T'_minus ∪ T'_plus) :=
      Set.image_mono Set.subset_union_right hz
    rw [← hInter_X1_M1] at hz_u
    exact hz_u.1

  have hLift1 : ∀ q₀ : AddCircle (1 : ℝ),
      ∃ x₀ : ℝ, |x₀| ≤ 1 / 2 ∧ (QuotientAddGroup.mk x₀ : AddCircle (1 : ℝ)) = q₀ := by
    intro q₀
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₀
    let k : ℤ := Int.floor (a + 1 / 2)
    let x₀ : ℝ := a - (k : ℝ)
    have hk_le : (k : ℝ) ≤ a + 1 / 2 := Int.floor_le (a + 1 / 2)
    have hk_lt : a + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (a + 1 / 2)
    refine ⟨x₀, abs_le.mpr ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩, ?_⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    dsimp [x₀]
    simp [zsmul_eq_mul]

  
  have hPeriph : ∀ (T_side : Set (Fin K.n → ℝ)) (σ₀ : ℝ),
      |σ₀| ≤ 1 / 2 →
      IsClosed T_side →
      T_side ⊆ K.bdryCarrier →
      ι_K '' T_side ⊆ X₁ →
      g'₁_slab '' (ι_K '' T_side) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = σ₀} →
      (∀ w ∈ T_side, (QuotientAddGroup.mk σ₀, (ψ_K w, y₂_K w)) = g'₁_slab (ι_K w)) →
      let B_side := surf2BdryCarrier K.n trisX ∩ T_side
      IsCompact B_side ∧
      Set.BijOn y₂_K B_side Set.univ ∧
      B_side.Nonempty ∧
      IsPreconnected B_side := by
    intro T_side σ₀ hσ₀ hCl_T hSub_bdry hImg_X1 hImg_g1 hSlab_T
    dsimp only
    let B_side := surf2BdryCarrier K.n trisX ∩ T_side
    have hSub_carr : T_side ⊆ K.carrier := Set.Subset.trans hSub_bdry hBdry_sub_K
    have hComp_T : IsCompact T_side := hComp_K.of_isClosed_subset hCl_T hSub_carr
    have hComp_B : IsCompact B_side :=
      hComp_T.of_isClosed_subset (hClosed_bdryX.inter hCl_T) Set.inter_subset_right
    let F : ↥T_side → wtTorus2 := fun w => (ψ_K w.1, y₂_K w.1)
    have hCont_F : Continuous F :=
      (hCont_ψ.comp_continuous continuous_subtype_val (fun w => hSub_carr w.2)).prodMk
        (hCont_y2.comp_continuous continuous_subtype_val (fun w => hSub_carr w.2))
    have hInj_F : Function.Injective F := by
      intro w₁ w₂ hEq
      have hPair : g'₁_slab (ι_K w₁.1) = g'₁_slab (ι_K w₂.1) := by
        rw [← hSlab_T w₁.1 w₁.2, ← hSlab_T w₂.1 w₂.2]
        exact congrArg (Prod.mk (QuotientAddGroup.mk σ₀ : AddCircle (1 : ℝ))) hEq
      have hι_eq : ι_K w₁.1 = ι_K w₂.1 := by
        calc ι_K w₁.1 = g'₁_slab_inv (g'₁_slab (ι_K w₁.1)) :=
              (hLeft_g1 _ (hImg_X1 ⟨w₁.1, w₁.2, rfl⟩)).symm
          _ = g'₁_slab_inv (g'₁_slab (ι_K w₂.1)) := by rw [hPair]
          _ = ι_K w₂.1 := hLeft_g1 _ (hImg_X1 ⟨w₂.1, w₂.2, rfl⟩)
      exact Subtype.ext (hInj_ιK (hSub_carr w₁.2) (hSub_carr w₂.2) hι_eq)
    have hSurj_F : Function.Surjective F := by
      rintro ⟨q₁, q₂⟩
      obtain ⟨x₁, hx₁_bd, hx₁_mk⟩ := hLift1 q₁
      obtain ⟨x₂, hx₂_bd, hx₂_mk⟩ := hLift1 q₂
      let x : R3 := BraidClosure.mkR3 σ₀ x₁ x₂
      have hx_cube : x ∈ closedCube3 (1 / 2) := by
        intro i
        fin_cases i <;> · simp [x, BraidClosure.mkR3]; linarith
      have hx0 : x 0 = σ₀ := by simp [x, BraidClosure.mkR3]
      have hx1 : x 1 = x₁ := by simp [x, BraidClosure.mkR3]
      have hx2 : x 2 = x₂ := by simp [x, BraidClosure.mkR3]
      have hProj_x : torus3Proj x = (QuotientAddGroup.mk σ₀, (q₁, q₂)) := by
        unfold torus3Proj
        rw [hx0, hx1, hx2, hx₁_mk, hx₂_mk]
      have hMem_proj : (QuotientAddGroup.mk σ₀, (q₁, q₂)) ∈
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = σ₀} :=
        ⟨x, ⟨hx_cube, hx0⟩, hProj_x⟩
      rw [← hImg_g1] at hMem_proj
      rcases hMem_proj with ⟨_, ⟨y, hy, rfl⟩, hy_g1⟩
      rw [← hSlab_T y hy] at hy_g1
      exact ⟨⟨y, hy⟩, (Prod.mk.inj hy_g1).2⟩
    have : CompactSpace ↥T_side := isCompact_iff_compactSpace.mp hComp_T
    let e_side : ↥T_side ≃ wtTorus2 := Equiv.ofBijective F ⟨hInj_F, hSurj_F⟩
    have hCont_e : Continuous ⇑e_side := hCont_F
    have hCont_esymm : Continuous ⇑e_side.symm :=
      hCont_e.continuous_symm_of_equiv_compact_to_t2
    have hB_iff : ∀ w : Fin K.n → ℝ,
        w ∈ B_side ↔ w ∈ T_side ∧ ψ_K w = QuotientAddGroup.mk c₁ := by
      intro w
      constructor
      · rintro ⟨⟨e, he_bdry, hw_e⟩, hw_T⟩
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.2 with ⟨f, hf, hef⟩
        have hw_surf : w ∈ surf2Carrier K.n trisX := ⟨f, hf, hSimp_mono hef hw_e⟩
        exact ⟨hw_T, (hLvlX w (hSub_carr hw_T)).mpr hw_surf⟩
      · rintro ⟨hw_T, hψw⟩
        refine ⟨?_, hw_T⟩
        obtain ⟨f, hf_tris, hw_f⟩ := (hLvlX w (hSub_carr hw_T)).mp hψw
        have hf_pow : f ∈ (X₀.powersetCard 3).toList := (List.mem_filter.mp hf_tris).1
        obtain ⟨hf_sub, hf_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)
        have hnBdry_f : ¬ K.isBdryFace f := (hhK_tri f hf_tris).1
        obtain ⟨f_b, hBdry_fb, hw_fb⟩ := hSub_bdry hw_T
        have hw_fb' : w ∈ simplexCarrier K.n f_b := hw_fb
        let s : Finset (Fin K.n) := f ∩ f_b
        have hw_s : w ∈ simplexCarrier K.n s := hSimp_inter f f_b hw_f hw_fb'
        have hs_lo : 1 ≤ s.card := Finset.one_le_card.mpr (hSimp_nonempty hw_s)
        have hs_hi : s.card ≤ 3 :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hf_card)
        have hs_ne3 : s.card ≠ 3 := by
          intro hs3
          have hsf : s = f :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hsfb : s = f_b :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hBdry_fb.1, hs3])
          exact hnBdry_f (hsf ▸ hsfb.symm ▸ hBdry_fb)
        have hs12 : s.card = 1 ∨ s.card = 2 := by omega
        rcases hs12 with hs1 | hs2
        · obtain ⟨v, hs_eq⟩ := Finset.card_eq_one.mp hs1
          have hv_s : v ∈ s := by rw [hs_eq]; exact Finset.mem_singleton_self v
          have hv_f : v ∈ f := (Finset.mem_inter.mp hv_s).1
          have hv_fb : v ∈ f_b := (Finset.mem_inter.mp hv_s).2
          obtain ⟨e, he_bdry, hv_e⟩ :=
            (hBdryVertIff v (hf_sub hv_f)).mp ⟨f_b, hBdry_fb, hv_fb⟩
          have hs_sub_e : s ⊆ e := by
            rw [hs_eq]
            exact Finset.singleton_subset_iff.mpr hv_e
          exact ⟨e, he_bdry, hSimp_mono hs_sub_e hw_s⟩
        · have hs_sub_X0 : s ⊆ X₀ := Finset.Subset.trans Finset.inter_subset_left hf_sub
          have hs_bdry : s ∈ E_bdry :=
            (hBdryEdgeIff s hs2 hs_sub_X0).mp ⟨f_b, hBdry_fb, Finset.inter_subset_right⟩
          exact ⟨s, hs_bdry, hw_s⟩
    let γ_side : AddCircle (1 : ℝ) → (Fin K.n → ℝ) :=
      fun q₂ => (e_side.symm (QuotientAddGroup.mk c₁, q₂)).1
    have hCont_γ : Continuous γ_side :=
      continuous_subtype_val.comp (hCont_esymm.comp (continuous_const.prodMk continuous_id))
    have hγ_spec : ∀ q₂ : AddCircle (1 : ℝ),
        γ_side q₂ ∈ B_side ∧ y₂_K (γ_side q₂) = q₂ := by
      intro q₂
      have hApp : e_side (e_side.symm (QuotientAddGroup.mk c₁, q₂)) =
          (QuotientAddGroup.mk c₁, q₂) :=
        e_side.apply_symm_apply _
      have hF_app : (ψ_K (γ_side q₂), y₂_K (γ_side q₂)) = (QuotientAddGroup.mk c₁, q₂) := hApp
      exact ⟨(hB_iff (γ_side q₂)).mpr
        ⟨(e_side.symm (QuotientAddGroup.mk c₁, q₂)).2, (Prod.mk.inj hF_app).1⟩,
        (Prod.mk.inj hF_app).2⟩
    have hγ_left : ∀ w ∈ B_side, γ_side (y₂_K w) = w := by
      intro w hw
      obtain ⟨hw_T, hψw⟩ := (hB_iff w).mp hw
      have hF_w : e_side ⟨w, hw_T⟩ = (QuotientAddGroup.mk c₁, y₂_K w) := by
        change (ψ_K w, y₂_K w) = (QuotientAddGroup.mk c₁, y₂_K w)
        rw [hψw]
      have hSymm : e_side.symm (QuotientAddGroup.mk c₁, y₂_K w) = ⟨w, hw_T⟩ := by
        rw [← hF_w, e_side.symm_apply_apply]
      exact congrArg Subtype.val hSymm
    have hBij_B : Set.BijOn y₂_K B_side Set.univ := by
      refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        calc w₁ = γ_side (y₂_K w₁) := (hγ_left w₁ hw₁).symm
          _ = γ_side (y₂_K w₂) := by rw [hEq]
          _ = w₂ := hγ_left w₂ hw₂
      · intro q₂ _
        exact ⟨γ_side q₂, (hγ_spec q₂).1, (hγ_spec q₂).2⟩
    have hB_img : B_side = γ_side '' Set.univ := by
      ext w
      constructor
      · intro hw
        exact ⟨y₂_K w, Set.mem_univ _, hγ_left w hw⟩
      · rintro ⟨q₂, _, rfl⟩
        exact (hγ_spec q₂).1
    have hPre_B : IsPreconnected B_side := by
      rw [hB_img]
      exact isPreconnected_univ.image γ_side hCont_γ.continuousOn
    exact ⟨hComp_B, hBij_B, ⟨γ_side 0, (hγ_spec 0).1⟩, hPre_B⟩

  obtain ⟨hComp_Bm, hBij_Bm, hNe_Bm, hPre_Bm⟩ :=
    hPeriph T_K_m (-(1 / 8 : ℝ)) (by norm_num) hCl_Tm hTm_sub_bdry hImg_Tm_X1
      (by rw [hImg_TKm]; exact hImg_T'm) hSlab_Tm
  obtain ⟨_, hBij_Bp, hNe_Bp, hPre_Bp⟩ :=
    hPeriph T_K_p (1 / 8 : ℝ) (by norm_num) hCl_Tp hTp_sub_bdry hImg_Tp_X1
      (by rw [hImg_TKp]; exact hImg_T'p) hSlab_Tp

  
  let B_m := surf2BdryCarrier K.n trisX ∩ T_K_m
  let B_p := surf2BdryCarrier K.n trisX ∩ T_K_p
  let E'_m : Finset (Finset (Fin K.n)) :=
    E_bdry.filter (fun e => simplexCarrier K.n e ⊆ T_K_m)
  let E'_p : Finset (Finset (Fin K.n)) :=
    E_bdry.filter (fun e => simplexCarrier K.n e ⊆ T_K_p)
  let V_m : Finset (Fin K.n) := Finset.univ.filter (fun v => ∃ e ∈ E'_m, v ∈ e)
  let V_p : Finset (Fin K.n) := Finset.univ.filter (fun v => ∃ e ∈ E'_p, v ∈ e)

  have hDichot : ∀ e ∈ E_bdry,
      simplexCarrier K.n e ⊆ T_K_m ∨ simplexCarrier K.n e ⊆ T_K_p := by
    intro e he
    have hSub_e : simplexCarrier K.n e ⊆ T_K_m ∪ T_K_p :=
      fun w hw => hBdrySub w ⟨e, he, hw⟩
    exact (isPreconnected_iff_subset_of_disjoint_closed.mp (hPre_simp e))
      T_K_m T_K_p hCl_Tm hCl_Tp hSub_e
      (by rw [Set.disjoint_iff_inter_eq_empty.mp hDisj_Tm_Tp, Set.inter_empty])

  have hUnion_E : E_bdry = E'_m ∪ E'_p := by
    ext e
    simp only [E'_m, E'_p, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases hDichot e he with hm | hp
      · exact Or.inl ⟨he, hm⟩
      · exact Or.inr ⟨he, hp⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he

  have hv_Tm : ∀ v ∈ V_m, Pi.single v (1 : ℝ) ∈ T_K_m := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨e, he_m, hv_e⟩
    exact (Finset.mem_filter.mp he_m).2 (hSimp_single hv_e)

  have hv_Tp : ∀ v ∈ V_p, Pi.single v (1 : ℝ) ∈ T_K_p := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨e, he_p, hv_e⟩
    exact (Finset.mem_filter.mp he_p).2 (hSimp_single hv_e)

  have hDisj_V : Disjoint V_m V_p :=
    Finset.disjoint_left.mpr (fun v hvm hvp =>
      Set.disjoint_left.mp hDisj_Tm_Tp (hv_Tm v hvm) (hv_Tp v hvp))

  have hBm_E' : B_m = {w : Fin K.n → ℝ | ∃ e ∈ E'_m, w ∈ simplexCarrier K.n e} := by
    ext w
    constructor
    · rintro ⟨⟨e, he_bdry, hw_e⟩, hw_Tm⟩
      rcases hDichot e he_bdry with hm | hp
      · exact ⟨e, Finset.mem_filter.mpr ⟨he_bdry, hm⟩, hw_e⟩
      · exfalso
        exact Set.disjoint_left.mp hDisj_Tm_Tp hw_Tm (hp hw_e)
    · rintro ⟨e, he_m, hw_e⟩
      obtain ⟨he_bdry, he_sub⟩ := Finset.mem_filter.mp he_m
      exact ⟨⟨e, he_bdry, hw_e⟩, he_sub hw_e⟩

  have hBp_E' : B_p = {w : Fin K.n → ℝ | ∃ e ∈ E'_p, w ∈ simplexCarrier K.n e} := by
    ext w
    constructor
    · rintro ⟨⟨e, he_bdry, hw_e⟩, hw_Tp⟩
      rcases hDichot e he_bdry with hm | hp
      · exfalso
        exact Set.disjoint_left.mp hDisj_Tm_Tp (hm hw_e) hw_Tp
      · exact ⟨e, Finset.mem_filter.mpr ⟨he_bdry, hp⟩, hw_e⟩
    · rintro ⟨e, he_p, hw_e⟩
      obtain ⟨he_bdry, he_sub⟩ := Finset.mem_filter.mp he_p
      exact ⟨⟨e, he_bdry, hw_e⟩, he_sub hw_e⟩

  have hNe_E'm : E'_m.Nonempty := by
    obtain ⟨w, hw⟩ := hNe_Bm
    change w ∈ B_m at hw
    rw [hBm_E'] at hw
    rcases hw with ⟨e, he_m, _⟩
    exact ⟨e, he_m⟩

  have hNe_E'p : E'_p.Nonempty := by
    obtain ⟨w, hw⟩ := hNe_Bp
    change w ∈ B_p at hw
    rw [hBp_E'] at hw
    rcases hw with ⟨e, he_p, _⟩
    exact ⟨e, he_p⟩

  have hTrap_m : ∀ e ∈ E_bdry, ∀ v ∈ e, v ∈ V_m → e ∈ E'_m := by
    intro e he v hv hvm
    rcases hDichot e he with hm | hp
    · exact Finset.mem_filter.mpr ⟨he, hm⟩
    · exfalso
      exact Set.disjoint_left.mp hDisj_Tm_Tp (hv_Tm v hvm) (hp (hSimp_single hv))

  have hTrap_p : ∀ e ∈ E_bdry, ∀ v ∈ e, v ∈ V_p → e ∈ E'_p := by
    intro e he v hv hvp
    rcases hDichot e he with hm | hp
    · exfalso
      exact Set.disjoint_left.mp hDisj_Tm_Tp (hm (hSimp_single hv)) (hv_Tp v hvp)
    · exact Finset.mem_filter.mpr ⟨he, hp⟩

  have hGraphConn : ∀ (E' : Finset (Finset (Fin K.n))) (B : Set (Fin K.n → ℝ)),
      B = {w : Fin K.n → ℝ | ∃ e ∈ E', w ∈ simplexCarrier K.n e} →
      IsPreconnected B →
      let V' : Finset (Fin K.n) := Finset.univ.filter (fun v => ∃ e ∈ E', v ∈ e)
      ∀ u₀ ∈ V', ∀ v₀ ∈ V',
        Relation.ReflTransGen (fun a b => ∃ e ∈ E', a ∈ e ∧ b ∈ e) u₀ v₀ := by
    intro E' B hB_eq hPre V' u₀ hu₀ v₀ hv₀
    let R := fun a b : Fin K.n => ∃ e ∈ E', a ∈ e ∧ b ∈ e
    change Relation.ReflTransGen R u₀ v₀
    by_contra hNot
    let R_reach : Finset (Fin K.n) :=
      V'.filter (fun x => Relation.ReflTransGen R u₀ x)
    have hu₀_r : u₀ ∈ R_reach := Finset.mem_filter.mpr ⟨hu₀, Relation.ReflTransGen.refl⟩
    have hv₀_nr : v₀ ∉ R_reach := fun h => hNot (Finset.mem_filter.mp h).2
    have hEdgeTrap : ∀ e ∈ E', ∀ a ∈ e, a ∈ R_reach → e ⊆ R_reach := by
      intro e he a ha ha_r b hb
      have hb_V : b ∈ V' := Finset.mem_filter.mpr ⟨Finset.mem_univ b, e, he, hb⟩
      exact Finset.mem_filter.mpr
        ⟨hb_V, Relation.ReflTransGen.tail (Finset.mem_filter.mp ha_r).2 ⟨e, he, ha, hb⟩⟩
    let E₁ : Finset (Finset (Fin K.n)) := E'.filter (fun e => e ⊆ R_reach)
    let E₂ : Finset (Finset (Fin K.n)) := E'.filter (fun e => ¬ (e ⊆ R_reach))
    let C₁ : Set (Fin K.n → ℝ) := ⋃ e ∈ E₁, simplexCarrier K.n e
    let C₂ : Set (Fin K.n → ℝ) := ⋃ e ∈ E₂, simplexCarrier K.n e
    have hCl₁ : IsClosed C₁ := isClosed_biUnion_finset (fun e _ => hClosed_simp e)
    have hCl₂ : IsClosed C₂ := isClosed_biUnion_finset (fun e _ => hClosed_simp e)
    have hCov : B ⊆ C₁ ∪ C₂ := by
      intro w hw
      rw [hB_eq] at hw
      rcases hw with ⟨e, he, hw_e⟩
      by_cases hsub : e ⊆ R_reach
      · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨he, hsub⟩) hw_e)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨he, hsub⟩) hw_e)
    have hNe₁ : (B ∩ C₁).Nonempty := by
      rcases (Finset.mem_filter.mp hu₀).2 with ⟨e_u, he_u, hu_e⟩
      have he_u1 : e_u ∈ E₁ := Finset.mem_filter.mpr ⟨he_u, hEdgeTrap e_u he_u u₀ hu_e hu₀_r⟩
      refine ⟨Pi.single u₀ (1 : ℝ), ?_, Set.mem_biUnion he_u1 (hSimp_single hu_e)⟩
      rw [hB_eq]
      exact ⟨e_u, he_u, hSimp_single hu_e⟩
    have hNe₂ : (B ∩ C₂).Nonempty := by
      rcases (Finset.mem_filter.mp hv₀).2 with ⟨e_v, he_v, hv_e⟩
      have he_v2 : e_v ∈ E₂ :=
        Finset.mem_filter.mpr ⟨he_v, fun hsub => hv₀_nr (hsub hv_e)⟩
      refine ⟨Pi.single v₀ (1 : ℝ), ?_, Set.mem_biUnion he_v2 (hSimp_single hv_e)⟩
      rw [hB_eq]
      exact ⟨e_v, he_v, hSimp_single hv_e⟩
    obtain ⟨w, _, hw₁, hw₂⟩ :=
      (isPreconnected_closed_iff.mp hPre) C₁ C₂ hCl₁ hCl₂ hCov hNe₁ hNe₂
    rcases Set.mem_iUnion₂.mp hw₁ with ⟨e₁, he₁, hw_e₁⟩
    rcases Set.mem_iUnion₂.mp hw₂ with ⟨e₂, he₂, hw_e₂⟩
    obtain ⟨z, hz⟩ := hSimp_nonempty (hSimp_inter e₁ e₂ hw_e₁ hw_e₂)
    have hz_r : z ∈ R_reach := (Finset.mem_filter.mp he₁).2 (Finset.mem_inter.mp hz).1
    exact (Finset.mem_filter.mp he₂).2
      (hEdgeTrap e₂ (Finset.mem_filter.mp he₂).1 z (Finset.mem_inter.mp hz).2 hz_r)

  
  have hBdryCard2 : ∀ e ∈ E_bdry, e.card = 2 :=
    fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1

  have hBdryDeg2 : ∀ v : Fin K.n, (∃ e ∈ E_bdry, v ∈ e) →
      (E_bdry.filter (fun e => v ∈ e)).card = 2 := by
    intro v hex
    have hv_X₀ : v ∈ X₀ := by
      rcases hex with ⟨e, he_bdry, hv_e⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.2 with ⟨f, hf, hef⟩
      have hf_pow : f ∈ (X₀.powersetCard 3).toList := (List.mem_filter.mp hf).1
      exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).1 (hef hv_e)
    let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    let A_v := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    have hCard_Av : A_v.card = 2 := ((hVertLkX v hv_X₀).2.1 hex).1
    have hLk_ne : ∀ u ∈ lkVerts, u ≠ v := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs_lk, hu_s⟩
      rcases List.mem_map.mp hs_lk with ⟨f, _, rfl⟩
      exact fun hEq => (Finset.mem_sdiff.mp hu_s).2 (Finset.mem_singleton.mpr hEq)
    have hMult : ∀ u : Fin K.n, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (trisX.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).length := by
      intro u hu_ne
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr (fun f _ => ?_))
      simp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hu_ne⟩, h.1⟩⟩
    have hBij_deg : A_v.card = (E_bdry.filter (fun e => v ∈ e)).card := by
      refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin K.n))) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu_lk, hu_len1⟩ := Finset.mem_filter.mp hu
        have hu_ne : u ≠ v := hLk_ne u hu_lk
        rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s, hs_lk, hu_s⟩
        rcases List.mem_map.mp hs_lk with ⟨f, hf_filt, rfl⟩
        obtain ⟨hf_tris, hv_f_dec⟩ := List.mem_filter.mp hf_filt
        have hv_f : v ∈ f := of_decide_eq_true hv_f_dec
        have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_s).1
        have hvu_sub : ({v, u} : Finset (Fin K.n)) ⊆ f :=
          Finset.insert_subset hv_f (Finset.singleton_subset_iff.mpr hu_f)
        have hvu_edges : ({v, u} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu_ne.symm, f, hf_tris, hvu_sub⟩
        have hvu_len1 : (trisX.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).length = 1 := by
          rw [← hMult u hu_ne]
          exact hu_len1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hvu_edges, hvu_len1⟩, Finset.mem_insert_self v {u}⟩
      · intro u₁ hu₁ u₂ _ hEq
        have hu₁_ne : u₁ ≠ v := hLk_ne u₁ (Finset.mem_filter.mp hu₁).1
        have hm : u₁ ∈ ({v, u₂} : Finset (Fin K.n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hm with rfl | hm₂
        · exact absurd rfl hu₁_ne
        · exact Finset.mem_singleton.mp hm₂
      · intro e he
        obtain ⟨he_bdry, hv_e⟩ := Finset.mem_filter.mp he
        obtain ⟨he_edges, he_len1⟩ := Finset.mem_filter.mp he_bdry
        obtain ⟨_, he_card2, f, hf_tris, he_sub_f⟩ := Finset.mem_filter.mp he_edges
        have herase_card : (e.erase v).card = 1 := by
          rw [Finset.card_erase_of_mem hv_e, he_card2]
        obtain ⟨u, herase⟩ := Finset.card_eq_one.mp herase_card
        have hu_er : u ∈ e.erase v := by
          rw [herase]; exact Finset.mem_singleton_self u
        obtain ⟨hu_ne, hu_e⟩ := Finset.mem_erase.mp hu_er
        have he_pair : ({v, u} : Finset (Fin K.n)) = e := by
          rw [← herase, Finset.insert_erase hv_e]
        have hs_lk : f \ {v} ∈ lkEdges :=
          List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_tris, decide_eq_true (he_sub_f hv_e)⟩)
        have hu_s : u ∈ f \ {v} :=
          Finset.mem_sdiff.mpr ⟨he_sub_f hu_e, Finset.notMem_singleton.mpr hu_ne⟩
        have hu_lk : u ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, f \ {v}, hs_lk, hu_s⟩
        have hu_len1 : (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
          rw [hMult u hu_ne, he_pair]
          exact he_len1
        exact ⟨u, Finset.mem_filter.mpr ⟨hu_lk, hu_len1⟩, he_pair⟩
    rw [← hBij_deg, hCard_Av]

  have hDeg_m : ∀ v ∈ V_m, (E'_m.filter (fun e => v ∈ e)).card = 2 := by
    intro v hvm
    rcases (Finset.mem_filter.mp hvm).2 with ⟨e₀, he₀_m, hv_e₀⟩
    have hex : ∃ e ∈ E_bdry, v ∈ e := ⟨e₀, (Finset.mem_filter.mp he₀_m).1, hv_e₀⟩
    have hFilt : E'_m.filter (fun e => v ∈ e) = E_bdry.filter (fun e => v ∈ e) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩,
        fun h => ⟨hTrap_m e h.1 v h.2 hvm, h.2⟩⟩
    rw [hFilt]
    exact hBdryDeg2 v hex

  have hDeg_p : ∀ v ∈ V_p, (E'_p.filter (fun e => v ∈ e)).card = 2 := by
    intro v hvp
    rcases (Finset.mem_filter.mp hvp).2 with ⟨e₀, he₀_p, hv_e₀⟩
    have hex : ∃ e ∈ E_bdry, v ∈ e := ⟨e₀, (Finset.mem_filter.mp he₀_p).1, hv_e₀⟩
    have hFilt : E'_p.filter (fun e => v ∈ e) = E_bdry.filter (fun e => v ∈ e) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩,
        fun h => ⟨hTrap_p e h.1 v h.2 hvp, h.2⟩⟩
    rw [hFilt]
    exact hBdryDeg2 v hex

  obtain ⟨cyc_m, hLen_m, hNodup_m, hMem_Vm, hEdge_m⟩ :=
    hWalk K.n E'_m hNe_E'm (fun e he => hBdryCard2 e (Finset.mem_filter.mp he).1)
      (hGraphConn E'_m B_m hBm_E' hPre_Bm) hDeg_m

  obtain ⟨cyc_p, hLen_p, hNodup_p, hMem_Vp, hEdge_p⟩ :=
    hWalk K.n E'_p hNe_E'p (fun e he => hBdryCard2 e (Finset.mem_filter.mp he).1)
      (hGraphConn E'_p B_p hBp_E' hPre_Bp) hDeg_p

  have hToFin_m : cyc_m.toFinset = V_m := by
    ext v; rw [List.mem_toFinset, hMem_Vm v]

  have hToFin_p : cyc_p.toFinset = V_p := by
    ext v; rw [List.mem_toFinset, hMem_Vp v]

  have hEm_eq : ∀ [DecidablePred (fun e : Finset (Fin K.n) => e ⊆ cyc_m.toFinset)],
      E_bdry.filter (fun e => e ⊆ cyc_m.toFinset) = E'_m := by
    intro _
    ext e
    simp only [Finset.mem_filter, hToFin_m]
    constructor
    · rintro ⟨he_bdry, he_sub⟩
      have he_ne : e.Nonempty := Finset.card_pos.mp (by have := hBdryCard2 e he_bdry; omega)
      obtain ⟨v, hv⟩ := he_ne
      exact hTrap_m e he_bdry v hv (he_sub hv)
    · intro he_m
      refine ⟨(Finset.mem_filter.mp he_m).1, fun v hv => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he_m, hv⟩

  have hEp_eq : ∀ [DecidablePred (fun e : Finset (Fin K.n) => e ⊆ cyc_p.toFinset)],
      E_bdry.filter (fun e => e ⊆ cyc_p.toFinset) = E'_p := by
    intro _
    ext e
    simp only [Finset.mem_filter, hToFin_p]
    constructor
    · rintro ⟨he_bdry, he_sub⟩
      have he_ne : e.Nonempty := Finset.card_pos.mp (by have := hBdryCard2 e he_bdry; omega)
      obtain ⟨v, hv⟩ := he_ne
      exact hTrap_p e he_bdry v hv (he_sub hv)
    · intro he_p
      refine ⟨(Finset.mem_filter.mp he_p).1, fun v hv => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he_p, hv⟩

  have hDoubleCount : ∀ (E' : Finset (Finset (Fin K.n))) (cyc : List (Fin K.n)),
      let V' : Finset (Fin K.n) := Finset.univ.filter (fun v => ∃ e ∈ E', v ∈ e)
      (∀ e ∈ E', e.card = 2) →
      (∀ v ∈ V', (E'.filter (fun e => v ∈ e)).card = 2) →
      cyc.Nodup →
      cyc.toFinset = V' →
      E'.card = cyc.length := by
    intro E' cyc V' hCardE hDegV hNodup hToFin
    have hRow : (∑ e ∈ E', ∑ v ∈ V', (if v ∈ e then (1 : ℕ) else 0)) = E'.card * 2 := by
      have hInner : ∀ e ∈ E', (∑ v ∈ V', (if v ∈ e then (1 : ℕ) else 0)) = 2 := by
        intro e he
        have hFilt_e : V'.filter (fun v => v ∈ e) = e := by
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hv => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he, hv⟩, hv⟩⟩
        rw [Finset.sum_boole, Nat.cast_id, hFilt_e, hCardE e he]
      rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul]
    have hCol : (∑ e ∈ E', ∑ v ∈ V', (if v ∈ e then (1 : ℕ) else 0)) = V'.card * 2 := by
      rw [Finset.sum_comm]
      have hInner : ∀ v ∈ V', (∑ e ∈ E', (if v ∈ e then (1 : ℕ) else 0)) = 2 := by
        intro v hv
        rw [Finset.sum_boole, Nat.cast_id, hDegV v hv]
      rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul]
    have hEV : E'.card = V'.card := by omega
    rw [hEV, ← hToFin, List.toFinset_card_of_nodup hNodup]

  have hCard_m : E'_m.card = cyc_m.length :=
    hDoubleCount E'_m cyc_m (fun e he => hBdryCard2 e (Finset.mem_filter.mp he).1)
      hDeg_m hNodup_m hToFin_m

  have hCard_p : E'_p.card = cyc_p.length :=
    hDoubleCount E'_p cyc_p (fun e he => hBdryCard2 e (Finset.mem_filter.mp he).1)
      hDeg_p hNodup_p hToFin_p

  refine ⟨cyc_m, cyc_p, ?_⟩
  dsimp only
  change IsCompact B_m ∧
    B_m = {w : Fin K.n → ℝ | ∃ e ∈ E_bdry.filter (fun e => e ⊆ cyc_m.toFinset),
      w ∈ simplexCarrier K.n e} ∧
    Set.BijOn y₂_K B_m Set.univ ∧
    B_p = {w : Fin K.n → ℝ | ∃ e ∈ E_bdry.filter (fun e => e ⊆ cyc_p.toFinset),
      w ∈ simplexCarrier K.n e} ∧
    Set.BijOn y₂_K B_p Set.univ ∧
    3 ≤ cyc_m.length ∧ cyc_m.Nodup ∧
    3 ≤ cyc_p.length ∧ cyc_p.Nodup ∧
    Disjoint cyc_m.toFinset cyc_p.toFinset ∧
    E_bdry = E_bdry.filter (fun e => e ⊆ cyc_m.toFinset) ∪
      E_bdry.filter (fun e => e ⊆ cyc_p.toFinset) ∧
    (∀ v : Fin K.n, v ∈ cyc_m ↔ ∃ e ∈ E_bdry.filter (fun e => e ⊆ cyc_m.toFinset), v ∈ e) ∧
    (∀ v : Fin K.n, v ∈ cyc_p ↔ ∃ e ∈ E_bdry.filter (fun e => e ⊆ cyc_p.toFinset), v ∈ e) ∧
    (∀ k : Fin cyc_m.length,
      ({cyc_m[k.val]'k.isLt,
        cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K.n)) ∈ E_bdry.filter (fun e => e ⊆ cyc_m.toFinset)) ∧
    (∀ k : Fin cyc_p.length,
      ({cyc_p[k.val]'k.isLt,
        cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K.n)) ∈ E_bdry.filter (fun e => e ⊆ cyc_p.toFinset)) ∧
    (E_bdry.filter (fun e => e ⊆ cyc_m.toFinset)).card = cyc_m.length ∧
    (E_bdry.filter (fun e => e ⊆ cyc_p.toFinset)).card = cyc_p.length
  rw [hEm_eq, hEp_eq]
  refine ⟨hComp_Bm, hBm_E', hBij_Bm, hBp_E', hBij_Bp,
    hLen_m, hNodup_m, hLen_p, hNodup_p,
    by rw [hToFin_m, hToFin_p]; exact hDisj_V,
    hUnion_E,
    fun v => by rw [hMem_Vm v]; simp,
    fun v => by rw [hMem_Vp v]; simp,
    hEdge_m, hEdge_p, hCard_m, hCard_p⟩


theorem cut2sh_co_tpos_orient_and_bdry_walk_coherence : ∀ (K : ZHCombMan3) (X₀ : Finset (Fin K.n)) (c₁ : ℝ) (h_K : Fin K.n → ℝ),
      let trisX := fc1SurfTris K X₀
      IsFC1CombMan3 K →
      (∀ t ∈ K.tets, ¬ (zhTetFinset t ⊆ X₀)) →
      (∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ X₀ →
        ((∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K.n trisX)) →
      (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
        (∀ v ∈ zhTetFinset t \ X₀, h_K v < c₁) ∨
        (∀ v ∈ zhTetFinset t \ X₀, c₁ < h_K v)) →
      (∀ f ∈ trisX,
        ¬ K.isBdryFace f ∧
        (∃ t_neg ∈ K.tets, f ⊆ zhTetFinset t_neg ∧
          ∀ v ∈ zhTetFinset t_neg \ f, h_K v < c₁) ∧
        (∃ t_pos ∈ K.tets, f ⊆ zhTetFinset t_pos ∧
          ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_K v)) →
      (∀ e ∈ surf2Edges K.n trisX,
        (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ v ∈ X₀, (∃ e ∈ surf2BdryEdges K.n trisX, v ∈ e) →
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2) →
      ∃ oriTris : List (Fin K.n × Fin K.n × Fin K.n),
        trisX.Nodup ∧
        oriTris.map pbtcTriFinset = trisX ∧
        (∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris, τ₁ ≠ τ₂ → ∀ a b : Fin K.n,
          ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) ∧
        (∀ e ∈ surf2Edges K.n trisX, e ∉ surf2BdryEdges K.n trisX →
          ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ a b = true) ∧
        (∀ cyc : List (Fin K.n),
          3 ≤ cyc.length →
          cyc.Nodup →
          (∀ k : Fin cyc.length,
            ({cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
                Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX) →
          ((∀ k : Fin cyc.length,
              ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc[k.val]'k.isLt)
                (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
           (∀ k : Fin cyc.length,
              ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
                (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
                (cyc[k.val]'k.isLt) = true))) :=
by
  intro K X₀ c₁ h_K trisX hFC1 hNoSub hBdryIff hTetSide hTriSides hEdgeMult hVertLk
  
  
  
  have hTetLaws : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      (zhTetFinset t).card = 4 →
      (∀ a b c : Fin K.n, zhTetHasOrientedFace t a b c = true →
        a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
        a ≠ b → a ≠ c → b ≠ c →
        zhTetHasOrientedFace t b a c = !zhTetHasOrientedFace t a b c) ∧
      (∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, a ≠ b →
        (∑ x : Fin K.n,
          if zhTetHasOrientedFace t a b x = true then (1 : ℤ)
          else if zhTetHasOrientedFace t b a x = true then (-1 : ℤ)
          else 0) = 0) ∧
      (∀ f : Finset (Fin K.n), f.card = 3 → f ⊆ zhTetFinset t →
        ∃ τ : Fin K.n × Fin K.n × Fin K.n,
          pbtcTriFinset τ = f ∧
          ∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ c ∈ f, c ≠ a → c ≠ b →
            pbtcTriHasDirEdge τ a b = zhTetHasOrientedFace t a b c) := by
    let t₀ : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
    let face4 : Fin 4 → Fin 4 × Fin 4 × Fin 4 := ![(1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1)]
    have hUniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hDist4 : ∀ i j k : Fin 4,
        zhTetHasOrientedFace t₀ i j k = true → i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    have hSwap4 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        zhTetHasOrientedFace t₀ j i k = !zhTetHasOrientedFace t₀ i j k := by decide
    have hSum4 : ∀ i j : Fin 4, i ≠ j →
        (∑ l : Fin 4,
          if zhTetHasOrientedFace t₀ i j l = true then (1 : ℤ)
          else if zhTetHasOrientedFace t₀ j i l = true then (-1 : ℤ)
          else 0) = 0 := by decide
    have hMem4 : ∀ m l : Fin 4,
        (l = (face4 m).1 ∨ l = (face4 m).2.1 ∨ l = (face4 m).2.2) ↔ l ≠ m := by decide
    have hDir4 : ∀ m i j k : Fin 4,
        i ≠ m → j ≠ m → k ≠ m → i ≠ j → k ≠ i → k ≠ j →
        pbtcTriHasDirEdge (face4 m) i j = zhTetHasOrientedFace t₀ i j k := by decide
    have hEvenMem : ∀ x y z u v w : Fin K.n,
        zhEvenCycle3 x y z u v w = true →
        (u = x ∨ u = y ∨ u = z) ∧ (v = x ∨ v = y ∨ v = z) ∧ (w = x ∨ w = y ∨ w = z) := by
      intro x y z u v w hev
      unfold zhEvenCycle3 at hev
      rcases of_decide_eq_true hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    intro t hcard
    let g : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hImg4 : (Finset.univ : Finset (Fin 4)).image g = zhTetFinset t := by
      rw [hUniv4]
      simp [g, zhTetFinset]
    have hg_injOn : Set.InjOn g ↑(Finset.univ : Finset (Fin 4)) := by
      apply Finset.injOn_of_card_image_eq
      rw [hImg4, hcard]
      decide
    have hg : Function.Injective g := fun x y hxy =>
      hg_injOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
    have hMemTet : ∀ x : Fin K.n, x ∈ zhTetFinset t ↔ ∃ i : Fin 4, g i = x := by
      intro x
      rw [← hImg4, Finset.mem_image]
      simp
    have hPullEven : ∀ x y z i j k : Fin 4,
        zhEvenCycle3 (g x) (g y) (g z) (g i) (g j) (g k) = zhEvenCycle3 x y z i j k := by
      intro x y z i j k
      simp only [zhEvenCycle3, hg.eq_iff]
    have hg0 : g 0 = t.1 := rfl
    have hg1 : g 1 = t.2.1 := rfl
    have hg2 : g 2 = t.2.2.1 := rfl
    have hg3 : g 3 = t.2.2.2 := rfl
    have hPullTet : ∀ i j k : Fin 4,
        zhTetHasOrientedFace t (g i) (g j) (g k) = zhTetHasOrientedFace t₀ i j k := by
      intro i j k
      unfold zhTetHasOrientedFace
      rw [← hg0, ← hg1, ← hg2, ← hg3]
      simp only [hPullEven]
      rfl
    have hA1 : ∀ a b c : Fin K.n, zhTetHasOrientedFace t a b c = true →
        a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      intro a b c hori
      have hmem3 : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
        have hori' := hori
        unfold zhTetHasOrientedFace at hori'
        simp only [Bool.or_eq_true] at hori'
        rcases hori' with ((h1 | h2) | h3) | h4
        · obtain ⟨ha, hb, hc⟩ := hEvenMem _ _ _ _ _ _ h1
          refine ⟨?_, ?_, ?_⟩ <;> [rcases ha with rfl | rfl | rfl; rcases hb with rfl | rfl | rfl; rcases hc with rfl | rfl | rfl] <;> simp [zhTetFinset]
        · obtain ⟨ha, hb, hc⟩ := hEvenMem _ _ _ _ _ _ h2
          refine ⟨?_, ?_, ?_⟩ <;> [rcases ha with rfl | rfl | rfl; rcases hb with rfl | rfl | rfl; rcases hc with rfl | rfl | rfl] <;> simp [zhTetFinset]
        · obtain ⟨ha, hb, hc⟩ := hEvenMem _ _ _ _ _ _ h3
          refine ⟨?_, ?_, ?_⟩ <;> [rcases ha with rfl | rfl | rfl; rcases hb with rfl | rfl | rfl; rcases hc with rfl | rfl | rfl] <;> simp [zhTetFinset]
        · obtain ⟨ha, hb, hc⟩ := hEvenMem _ _ _ _ _ _ h4
          refine ⟨?_, ?_, ?_⟩ <;> [rcases ha with rfl | rfl | rfl; rcases hb with rfl | rfl | rfl; rcases hc with rfl | rfl | rfl] <;> simp [zhTetFinset]
      obtain ⟨ha, hb, hc⟩ := hmem3
      obtain ⟨i, rfl⟩ := (hMemTet a).mp ha
      obtain ⟨j, rfl⟩ := (hMemTet b).mp hb
      obtain ⟨k, rfl⟩ := (hMemTet c).mp hc
      rw [hPullTet] at hori
      obtain ⟨hij, hik, hjk⟩ := hDist4 i j k hori
      exact ⟨ha, hb, hc, hg.ne hij, hg.ne hik, hg.ne hjk⟩
    refine ⟨hA1, ?_, ?_, ?_⟩
    · intro a ha b hb c hc hab hac hbc
      obtain ⟨i, rfl⟩ := (hMemTet a).mp ha
      obtain ⟨j, rfl⟩ := (hMemTet b).mp hb
      obtain ⟨k, rfl⟩ := (hMemTet c).mp hc
      rw [hPullTet, hPullTet]
      exact hSwap4 i j k (fun h => hab (congrArg g h)) (fun h => hac (congrArg g h))
        (fun h => hbc (congrArg g h))
    · intro a ha b hb hab
      let F : Fin K.n → ℤ := fun x =>
        if zhTetHasOrientedFace t a b x = true then 1
        else if zhTetHasOrientedFace t b a x = true then -1
        else 0
      change (∑ x : Fin K.n, F x) = 0
      have hZeroOut : ∀ x ∈ (Finset.univ : Finset (Fin K.n)), x ∉ zhTetFinset t → F x = 0 := by
        intro x _ hx
        dsimp only [F]
        split_ifs with h1 h2
        · exact absurd (hA1 a b x h1).2.2.1 hx
        · exact absurd (hA1 b a x h2).2.2.1 hx
        · rfl
      rw [← Finset.sum_subset (Finset.subset_univ (zhTetFinset t)) hZeroOut,
          ← hImg4, Finset.sum_image hg_injOn]
      obtain ⟨i, rfl⟩ := (hMemTet a).mp ha
      obtain ⟨j, rfl⟩ := (hMemTet b).mp hb
      have hij : i ≠ j := fun h => hab (congrArg g h)
      dsimp only [F]
      simp only [hPullTet]
      exact hSum4 i j hij
    · intro f hf3 hft
      have hdiff_card : (zhTetFinset t \ f).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hft
        omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hd_mem_sdiff : d ∈ zhTetFinset t \ f := by rw [hd_eq]; simp
      obtain ⟨hd_tet, hd_not_f⟩ := Finset.mem_sdiff.mp hd_mem_sdiff
      have hf_iff : ∀ x : Fin K.n, x ∈ f ↔ x ∈ zhTetFinset t ∧ x ≠ d := by
        intro x
        constructor
        · intro hx
          exact ⟨hft hx, fun hxd => hd_not_f (hxd ▸ hx)⟩
        · rintro ⟨hx_tet, hxd⟩
          by_contra hx_not_f
          have hx_sd : x ∈ zhTetFinset t \ f := Finset.mem_sdiff.mpr ⟨hx_tet, hx_not_f⟩
          rw [hd_eq, Finset.mem_singleton] at hx_sd
          exact hxd hx_sd
      obtain ⟨m, rfl⟩ := (hMemTet d).mp hd_tet
      let τ₀ := face4 m
      refine ⟨(g τ₀.1, g τ₀.2.1, g τ₀.2.2), ?_, ?_⟩
      · ext x
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, hf_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨(hMemTet _).mpr ⟨τ₀.1, rfl⟩, hg.ne ((hMem4 m τ₀.1).mp (Or.inl rfl))⟩
          · exact ⟨(hMemTet _).mpr ⟨τ₀.2.1, rfl⟩, hg.ne ((hMem4 m τ₀.2.1).mp (Or.inr (Or.inl rfl)))⟩
          · exact ⟨(hMemTet _).mpr ⟨τ₀.2.2, rfl⟩, hg.ne ((hMem4 m τ₀.2.2).mp (Or.inr (Or.inr rfl)))⟩
        · rintro ⟨hx_tet, hxm⟩
          obtain ⟨l, rfl⟩ := (hMemTet x).mp hx_tet
          have hlm : l ≠ m := fun h => hxm (congrArg g h)
          rcases (hMem4 m l).mpr hlm with h1 | h2 | h3
          · exact Or.inl (congrArg g h1)
          · exact Or.inr (Or.inl (congrArg g h2))
          · exact Or.inr (Or.inr (congrArg g h3))
      · intro a ha b hb hab c hc hca hcb
        obtain ⟨ha_tet, ham⟩ := (hf_iff a).mp ha
        obtain ⟨hb_tet, hbm⟩ := (hf_iff b).mp hb
        obtain ⟨hc_tet, hcm⟩ := (hf_iff c).mp hc
        obtain ⟨i, rfl⟩ := (hMemTet a).mp ha_tet
        obtain ⟨j, rfl⟩ := (hMemTet b).mp hb_tet
        obtain ⟨k, rfl⟩ := (hMemTet c).mp hc_tet
        have him : i ≠ m := fun h => ham (congrArg g h)
        have hjm : j ≠ m := fun h => hbm (congrArg g h)
        have hkm : k ≠ m := fun h => hcm (congrArg g h)
        have hij : i ≠ j := fun h => hab (congrArg g h)
        have hki : k ≠ i := fun h => hca (congrArg g h)
        have hkj : k ≠ j := fun h => hcb (congrArg g h)
        have hPullTri : pbtcTriHasDirEdge (g τ₀.1, g τ₀.2.1, g τ₀.2.2) (g i) (g j) =
            pbtcTriHasDirEdge τ₀ i j := by
          simp only [pbtcTriHasDirEdge, hg.eq_iff]
        rw [hPullTri, hDir4 m i j k him hjm hkm hij hki hkj, ← hPullTet]

  have hTriLaws : ∀ (τ : Fin K.n × Fin K.n × Fin K.n),
      (pbtcTriFinset τ).card = 3 →
      (∀ a b : Fin K.n, pbtcTriHasDirEdge τ a b = true →
        a ∈ pbtcTriFinset τ ∧ b ∈ pbtcTriFinset τ ∧ a ≠ b) ∧
      (∀ a ∈ pbtcTriFinset τ, ∀ b ∈ pbtcTriFinset τ, a ≠ b →
        pbtcTriHasDirEdge τ b a = !pbtcTriHasDirEdge τ a b) ∧
      (∀ v ∈ pbtcTriFinset τ,
        (∑ u : Fin K.n,
          if pbtcTriHasDirEdge τ v u = true then (1 : ℤ)
          else if pbtcTriHasDirEdge τ u v = true then (-1 : ℤ)
          else 0) = 0) := by
    let τ_std : Fin 3 × Fin 3 × Fin 3 := (0, 1, 2)
    have hUniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hDist3 : ∀ i j : Fin 3, pbtcTriHasDirEdge τ_std i j = true → i ≠ j := by decide
    have hSwap3 : ∀ i j : Fin 3, i ≠ j →
        pbtcTriHasDirEdge τ_std j i = !pbtcTriHasDirEdge τ_std i j := by decide
    have hSum3 : ∀ m : Fin 3,
        (∑ l : Fin 3,
          if pbtcTriHasDirEdge τ_std m l = true then (1 : ℤ)
          else if pbtcTriHasDirEdge τ_std l m = true then (-1 : ℤ)
          else 0) = 0 := by decide
    intro τ hcard
    let h : Fin 3 → Fin K.n := ![τ.1, τ.2.1, τ.2.2]
    have hImg3 : (Finset.univ : Finset (Fin 3)).image h = pbtcTriFinset τ := by
      rw [hUniv3]
      simp [h, pbtcTriFinset]
    have hh_injOn : Set.InjOn h ↑(Finset.univ : Finset (Fin 3)) := by
      apply Finset.injOn_of_card_image_eq
      rw [hImg3, hcard]
      decide
    have hh : Function.Injective h := fun x y hxy =>
      hh_injOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
    have hMemTri : ∀ x : Fin K.n, x ∈ pbtcTriFinset τ ↔ ∃ i : Fin 3, h i = x := by
      intro x
      rw [← hImg3, Finset.mem_image]
      simp
    have hh0 : h 0 = τ.1 := rfl
    have hh1 : h 1 = τ.2.1 := rfl
    have hh2 : h 2 = τ.2.2 := rfl
    have hPullTri : ∀ i j : Fin 3,
        pbtcTriHasDirEdge τ (h i) (h j) = pbtcTriHasDirEdge τ_std i j := by
      intro i j
      unfold pbtcTriHasDirEdge
      rw [← hh0, ← hh1, ← hh2]
      simp only [hh.eq_iff]
      rfl
    have hB1 : ∀ a b : Fin K.n, pbtcTriHasDirEdge τ a b = true →
        a ∈ pbtcTriFinset τ ∧ b ∈ pbtcTriFinset τ ∧ a ≠ b := by
      intro a b hdir
      have hmem2 : a ∈ pbtcTriFinset τ ∧ b ∈ pbtcTriFinset τ := by
        have hdir' := hdir
        unfold pbtcTriHasDirEdge at hdir'
        rcases of_decide_eq_true hdir' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [pbtcTriFinset]
      obtain ⟨ha, hb⟩ := hmem2
      obtain ⟨i, rfl⟩ := (hMemTri a).mp ha
      obtain ⟨j, rfl⟩ := (hMemTri b).mp hb
      rw [hPullTri] at hdir
      exact ⟨ha, hb, hh.ne (hDist3 i j hdir)⟩
    refine ⟨hB1, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨i, rfl⟩ := (hMemTri a).mp ha
      obtain ⟨j, rfl⟩ := (hMemTri b).mp hb
      rw [hPullTri, hPullTri]
      exact hSwap3 i j (fun heq => hab (congrArg h heq))
    · intro v hv
      let G : Fin K.n → ℤ := fun u =>
        if pbtcTriHasDirEdge τ v u = true then 1
        else if pbtcTriHasDirEdge τ u v = true then -1
        else 0
      change (∑ u : Fin K.n, G u) = 0
      have hZeroOut : ∀ u ∈ (Finset.univ : Finset (Fin K.n)), u ∉ pbtcTriFinset τ → G u = 0 := by
        intro u _ hu
        dsimp only [G]
        split_ifs with h1 h2
        · exact absurd (hB1 v u h1).2.1 hu
        · exact absurd (hB1 u v h2).1 hu
        · rfl
      rw [← Finset.sum_subset (Finset.subset_univ (pbtcTriFinset τ)) hZeroOut,
          ← hImg3, Finset.sum_image hh_injOn]
      obtain ⟨m, rfl⟩ := (hMemTri v).mp hv
      dsimp only [G]
      simp only [hPullTri]
      exact hSum3 m

  
  
  
  have hStep2 : ∃ oriTris : List (Fin K.n × Fin K.n × Fin K.n),
      trisX.Nodup ∧
      oriTris.map pbtcTriFinset = trisX ∧
      (∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris, τ₁ ≠ τ₂ → ∀ a b : Fin K.n,
        ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) ∧
      (∀ e ∈ surf2Edges K.n trisX, e ∉ surf2BdryEdges K.n trisX →
        ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ a b = true) := by
    classical
    rcases hFC1 with ⟨_, hMapTetNodup, hTetCard4, _, hFaceMult, hNoDupTetFace, _⟩
    have hTetsNodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hMapTetNodup
    have hNodupX : trisX.Nodup := by
      dsimp only [trisX, fc1SurfTris]
      exact (Finset.nodup_toList _).filter _
    have hMemTrisX : ∀ f : Finset (Fin K.n),
        f ∈ trisX ↔ (f ⊆ X₀ ∧ f.card = 3 ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t) := by
      intro f
      dsimp only [trisX, fc1SurfTris]
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hTetInterEq : ∀ f ∈ trisX, ∀ t ∈ K.tets, f ⊆ zhTetFinset t →
        zhTetFinset t ∩ X₀ = f ∧ zhTetFinset t \ X₀ = zhTetFinset t \ f ∧
        (zhTetFinset t \ f).Nonempty := by
      intro f hf t ht hft
      obtain ⟨hf_X₀, hf_card, _⟩ := (hMemTrisX f).mp hf
      have hsub_inter : f ⊆ zhTetFinset t ∩ X₀ := Finset.subset_inter hft hf_X₀
      have hssub : zhTetFinset t ∩ X₀ ⊂ zhTetFinset t := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, ?_⟩
        intro heq
        apply hNoSub t ht
        intro x hx
        rw [← heq] at hx
        exact (Finset.mem_inter.mp hx).2
      have hcard_lt : (zhTetFinset t ∩ X₀).card < 4 := by
        rw [← hTetCard4 t ht]
        exact Finset.card_lt_card hssub
      have hinter_eq : zhTetFinset t ∩ X₀ = f :=
        (Finset.eq_of_subset_of_card_le hsub_inter (by omega)).symm
      have hsdiff_eq : zhTetFinset t \ X₀ = zhTetFinset t \ f := by
        ext v
        simp only [Finset.mem_sdiff, ← hinter_eq, Finset.mem_inter]
        tauto
      have hsdiff_card : (zhTetFinset t \ f).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hft
        have htc := hTetCard4 t ht
        omega
      exact ⟨hinter_eq, hsdiff_eq, Finset.card_pos.mp (by omega)⟩
    let tPosOf : (f : Finset (Fin K.n)) → f ∈ trisX →
        Fin K.n × Fin K.n × Fin K.n × Fin K.n :=
      fun f hf => Classical.choose (hTriSides f hf).2.2
    have htPos_spec : ∀ (f : Finset (Fin K.n)) (hf : f ∈ trisX),
        tPosOf f hf ∈ K.tets ∧ f ⊆ zhTetFinset (tPosOf f hf) ∧
        ∀ v ∈ zhTetFinset (tPosOf f hf) \ f, c₁ < h_K v :=
      fun f hf => Classical.choose_spec (hTriSides f hf).2.2
    have htPos_uniq : ∀ (f : Finset (Fin K.n)) (hf : f ∈ trisX)
        (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        t ∈ K.tets →
        ((f ⊆ zhTetFinset t ∧ ∀ v ∈ zhTetFinset t \ X₀, c₁ < h_K v) ↔ t = tPosOf f hf) := by
      intro f hf t ht
      obtain ⟨_, hf_card, _⟩ := (hMemTrisX f).mp hf
      obtain ⟨hNotBdry_f, ⟨t_neg, ht_neg_mem, ht_neg_sub, ht_neg_lt⟩, _⟩ := hTriSides f hf
      obtain ⟨ht_pos_mem, ht_pos_sub, ht_pos_gt⟩ := htPos_spec f hf
      constructor
      · rintro ⟨hft, ht_gt⟩
        obtain ⟨_, hsdiff_neg, hne_neg⟩ := hTetInterEq f hf t_neg ht_neg_mem ht_neg_sub
        obtain ⟨_, _, hne_pos⟩ := hTetInterEq f hf (tPosOf f hf) ht_pos_mem ht_pos_sub
        have hne_np : t_neg ≠ tPosOf f hf := by
          intro heq
          obtain ⟨v₀, hv₀⟩ := hne_pos
          have h1 : h_K v₀ < c₁ := ht_neg_lt v₀ (heq ▸ hv₀)
          have h2 : c₁ < h_K v₀ := ht_pos_gt v₀ hv₀
          exact lt_asymm h1 h2
        let L_f := K.tets.filter (fun q => decide (f ⊆ zhTetFinset q))
        have hLf_len : L_f.length = 2 := by
          rcases hFaceMult f hf_card ⟨tPosOf f hf, ht_pos_mem, ht_pos_sub⟩ with h1 | h2
          · exact absurd ⟨hf_card, h1⟩ hNotBdry_f
          · exact h2
        have hLf_card : L_f.toFinset.card = 2 := by
          rw [List.toFinset_card_of_nodup (hTetsNodup.filter _), hLf_len]
        have hPairSub : ({t_neg, tPosOf f hf} : Finset _) ⊆ L_f.toFinset := by
          intro q hq
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact ⟨ht_neg_mem, ht_neg_sub⟩
          · rw [Finset.mem_singleton.mp hq2]
            exact ⟨ht_pos_mem, ht_pos_sub⟩
        have hLf_eq : L_f.toFinset = {t_neg, tPosOf f hf} :=
          (Finset.eq_of_subset_of_card_le hPairSub
            (by rw [hLf_card, Finset.card_pair hne_np])).symm
        have ht_in : t ∈ L_f.toFinset := by
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht, hft⟩
        rw [hLf_eq, Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with ht_eq | ht_eq
        · exfalso
          obtain ⟨v₁, hv₁⟩ := hne_neg
          have hv₁_X₀ : v₁ ∈ zhTetFinset t_neg \ X₀ := hsdiff_neg.symm ▸ hv₁
          rw [ht_eq] at ht_gt
          exact lt_asymm (ht_neg_lt v₁ hv₁) (ht_gt v₁ hv₁_X₀)
        · exact ht_eq
      · rintro rfl
        obtain ⟨_, hsdiff_pos, _⟩ := hTetInterEq f hf (tPosOf f hf) ht_pos_mem ht_pos_sub
        refine ⟨ht_pos_sub, ?_⟩
        rw [hsdiff_pos]
        exact ht_pos_gt
    have hOrientEx : ∀ (f : Finset (Fin K.n)) (hf : f ∈ trisX),
        ∃ τ : Fin K.n × Fin K.n × Fin K.n,
          pbtcTriFinset τ = f ∧
          ∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ c ∈ f, c ≠ a → c ≠ b →
            pbtcTriHasDirEdge τ a b = zhTetHasOrientedFace (tPosOf f hf) a b c := by
      intro f hf
      obtain ⟨_, hf_card, _⟩ := (hMemTrisX f).mp hf
      obtain ⟨ht_pos_mem, ht_pos_sub, _⟩ := htPos_spec f hf
      exact (hTetLaws (tPosOf f hf) (hTetCard4 _ ht_pos_mem)).2.2.2 f hf_card ht_pos_sub
    let orientTri : (f : Finset (Fin K.n)) → f ∈ trisX → Fin K.n × Fin K.n × Fin K.n :=
      fun f hf => Classical.choose (hOrientEx f hf)
    have hOrient_spec : ∀ (f : Finset (Fin K.n)) (hf : f ∈ trisX),
        pbtcTriFinset (orientTri f hf) = f ∧
        ∀ a ∈ f, ∀ b ∈ f, a ≠ b → ∀ c ∈ f, c ≠ a → c ≠ b →
          pbtcTriHasDirEdge (orientTri f hf) a b = zhTetHasOrientedFace (tPosOf f hf) a b c :=
      fun f hf => Classical.choose_spec (hOrientEx f hf)
    let oriTris : List (Fin K.n × Fin K.n × Fin K.n) :=
      trisX.attach.map (fun q => orientTri q.1 q.2)
    have hOriMap : oriTris.map pbtcTriFinset = trisX := by
      dsimp only [oriTris]
      rw [List.map_map]
      have hcomp : (pbtcTriFinset ∘ fun q : {f // f ∈ trisX} => orientTri q.1 q.2) = Subtype.val := by
        funext ⟨f, hf⟩
        exact (hOrient_spec f hf).1
      rw [hcomp]
      simp
    have hOriNodup : oriTris.Nodup :=
      List.Nodup.of_map pbtcTriFinset (hOriMap.symm ▸ hNodupX)
    have hOriInj : ∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris,
        pbtcTriFinset τ₁ = pbtcTriFinset τ₂ → τ₁ = τ₂ :=
      (List.nodup_map_iff_inj_on hOriNodup).mp (hOriMap.symm ▸ hNodupX)
    have hOrientMem : ∀ (f : Finset (Fin K.n)) (hf : f ∈ trisX), orientTri f hf ∈ oriTris := by
      intro f hf
      exact List.mem_map.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, rfl⟩
    
    have hIntCancel : ∀ e ∈ surf2Edges K.n trisX, e ∉ surf2BdryEdges K.n trisX →
        ∀ a ∈ e, ∀ b ∈ e, a ≠ b →
        ∃ (f₁ f₂ : Finset (Fin K.n)) (hf₁ : f₁ ∈ trisX) (hf₂ : f₂ ∈ trisX),
          f₁ ≠ f₂ ∧
          (trisX.filter (fun f => decide (e ⊆ f))).toFinset = {f₁, f₂} ∧
          ((if pbtcTriHasDirEdge (orientTri f₁ hf₁) a b = true then (1 : ℤ) else -1) +
           (if pbtcTriHasDirEdge (orientTri f₂ hf₂) a b = true then (1 : ℤ) else -1)) = 0 := by
      intro e he_surf he_not_bdry a ha_e b hb_e hab
      rcases Finset.mem_filter.mp he_surf with ⟨_, he_card, f₀, hf₀, he_f₀⟩
      have he_X₀ : e ⊆ X₀ := Finset.Subset.trans he_f₀ ((hMemTrisX f₀).mp hf₀).1
      have he_eq : e = {a, b} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hab])
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact ha_e
        · rw [Finset.mem_singleton.mp hz2]; exact hb_e
      let L_e := trisX.filter (fun f => decide (e ⊆ f))
      have hLe_len : L_e.length = 2 := by
        rcases hEdgeMult e he_surf with h1 | h2
        · exfalso
          exact he_not_bdry (Finset.mem_filter.mpr ⟨he_surf, h1⟩)
        · exact h2
      have hLe_card : L_e.toFinset.card = 2 := by
        rw [List.toFinset_card_of_nodup (hNodupX.filter _), hLe_len]
      obtain ⟨f₁, f₂, hf12_ne, hLe_eq⟩ := Finset.card_eq_two.mp hLe_card
      have hf₁_in_Le : f₁ ∈ L_e := List.mem_toFinset.mp (by rw [hLe_eq]; simp)
      have hf₂_in_Le : f₂ ∈ L_e := List.mem_toFinset.mp (by rw [hLe_eq]; simp)
      obtain ⟨hf₁, he_f₁_dec⟩ := List.mem_filter.mp hf₁_in_Le
      obtain ⟨hf₂, he_f₂_dec⟩ := List.mem_filter.mp hf₂_in_Le
      have he_f₁ : e ⊆ f₁ := of_decide_eq_true he_f₁_dec
      have he_f₂ : e ⊆ f₂ := of_decide_eq_true he_f₂_dec
      have hApexOf : ∀ f ∈ trisX, e ⊆ f → ∃ x : Fin K.n, x ∉ e ∧ f = insert x e := by
        intro f hf hef
        have hfc := ((hMemTrisX f).mp hf).2.1
        have hsd : (f \ e).card = 1 := by
          have hadd := Finset.card_sdiff_add_card_eq_card hef
          omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd
        have hx_sd : x ∈ f \ e := by rw [hx_eq]; simp
        obtain ⟨hx_f, hx_ne⟩ := Finset.mem_sdiff.mp hx_sd
        refine ⟨x, hx_ne, ?_⟩
        ext y
        simp only [Finset.mem_insert]
        constructor
        · intro hy
          by_cases hye : y ∈ e
          · exact Or.inr hye
          · have hysd : y ∈ f \ e := Finset.mem_sdiff.mpr ⟨hy, hye⟩
            rw [hx_eq, Finset.mem_singleton] at hysd
            exact Or.inl hysd
        · rintro (rfl | hye)
          · exact hx_f
          · exact hef hye
      obtain ⟨x₁, hx₁_not_e, hf₁_eq⟩ := hApexOf f₁ hf₁ he_f₁
      obtain ⟨x₂, hx₂_not_e, hf₂_eq⟩ := hApexOf f₂ hf₂ he_f₂
      have hx12_ne : x₁ ≠ x₂ := by
        intro hxeq
        apply hf12_ne
        rw [hf₁_eq, hf₂_eq, hxeq]
      let T_pos_e := K.tets.toFinset.filter (fun t =>
        e ⊆ zhTetFinset t ∧ ∀ v ∈ zhTetFinset t \ X₀, c₁ < h_K v)
      let dirSign : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → Fin K.n → ℤ := fun t x =>
        if zhTetHasOrientedFace t a b x = true then 1
        else if zhTetHasOrientedFace t b a x = true then -1
        else 0
      have hRowZero : ∀ t ∈ T_pos_e, (∑ x : Fin K.n, dirSign t x) = 0 := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨ht_in, he_t, _⟩
        have ht_mem : t ∈ K.tets := List.mem_toFinset.mp ht_in
        exact (hTetLaws t (hTetCard4 t ht_mem)).2.2.1 a (he_t ha_e) b (he_t hb_e) hab
      have hDoubleZero : (∑ x : Fin K.n, ∑ t ∈ T_pos_e, dirSign t x) = 0 := by
        rw [← Finset.sum_comm]
        exact Finset.sum_eq_zero hRowZero
      let S : Fin K.n → ℤ := fun x => ∑ t ∈ T_pos_e, dirSign t x
      have hSignSupport : ∀ t ∈ T_pos_e, ∀ x : Fin K.n, x ∉ zhTetFinset t → dirSign t x = 0 := by
        intro t ht x hx_not
        have ht_mem : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
        have hA1 := (hTetLaws t (hTetCard4 t ht_mem)).1
        dsimp only [dirSign]
        split_ifs with h1 h2
        · exact absurd (hA1 a b x h1).2.2.1 hx_not
        · exact absurd (hA1 b a x h2).2.2.1 hx_not
        · rfl
      have hColFilter : ∀ x : Fin K.n,
          S x = ∑ t ∈ T_pos_e.filter (fun t => x ∈ zhTetFinset t), dirSign t x := by
        intro x
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => ?_)
        have hx_not : x ∉ zhTetFinset t := fun hx => hnot (Finset.mem_filter.mpr ⟨ht, hx⟩)
        exact hSignSupport t ht x hx_not
      have hZeroOutside : ∀ x ∈ (Finset.univ : Finset (Fin K.n)),
          x ∉ ({x₁, x₂} : Finset (Fin K.n)) → S x = 0 := by
        intro x _ hx_not12
        by_cases hxe : x ∈ e
        · refine Finset.sum_eq_zero (fun t ht => ?_)
          have ht_mem : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
          have hA1 := (hTetLaws t (hTetCard4 t ht_mem)).1
          have hxa_or_xb : x = a ∨ x = b := by
            rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
            exact hxe
          dsimp only [dirSign]
          split_ifs with h1 h2
          · rcases hxa_or_xb with rfl | rfl
            · exact absurd rfl (hA1 x b x h1).2.2.2.2.1
            · exact absurd rfl (hA1 a x x h1).2.2.2.2.2
          · rcases hxa_or_xb with rfl | rfl
            · exact absurd rfl (hA1 b x x h2).2.2.2.2.2
            · exact absurd rfl (hA1 x a x h2).2.2.2.2.1
          · rfl
        · by_cases hx_X₀ : x ∈ X₀
          · 
            rw [hColFilter x]
            refine Finset.sum_eq_zero (fun t ht => ?_)
            exfalso
            rcases Finset.mem_filter.mp ht with ⟨ht_pos, hx_t⟩
            rcases Finset.mem_filter.mp ht_pos with ⟨ht_in, he_t, _⟩
            have ht_mem : t ∈ K.tets := List.mem_toFinset.mp ht_in
            let F : Finset (Fin K.n) := insert x e
            have hF_X₀ : F ⊆ X₀ := Finset.insert_subset hx_X₀ he_X₀
            have hF_card : F.card = 3 := by
              rw [Finset.card_insert_of_notMem hxe, he_card]
            have hF_t : F ⊆ zhTetFinset t := Finset.insert_subset hx_t he_t
            have hF_tris : F ∈ trisX := (hMemTrisX F).mpr ⟨hF_X₀, hF_card, ⟨t, ht_mem, hF_t⟩⟩
            have hF_Le : F ∈ L_e.toFinset := by
              rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
              exact ⟨hF_tris, Finset.subset_insert x e⟩
            rw [hLe_eq, Finset.mem_insert, Finset.mem_singleton] at hF_Le
            apply hx_not12
            rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hF_Le with hEq1 | hEq2
            · left
              have hx_in1 : x ∈ f₁ \ e := by
                rw [← hEq1]
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x e, hxe⟩
              rw [hf₁_eq] at hx_in1
              rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx_in1).1 with rfl | hxe'
              · rfl
              · exact absurd hxe' hxe
            · right
              have hx_in2 : x ∈ f₂ \ e := by
                rw [← hEq2]
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x e, hxe⟩
              rw [hf₂_eq] at hx_in2
              rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx_in2).1 with rfl | hxe'
              · rfl
              · exact absurd hxe' hxe
          · 
            rw [hColFilter x]
            let T_ex := T_pos_e.filter (fun t => x ∈ zhTetFinset t)
            change (∑ t ∈ T_ex, dirSign t x) = 0
            by_cases hTex_ne : T_ex.Nonempty
            · obtain ⟨t₁, ht₁_ex⟩ := hTex_ne
              rcases Finset.mem_filter.mp ht₁_ex with ⟨ht₁_pos, hx_t₁⟩
              rcases Finset.mem_filter.mp ht₁_pos with ⟨ht₁_in, he_t₁, ht₁_gt⟩
              have ht₁_mem : t₁ ∈ K.tets := List.mem_toFinset.mp ht₁_in
              have hcx : c₁ < h_K x := ht₁_gt x (Finset.mem_sdiff.mpr ⟨hx_t₁, hx_X₀⟩)
              let F : Finset (Fin K.n) := insert x e
              have hF_card : F.card = 3 := by
                rw [Finset.card_insert_of_notMem hxe, he_card]
              have hF_t₁ : F ⊆ zhTetFinset t₁ := Finset.insert_subset hx_t₁ he_t₁
              have hNotBdry_F : ¬ K.isBdryFace F := by
                intro hBdryF
                exact he_not_bdry
                  ((hBdryIff e he_card he_X₀).mp ⟨F, hBdryF, Finset.subset_insert x e⟩)
              let L_F := K.tets.filter (fun t => decide (F ⊆ zhTetFinset t))
              have hLF_len : L_F.length = 2 := by
                rcases hFaceMult F hF_card ⟨t₁, ht₁_mem, hF_t₁⟩ with h1 | h2
                · exact absurd ⟨hF_card, h1⟩ hNotBdry_F
                · exact h2
              have hTex_eq_LF : T_ex = L_F.toFinset := by
                ext t
                simp only [T_ex, T_pos_e, L_F, Finset.mem_filter, List.mem_toFinset,
                  List.mem_filter, decide_eq_true_eq]
                constructor
                · rintro ⟨⟨ht_mem, he_t, _⟩, hx_t⟩
                  exact ⟨ht_mem, Finset.insert_subset hx_t he_t⟩
                · rintro ⟨ht_mem, hF_t⟩
                  have hx_t : x ∈ zhTetFinset t := hF_t (Finset.mem_insert_self x e)
                  have he_t : e ⊆ zhTetFinset t :=
                    Finset.Subset.trans (Finset.subset_insert x e) hF_t
                  have hne_inter : (zhTetFinset t ∩ X₀).Nonempty :=
                    ⟨a, Finset.mem_inter.mpr ⟨he_t ha_e, he_X₀ ha_e⟩⟩
                  rcases hTetSide t ht_mem hne_inter with hlt_all | hgt_all
                  · exfalso
                    exact lt_asymm (hlt_all x (Finset.mem_sdiff.mpr ⟨hx_t, hx_X₀⟩)) hcx
                  · exact ⟨⟨ht_mem, he_t, hgt_all⟩, hx_t⟩
              have hTex_card : T_ex.card = 2 := by
                rw [hTex_eq_LF, List.toFinset_card_of_nodup (hTetsNodup.filter _), hLF_len]
              obtain ⟨q₁, q₂, hq_ne, hTex_pair⟩ := Finset.card_eq_two.mp hTex_card
              have hq₁_LF : q₁ ∈ L_F :=
                List.mem_toFinset.mp (by rw [← hTex_eq_LF, hTex_pair]; simp)
              have hq₂_LF : q₂ ∈ L_F :=
                List.mem_toFinset.mp (by rw [← hTex_eq_LF, hTex_pair]; simp)
              obtain ⟨hq₁_mem, hF_q₁_dec⟩ := List.mem_filter.mp hq₁_LF
              obtain ⟨hq₂_mem, hF_q₂_dec⟩ := List.mem_filter.mp hq₂_LF
              have hF_q₁ : F ⊆ zhTetFinset q₁ := of_decide_eq_true hF_q₁_dec
              have hF_q₂ : F ⊆ zhTetFinset q₂ := of_decide_eq_true hF_q₂_dec
              have hxa : a ≠ x := fun h => hxe (h ▸ ha_e)
              have hxb : b ≠ x := fun h => hxe (h ▸ hb_e)
              have hsw₁ : zhTetHasOrientedFace q₁ b a x = !zhTetHasOrientedFace q₁ a b x :=
                (hTetLaws q₁ (hTetCard4 q₁ hq₁_mem)).2.1
                  a (hF_q₁ (Finset.mem_insert_of_mem ha_e))
                  b (hF_q₁ (Finset.mem_insert_of_mem hb_e))
                  x (hF_q₁ (Finset.mem_insert_self x e)) hab hxa hxb
              have hsw₂ : zhTetHasOrientedFace q₂ b a x = !zhTetHasOrientedFace q₂ a b x :=
                (hTetLaws q₂ (hTetCard4 q₂ hq₂_mem)).2.1
                  a (hF_q₂ (Finset.mem_insert_of_mem ha_e))
                  b (hF_q₂ (Finset.mem_insert_of_mem hb_e))
                  x (hF_q₂ (Finset.mem_insert_self x e)) hab hxa hxb
              have hnot_both_ab := hNoDupTetFace q₁ hq₁_mem q₂ hq₂_mem hq_ne a b x
              have hnot_both_ba := hNoDupTetFace q₁ hq₁_mem q₂ hq₂_mem hq_ne b a x
              rw [hTex_pair, Finset.sum_pair hq_ne]
              dsimp only [dirSign]
              rw [hsw₁, hsw₂] at hnot_both_ba ⊢
              cases hq1_b : zhTetHasOrientedFace q₁ a b x <;>
                cases hq2_b : zhTetHasOrientedFace q₂ a b x
              · exfalso; rw [hq1_b, hq2_b] at hnot_both_ba; exact hnot_both_ba ⟨rfl, rfl⟩
              · simp
              · simp
              · exfalso; rw [hq1_b, hq2_b] at hnot_both_ab; exact hnot_both_ab ⟨rfl, rfl⟩
            · rw [Finset.not_nonempty_iff_eq_empty.mp hTex_ne]
              rfl
      have hEvalApex : ∀ (f : Finset (Fin K.n)) (hf : f ∈ trisX) (x : Fin K.n),
          x ∉ e → f = insert x e →
          S x = (if pbtcTriHasDirEdge (orientTri f hf) a b = true then (1 : ℤ) else -1) := by
        intro f hf x hx_not_e hf_ins
        rw [hColFilter x]
        have hFilterSingleton : T_pos_e.filter (fun t => x ∈ zhTetFinset t) = {tPosOf f hf} := by
          ext t
          simp only [T_pos_e, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨ht_mem, he_t, ht_gt⟩, hx_t⟩
            have hf_t : f ⊆ zhTetFinset t := by
              rw [hf_ins]
              exact Finset.insert_subset hx_t he_t
            exact (htPos_uniq f hf t ht_mem).mp ⟨hf_t, ht_gt⟩
          · rintro rfl
            obtain ⟨ht_pos_mem, ht_pos_sub, _⟩ := htPos_spec f hf
            obtain ⟨_, ht_gt⟩ := (htPos_uniq f hf (tPosOf f hf) ht_pos_mem).mpr rfl
            have he_f : e ⊆ f := by rw [hf_ins]; exact Finset.subset_insert x e
            have hx_f : x ∈ f := by rw [hf_ins]; exact Finset.mem_insert_self x e
            exact ⟨⟨ht_pos_mem, Finset.Subset.trans he_f ht_pos_sub, ht_gt⟩, ht_pos_sub hx_f⟩
        rw [hFilterSingleton, Finset.sum_singleton]
        obtain ⟨ht_pos_mem, ht_pos_sub, _⟩ := htPos_spec f hf
        have ha_f : a ∈ f := by rw [hf_ins]; exact Finset.mem_insert_of_mem ha_e
        have hb_f : b ∈ f := by rw [hf_ins]; exact Finset.mem_insert_of_mem hb_e
        have hx_f : x ∈ f := by rw [hf_ins]; exact Finset.mem_insert_self x e
        have hxa : x ≠ a := fun h => hx_not_e (h ▸ ha_e)
        have hxb : x ≠ b := fun h => hx_not_e (h ▸ hb_e)
        have hdir_eq := (hOrient_spec f hf).2 a ha_f b hb_f hab x hx_f hxa hxb
        have hsw : zhTetHasOrientedFace (tPosOf f hf) b a x =
            !zhTetHasOrientedFace (tPosOf f hf) a b x :=
          (hTetLaws (tPosOf f hf) (hTetCard4 _ ht_pos_mem)).2.1
            a (ht_pos_sub ha_f) b (ht_pos_sub hb_f) x (ht_pos_sub hx_f) hab hxa.symm hxb.symm
        dsimp only [dirSign]
        rw [hsw, ← hdir_eq]
        cases pbtcTriHasDirEdge (orientTri f hf) a b <;> simp
      have hSum12 : S x₁ + S x₂ = 0 := by
        rw [← Finset.sum_pair hx12_ne,
            Finset.sum_subset (Finset.subset_univ _) hZeroOutside]
        exact hDoubleZero
      rw [hEvalApex f₁ hf₁ x₁ hx₁_not_e hf₁_eq,
          hEvalApex f₂ hf₂ x₂ hx₂_not_e hf₂_eq] at hSum12
      exact ⟨f₁, f₂, hf₁, hf₂, hf12_ne, hLe_eq, hSum12⟩
    refine ⟨oriTris, hNodupX, hOriMap, ?_, ?_⟩
    · 
      intro σ₁ hσ₁ σ₂ hσ₂ hσ_ne a b ⟨hdir₁, hdir₂⟩
      have hg₁_mem : pbtcTriFinset σ₁ ∈ trisX := by
        rw [← hOriMap]; exact List.mem_map_of_mem hσ₁
      have hg₂_mem : pbtcTriFinset σ₂ ∈ trisX := by
        rw [← hOriMap]; exact List.mem_map_of_mem hσ₂
      have hg₁_card : (pbtcTriFinset σ₁).card = 3 := ((hMemTrisX _).mp hg₁_mem).2.1
      have hg₂_card : (pbtcTriFinset σ₂).card = 3 := ((hMemTrisX _).mp hg₂_mem).2.1
      obtain ⟨ha₁, hb₁, hab⟩ := (hTriLaws σ₁ hg₁_card).1 a b hdir₁
      obtain ⟨ha₂, hb₂, _⟩ := (hTriLaws σ₂ hg₂_card).1 a b hdir₂
      have hg_ne : pbtcTriFinset σ₁ ≠ pbtcTriFinset σ₂ :=
        fun heq => hσ_ne (hOriInj σ₁ hσ₁ σ₂ hσ₂ heq)
      let e' : Finset (Fin K.n) := {a, b}
      have he'_card : e'.card = 2 := Finset.card_pair hab
      have he'_g₁ : e' ⊆ pbtcTriFinset σ₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact ha₁
        · rw [Finset.mem_singleton.mp hz2]; exact hb₁
      have he'_g₂ : e' ⊆ pbtcTriFinset σ₂ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact ha₂
        · rw [Finset.mem_singleton.mp hz2]; exact hb₂
      have he'_surf : e' ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'_card, pbtcTriFinset σ₁, hg₁_mem, he'_g₁⟩
      have he'_not_bdry : e' ∉ surf2BdryEdges K.n trisX := by
        intro he'_bdry
        have hlen1 : (trisX.filter (fun f => decide (e' ⊆ f))).length = 1 :=
          (Finset.mem_filter.mp he'_bdry).2
        have hsub2 : ({pbtcTriFinset σ₁, pbtcTriFinset σ₂} : Finset _) ⊆
            (trisX.filter (fun f => decide (e' ⊆ f))).toFinset := by
          intro g hg
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          rcases Finset.mem_insert.mp hg with rfl | hg2
          · exact ⟨hg₁_mem, he'_g₁⟩
          · rw [Finset.mem_singleton.mp hg2]; exact ⟨hg₂_mem, he'_g₂⟩
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_pair hg_ne, List.toFinset_card_of_nodup (hNodupX.filter _), hlen1] at hle
        omega
      obtain ⟨f₁, f₂, hf₁, hf₂, _, hLe_eq, hSum0⟩ :=
        hIntCancel e' he'_surf he'_not_bdry a (by simp [e']) b (by simp [e']) hab
      have hg₁_in : pbtcTriFinset σ₁ ∈ ({f₁, f₂} : Finset _) := by
        rw [← hLe_eq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hg₁_mem, he'_g₁⟩
      have hg₂_in : pbtcTriFinset σ₂ ∈ ({f₁, f₂} : Finset _) := by
        rw [← hLe_eq, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hg₂_mem, he'_g₂⟩
      have hPairEq : ({pbtcTriFinset σ₁, pbtcTriFinset σ₂} : Finset _) = {f₁, f₂} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg2
          · exact hg₁_in
          · rw [Finset.mem_singleton.mp hg2]; exact hg₂_in
        · rw [Finset.card_pair hg_ne]
          exact Finset.card_insert_le f₁ {f₂}
      have hf₁_in : f₁ ∈ ({pbtcTriFinset σ₁, pbtcTriFinset σ₂} : Finset _) := by
        rw [hPairEq]; simp
      have hf₂_in : f₂ ∈ ({pbtcTriFinset σ₁, pbtcTriFinset σ₂} : Finset _) := by
        rw [hPairEq]; simp
      have hτ₁_dir : pbtcTriHasDirEdge (orientTri f₁ hf₁) a b = true := by
        rcases Finset.mem_insert.mp hf₁_in with hEq | hEq2
        · have hτ_eq := hOriInj _ (hOrientMem f₁ hf₁) σ₁ hσ₁ ((hOrient_spec f₁ hf₁).1.trans hEq)
          rwa [hτ_eq]
        · have hEq' := Finset.mem_singleton.mp hEq2
          have hτ_eq := hOriInj _ (hOrientMem f₁ hf₁) σ₂ hσ₂ ((hOrient_spec f₁ hf₁).1.trans hEq')
          rwa [hτ_eq]
      have hτ₂_dir : pbtcTriHasDirEdge (orientTri f₂ hf₂) a b = true := by
        rcases Finset.mem_insert.mp hf₂_in with hEq | hEq2
        · have hτ_eq := hOriInj _ (hOrientMem f₂ hf₂) σ₁ hσ₁ ((hOrient_spec f₂ hf₂).1.trans hEq)
          rwa [hτ_eq]
        · have hEq' := Finset.mem_singleton.mp hEq2
          have hτ_eq := hOriInj _ (hOrientMem f₂ hf₂) σ₂ hσ₂ ((hOrient_spec f₂ hf₂).1.trans hEq')
          rwa [hτ_eq]
      rw [hτ₁_dir, hτ₂_dir] at hSum0
      norm_num at hSum0
    · 
      intro e he_surf he_not_bdry a ha_e b hb_e hab
      obtain ⟨f₁, f₂, hf₁, hf₂, _, _, hSum0⟩ :=
        hIntCancel e he_surf he_not_bdry a ha_e b hb_e hab
      by_cases h1 : pbtcTriHasDirEdge (orientTri f₁ hf₁) a b = true
      · exact ⟨orientTri f₁ hf₁, hOrientMem f₁ hf₁, h1⟩
      · have h2 : pbtcTriHasDirEdge (orientTri f₂ hf₂) a b = true := by
          by_contra h2_not
          simp only [h1, h2_not, ↓reduceIte] at hSum0
          norm_num at hSum0
        exact ⟨orientTri f₂ hf₂, hOrientMem f₂ hf₂, h2⟩

  obtain ⟨oriTris, hNodupX, hOriMap, hNoDupDir, hIntDir⟩ := hStep2
  refine ⟨oriTris, hNodupX, hOriMap, hNoDupDir, hIntDir, ?_⟩

  
  
  
  have hCard3 : ∀ f ∈ trisX, f.card = 3 := by
    intro f hf
    dsimp only [trisX, fc1SurfTris] at hf
    exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).2
  have hSubX₀ : ∀ f ∈ trisX, f ⊆ X₀ := by
    intro f hf
    dsimp only [trisX, fc1SurfTris] at hf
    exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).1
  have hOriCard3 : ∀ τ ∈ oriTris, (pbtcTriFinset τ).card = 3 := by
    intro τ hτ
    apply hCard3
    rw [← hOriMap]
    exact List.mem_map_of_mem hτ
  
  have hUniqueBdryTri : ∀ e ∈ surf2BdryEdges K.n trisX,
      ∃ τ_e ∈ oriTris,
        e ⊆ pbtcTriFinset τ_e ∧
        ∀ τ ∈ oriTris, e ⊆ pbtcTriFinset τ ↔ τ = τ_e := by
    intro e he_bdry
    have hlen1 : (trisX.filter (fun f => decide (e ⊆ f))).length = 1 :=
      (Finset.mem_filter.mp he_bdry).2
    have hlen_ori : (oriTris.filter (fun τ => decide (e ⊆ pbtcTriFinset τ))).length = 1 := by
      rw [← hOriMap, List.filter_map, List.length_map] at hlen1
      exact hlen1
    obtain ⟨τ_e, hListEq⟩ := List.length_eq_one_iff.mp hlen_ori
    have hτ_in_f : τ_e ∈ oriTris.filter (fun τ => decide (e ⊆ pbtcTriFinset τ)) := by
      rw [hListEq]; simp
    obtain ⟨hτ_mem, he_sub_dec⟩ := List.mem_filter.mp hτ_in_f
    refine ⟨τ_e, hτ_mem, of_decide_eq_true he_sub_dec, ?_⟩
    intro τ hτ
    constructor
    · intro he_τ
      have h_in : τ ∈ oriTris.filter (fun q => decide (e ⊆ pbtcTriFinset q)) :=
        List.mem_filter.mpr ⟨hτ, decide_eq_true he_τ⟩
      rw [hListEq, List.mem_singleton] at h_in
      exact h_in
    · rintro rfl
      exact of_decide_eq_true he_sub_dec
  have hBdryDirIff : ∀ e ∈ surf2BdryEdges K.n trisX,
      ∀ a ∈ e, ∀ b ∈ e, a ≠ b →
      ∀ τ_e ∈ oriTris, (∀ τ ∈ oriTris, e ⊆ pbtcTriFinset τ ↔ τ = τ_e) →
        ((∃ τ ∈ oriTris, pbtcTriHasDirEdge τ a b = true) ↔
          pbtcTriHasDirEdge τ_e a b = true) ∧
        ((∃ τ ∈ oriTris, pbtcTriHasDirEdge τ b a = true) ↔
          pbtcTriHasDirEdge τ_e a b = false) := by
    intro e _ a ha_e b hb_e hab τ_e hτ_e hτ_uniq
    have he_eq : e = {a, b} := by
      have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹e ∈ surf2BdryEdges K.n trisX›).1).2.1
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hab])
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact ha_e
      · rw [Finset.mem_singleton.mp hz2]; exact hb_e
    have he_sub_τe : e ⊆ pbtcTriFinset τ_e := (hτ_uniq τ_e hτ_e).mpr rfl
    have hsw : pbtcTriHasDirEdge τ_e b a = !pbtcTriHasDirEdge τ_e a b :=
      (hTriLaws τ_e (hOriCard3 τ_e hτ_e)).2.1 a (he_sub_τe ha_e) b (he_sub_τe hb_e) hab
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨τ, hτ, hdir⟩
        obtain ⟨ha_τ, hb_τ, _⟩ := (hTriLaws τ (hOriCard3 τ hτ)).1 a b hdir
        have he_τ : e ⊆ pbtcTriFinset τ := by
          rw [he_eq]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact ha_τ
          · rw [Finset.mem_singleton.mp hz2]; exact hb_τ
        rwa [← (hτ_uniq τ hτ).mp he_τ]
      · intro hdir
        exact ⟨τ_e, hτ_e, hdir⟩
    · constructor
      · rintro ⟨τ, hτ, hdir⟩
        obtain ⟨hb_τ, ha_τ, _⟩ := (hTriLaws τ (hOriCard3 τ hτ)).1 b a hdir
        have he_τ : e ⊆ pbtcTriFinset τ := by
          rw [he_eq]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact ha_τ
          · rw [Finset.mem_singleton.mp hz2]; exact hb_τ
        have hτ_eq := (hτ_uniq τ hτ).mp he_τ
        rw [hτ_eq, hsw] at hdir
        simpa using hdir
      · intro hfalse
        refine ⟨τ_e, hτ_e, ?_⟩
        rw [hsw, hfalse]
        rfl
  
  have hBlkIff : ∀ (v u : Fin K.n),
      let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      u ∈ lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) ↔
        (u ≠ v ∧ ({v, u} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX) := by
    intro v u lkEdges lkVerts
    have hLenEq : u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (trisX.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).length := by
      intro huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr (fun f _ => ?_)
      have hiff : (u ∈ f \ {v} ∧ v ∈ f) ↔ ({v, u} : Finset (Fin K.n)) ⊆ f := by
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hu_f, _⟩, hv_f⟩ z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact hv_f
          · rw [Finset.mem_singleton.mp hz2]; exact hu_f
        · intro hsub
          exact ⟨⟨hsub (by simp), huv⟩, hsub (by simp)⟩
      by_cases h1 : u ∈ f \ {v} <;> by_cases h2 : v ∈ f
      · have hs : ({v, u} : Finset (Fin K.n)) ⊆ f := hiff.mp ⟨h1, h2⟩
        simp [h1, h2, hs]
      · have hns : ¬ (({v, u} : Finset (Fin K.n)) ⊆ f) := fun hs => h2 (hiff.mpr hs).2
        simp [h1, h2, hns]
      · have hns : ¬ (({v, u} : Finset (Fin K.n)) ⊆ f) := fun hs => h1 (hiff.mpr hs).1
        simp [h1, h2, hns]
      · have hns : ¬ (({v, u} : Finset (Fin K.n)) ⊆ f) := fun hs => h2 (hiff.mpr hs).2
        simp [h1, h2, hns]
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hu_lk, hlen1⟩
      rcases Finset.mem_filter.mp hu_lk with ⟨_, s, hs_lk, hu_s⟩
      rcases List.mem_map.mp hs_lk with ⟨f₀, hf₀_in, rfl⟩
      obtain ⟨hf₀_tris, hv_f₀_dec⟩ := List.mem_filter.mp hf₀_in
      have hv_f₀ : v ∈ f₀ := of_decide_eq_true hv_f₀_dec
      obtain ⟨hu_f₀, huv⟩ := Finset.mem_sdiff.mp hu_s
      have huv' : u ≠ v := Finset.notMem_singleton.mp huv
      have hvu_sub : ({v, u} : Finset (Fin K.n)) ⊆ f₀ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact hv_f₀
        · rw [Finset.mem_singleton.mp hz2]; exact hu_f₀
      have hvu_surf : ({v, u} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv'.symm, f₀, hf₀_tris, hvu_sub⟩
      rw [hLenEq huv'] at hlen1
      exact ⟨huv', Finset.mem_filter.mpr ⟨hvu_surf, hlen1⟩⟩
    · rintro ⟨huv, hvu_bdry⟩
      rcases Finset.mem_filter.mp hvu_bdry with ⟨hvu_surf, hlen1⟩
      rcases Finset.mem_filter.mp hvu_surf with ⟨_, _, f₀, hf₀_tris, hvu_f₀⟩
      have hu_lk : u ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₀ \ {v}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_tris, decide_eq_true (hvu_f₀ (by simp))⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hvu_f₀ (by simp), Finset.notMem_singleton.mpr huv⟩
      rw [hLenEq huv]
      exact ⟨hu_lk, hlen1⟩

  
  intro cyc hLen hNodupCyc hCycBdry
  let M := cyc.length
  have hM_pos : 0 < M := by omega
  
  have hStepCoh : ∀ (r : ℕ) (hr1 : r + 1 < M),
      let hr0 : r < M := Nat.lt_of_succ_lt hr1
      let hr2_mod : (r + 2) % M < M := Nat.mod_lt _ hM_pos
      let v_prev := cyc[r]'hr0
      let v := cyc[r + 1]'hr1
      let v_next := cyc[(r + 2) % M]'hr2_mod
      ((∃ τ ∈ oriTris, pbtcTriHasDirEdge τ v_prev
          (cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos)) = true) ↔
       (∃ τ ∈ oriTris, pbtcTriHasDirEdge τ v v_next = true)) ∧
      ((∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
          (cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos)) v_prev = true) ↔
       (∃ τ ∈ oriTris, pbtcTriHasDirEdge τ v_next v = true)) := by
    intro r hr1 hr0 hr2_mod v_prev v v_next
    have hmod1 : (r + 1) % M = r + 1 := Nat.mod_eq_of_lt hr1
    have hcyc_eq1 : cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos) = v := by
      dsimp only [v]
      congr 1
    have hidx_ne01 : r ≠ r + 1 := by omega
    have hidx_ne12 : r + 1 ≠ (r + 2) % M := by
      by_cases hlt2 : r + 2 < M
      · rw [Nat.mod_eq_of_lt hlt2]; omega
      · have heqM : r + 2 = M := by omega
        rw [heqM, Nat.mod_self]; omega
    have hidx_ne02 : r ≠ (r + 2) % M := by
      by_cases hlt2 : r + 2 < M
      · rw [Nat.mod_eq_of_lt hlt2]; omega
      · have heqM : r + 2 = M := by omega
        rw [heqM, Nat.mod_self]; omega
    have hv_prev_v : v_prev ≠ v := fun h =>
      hidx_ne01 ((hNodupCyc.getElem_inj_iff (i := r) (j := r + 1)).mp h)
    have hv_next_v : v_next ≠ v := fun h =>
      hidx_ne12.symm ((hNodupCyc.getElem_inj_iff (i := (r + 2) % M) (j := r + 1)).mp h)
    have hv_prev_next : v_prev ≠ v_next := fun h =>
      hidx_ne02 ((hNodupCyc.getElem_inj_iff (i := r) (j := (r + 2) % M)).mp h)
    have he_prev_bdry : ({v_prev, v} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX := by
      have hk := hCycBdry ⟨r, hr0⟩
      dsimp only at hk
      rwa [hcyc_eq1] at hk
    have he_prev_bdry' : ({v, v_prev} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX := by
      rwa [Finset.pair_comm] at he_prev_bdry
    have he_next_bdry : ({v, v_next} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX :=
      hCycBdry ⟨r + 1, hr1⟩
    have hv_X₀ : v ∈ X₀ := by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_next_bdry).1).2.2 with ⟨f₀, hf₀, he_f₀⟩
      exact hSubX₀ f₀ hf₀ (he_f₀ (by simp))
    let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
    let B_lk := lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1)
    have hBlk_card : B_lk.card = 2 :=
      hVertLk v hv_X₀ ⟨{v, v_next}, he_next_bdry, by simp⟩
    have hBlk_eq : B_lk = {v_prev, v_next} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_
        (by rw [hBlk_card, Finset.card_pair hv_prev_next])
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact (hBlkIff v v_prev).mpr ⟨hv_prev_v, he_prev_bdry'⟩
      · rw [Finset.mem_singleton.mp hu2]
        exact (hBlkIff v v_next).mpr ⟨hv_next_v, he_next_bdry⟩
    
    let ori_v := (oriTris.filter (fun τ => decide (v ∈ pbtcTriFinset τ))).toFinset
    let vSign : (Fin K.n × Fin K.n × Fin K.n) → Fin K.n → ℤ := fun τ u =>
      if pbtcTriHasDirEdge τ v u = true then 1
      else if pbtcTriHasDirEdge τ u v = true then -1
      else 0
    have hRowZero_v : ∀ τ ∈ ori_v, (∑ u : Fin K.n, vSign τ u) = 0 := by
      intro τ hτ
      obtain ⟨hτ_mem, hv_τ_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hτ)
      exact (hTriLaws τ (hOriCard3 τ hτ_mem)).2.2 v (of_decide_eq_true hv_τ_dec)
    have hDoubleZero_v : (∑ u : Fin K.n, ∑ τ ∈ ori_v, vSign τ u) = 0 := by
      rw [← Finset.sum_comm]
      exact Finset.sum_eq_zero hRowZero_v
    let T : Fin K.n → ℤ := fun u => ∑ τ ∈ ori_v, vSign τ u
    have hvSignSupport : ∀ τ ∈ ori_v, ∀ u : Fin K.n, u ∉ pbtcTriFinset τ → vSign τ u = 0 := by
      intro τ hτ u hu_not
      have hτ_mem : τ ∈ oriTris := (List.mem_filter.mp (List.mem_toFinset.mp hτ)).1
      have hB1 := (hTriLaws τ (hOriCard3 τ hτ_mem)).1
      dsimp only [vSign]
      split_ifs with h1 h2
      · exact absurd (hB1 v u h1).2.1 hu_not
      · exact absurd (hB1 u v h2).1 hu_not
      · rfl
    have hTFilter : ∀ u : Fin K.n,
        T u = ∑ τ ∈ ori_v.filter (fun τ => u ∈ pbtcTriFinset τ), vSign τ u := by
      intro u
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun τ hτ hnot => ?_)
      have hu_not : u ∉ pbtcTriFinset τ := fun hu => hnot (Finset.mem_filter.mpr ⟨hτ, hu⟩)
      exact hvSignSupport τ hτ u hu_not
    have hTZeroOut : ∀ u ∈ (Finset.univ : Finset (Fin K.n)),
        u ∉ ({v_prev, v_next} : Finset (Fin K.n)) → T u = 0 := by
      intro u _ hu_not_pn
      by_cases huv : u = v
      · refine Finset.sum_eq_zero (fun τ hτ => ?_)
        have hτ_mem : τ ∈ oriTris := (List.mem_filter.mp (List.mem_toFinset.mp hτ)).1
        have hB1 := (hTriLaws τ (hOriCard3 τ hτ_mem)).1
        dsimp only [vSign]
        rw [huv]
        split_ifs with h1
        · exact absurd rfl (hB1 v v h1).2.2
        · rfl
      · rw [hTFilter u]
        let ori_vu := ori_v.filter (fun τ => u ∈ pbtcTriFinset τ)
        change (∑ τ ∈ ori_vu, vSign τ u) = 0
        by_cases hne_vu : ori_vu.Nonempty
        · obtain ⟨τ₀, hτ₀_vu⟩ := hne_vu
          rcases Finset.mem_filter.mp hτ₀_vu with ⟨hτ₀_v, hu_τ₀⟩
          obtain ⟨hτ₀_mem, hv_τ₀_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hτ₀_v)
          have hv_τ₀ : v ∈ pbtcTriFinset τ₀ := of_decide_eq_true hv_τ₀_dec
          have hf₀_tris : pbtcTriFinset τ₀ ∈ trisX := by
            rw [← hOriMap]; exact List.mem_map_of_mem hτ₀_mem
          let e_u : Finset (Fin K.n) := {v, u}
          have heu_sub : e_u ⊆ pbtcTriFinset τ₀ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact hv_τ₀
            · rw [Finset.mem_singleton.mp hz2]; exact hu_τ₀
          have heu_surf : e_u ∈ surf2Edges K.n trisX :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (Ne.symm huv),
              pbtcTriFinset τ₀, hf₀_tris, heu_sub⟩
          have heu_not_bdry : e_u ∉ surf2BdryEdges K.n trisX := by
            intro heu_bdry
            have hu_blk : u ∈ B_lk := (hBlkIff v u).mpr ⟨huv, heu_bdry⟩
            rw [hBlk_eq] at hu_blk
            exact hu_not_pn hu_blk
          obtain ⟨τ_pos, hτ_pos_mem, hdir_pos⟩ :=
            hIntDir e_u heu_surf heu_not_bdry v (by simp [e_u]) u (by simp [e_u]) (Ne.symm huv)
          obtain ⟨τ_neg, hτ_neg_mem, hdir_neg⟩ :=
            hIntDir e_u heu_surf heu_not_bdry u (by simp [e_u]) v (by simp [e_u]) huv
          have hdir_neg_vu : pbtcTriHasDirEdge τ_neg v u = false := by
            obtain ⟨hu_n, hv_n, _⟩ := (hTriLaws τ_neg (hOriCard3 τ_neg hτ_neg_mem)).1 u v hdir_neg
            have hsw := (hTriLaws τ_neg (hOriCard3 τ_neg hτ_neg_mem)).2.1 u hu_n v hv_n huv
            rw [hsw, hdir_neg]; rfl
          have hdir_pos_uv : pbtcTriHasDirEdge τ_pos u v = false := by
            obtain ⟨hv_p, hu_p, _⟩ := (hTriLaws τ_pos (hOriCard3 τ_pos hτ_pos_mem)).1 v u hdir_pos
            have hsw := (hTriLaws τ_pos (hOriCard3 τ_pos hτ_pos_mem)).2.1 v hv_p u hu_p (Ne.symm huv)
            rw [hsw, hdir_pos]; rfl
          have hpn_ne : τ_pos ≠ τ_neg := by
            intro heq
            rw [heq, hdir_neg_vu] at hdir_pos
            exact Bool.noConfusion hdir_pos
          have hori_vu_eq : ori_vu = {τ_pos, τ_neg} := by
            ext τ
            simp only [ori_vu, ori_v, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hτ_mem, hv_τ⟩, hu_τ⟩
              have hsw := (hTriLaws τ (hOriCard3 τ hτ_mem)).2.1 v hv_τ u hu_τ (Ne.symm huv)
              by_cases hd : pbtcTriHasDirEdge τ v u = true
              · left
                by_contra hne
                exact hNoDupDir τ hτ_mem τ_pos hτ_pos_mem hne v u ⟨hd, hdir_pos⟩
              · right
                have hd' : pbtcTriHasDirEdge τ u v = true := by
                  rw [hsw]
                  cases hc : pbtcTriHasDirEdge τ v u
                  · rfl
                  · exact absurd hc hd
                by_contra hne
                exact hNoDupDir τ hτ_mem τ_neg hτ_neg_mem hne u v ⟨hd', hdir_neg⟩
            · rintro (hEq | hEq)
              · obtain ⟨hv_p, hu_p, _⟩ := (hTriLaws τ_pos (hOriCard3 τ_pos hτ_pos_mem)).1 v u hdir_pos
                rw [hEq]
                exact ⟨⟨hτ_pos_mem, hv_p⟩, hu_p⟩
              · obtain ⟨hu_n, hv_n, _⟩ := (hTriLaws τ_neg (hOriCard3 τ_neg hτ_neg_mem)).1 u v hdir_neg
                rw [hEq]
                exact ⟨⟨hτ_neg_mem, hv_n⟩, hu_n⟩
          rw [hori_vu_eq, Finset.sum_pair hpn_ne]
          dsimp only [vSign]
          rw [hdir_pos, hdir_neg_vu, hdir_neg]
          simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_vu]
          rfl
    obtain ⟨τ_prev, hτ_prev_mem, he_prev_sub, hτ_prev_uniq⟩ :=
      hUniqueBdryTri {v_prev, v} he_prev_bdry
    obtain ⟨τ_next, hτ_next_mem, he_next_sub, hτ_next_uniq⟩ :=
      hUniqueBdryTri {v, v_next} he_next_bdry
    have hT_prev : T v_prev =
        (if pbtcTriHasDirEdge τ_prev v_prev v = true then (-1 : ℤ) else 1) := by
      rw [hTFilter v_prev]
      have hSing : ori_v.filter (fun τ => v_prev ∈ pbtcTriFinset τ) = {τ_prev} := by
        ext τ
        simp only [ori_v, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hτ_mem, hv_τ⟩, hvp_τ⟩
          refine (hτ_prev_uniq τ hτ_mem).mp ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact hvp_τ
          · rw [Finset.mem_singleton.mp hz2]; exact hv_τ
        · rintro rfl
          exact ⟨⟨hτ_prev_mem, he_prev_sub (by simp)⟩, he_prev_sub (by simp)⟩
      rw [hSing, Finset.sum_singleton]
      have hsw := (hTriLaws τ_prev (hOriCard3 τ_prev hτ_prev_mem)).2.1
        v_prev (he_prev_sub (by simp)) v (he_prev_sub (by simp)) hv_prev_v
      dsimp only [vSign]
      rw [hsw]
      cases pbtcTriHasDirEdge τ_prev v_prev v <;> simp
    have hT_next : T v_next =
        (if pbtcTriHasDirEdge τ_next v v_next = true then (1 : ℤ) else -1) := by
      rw [hTFilter v_next]
      have hSing : ori_v.filter (fun τ => v_next ∈ pbtcTriFinset τ) = {τ_next} := by
        ext τ
        simp only [ori_v, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hτ_mem, hv_τ⟩, hvn_τ⟩
          refine (hτ_next_uniq τ hτ_mem).mp ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact hv_τ
          · rw [Finset.mem_singleton.mp hz2]; exact hvn_τ
        · rintro rfl
          exact ⟨⟨hτ_next_mem, he_next_sub (by simp)⟩, he_next_sub (by simp)⟩
      rw [hSing, Finset.sum_singleton]
      have hsw := (hTriLaws τ_next (hOriCard3 τ_next hτ_next_mem)).2.1
        v (he_next_sub (by simp)) v_next (he_next_sub (by simp)) hv_next_v.symm
      dsimp only [vSign]
      rw [hsw]
      cases pbtcTriHasDirEdge τ_next v v_next <;> simp
    have hSumPN : T v_prev + T v_next = 0 := by
      rw [← Finset.sum_pair hv_prev_next,
          Finset.sum_subset (Finset.subset_univ _) hTZeroOut]
      exact hDoubleZero_v
    rw [hT_prev, hT_next] at hSumPN
    have hBoolEq : pbtcTriHasDirEdge τ_prev v_prev v = pbtcTriHasDirEdge τ_next v v_next := by
      cases b1 : pbtcTriHasDirEdge τ_prev v_prev v <;>
        cases b2 : pbtcTriHasDirEdge τ_next v v_next
      · rfl
      · rw [b1, b2] at hSumPN; norm_num at hSumPN
      · rw [b1, b2] at hSumPN; norm_num at hSumPN
      · rfl
    obtain ⟨hFwd_prev, hRev_prev⟩ := hBdryDirIff {v_prev, v} he_prev_bdry
      v_prev (by simp) v (by simp) hv_prev_v τ_prev hτ_prev_mem hτ_prev_uniq
    obtain ⟨hFwd_next, hRev_next⟩ := hBdryDirIff {v, v_next} he_next_bdry
      v (by simp) v_next (by simp) hv_next_v.symm τ_next hτ_next_mem hτ_next_uniq
    rw [hcyc_eq1]
    exact ⟨hFwd_prev.trans (by rw [hBoolEq]; exact hFwd_next.symm),
           hRev_prev.trans (by rw [hBoolEq]; exact hRev_next.symm)⟩

  
  have h0_lt : 0 < M := hM_pos
  have h1_lt : 1 < M := by omega
  have he₀_bdry : ({cyc[0]'h0_lt, cyc[(0 + 1) % M]'(Nat.mod_lt _ hM_pos)} :
      Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX :=
    hCycBdry ⟨0, h0_lt⟩
  have h01_ne : cyc[0]'h0_lt ≠ cyc[(0 + 1) % M]'(Nat.mod_lt _ hM_pos) := by
    have hmod01 : (0 + 1) % M = 1 := Nat.mod_eq_of_lt h1_lt
    intro heq
    have hinj := (hNodupCyc.getElem_inj_iff (i := 0) (j := (0 + 1) % M)).mp heq
    omega
  obtain ⟨τ₀, hτ₀_mem, _, hτ₀_uniq⟩ := hUniqueBdryTri _ he₀_bdry
  obtain ⟨hFwd₀, hRev₀⟩ := hBdryDirIff _ he₀_bdry
    (cyc[0]'h0_lt) (by simp) (cyc[(0 + 1) % M]'(Nat.mod_lt _ hM_pos)) (by simp)
    h01_ne τ₀ hτ₀_mem hτ₀_uniq
  cases hb₀ : pbtcTriHasDirEdge τ₀ (cyc[0]'h0_lt) (cyc[(0 + 1) % M]'(Nat.mod_lt _ hM_pos))
  · right
    have hBaseRev : ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
        (cyc[(0 + 1) % M]'(Nat.mod_lt _ hM_pos)) (cyc[0]'h0_lt) = true :=
      hRev₀.mpr hb₀
    have hAllRev : ∀ r : ℕ, ∀ hr : r < M,
        ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
          (cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos)) (cyc[r]'hr) = true := by
      intro r
      induction r with
      | zero => intro _; exact hBaseRev
      | succ r ih =>
          intro hr1
          exact (hStepCoh r hr1).2.mp (ih (Nat.lt_of_succ_lt hr1))
    intro k
    exact hAllRev k.val k.isLt
  · left
    have hBaseFwd : ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
        (cyc[0]'h0_lt) (cyc[(0 + 1) % M]'(Nat.mod_lt _ hM_pos)) = true :=
      hFwd₀.mpr hb₀
    have hAllFwd : ∀ r : ℕ, ∀ hr : r < M,
        ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
          (cyc[r]'hr) (cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos)) = true := by
      intro r
      induction r with
      | zero => intro _; exact hBaseFwd
      | succ r ih =>
          intro hr1
          exact (hStepCoh r hr1).1.mp (ih (Nat.lt_of_succ_lt hr1))
    intro k
    exact hAllFwd k.val k.isLt


theorem cut2sh_co_delta_y2_cocycle_and_bdry_winding_ne_zero : ∀ (K : ZHCombMan3) (y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      (∀ t ∈ K.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3,
          y₂_K (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (m_t u))) →
      ∃ δ_y₂ : Fin K.n → Fin K.n → ℝ,
        (∀ u v : Fin K.n, δ_y₂ v u = - δ_y₂ u v) ∧
        (∀ a b c : Fin K.n,
          (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
          δ_y₂ a b + δ_y₂ b c + δ_y₂ c a = 0) ∧
        (∀ u v : Fin K.n,
          (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t) →
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            y₂_K ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ)) =
              y₂_K (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * δ_y₂ u v)) ∧
        (∀ (cyc : List (Fin K.n)) (B : Set (Fin K.n → ℝ)),
          3 ≤ cyc.length →
          cyc.Nodup →
          Set.InjOn y₂_K B →
          (∀ k : Fin cyc.length,
            let u := cyc[k.val]'k.isLt
            let v := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t) ∧
            simplexCarrier K.n {u, v} ⊆ B) →
          (∑ k : Fin cyc.length,
            δ_y₂ (cyc[k.val]'k.isLt)
              (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ≠ 0) :=
by
  intro K y₂_K _hCard4 hm_ex
  let u_std : Fin 4 → R3 :=
    ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
      BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
  let tetVert (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : Fin 4 → Fin K.n :=
    ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  have hu_std : ∀ j : Fin 4, u_std j ∈ stdTetSet3 := by
    intro j
    fin_cases j <;>
      change 0 ≤ (u_std _) 0 ∧ 0 ≤ (u_std _) 1 ∧ 0 ≤ (u_std _) 2 ∧
        (u_std _) 0 + (u_std _) 1 + (u_std _) 2 ≤ 1 <;>
      simp [u_std, BraidClosure.mkR3]
  have hStdTet_conv : ∀ {p q : R3} {s : ℝ},
      p ∈ stdTetSet3 → q ∈ stdTetSet3 → s ∈ Set.Icc (0 : ℝ) 1 →
      (1 - s) • p + s • q ∈ stdTetSet3 := by
    rintro p q s ⟨hp0, hp1, hp2, hpsum⟩ ⟨hq0, hq1, hq2, hqsum⟩ ⟨hs0, hs1⟩
    have h1s : 0 ≤ 1 - s := by linarith
    change 0 ≤ ((1 - s) • p + s • q) 0 ∧ 0 ≤ ((1 - s) • p + s • q) 1 ∧
      0 ≤ ((1 - s) • p + s • q) 2 ∧
      ((1 - s) • p + s • q) 0 + ((1 - s) • p + s • q) 1 + ((1 - s) • p + s • q) 2 ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hEmbed_std : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (j : Fin 4),
      zhStdTetEmbed K.n t (u_std j) = Pi.single (tetVert t j) (1 : ℝ) := by
    intro t j
    ext w
    fin_cases j <;> simp [zhStdTetEmbed, zhTetBaryComb, u_std, tetVert, BraidClosure.mkR3]
  have hEmbed_conv : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (p q : R3) (s : ℝ),
      zhStdTetEmbed K.n t ((1 - s) • p + s • q) =
        (1 - s) • zhStdTetEmbed K.n t p + s • zhStdTetEmbed K.n t q := by
    intro t p q s
    ext w
    simp [zhStdTetEmbed, zhTetBaryComb, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hMem_tet : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (x : Fin K.n),
      x ∈ zhTetFinset t ↔ ∃ j : Fin 4, tetVert t j = x := by
    intro t x
    constructor
    · intro hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [zhTetFinset, tetVert]
  let P (u v : Fin K.n) (d : ℝ) : Prop :=
    ∃ t ∈ K.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
      (∀ p ∈ stdTetSet3, ∀ q ∈ stdTetSet3, |m_t p - m_t q| < 1 / 8) ∧
      (∀ p ∈ stdTetSet3, y₂_K (zhStdTetEmbed K.n t p) = QuotientAddGroup.mk (m_t p)) ∧
      ∃ i j : Fin 4, tetVert t i = u ∧ tetVert t j = v ∧ d = m_t (u_std j) - m_t (u_std i)
  have hP_uniq : ∀ u v : Fin K.n, ∀ d₁ d₂ : ℝ, P u v d₁ → P u v d₂ → d₁ = d₂ := by
    rintro u v d₁ d₂
      ⟨t₁, _, m₁, hbd₁, heq₁, i₁, j₁, hi₁, hj₁, hd₁⟩
      ⟨t₂, _, m₂, hbd₂, heq₂, i₂, j₂, hi₂, hj₂, hd₂⟩
    have hmk₁ : (QuotientAddGroup.mk d₁ : AddCircle (1 : ℝ)) =
        y₂_K (Pi.single v (1 : ℝ)) - y₂_K (Pi.single u (1 : ℝ)) := by
      rw [hd₁, QuotientAddGroup.mk_sub, ← heq₁ _ (hu_std j₁), ← heq₁ _ (hu_std i₁),
        hEmbed_std, hEmbed_std, hj₁, hi₁]
    have hmk₂ : (QuotientAddGroup.mk d₂ : AddCircle (1 : ℝ)) =
        y₂_K (Pi.single v (1 : ℝ)) - y₂_K (Pi.single u (1 : ℝ)) := by
      rw [hd₂, QuotientAddGroup.mk_sub, ← heq₂ _ (hu_std j₂), ← heq₂ _ (hu_std i₂),
        hEmbed_std, hEmbed_std, hj₂, hi₂]
    have hsub_zero : ((d₁ - d₂ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hmk₁, hmk₂, sub_self]
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub_zero
    rw [zsmul_one] at hz
    have h1 : |d₁| < 1 / 8 := by rw [hd₁]; exact hbd₁ _ (hu_std j₁) _ (hu_std i₁)
    have h2 : |d₂| < 1 / 8 := by rw [hd₂]; exact hbd₂ _ (hu_std j₂) _ (hu_std i₂)
    rcases abs_lt.mp h1 with ⟨h1_lo, h1_hi⟩
    rcases abs_lt.mp h2 with ⟨h2_lo, h2_hi⟩
    have hz_lo : ((-1 : ℤ) : ℝ) < (z : ℝ) := by norm_num; linarith
    have hz_hi : (z : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
    have hz_lo' : (-1 : ℤ) < z := Int.cast_lt.mp hz_lo
    have hz_hi' : z < (1 : ℤ) := Int.cast_lt.mp hz_hi
    have hz0 : z = 0 := by omega
    rw [hz0, Int.cast_zero] at hz
    linarith
  have hP_symm : ∀ {u v : Fin K.n} {d : ℝ}, P u v d → P v u (-d) := by
    rintro u v d ⟨t, ht, m_t, hbd, heq, i, j, hi, hj, hd⟩
    exact ⟨t, ht, m_t, hbd, heq, j, i, hj, hi, by linarith⟩
  let δ_y₂ : Fin K.n → Fin K.n → ℝ := fun u v =>
    @dite ℝ (∃ d : ℝ, P u v d) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => 0)
  have hDelta_eq : ∀ {u v : Fin K.n} {d : ℝ}, P u v d → δ_y₂ u v = d := by
    intro u v d hP
    have hex : ∃ d' : ℝ, P u v d' := ⟨d, hP⟩
    dsimp only [δ_y₂]
    simp only [hex, ↓reduceDIte]
    exact hP_uniq u v _ d (Classical.choose_spec hex) hP
  have hSkew : ∀ u v : Fin K.n, δ_y₂ v u = - δ_y₂ u v := by
    intro u v
    by_cases hex : ∃ d : ℝ, P u v d
    · rcases hex with ⟨d, hP⟩
      rw [hDelta_eq hP, hDelta_eq (hP_symm hP)]
    · have hex' : ¬ ∃ d' : ℝ, P v u d' := fun ⟨d', hP'⟩ => hex ⟨-d', hP_symm hP'⟩
      dsimp only [δ_y₂]
      simp only [hex, hex', ↓reduceDIte, neg_zero]
  have hCocyc : ∀ a b c : Fin K.n,
      (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
      δ_y₂ a b + δ_y₂ b c + δ_y₂ c a = 0 := by
    rintro a b c ⟨t, ht, habc⟩
    obtain ⟨m_t, hbd, heq⟩ := hm_ex t ht
    obtain ⟨ia, hia⟩ := (hMem_tet t a).mp (habc (by simp))
    obtain ⟨ib, hib⟩ := (hMem_tet t b).mp (habc (by simp))
    obtain ⟨ic, hic⟩ := (hMem_tet t c).mp (habc (by simp))
    have h1 := hDelta_eq ⟨t, ht, m_t, hbd, heq, ia, ib, hia, hib, rfl⟩
    have h2 := hDelta_eq ⟨t, ht, m_t, hbd, heq, ib, ic, hib, hic, rfl⟩
    have h3 := hDelta_eq ⟨t, ht, m_t, hbd, heq, ic, ia, hic, hia, rfl⟩
    linarith
  have hSegAff : ∀ u v : Fin K.n,
      (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        y₂_K ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ)) =
          y₂_K (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * δ_y₂ u v) := by
    rintro u v ⟨t, ht, hu, hv⟩ s hs
    obtain ⟨m_t, hbd, heq⟩ := hm_ex t ht
    obtain ⟨i, hi⟩ := (hMem_tet t u).mp hu
    obtain ⟨j, hj⟩ := (hMem_tet t v).mp hv
    have hd : δ_y₂ u v = m_t (u_std j) - m_t (u_std i) :=
      hDelta_eq ⟨t, ht, m_t, hbd, heq, i, j, hi, hj, rfl⟩
    let p : R3 := (1 - s) • u_std i + s • u_std j
    have hp_mem : p ∈ stdTetSet3 := hStdTet_conv (hu_std i) (hu_std j) hs
    have hp_emb : zhStdTetEmbed K.n t p =
        (1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ) := by
      dsimp only [p]
      rw [hEmbed_conv, hEmbed_std, hEmbed_std, hi, hj]
    have hp_aff : m_t p = m_t (u_std i) + s * δ_y₂ u v := by
      have hcomb : m_t p = (1 - s) • m_t (u_std i) + s • m_t (u_std j) :=
        Convex.combo_affine_apply (by ring)
      simp only [smul_eq_mul] at hcomb
      rw [hcomb, hd]
      ring
    calc y₂_K ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ))
        = y₂_K (zhStdTetEmbed K.n t p) := by rw [hp_emb]
      _ = QuotientAddGroup.mk (m_t p) := heq p hp_mem
      _ = QuotientAddGroup.mk (m_t (u_std i) + s * δ_y₂ u v) := by rw [hp_aff]
      _ = QuotientAddGroup.mk (m_t (u_std i)) + QuotientAddGroup.mk (s * δ_y₂ u v) := by
          rw [QuotientAddGroup.mk_add]
      _ = y₂_K (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * δ_y₂ u v) := by
          rw [← heq (u_std i) (hu_std i), hEmbed_std, hi]
  refine ⟨δ_y₂, hSkew, hCocyc, hSegAff, ?_⟩
  intro cyc B hLen hNodup hInjB hEdges hSum0
  let M : ℕ := cyc.length
  have hM_pos : 0 < M := by omega
  let vOf (j : ℕ) (hj : j < M) : Fin K.n := cyc[j]'hj
  let vNext (j : ℕ) (hj : j < M) : Fin K.n := cyc[(j + 1) % M]'(Nat.mod_lt _ hM_pos)
  let d_step (k : Fin M) : ℝ := δ_y₂ (vOf k.val k.isLt) (vNext k.val k.isLt)
  let g_tilde (t : ℝ) : ℝ :=
    ∑ k : Fin M, min (1 : ℝ) (max (0 : ℝ) (t - (k.val : ℝ))) * d_step k
  have hCont_g : Continuous g_tilde :=
    continuous_finsetSum Finset.univ (fun k _ =>
      (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))).mul
        continuous_const)
  have hg0 : g_tilde 0 = 0 := by
    dsimp only [g_tilde]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have hk0 : (0 : ℝ) - (k.val : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
    rw [max_eq_left hk0, min_eq_right zero_le_one, zero_mul]
  have hgM : g_tilde (M : ℝ) = ∑ k : Fin M, d_step k := by
    dsimp only [g_tilde]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hkM : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ (M : ℝ) - (k.val : ℝ)),
      min_eq_left (by linarith : (1 : ℝ) ≤ (M : ℝ) - (k.val : ℝ)), one_mul]
  have hg_seg : ∀ (j : ℕ) (hj : j < M) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      g_tilde ((j : ℝ) + α) = g_tilde (j : ℝ) + α * d_step ⟨j, hj⟩ := by
    intro j hj α ⟨hα0, hα1⟩
    have hpt : ∀ k : Fin M,
        min (1 : ℝ) (max (0 : ℝ) ((j : ℝ) + α - (k.val : ℝ))) * d_step k =
        min (1 : ℝ) (max (0 : ℝ) ((j : ℝ) - (k.val : ℝ))) * d_step k +
          (if k = ⟨j, hj⟩ then α * d_step k else 0) := by
      intro k
      rcases lt_trichotomy k.val j with hlt | heq | hgt
      · have hne : k ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        have hkj : (k.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        simp only [hne, ↓reduceIte, add_zero]
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ (j : ℝ) + α - (k.val : ℝ)),
          min_eq_left (by linarith : (1 : ℝ) ≤ (j : ℝ) + α - (k.val : ℝ)),
          max_eq_right (by linarith : (0 : ℝ) ≤ (j : ℝ) - (k.val : ℝ)),
          min_eq_left (by linarith : (1 : ℝ) ≤ (j : ℝ) - (k.val : ℝ))]
      · have hk_eq : k = ⟨j, hj⟩ := Fin.ext heq
        simp only [hk_eq, ↓reduceIte]
        have hsub1 : (j : ℝ) + α - (j : ℝ) = α := by ring
        have hsub0 : (j : ℝ) - (j : ℝ) = 0 := by ring
        rw [hsub1, hsub0, max_eq_right hα0, min_eq_right hα1,
          max_self, min_eq_right zero_le_one, zero_mul, zero_add]
      · have hne : k ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
        have hjk : (j : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        simp only [hne, ↓reduceIte, add_zero]
        rw [max_eq_left (by linarith : (j : ℝ) + α - (k.val : ℝ) ≤ 0),
          min_eq_right zero_le_one,
          max_eq_left (by linarith : (j : ℝ) - (k.val : ℝ) ≤ 0),
          min_eq_right zero_le_one]
    dsimp only [g_tilde]
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hVert_y2 : ∀ (j : ℕ) (hj : j < M),
      y₂_K (Pi.single (vOf j hj) (1 : ℝ)) =
        y₂_K (Pi.single (vOf 0 hM_pos) (1 : ℝ)) + QuotientAddGroup.mk (g_tilde (j : ℝ)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hv0 : vOf 0 hj = vOf 0 hM_pos := rfl
      rw [hv0, Nat.cast_zero, hg0, QuotientAddGroup.mk_zero, add_zero]
    | succ j ih =>
      intro hj1
      have hj : j < M := Nat.lt_of_succ_lt hj1
      have hv_step : vOf (j + 1) hj1 = vNext j hj := by
        dsimp only [vOf, vNext]
        congr 1
        exact (Nat.mod_eq_of_lt hj1).symm
      have hseg1 := hSegAff (vOf j hj) (vNext j hj) (hEdges ⟨j, hj⟩).1 1 ⟨zero_le_one, le_rfl⟩
      simp only [sub_self, zero_smul, one_smul, zero_add, one_mul] at hseg1
      rw [hv_step, hseg1, ih hj, add_assoc, ← QuotientAddGroup.mk_add]
      congr 2
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast, hg_seg j hj 1 ⟨zero_le_one, le_rfl⟩, one_mul]
  have hv_ne : ∀ (j : ℕ) (hj : j < M), vOf j hj ≠ vNext j hj := by
    intro j hj hEq
    have hij : j = (j + 1) % M := hNodup.getElem_inj_iff.mp hEq
    by_cases h1 : j + 1 < M
    · rw [Nat.mod_eq_of_lt h1] at hij; omega
    · have hM_eq : j + 1 = M := by omega
      rw [hM_eq, Nat.mod_self] at hij; omega
  have hSeg_eval : ∀ (u v i : Fin K.n) (α : ℝ),
      ((1 - α) • (Pi.single u (1 : ℝ) : Fin K.n → ℝ) +
        α • (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) i =
        (if i = u then 1 - α else 0) + (if i = v then α else 0) := by
    intro u v i α
    by_cases hiu : i = u <;> by_cases hiv : i = v <;> simp [Pi.single_apply, hiu, hiv]
  let γ_cyc (t : ℝ) : Fin K.n → ℝ :=
    let j : ℕ := (Int.floor t).toNat
    if hj : j < M then
      let α : ℝ := t - (j : ℝ)
      (1 - α) • (Pi.single (vOf j hj) (1 : ℝ) : Fin K.n → ℝ) +
        α • (Pi.single (vNext j hj) (1 : ℝ) : Fin K.n → ℝ)
    else 0
  have hDecomp : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (M : ℝ) →
      ∃ (j : ℕ) (hj : j < M) (α : ℝ),
        0 ≤ α ∧ α < 1 ∧ t = (j : ℝ) + α ∧
        γ_cyc t = (1 - α) • (Pi.single (vOf j hj) (1 : ℝ) : Fin K.n → ℝ) +
                  α • (Pi.single (vNext j hj) (1 : ℝ) : Fin K.n → ℝ) := by
    rintro t ⟨ht0, htM⟩
    let j : ℕ := (Int.floor t).toNat
    have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hj_int : (j : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
    have hj_real : (j : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hj_int
    have hfl_lt : Int.floor t < (M : ℤ) := Int.floor_lt.mpr htM
    have hj : j < M := by omega
    let α : ℝ := t - (j : ℝ)
    have hα0 : 0 ≤ α := by dsimp only [α]; rw [hj_real]; linarith [Int.floor_le t]
    have hα1 : α < 1 := by dsimp only [α]; rw [hj_real]; linarith [Int.lt_floor_add_one t]
    refine ⟨j, hj, α, hα0, hα1, by dsimp only [α]; ring, ?_⟩
    dsimp only [γ_cyc]
    split_ifs with hj'
    · rfl
    · exact absurd hj hj'
  have hγ_memB : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (M : ℝ) → γ_cyc t ∈ B := by
    intro t ht
    obtain ⟨j, hj, α, hα0, hα1, _, hγ_eq⟩ := hDecomp ht
    rw [hγ_eq]
    apply (hEdges ⟨j, hj⟩).2
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hSeg_eval]
      split_ifs <;> linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hSeg_eval]
      dsimp only [vOf, vNext, M]
      simp only [hi.1, hi.2, ↓reduceIte, add_zero]
  have hy2_γ : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (M : ℝ) →
      y₂_K (γ_cyc t) =
        y₂_K (Pi.single (vOf 0 hM_pos) (1 : ℝ)) + QuotientAddGroup.mk (g_tilde t) := by
    intro t ht
    obtain ⟨j, hj, α, hα0, hα1, ht_eq, hγ_eq⟩ := hDecomp ht
    rw [hγ_eq, ht_eq, hSegAff _ _ (hEdges ⟨j, hj⟩).1 α ⟨hα0, le_of_lt hα1⟩,
      hVert_y2 j hj, add_assoc, ← QuotientAddGroup.mk_add,
      ← hg_seg j hj α ⟨hα0, le_of_lt hα1⟩]
  have hInj_γ : Set.InjOn γ_cyc (Set.Ico (0 : ℝ) (M : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    obtain ⟨j₁, hj₁, α₁, _, hα₁1, ht₁_eq, hγ₁_eq⟩ := hDecomp ht₁
    obtain ⟨j₂, hj₂, α₂, _, hα₂1, ht₂_eq, hγ₂_eq⟩ := hDecomp ht₂
    let u₁ := vOf j₁ hj₁
    let v₁ := vNext j₁ hj₁
    let u₂ := vOf j₂ hj₂
    let v₂ := vNext j₂ hj₂
    have heval₁_u₁ : γ_cyc t₁ u₁ = 1 - α₁ := by
      rw [hγ₁_eq, hSeg_eval]
      dsimp only [u₁]
      simp only [↓reduceIte, hv_ne j₁ hj₁, add_zero]
    have heval₂_u₂ : γ_cyc t₂ u₂ = 1 - α₂ := by
      rw [hγ₂_eq, hSeg_eval]
      dsimp only [u₂]
      simp only [↓reduceIte, hv_ne j₂ hj₂, add_zero]
    have hu₁_in : u₁ = u₂ ∨ u₁ = v₂ := by
      by_contra hnot
      rw [not_or] at hnot
      have hzero : γ_cyc t₂ u₁ = 0 := by
        rw [hγ₂_eq, hSeg_eval]
        dsimp only [u₂, v₂] at hnot
        simp only [hnot.1, hnot.2, ↓reduceIte, add_zero]
      rw [← hEq, heval₁_u₁] at hzero
      linarith
    have hu₂_in : u₂ = u₁ ∨ u₂ = v₁ := by
      by_contra hnot
      rw [not_or] at hnot
      have hzero : γ_cyc t₁ u₂ = 0 := by
        rw [hγ₁_eq, hSeg_eval]
        dsimp only [u₁, v₁] at hnot
        simp only [hnot.1, hnot.2, ↓reduceIte, add_zero]
      rw [hEq, heval₂_u₂] at hzero
      linarith
    by_cases hu12 : u₁ = u₂
    · have hj12 : j₁ = j₂ := hNodup.getElem_inj_iff.mp hu12
      have hval_eq : γ_cyc t₁ u₁ = γ_cyc t₂ u₂ := by rw [hEq, hu12]
      rw [heval₁_u₁, heval₂_u₂] at hval_eq
      rw [ht₁_eq, ht₂_eq, hj12]
      linarith
    · have hu1v2 : u₁ = v₂ := hu₁_in.resolve_left hu12
      have hu2v1 : u₂ = v₁ := hu₂_in.resolve_left (Ne.symm hu12)
      have hj1_mod : j₁ = (j₂ + 1) % M := hNodup.getElem_inj_iff.mp hu1v2
      have hj2_mod : j₂ = (j₁ + 1) % M := hNodup.getElem_inj_iff.mp hu2v1
      exfalso
      by_cases c1 : j₁ + 1 < M <;> by_cases c2 : j₂ + 1 < M
      · rw [Nat.mod_eq_of_lt c1] at hj2_mod
        rw [Nat.mod_eq_of_lt c2] at hj1_mod
        omega
      · rw [Nat.mod_eq_of_lt c1] at hj2_mod
        have hM2 : j₂ + 1 = M := by omega
        rw [hM2, Nat.mod_self] at hj1_mod
        omega
      · have hM1 : j₁ + 1 = M := by omega
        rw [hM1, Nat.mod_self] at hj2_mod
        rw [Nat.mod_eq_of_lt c2] at hj1_mod
        omega
      · have hM1 : j₁ + 1 = M := by omega
        rw [hM1, Nat.mod_self] at hj2_mod
        omega
  have hInj_g : Set.InjOn g_tilde (Set.Ico (0 : ℝ) (M : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hg_eq
    have hy_eq : y₂_K (γ_cyc t₁) = y₂_K (γ_cyc t₂) := by
      rw [hy2_γ ht₁, hy2_γ ht₂, hg_eq]
    exact hInj_γ ht₁ ht₂ (hInjB (hγ_memB ht₁) (hγ_memB ht₂) hy_eq)
  have hgM_eq_g0 : g_tilde (M : ℝ) = g_tilde 0 := by
    rw [hgM, hg0]
    exact hSum0
  have h0_Ico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) :=
    ⟨le_rfl, by exact_mod_cast hM_pos⟩
  have h1_Ico : (1 : ℝ) ∈ Set.Ico (0 : ℝ) (M : ℝ) :=
    ⟨zero_le_one, by exact_mod_cast (show 1 < M by omega)⟩
  have hne01 : g_tilde 1 ≠ g_tilde 0 := by
    intro hEq01
    have h10 : (1 : ℝ) = 0 := hInj_g h1_Ico h0_Ico hEq01
    norm_num at h10
  let μ : ℝ := (g_tilde 0 + g_tilde 1) / 2
  have hμ_ne0 : μ ≠ g_tilde 0 := by
    intro h; dsimp only [μ] at h; exact hne01 (by linarith)
  have hμ_ne1 : μ ≠ g_tilde 1 := by
    intro h; dsimp only [μ] at h; exact hne01 (by linarith)
  have hμ_uIcc1 : μ ∈ Set.uIcc (g_tilde 0) (g_tilde 1) := by
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne hne01 with hlt | hgt
    · right; dsimp only [μ]; exact ⟨by linarith, by linarith⟩
    · left; dsimp only [μ]; exact ⟨by linarith, by linarith⟩
  have hμ_uIcc2 : μ ∈ Set.uIcc (g_tilde 1) (g_tilde (M : ℝ)) := by
    rw [hgM_eq_g0, Set.uIcc_comm]
    exact hμ_uIcc1
  obtain ⟨t₁, ht₁_uIcc, ht₁_eq⟩ :=
    intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hCont_g.continuousOn hμ_uIcc1
  rw [Set.uIcc_of_le zero_le_one] at ht₁_uIcc
  obtain ⟨t₂, ht₂_uIcc, ht₂_eq⟩ :=
    intermediate_value_uIcc (a := (1 : ℝ)) (b := (M : ℝ)) hCont_g.continuousOn hμ_uIcc2
  rw [Set.uIcc_of_le (by exact_mod_cast (show 1 ≤ M by omega))] at ht₂_uIcc
  have ht₁_ne0 : t₁ ≠ 0 := by rintro rfl; exact hμ_ne0 ht₁_eq.symm
  have ht₁_ne1 : t₁ ≠ 1 := by rintro rfl; exact hμ_ne1 ht₁_eq.symm
  have ht₂_ne1 : t₂ ≠ 1 := by rintro rfl; exact hμ_ne1 ht₂_eq.symm
  have ht₂_neM : t₂ ≠ (M : ℝ) := by
    rintro rfl; exact hμ_ne0 (by rw [← ht₂_eq, hgM_eq_g0])
  have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁_uIcc.2 ht₁_ne1
  have ht₂_gt1 : 1 < t₂ := lt_of_le_of_ne ht₂_uIcc.1 ht₂_ne1.symm
  have ht₂_ltM : t₂ < (M : ℝ) := lt_of_le_of_ne ht₂_uIcc.2 ht₂_neM
  have ht₁_Ico : t₁ ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨ht₁_uIcc.1, by linarith⟩
  have ht₂_Ico : t₂ ∈ Set.Ico (0 : ℝ) (M : ℝ) := ⟨by linarith, ht₂_ltM⟩
  have ht12 : t₁ = t₂ := hInj_g ht₁_Ico ht₂_Ico (ht₁_eq.trans ht₂_eq.symm)
  linarith


theorem cut2sh_co_surf_comps_and_stokes_bdry_dichotomy : ∀ (K : ZHCombMan3) (X₀ : Finset (Fin K.n))
      (cyc_m cyc_p : List (Fin K.n))
      (oriTris : List (Fin K.n × Fin K.n × Fin K.n))
      (δ_y₂ : Fin K.n → Fin K.n → ℝ),
      let trisX := fc1SurfTris K X₀
      let E_m := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_m.toFinset)
      let E_p := (surf2BdryEdges K.n trisX).filter (fun e => e ⊆ cyc_p.toFinset)
      surf2Verts K.n trisX = X₀ →
      trisX.Nodup →
      oriTris.map pbtcTriFinset = trisX →
      3 ≤ cyc_m.length →
      cyc_m.Nodup →
      3 ≤ cyc_p.length →
      cyc_p.Nodup →
      surf2BdryEdges K.n trisX = E_m ∪ E_p →
      (∀ v : Fin K.n, v ∈ cyc_m ↔ ∃ e ∈ E_m, v ∈ e) →
      (∀ v : Fin K.n, v ∈ cyc_p ↔ ∃ e ∈ E_p, v ∈ e) →
      (∀ k : Fin cyc_m.length,
        ({cyc_m[k.val]'k.isLt,
          cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K.n)) ∈ E_m) →
      (∀ k : Fin cyc_p.length,
        ({cyc_p[k.val]'k.isLt,
          cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K.n)) ∈ E_p) →
      E_m.card = cyc_m.length →
      E_p.card = cyc_p.length →
      (∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris, τ₁ ≠ τ₂ → ∀ a b : Fin K.n,
        ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) →
      (∀ e ∈ surf2Edges K.n trisX, e ∉ surf2BdryEdges K.n trisX →
        ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ a b = true) →
      ((∀ k : Fin cyc_m.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc_m[k.val]'k.isLt)
            (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
       (∀ k : Fin cyc_m.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
            (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (cyc_m[k.val]'k.isLt) = true)) →
      ((∀ k : Fin cyc_p.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc_p[k.val]'k.isLt)
            (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
       (∀ k : Fin cyc_p.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
            (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (cyc_p[k.val]'k.isLt) = true)) →
      (∀ u v : Fin K.n, δ_y₂ v u = - δ_y₂ u v) →
      (∀ τ ∈ oriTris, δ_y₂ τ.1 τ.2.1 + δ_y₂ τ.2.1 τ.2.2 + δ_y₂ τ.2.2 τ.1 = 0) →
      (∑ k : Fin cyc_m.length,
        δ_y₂ (cyc_m[k.val]'k.isLt)
          (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ≠ 0 →
      (∑ k : Fin cyc_p.length,
        δ_y₂ (cyc_p[k.val]'k.isLt)
          (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ≠ 0 →
      ∀ C ∈ fc1SurfComps K X₀,
        let trisC := trisX.filter (fun f => decide (f ⊆ C))
        C.Nonempty ∧
        C ⊆ X₀ ∧
        trisC ≠ [] ∧
        surf2Verts K.n trisC = C ∧
        IsSimpleGraphConn C trisC ∧
        (∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C) ∧
        (surf2BdryEdges K.n trisC = ∅ ∨
         (surf2BdryEdges K.n trisC = E_m ∪ E_p ∧ cyc_m.toFinset ⊆ C ∧ cyc_p.toFinset ⊆ C)) :=
by
  intro K X₀ cyc_m cyc_p oriTris δ_y₂ trisX E_m E_p
    hVertsX hNodupX hOriMap hLen_m hNodup_m hLen_p hNodup_p
    hBdryUnion _hMem_m _hMem_p hCycEdge_m hCycEdge_p hCard_m hCard_p
    hNoDupDir hIntDir hCoh_m hCoh_p hSkew hCocyc hWind_m hWind_p
    C hC trisC

  have hTriSubCard : ∀ f ∈ trisX, f ⊆ X₀ ∧ f.card = 3 := by
    intro f hf
    dsimp only [trisX, fc1SurfTris] at hf
    exact Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)

  obtain ⟨v₀, hv₀_X₀, hv₀_eq⟩ := Finset.mem_image.mp hC
  have hMemC : ∀ u : Fin K.n,
      u ∈ C ↔ u ∈ X₀ ∧ Relation.ReflTransGen (fc1SurfAdj trisX) v₀ u := by
    intro u
    rw [← hv₀_eq]
    exact @Finset.mem_filter _ _ (Classical.decPred _) X₀ u

  have hv₀_C : v₀ ∈ C := (hMemC v₀).mpr ⟨hv₀_X₀, Relation.ReflTransGen.refl⟩
  have hC_ne : C.Nonempty := ⟨v₀, hv₀_C⟩
  have hC_sub : C ⊆ X₀ := fun u hu => ((hMemC u).mp hu).1

  have hTrap : ∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C := by
    rintro f hf ⟨u, hu⟩ w hw
    rcases Finset.mem_inter.mp hu with ⟨hu_f, hu_C⟩
    have hu_path : Relation.ReflTransGen (fc1SurfAdj trisX) v₀ u := ((hMemC u).mp hu_C).2
    have hw_X₀ : w ∈ X₀ := (hTriSubCard f hf).1 hw
    exact (hMemC w).mpr ⟨hw_X₀, Relation.ReflTransGen.tail hu_path ⟨f, hf, hu_f, hw⟩⟩

  have hVertTriC : ∀ u ∈ C, ∃ f ∈ trisC, u ∈ f := by
    intro u hu
    have hu_vertsX : u ∈ surf2Verts K.n trisX := by
      rw [hVertsX]
      exact hC_sub hu
    rcases Finset.mem_filter.mp hu_vertsX with ⟨_, f, hf_X, hu_f⟩
    have hf_sub : f ⊆ C := hTrap f hf_X ⟨u, Finset.mem_inter.mpr ⟨hu_f, hu⟩⟩
    exact ⟨f, List.mem_filter.mpr ⟨hf_X, decide_eq_true hf_sub⟩, hu_f⟩

  have htrisC_ne : trisC ≠ [] := by
    obtain ⟨f₀, hf₀, _⟩ := hVertTriC v₀ hv₀_C
    exact List.ne_nil_of_mem hf₀

  have hVertsC : surf2Verts K.n trisC = C := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_filter.mp hu with ⟨_, f, hf_C, hu_f⟩
      exact (of_decide_eq_true (List.mem_filter.mp hf_C).2) hu_f
    · intro hu
      obtain ⟨f, hf_C, hu_f⟩ := hVertTriC u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf_C, hu_f⟩

  have hRTG_symm : ∀ {L : List (Finset (Fin K.n))} {a b : Fin K.n},
      Relation.ReflTransGen (fc1SurfAdj L) a b →
      Relation.ReflTransGen (fc1SurfAdj L) b a := by
    intro L a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h_yz ih =>
      rcases h_yz with ⟨f, hf, hy, hz⟩
      exact Relation.ReflTransGen.head ⟨f, hf, hz, hy⟩ ih

  have hLiftWalk : ∀ {x : Fin K.n},
      Relation.ReflTransGen (fc1SurfAdj trisX) v₀ x →
      x ∈ C ∧ Relation.ReflTransGen (fc1SurfAdj trisC) v₀ x := by
    intro x h
    induction h with
    | refl => exact ⟨hv₀_C, Relation.ReflTransGen.refl⟩
    | tail _ h_yz ih =>
      rcases h_yz with ⟨f, hf_X, hy_f, hz_f⟩
      have hf_sub : f ⊆ C := hTrap f hf_X ⟨_, Finset.mem_inter.mpr ⟨hy_f, ih.1⟩⟩
      have hf_C : f ∈ trisC := List.mem_filter.mpr ⟨hf_X, decide_eq_true hf_sub⟩
      exact ⟨hf_sub hz_f, Relation.ReflTransGen.tail ih.2 ⟨f, hf_C, hy_f, hz_f⟩⟩

  have hConnC : IsSimpleGraphConn C trisC := by
    refine ⟨hC_ne, fun u hu v hv => ?_⟩
    have hu_C : Relation.ReflTransGen (fc1SurfAdj trisC) v₀ u :=
      (hLiftWalk ((hMemC u).mp hu).2).2
    have hv_C : Relation.ReflTransGen (fc1SurfAdj trisC) v₀ v :=
      (hLiftWalk ((hMemC v).mp hv).2).2
    exact Relation.ReflTransGen.trans (hRTG_symm hu_C) hv_C

  have hFilterSubEq : ∀ (e : Finset (Fin K.n)), e.Nonempty → e ⊆ C →
      trisC.filter (fun f => decide (e ⊆ f)) = trisX.filter (fun f => decide (e ⊆ f)) := by
    rintro e ⟨x, hx⟩ he_sub
    dsimp only [trisC]
    rw [List.filter_filter]
    refine List.filter_congr (fun f hf_X => ?_)
    by_cases hef : e ⊆ f
    · have hf_sub : f ⊆ C := hTrap f hf_X ⟨x, Finset.mem_inter.mpr ⟨hef hx, he_sub hx⟩⟩
      simp [hef, hf_sub]
    · simp [hef]

  have hBdryC_iff : ∀ e : Finset (Fin K.n),
      e ∈ surf2BdryEdges K.n trisC ↔ e ∈ surf2BdryEdges K.n trisX ∧ e ⊆ C := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he_edgesC, he_len⟩
      rcases Finset.mem_filter.mp he_edgesC with ⟨_, he_card, f₀, hf₀_C, he_f₀⟩
      have hf₀_X : f₀ ∈ trisX := (List.mem_filter.mp hf₀_C).1
      have hf₀_sub : f₀ ⊆ C := of_decide_eq_true (List.mem_filter.mp hf₀_C).2
      have he_sub : e ⊆ C := Finset.Subset.trans he_f₀ hf₀_sub
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      have he_edgesX : e ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_X, he_f₀⟩
      rw [hFilterSubEq e he_ne he_sub] at he_len
      exact ⟨Finset.mem_filter.mpr ⟨he_edgesX, he_len⟩, he_sub⟩
    · rintro ⟨he_bdryX, he_sub⟩
      rcases Finset.mem_filter.mp he_bdryX with ⟨he_edgesX, he_len⟩
      rcases Finset.mem_filter.mp he_edgesX with ⟨_, he_card, f₀, hf₀_X, he_f₀⟩
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := he_ne
      have hf₀_sub : f₀ ⊆ C := hTrap f₀ hf₀_X ⟨x, Finset.mem_inter.mpr ⟨he_f₀ hx, he_sub hx⟩⟩
      have hf₀_C : f₀ ∈ trisC := List.mem_filter.mpr ⟨hf₀_X, decide_eq_true hf₀_sub⟩
      have he_edgesC : e ∈ surf2Edges K.n trisC :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₀, hf₀_C, he_f₀⟩
      refine Finset.mem_filter.mpr ⟨he_edgesC, ?_⟩
      rw [hFilterSubEq e ⟨x, hx⟩ he_sub]
      exact he_len

  have hCycleProps : ∀ (cyc : List (Fin K.n)) (E_side : Finset (Finset (Fin K.n))),
      3 ≤ cyc.length →
      cyc.Nodup →
      E_side ⊆ surf2BdryEdges K.n trisX →
      (∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K.n)) ∈ E_side) →
      E_side.card = cyc.length →
      ((cyc.toFinset ∩ C).Nonempty → cyc.toFinset ⊆ C) ∧
      Finset.univ.image (fun k : Fin cyc.length =>
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K.n))) = E_side := by
    intro cyc E_side hLen hNodup hSubBdry hCycEdge hCard
    set M := cyc.length
    have hM_pos : 0 < M := by omega
    let edgeOf : Fin M → Finset (Fin K.n) := fun k =>
      {cyc[k.val]'k.isLt, cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)}
    have hStepAdj : ∀ k : Fin M,
        cyc[k.val]'k.isLt ∈ X₀ ∧
        fc1SurfAdj trisX (cyc[k.val]'k.isLt) (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
      intro k
      have he_bdry : edgeOf k ∈ surf2BdryEdges K.n trisX := hSubBdry (hCycEdge k)
      have he_edges : edgeOf k ∈ surf2Edges K.n trisX := (Finset.mem_filter.mp he_bdry).1
      rcases Finset.mem_filter.mp he_edges with ⟨_, _, f, hf_X, hef⟩
      have hu_f : cyc[k.val]'k.isLt ∈ f := hef (by simp [edgeOf])
      have hv_f : cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) ∈ f := hef (by simp [edgeOf])
      exact ⟨(hTriSubCard f hf_X).1 hu_f, f, hf_X, hu_f, hv_f⟩
    have hWalk0 : ∀ (r : ℕ) (hr : r < M),
        Relation.ReflTransGen (fc1SurfAdj trisX) (cyc[0]'hM_pos) (cyc[r]'hr) := by
      intro r
      induction r with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr1
        have hr : r < M := Nat.lt_of_succ_lt hr1
        have hstep := (hStepAdj ⟨r, hr⟩).2
        have helem : cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos) = cyc[r + 1]'hr1 := by
          simp [Nat.mod_eq_of_lt hr1]
        rw [helem] at hstep
        exact Relation.ReflTransGen.tail (ih hr) hstep
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩ w hw
      rcases Finset.mem_inter.mp hu with ⟨hu_cyc, hu_C⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu_cyc)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
      have hj_X₀ : cyc[j]'hj ∈ X₀ := (hStepAdj ⟨j, hj⟩).1
      have h_v0_i : Relation.ReflTransGen (fc1SurfAdj trisX) v₀ (cyc[i]'hi) :=
        ((hMemC (cyc[i]'hi)).mp hu_C).2
      have h_i_0 : Relation.ReflTransGen (fc1SurfAdj trisX) (cyc[i]'hi) (cyc[0]'hM_pos) :=
        hRTG_symm (hWalk0 i hi)
      have h_0_j : Relation.ReflTransGen (fc1SurfAdj trisX) (cyc[0]'hM_pos) (cyc[j]'hj) :=
        hWalk0 j hj
      exact (hMemC (cyc[j]'hj)).mpr
        ⟨hj_X₀, Relation.ReflTransGen.trans h_v0_i (Relation.ReflTransGen.trans h_i_0 h_0_j)⟩
    · have hInj : Function.Injective edgeOf := by
        intro k₁ k₂ hEq
        have hm1 : cyc[k₁.val]'k₁.isLt ∈ edgeOf k₂ := by
          rw [← hEq]; simp [edgeOf]
        have hm2 : cyc[(k₁.val + 1) % M]'(Nat.mod_lt _ hM_pos) ∈ edgeOf k₂ := by
          rw [← hEq]; simp [edgeOf]
        simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have hA : k₁.val = k₂.val ∨ k₁.val = (k₂.val + 1) % M :=
          hm1.imp (List.Nodup.getElem_inj_iff hNodup).mp (List.Nodup.getElem_inj_iff hNodup).mp
        have hB : (k₁.val + 1) % M = k₂.val ∨ (k₁.val + 1) % M = (k₂.val + 1) % M :=
          hm2.imp (List.Nodup.getElem_inj_iff hNodup).mp (List.Nodup.getElem_inj_iff hNodup).mp
        have hj₁ : (k₁.val + 1) % M = if k₁.val + 1 < M then k₁.val + 1 else 0 := by
          split_ifs with h1
          · exact Nat.mod_eq_of_lt h1
          · rw [show k₁.val + 1 = M by omega, Nat.mod_self]
        have hj₂ : (k₂.val + 1) % M = if k₂.val + 1 < M then k₂.val + 1 else 0 := by
          split_ifs with h2
          · exact Nat.mod_eq_of_lt h2
          · rw [show k₂.val + 1 = M by omega, Nat.mod_self]
        rw [hj₂] at hA
        rw [hj₁, hj₂] at hB
        have hk₁_lt : k₁.val < M := k₁.isLt
        have hk₂_lt : k₂.val < M := k₂.isLt
        have hM3 : 3 ≤ M := hLen
        apply Fin.ext
        by_cases h1 : k₁.val + 1 < M <;> by_cases h2 : k₂.val + 1 < M <;>
          simp only [h1, h2, ↓reduceIte] at hA hB <;> omega
      have hSub : Finset.univ.image edgeOf ⊆ E_side := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact hCycEdge k
      refine Finset.eq_of_subset_of_card_le hSub ?_
      rw [Finset.card_image_of_injective Finset.univ hInj, Finset.card_univ, Fintype.card_fin]
      exact le_of_eq hCard

  have hMapNodup : (oriTris.map pbtcTriFinset).Nodup := by
    rwa [hOriMap]
  have horiNodup : oriTris.Nodup := List.Nodup.of_map pbtcTriFinset hMapNodup
  have hOriInj : ∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris,
      pbtcTriFinset τ₁ = pbtcTriFinset τ₂ → τ₁ = τ₂ :=
    (List.nodup_map_iff_inj_on horiNodup).mp hMapNodup

  have hOriInTrisX : ∀ τ ∈ oriTris, pbtcTriFinset τ ∈ trisX := by
    intro τ hτ
    rw [← hOriMap]
    exact List.mem_map_of_mem hτ

  have hOriVertDist : ∀ τ ∈ oriTris, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    have hcard : (pbtcTriFinset τ).card = 3 := (hTriSubCard _ (hOriInTrisX τ hτ)).2
    dsimp only [pbtcTriFinset] at hcard
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      have hEq : ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K.n)) = {τ.2.1, τ.2.2} := by
        ext x; simp [h12]
      rw [hEq] at hcard
      have hle := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin K.n))
      simp only [Finset.card_singleton] at hle
      omega
    · intro h23
      have hEq : ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K.n)) = {τ.1, τ.2.2} := by
        ext x; simp [h23]
      rw [hEq] at hcard
      have hle := Finset.card_insert_le τ.1 ({τ.2.2} : Finset (Fin K.n))
      simp only [Finset.card_singleton] at hle
      omega
    · intro h31
      have hEq : ({τ.1, τ.2.1, τ.2.2} : Finset (Fin K.n)) = {τ.1, τ.2.1} := by
        ext x; simp [h31, or_comm]
      rw [hEq] at hcard
      have hle := Finset.card_insert_le τ.1 ({τ.2.1} : Finset (Fin K.n))
      simp only [Finset.card_singleton] at hle
      omega

  have hDirEdgeProps : ∀ τ ∈ oriTris, ∀ a b : Fin K.n,
      pbtcTriHasDirEdge τ a b = true →
      a ≠ b ∧ ({a, b} : Finset (Fin K.n)) ⊆ pbtcTriFinset τ ∧
      pbtcTriHasDirEdge τ b a = false := by
    intro τ hτ a b hdir
    obtain ⟨h12, h23, h31⟩ := hOriVertDist τ hτ
    have hor : (a = τ.1 ∧ b = τ.2.1) ∨ (a = τ.2.1 ∧ b = τ.2.2) ∨ (a = τ.2.2 ∧ b = τ.1) :=
      of_decide_eq_true hdir
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨h12, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [pbtcTriFinset]
      · unfold pbtcTriHasDirEdge
        rw [decide_eq_false_iff_not]
        rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact h12 h.symm
        · exact h31 h.symm
        · exact h23 h
    · refine ⟨h23, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [pbtcTriFinset]
      · unfold pbtcTriHasDirEdge
        rw [decide_eq_false_iff_not]
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
        · exact h31 h
        · exact h23 h.symm
        · exact h12 h.symm
    · refine ⟨h31, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [pbtcTriFinset]
      · unfold pbtcTriHasDirEdge
        rw [decide_eq_false_iff_not]
        rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact h23 h.symm
        · exact h12 h
        · exact h31 h.symm

  have hSingleCycleContra : ∀ (cyc : List (Fin K.n)) (E_side : Finset (Finset (Fin K.n))),
      3 ≤ cyc.length →
      cyc.Nodup →
      E_side ⊆ surf2BdryEdges K.n trisX →
      (∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K.n)) ∈ E_side) →
      E_side.card = cyc.length →
      ((∀ k : Fin cyc.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
       (∀ k : Fin cyc.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
            (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (cyc[k.val]'k.isLt) = true)) →
      (∑ k : Fin cyc.length,
        δ_y₂ (cyc[k.val]'k.isLt)
          (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ≠ 0 →
      cyc.toFinset ⊆ C →
      (∀ e : Finset (Fin K.n), (e ∈ surf2BdryEdges K.n trisX ∧ e ⊆ C) ↔ e ∈ E_side) →
      False := by
    classical
    intro cyc E_side hLen hNodup hSubBdry hCycEdge hCard hCoh hWind hCycSubC hOnly
    let S_ori : Finset (Fin K.n × Fin K.n × Fin K.n) :=
      (oriTris.filter (fun τ => decide (pbtcTriFinset τ ⊆ C))).toFinset
    have hMemS : ∀ τ, τ ∈ S_ori ↔ τ ∈ oriTris ∧ pbtcTriFinset τ ⊆ C := by
      intro τ
      simp only [S_ori, List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
    let F : (Fin K.n × Fin K.n × Fin K.n) → (Fin K.n × Fin K.n) → ℝ :=
      fun τ p => if pbtcTriHasDirEdge τ p.1 p.2 = true then δ_y₂ p.1 p.2 else 0

    have hRowZero : ∀ τ ∈ S_ori, (∑ p : Fin K.n × Fin K.n, F τ p) = 0 := by
      intro τ hτ_S
      have hτ_ori : τ ∈ oriTris := ((hMemS τ).mp hτ_S).1
      obtain ⟨h12, h23, h31⟩ := hOriVertDist τ hτ_ori
      let p₁ : Fin K.n × Fin K.n := (τ.1, τ.2.1)
      let p₂ : Fin K.n × Fin K.n := (τ.2.1, τ.2.2)
      let p₃ : Fin K.n × Fin K.n := (τ.2.2, τ.1)
      let T_τ : Finset (Fin K.n × Fin K.n) := {p₁, p₂, p₃}
      have hp1_not : p₁ ∉ ({p₂, p₃} : Finset (Fin K.n × Fin K.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => h12 (congrArg Prod.fst h), fun h => h31 (congrArg Prod.fst h).symm⟩
      have hp2_not : p₂ ∉ ({p₃} : Finset (Fin K.n × Fin K.n)) := by
        simp only [Finset.mem_singleton]
        exact fun h => h23 (congrArg Prod.fst h)
      have hSubUniv : (∑ p : Fin K.n × Fin K.n, F τ p) = ∑ p ∈ T_τ, F τ p := by
        refine (Finset.sum_subset (Finset.subset_univ T_τ) (fun p _ hp_not => ?_)).symm
        have hnot_or : ¬ ((p.1 = τ.1 ∧ p.2 = τ.2.1) ∨
            (p.1 = τ.2.1 ∧ p.2 = τ.2.2) ∨ (p.1 = τ.2.2 ∧ p.2 = τ.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hp : p = p₁ := Prod.ext h1 h2
            exact hp_not (by simp [T_τ, hp])
          · have hp : p = p₂ := Prod.ext h1 h2
            exact hp_not (by simp [T_τ, hp])
          · have hp : p = p₃ := Prod.ext h1 h2
            exact hp_not (by simp [T_τ, hp])
        have hfalse : pbtcTriHasDirEdge τ p.1 p.2 ≠ true := by
          unfold pbtcTriHasDirEdge
          simpa using hnot_or
        simp [F, hfalse]
      rw [hSubUniv]
      dsimp only [T_τ]
      rw [Finset.sum_insert hp1_not, Finset.sum_insert hp2_not, Finset.sum_singleton]
      have hF1 : F τ p₁ = δ_y₂ τ.1 τ.2.1 := by simp [F, p₁, pbtcTriHasDirEdge]
      have hF2 : F τ p₂ = δ_y₂ τ.2.1 τ.2.2 := by simp [F, p₂, pbtcTriHasDirEdge]
      have hF3 : F τ p₃ = δ_y₂ τ.2.2 τ.1 := by simp [F, p₃, pbtcTriHasDirEdge]
      rw [hF1, hF2, hF3]
      linarith [hCocyc τ hτ_ori]

    have hDoubleZero : (∑ p : Fin K.n × Fin K.n, ∑ τ ∈ S_ori, F τ p) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero hRowZero

    let D_C : Finset (Fin K.n × Fin K.n) :=
      Finset.univ.filter (fun p => ∃ τ ∈ S_ori, pbtcTriHasDirEdge τ p.1 p.2 = true)
    have hInnerCollapse : ∀ p : Fin K.n × Fin K.n,
        (∑ τ ∈ S_ori, F τ p) = if p ∈ D_C then δ_y₂ p.1 p.2 else 0 := by
      intro p
      by_cases hp : p ∈ D_C
      · simp only [hp, ↓reduceIte]
        rcases Finset.mem_filter.mp hp with ⟨_, τ₀, hτ₀_S, hτ₀_dir⟩
        rw [Finset.sum_eq_single τ₀]
        · simp [F, hτ₀_dir]
        · intro τ hτ_S hne
          have hnot : pbtcTriHasDirEdge τ p.1 p.2 ≠ true := by
            intro hdir
            exact hNoDupDir τ ((hMemS τ).mp hτ_S).1 τ₀ ((hMemS τ₀).mp hτ₀_S).1 hne p.1 p.2
              ⟨hdir, hτ₀_dir⟩
          simp [F, hnot]
        · intro hnotMem
          exact absurd hτ₀_S hnotMem
      · simp only [hp, ↓reduceIte]
        refine Finset.sum_eq_zero (fun τ hτ_S => ?_)
        have hnot : pbtcTriHasDirEdge τ p.1 p.2 ≠ true := by
          intro hdir
          exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, τ, hτ_S, hdir⟩)
        simp [F, hnot]

    have hSumDC : (∑ p ∈ D_C, δ_y₂ p.1 p.2) = 0 := by
      have h1 : (∑ p : Fin K.n × Fin K.n, if p ∈ D_C then δ_y₂ p.1 p.2 else 0) = 0 := by
        simpa only [hInnerCollapse] using hDoubleZero
      have h2 : (∑ p : Fin K.n × Fin K.n, if p ∈ D_C then δ_y₂ p.1 p.2 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p => p ∈ D_C), δ_y₂ p.1 p.2 :=
        (Finset.sum_filter (fun p => p ∈ D_C) (fun p => δ_y₂ p.1 p.2)).symm
      have hFilterId : Finset.univ.filter (fun p => p ∈ D_C) = D_C := by
        ext p; simp
      rw [h2, hFilterId] at h1
      exact h1

    let D_sym : Finset (Fin K.n × Fin K.n) := D_C.filter (fun p => (p.2, p.1) ∈ D_C)
    let D_bdry : Finset (Fin K.n × Fin K.n) := D_C.filter (fun p => (p.2, p.1) ∉ D_C)
    have hSplitSum :
        (∑ p ∈ D_sym, δ_y₂ p.1 p.2) + (∑ p ∈ D_bdry, δ_y₂ p.1 p.2) = ∑ p ∈ D_C, δ_y₂ p.1 p.2 :=
      Finset.sum_filter_add_sum_filter_not D_C (fun p => (p.2, p.1) ∈ D_C) (fun p => δ_y₂ p.1 p.2)
    have hSymNeg : (∑ p ∈ D_sym, δ_y₂ p.1 p.2) = ∑ p ∈ D_sym, (- δ_y₂ p.1 p.2) := by
      refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpD, hswapD⟩
        exact Finset.mem_filter.mpr ⟨hswapD, hpD⟩
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpD, hswapD⟩
        exact Finset.mem_filter.mpr ⟨hswapD, hpD⟩
      · intro p _; exact Prod.mk.eta
      · intro p _; exact Prod.mk.eta
      · intro p _
        have := hSkew p.1 p.2
        dsimp only
        linarith
    rw [Finset.sum_neg_distrib] at hSymNeg
    have hSumBdryZero : (∑ p ∈ D_bdry, δ_y₂ p.1 p.2) = 0 := by
      linarith [hSplitSum, hSumDC, hSymNeg]

    have hDBdryChar : ∀ p : Fin K.n × Fin K.n,
        p ∈ D_bdry ↔ p ∈ D_C ∧ ({p.1, p.2} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX := by
      rintro ⟨a, b⟩
      rw [Finset.mem_filter]
      refine and_congr_right (fun hab_DC => ?_)
      rcases Finset.mem_filter.mp hab_DC with ⟨_, τ, hτ_S, hτ_dir⟩
      rcases (hMemS τ).mp hτ_S with ⟨hτ_ori, hτ_subC⟩
      obtain ⟨hab_ne, he_sub_τ, hτ_opp_false⟩ := hDirEdgeProps τ hτ_ori a b hτ_dir
      let e : Finset (Fin K.n) := {a, b}
      have he_card : e.card = 2 := Finset.card_pair hab_ne
      have he_subC : e ⊆ C := Finset.Subset.trans he_sub_τ hτ_subC
      have he_edgesX : e ∈ surf2Edges K.n trisX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, pbtcTriFinset τ, hOriInTrisX τ hτ_ori, he_sub_τ⟩
      constructor
      · intro hba_not_DC
        by_contra he_not_bdry
        obtain ⟨τ', hτ'_ori, hτ'_dir⟩ :=
          hIntDir e he_edgesX he_not_bdry b (by simp [e]) a (by simp [e]) hab_ne.symm
        obtain ⟨_, he'_sub_τ', _⟩ := hDirEdgeProps τ' hτ'_ori b a hτ'_dir
        have ha_in_τ' : a ∈ pbtcTriFinset τ' := he'_sub_τ' (by simp)
        have ha_in_C : a ∈ C := he_subC (by simp [e])
        have hτ'_subC : pbtcTriFinset τ' ⊆ C :=
          hTrap (pbtcTriFinset τ') (hOriInTrisX τ' hτ'_ori)
            ⟨a, Finset.mem_inter.mpr ⟨ha_in_τ', ha_in_C⟩⟩
        have hτ'_S : τ' ∈ S_ori := (hMemS τ').mpr ⟨hτ'_ori, hτ'_subC⟩
        exact hba_not_DC (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), τ', hτ'_S, hτ'_dir⟩)
      · intro he_bdry hba_DC
        rcases Finset.mem_filter.mp hba_DC with ⟨_, τ', hτ'_S, hτ'_dir⟩
        have hτ'_ori : τ' ∈ oriTris := ((hMemS τ').mp hτ'_S).1
        obtain ⟨_, he'_sub_τ', _⟩ := hDirEdgeProps τ' hτ'_ori b a hτ'_dir
        have hτ_ne : τ ≠ τ' := by
          intro hEq
          rw [← hEq, hτ_opp_false] at hτ'_dir
          exact Bool.false_ne_true hτ'_dir
        have hf_ne : pbtcTriFinset τ ≠ pbtcTriFinset τ' :=
          fun hEq => hτ_ne (hOriInj τ hτ_ori τ' hτ'_ori hEq)
        have he_sub_τ' : e ⊆ pbtcTriFinset τ' := by
          dsimp only [e]
          rw [Finset.pair_comm]
          exact he'_sub_τ'
        have hlen1 : (trisX.filter (fun f => decide (e ⊆ f))).length = 1 :=
          (Finset.mem_filter.mp he_bdry).2
        obtain ⟨g₀, hg₀⟩ := List.length_eq_one_iff.mp hlen1
        have hm_τ : pbtcTriFinset τ ∈ trisX.filter (fun f => decide (e ⊆ f)) :=
          List.mem_filter.mpr ⟨hOriInTrisX τ hτ_ori, decide_eq_true he_sub_τ⟩
        have hm_τ' : pbtcTriFinset τ' ∈ trisX.filter (fun f => decide (e ⊆ f)) :=
          List.mem_filter.mpr ⟨hOriInTrisX τ' hτ'_ori, decide_eq_true he_sub_τ'⟩
        rw [hg₀, List.mem_singleton] at hm_τ hm_τ'
        exact hf_ne (hm_τ.trans hm_τ'.symm)

    set M := cyc.length
    have hM_pos : 0 < M := by omega
    have hEdgeImg : Finset.univ.image (fun k : Fin M =>
        ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin K.n))) =
        E_side :=
      (hCycleProps cyc E_side hLen hNodup hSubBdry hCycEdge hCard).2

    rcases hCoh with hCohFwd | hCohBwd
    · let φ_f : Fin M → Fin K.n × Fin K.n := fun k =>
        (cyc[k.val]'k.isLt, cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      have hInj_f : Function.Injective φ_f := by
        intro k₁ k₂ hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp (congrArg Prod.fst hEq))
      have hMap_f : ∀ k : Fin M, φ_f k ∈ D_bdry := by
        intro k
        obtain ⟨τ, hτ_ori, hτ_dir⟩ := hCohFwd k
        obtain ⟨_, he_sub_τ, _⟩ := hDirEdgeProps τ hτ_ori (φ_f k).1 (φ_f k).2 hτ_dir
        have hu_C : (φ_f k).1 ∈ C :=
          hCycSubC (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
        have hu_τ : (φ_f k).1 ∈ pbtcTriFinset τ := he_sub_τ (by simp)
        have hτ_subC : pbtcTriFinset τ ⊆ C :=
          hTrap (pbtcTriFinset τ) (hOriInTrisX τ hτ_ori)
            ⟨(φ_f k).1, Finset.mem_inter.mpr ⟨hu_τ, hu_C⟩⟩
        have hDC_k : φ_f k ∈ D_C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, (hMemS τ).mpr ⟨hτ_ori, hτ_subC⟩, hτ_dir⟩
        exact (hDBdryChar (φ_f k)).mpr ⟨hDC_k, hSubBdry (hCycEdge k)⟩
      have hImg_f : Finset.univ.image φ_f = D_bdry := by
        ext ⟨a, b⟩
        constructor
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, _, hEq⟩
          rw [← hEq]
          exact hMap_f k
        · intro hab_bdry
          rcases (hDBdryChar (a, b)).mp hab_bdry with ⟨hab_DC, he_bdryX⟩
          rcases Finset.mem_filter.mp hab_DC with ⟨_, τ, hτ_S, hτ_dir⟩
          rcases (hMemS τ).mp hτ_S with ⟨hτ_ori, hτ_subC⟩
          obtain ⟨hab_ne, he_sub_τ, _⟩ := hDirEdgeProps τ hτ_ori a b hτ_dir
          have he_side : ({a, b} : Finset (Fin K.n)) ∈ E_side :=
            (hOnly {a, b}).mp ⟨he_bdryX, Finset.Subset.trans he_sub_τ hτ_subC⟩
          rw [← hEdgeImg] at he_side
          rcases Finset.mem_image.mp he_side with ⟨k, _, hk_eq⟩
          have ha_mem : a ∈ ({(φ_f k).1, (φ_f k).2} : Finset (Fin K.n)) := by
            change a ∈ ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin K.n))
            rw [hk_eq]; simp
          have hb_mem : b ∈ ({(φ_f k).1, (φ_f k).2} : Finset (Fin K.n)) := by
            change b ∈ ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin K.n))
            rw [hk_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
          · exact absurd (ha1.trans hb1.symm) hab_ne
          · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext ha1.symm hb2.symm⟩
          · exfalso
            have hba_eq : (b, a) = φ_f k := Prod.ext hb1 ha2
            have hba_DC : (b, a) ∈ D_C := by
              rw [hba_eq]
              exact (Finset.mem_filter.mp (hMap_f k)).1
            exact (Finset.mem_filter.mp hab_bdry).2 hba_DC
          · exact absurd (ha2.trans hb2.symm) hab_ne
      rw [← hImg_f, Finset.sum_image (fun k₁ _ k₂ _ h => hInj_f h)] at hSumBdryZero
      exact hWind hSumBdryZero
    · let φ_b : Fin M → Fin K.n × Fin K.n := fun k =>
        (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos), cyc[k.val]'k.isLt)
      have hInj_b : Function.Injective φ_b := by
        intro k₁ k₂ hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp (congrArg Prod.snd hEq))
      have hMap_b : ∀ k : Fin M, φ_b k ∈ D_bdry := by
        intro k
        obtain ⟨τ, hτ_ori, hτ_dir⟩ := hCohBwd k
        obtain ⟨_, he_sub_τ, _⟩ := hDirEdgeProps τ hτ_ori (φ_b k).1 (φ_b k).2 hτ_dir
        have hv_C : (φ_b k).2 ∈ C :=
          hCycSubC (List.mem_toFinset.mpr (List.getElem_mem k.isLt))
        have hv_τ : (φ_b k).2 ∈ pbtcTriFinset τ := he_sub_τ (by simp)
        have hτ_subC : pbtcTriFinset τ ⊆ C :=
          hTrap (pbtcTriFinset τ) (hOriInTrisX τ hτ_ori)
            ⟨(φ_b k).2, Finset.mem_inter.mpr ⟨hv_τ, hv_C⟩⟩
        have hDC_k : φ_b k ∈ D_C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, (hMemS τ).mpr ⟨hτ_ori, hτ_subC⟩, hτ_dir⟩
        have he_bdry : ({(φ_b k).1, (φ_b k).2} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n trisX := by
          rw [Finset.pair_comm]
          exact hSubBdry (hCycEdge k)
        exact (hDBdryChar (φ_b k)).mpr ⟨hDC_k, he_bdry⟩
      have hImg_b : Finset.univ.image φ_b = D_bdry := by
        ext ⟨a, b⟩
        constructor
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, _, hEq⟩
          rw [← hEq]
          exact hMap_b k
        · intro hab_bdry
          rcases (hDBdryChar (a, b)).mp hab_bdry with ⟨hab_DC, he_bdryX⟩
          rcases Finset.mem_filter.mp hab_DC with ⟨_, τ, hτ_S, hτ_dir⟩
          rcases (hMemS τ).mp hτ_S with ⟨hτ_ori, hτ_subC⟩
          obtain ⟨hab_ne, he_sub_τ, _⟩ := hDirEdgeProps τ hτ_ori a b hτ_dir
          have he_side : ({a, b} : Finset (Fin K.n)) ∈ E_side :=
            (hOnly {a, b}).mp ⟨he_bdryX, Finset.Subset.trans he_sub_τ hτ_subC⟩
          rw [← hEdgeImg] at he_side
          rcases Finset.mem_image.mp he_side with ⟨k, _, hk_eq⟩
          have hpair : ({(φ_b k).1, (φ_b k).2} : Finset (Fin K.n)) = {a, b} := by
            rw [Finset.pair_comm]
            exact hk_eq
          have ha_mem : a ∈ ({(φ_b k).1, (φ_b k).2} : Finset (Fin K.n)) := by
            rw [hpair]; simp
          have hb_mem : b ∈ ({(φ_b k).1, (φ_b k).2} : Finset (Fin K.n)) := by
            rw [hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
          · exact absurd (ha1.trans hb1.symm) hab_ne
          · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext ha1.symm hb2.symm⟩
          · exfalso
            have hba_eq : (b, a) = φ_b k := Prod.ext hb1 ha2
            have hba_DC : (b, a) ∈ D_C := by
              rw [hba_eq]
              exact (Finset.mem_filter.mp (hMap_b k)).1
            exact (Finset.mem_filter.mp hab_bdry).2 hba_DC
          · exact absurd (ha2.trans hb2.symm) hab_ne
      rw [← hImg_b, Finset.sum_image (fun k₁ _ k₂ _ h => hInj_b h)] at hSumBdryZero
      have hNegWind : (∑ k : Fin M, δ_y₂ (φ_b k).1 (φ_b k).2) =
          - (∑ k : Fin M, δ_y₂ (cyc[k.val]'k.isLt) (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact hSkew (cyc[k.val]'k.isLt) (cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      rw [hNegWind] at hSumBdryZero
      apply hWind
      linarith

  have hEm_sub : E_m ⊆ surf2BdryEdges K.n trisX := fun _ he => (Finset.mem_filter.mp he).1
  have hEp_sub : E_p ⊆ surf2BdryEdges K.n trisX := fun _ he => (Finset.mem_filter.mp he).1
  have hAllOrNothing_m : (cyc_m.toFinset ∩ C).Nonempty → cyc_m.toFinset ⊆ C :=
    (hCycleProps cyc_m E_m hLen_m hNodup_m hEm_sub hCycEdge_m hCard_m).1
  have hAllOrNothing_p : (cyc_p.toFinset ∩ C).Nonempty → cyc_p.toFinset ⊆ C :=
    (hCycleProps cyc_p E_p hLen_p hNodup_p hEp_sub hCycEdge_p hCard_p).1

  have hBdryNonempty : ∀ e ∈ surf2BdryEdges K.n trisX, e.Nonempty := by
    intro e he
    have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    exact Finset.card_pos.mp (by omega)

  have hDichotomy :
      surf2BdryEdges K.n trisC = ∅ ∨
      (surf2BdryEdges K.n trisC = E_m ∪ E_p ∧ cyc_m.toFinset ⊆ C ∧ cyc_p.toFinset ⊆ C) := by
    by_cases hm : cyc_m.toFinset ⊆ C <;> by_cases hp : cyc_p.toFinset ⊆ C
    · right
      refine ⟨?_, hm, hp⟩
      ext e
      rw [hBdryC_iff e, hBdryUnion]
      constructor
      · exact fun h => h.1
      · intro he_union
        refine ⟨he_union, ?_⟩
        rcases Finset.mem_union.mp he_union with he_m | he_p
        · exact Finset.Subset.trans (Finset.mem_filter.mp he_m).2 hm
        · exact Finset.Subset.trans (Finset.mem_filter.mp he_p).2 hp
    · exfalso
      have hOnly_m : ∀ e : Finset (Fin K.n),
          (e ∈ surf2BdryEdges K.n trisX ∧ e ⊆ C) ↔ e ∈ E_m := by
        intro e
        constructor
        · rintro ⟨he_bdry, he_subC⟩
          rw [hBdryUnion] at he_bdry
          rcases Finset.mem_union.mp he_bdry with he_m | he_p
          · exact he_m
          · exfalso
            obtain ⟨x, hx⟩ := hBdryNonempty e (hEp_sub he_p)
            have hx_p : x ∈ cyc_p.toFinset := (Finset.mem_filter.mp he_p).2 hx
            exact hp (hAllOrNothing_p ⟨x, Finset.mem_inter.mpr ⟨hx_p, he_subC hx⟩⟩)
        · intro he_m
          exact ⟨hEm_sub he_m, Finset.Subset.trans (Finset.mem_filter.mp he_m).2 hm⟩
      exact hSingleCycleContra cyc_m E_m hLen_m hNodup_m hEm_sub hCycEdge_m hCard_m
        hCoh_m hWind_m hm hOnly_m
    · exfalso
      have hOnly_p : ∀ e : Finset (Fin K.n),
          (e ∈ surf2BdryEdges K.n trisX ∧ e ⊆ C) ↔ e ∈ E_p := by
        intro e
        constructor
        · rintro ⟨he_bdry, he_subC⟩
          rw [hBdryUnion] at he_bdry
          rcases Finset.mem_union.mp he_bdry with he_m | he_p
          · exfalso
            obtain ⟨x, hx⟩ := hBdryNonempty e (hEm_sub he_m)
            have hx_m : x ∈ cyc_m.toFinset := (Finset.mem_filter.mp he_m).2 hx
            exact hm (hAllOrNothing_m ⟨x, Finset.mem_inter.mpr ⟨hx_m, he_subC hx⟩⟩)
          · exact he_p
        · intro he_p
          exact ⟨hEp_sub he_p, Finset.Subset.trans (Finset.mem_filter.mp he_p).2 hp⟩
      exact hSingleCycleContra cyc_p E_p hLen_p hNodup_p hEp_sub hCycEdge_p hCard_p
        hCoh_p hWind_p hp hOnly_p
    · left
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he_bdryC
      rcases (hBdryC_iff e).mp he_bdryC with ⟨he_bdryX, he_subC⟩
      obtain ⟨x, hx⟩ := hBdryNonempty e he_bdryX
      rw [hBdryUnion] at he_bdryX
      rcases Finset.mem_union.mp he_bdryX with he_m | he_p
      · have hx_m : x ∈ cyc_m.toFinset := (Finset.mem_filter.mp he_m).2 hx
        exact hm (hAllOrNothing_m ⟨x, Finset.mem_inter.mpr ⟨hx_m, he_subC hx⟩⟩)
      · have hx_p : x ∈ cyc_p.toFinset := (Finset.mem_filter.mp he_p).2 hx
        exact hp (hAllOrNothing_p ⟨x, Finset.mem_inter.mpr ⟨hx_p, he_subC hx⟩⟩)

  exact ⟨hC_ne, hC_sub, htrisC_ne, hVertsC, hConnC, hTrap, hDichotomy⟩


theorem cut2sh_rn_co_orient_and_two_bdry_cycles : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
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
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        ∃ (cyc_m cyc_p : List (Fin K.n))
          (oriTris : List (Fin K.n × Fin K.n × Fin K.n))
          (δ_y₂ : Fin K.n → Fin K.n → ℝ),
          Cut2SHCoOrientAndBdrySpec K T_K_m T_K_p X₀ ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂ :=
by
  intro hWalk
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
    P₁
    _hInj_ι1 hInter_X1_M1 _hDisj_T'm_T'p
    _hCont_g1 _hCont_g1inv _hMaps_g1 _hMaps_g1inv hLeft_g1 _hRight_g1 hImg_T'm hImg_T'p
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
  obtain ⟨cyc_m, cyc_p,
    hComp_Bm, hEq_Bm, hBij_Bm, hEq_Bp, hBij_Bp,
    hLen_m, hNodup_m, hLen_p, hNodup_p, hDisj_mp, hBdryEdges_eq,
    hMem_m, hMem_p, hCycEdge_m, hCycEdge_p, hCard_m, hCard_p⟩ :=
    cut2sh_co_periph_circle_slices_and_two_bdry_cycles hWalk
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
      hInter_X1_M1 hLeft_g1 hImg_T'm hImg_T'p
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
  have hSlice' := hSlice
  rcases hSlice' with ⟨_, _, _, _, _,
    hMan_K, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    hCont_ψ, hCont_y2, _, _, _, _, _,
    hTetLifts, hPi1Refl, hVertsX, hLvlX, hNoTetSubX, _, _, hBdryEdgeIff, _,
    hhK_ex, hEdgeMultX, hVertLkX⟩
  obtain ⟨h_K, _, hhK_tet, hhK_tri⟩ := hhK_ex
  obtain ⟨oriTris, hNodupX, hOriMap, hNoDupDir, hIntDir, hBdryCoh⟩ :=
    cut2sh_co_tpos_orient_and_bdry_walk_coherence K X₀ c₁ h_K
      hMan_K hNoTetSubX hBdryEdgeIff
      (fun t ht hne => (hhK_tet t ht hne).2.2)
      hhK_tri hEdgeMultX
      (fun v hv hex => ((hVertLkX v hv).2.1 hex).1)
  have hCoh_m := hBdryCoh cyc_m hLen_m hNodup_m
    (fun k => (Finset.mem_filter.mp (hCycEdge_m k)).1)
  have hCoh_p := hBdryCoh cyc_p hLen_p hNodup_p
    (fun k => (Finset.mem_filter.mp (hCycEdge_p k)).1)
  have hm_ex : ∀ t ∈ K.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
      (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) ∧
      (∀ u ∈ stdTetSet3,
        y₂_K (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (m_t u)) := by
    intro t ht
    obtain ⟨_, m_t, hbd, heq⟩ := hTetLifts t ht
    exact ⟨m_t, fun u hu v hv => (hbd u hu v hv).2, fun u hu => (heq u hu).2⟩
  obtain ⟨δ_y₂, hSkew, hCocyc3, hSegAff, hWindNe⟩ :=
    cut2sh_co_delta_y2_cocycle_and_bdry_winding_ne_zero K y₂_K hMan_K.2.2.1 hm_ex
  have hTriInTet : ∀ f ∈ fc1SurfTris K X₀, ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
    intro f hf
    unfold fc1SurfTris at hf
    exact of_decide_eq_true (List.mem_filter.mp hf).2
  have hEdgeInTet : ∀ e ∈ surf2Edges K.n (fc1SurfTris K X₀), ∀ u ∈ e, ∀ v ∈ e,
      ∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t := by
    intro e he u hu v hv
    rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
    obtain ⟨t, ht, hft⟩ := hTriInTet f hf
    exact ⟨t, ht, hft (hef hu), hft (hef hv)⟩
  have hCarrSub : surf2Carrier K.n (fc1SurfTris K X₀) ⊆ K.carrier := by
    rintro w ⟨f, hf, hwf⟩
    obtain ⟨t, ht, hft⟩ := hTriInTet f hf
    exact ⟨t, ht, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hft hif))⟩
  have hLvlSurf : ∀ w ∈ surf2Carrier K.n (fc1SurfTris K X₀),
      ψ_K w = QuotientAddGroup.mk c₁ :=
    fun w hw => (hLvlX w (hCarrSub hw)).mpr hw
  have hCocycOri : ∀ τ ∈ oriTris,
      δ_y₂ τ.1 τ.2.1 + δ_y₂ τ.2.1 τ.2.2 + δ_y₂ τ.2.2 τ.1 = 0 := by
    intro τ hτ
    have hf : pbtcTriFinset τ ∈ fc1SurfTris K X₀ := by
      rw [← hOriMap]
      exact List.mem_map_of_mem hτ
    exact hCocyc3 τ.1 τ.2.1 τ.2.2 (hTriInTet (pbtcTriFinset τ) hf)
  have hSegSurf : ∀ e ∈ surf2Edges K.n (fc1SurfTris K X₀), ∀ u ∈ e, ∀ v ∈ e,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        y₂_K ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ)) =
          y₂_K (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * δ_y₂ u v) :=
    fun e he u hu v hv s hs => hSegAff u v (hEdgeInTet e he u hu v hv) s hs
  have hWind_m : (∑ k : Fin cyc_m.length,
      δ_y₂ (cyc_m[k.val]'k.isLt)
        (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ≠ 0 := by
    refine hWindNe cyc_m (surf2BdryCarrier K.n (fc1SurfTris K X₀) ∩ T_K_m)
      hLen_m hNodup_m hBij_Bm.injOn (fun k => ?_)
    have he_m := hCycEdge_m k
    have he_bdry : ({cyc_m[k.val]'k.isLt,
        cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K.n)) ∈ surf2BdryEdges K.n (fc1SurfTris K X₀) :=
      (Finset.mem_filter.mp he_m).1
    have he_surf : ({cyc_m[k.val]'k.isLt,
        cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K.n)) ∈ surf2Edges K.n (fc1SurfTris K X₀) :=
      (Finset.mem_filter.mp he_bdry).1
    refine ⟨hEdgeInTet _ he_surf _ (by simp) _ (by simp), ?_⟩
    intro w hw
    rw [hEq_Bm]
    exact ⟨_, he_m, hw⟩
  have hWind_p : (∑ k : Fin cyc_p.length,
      δ_y₂ (cyc_p[k.val]'k.isLt)
        (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ≠ 0 := by
    refine hWindNe cyc_p (surf2BdryCarrier K.n (fc1SurfTris K X₀) ∩ T_K_p)
      hLen_p hNodup_p hBij_Bp.injOn (fun k => ?_)
    have he_p := hCycEdge_p k
    have he_bdry : ({cyc_p[k.val]'k.isLt,
        cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K.n)) ∈ surf2BdryEdges K.n (fc1SurfTris K X₀) :=
      (Finset.mem_filter.mp he_p).1
    have he_surf : ({cyc_p[k.val]'k.isLt,
        cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin K.n)) ∈ surf2Edges K.n (fc1SurfTris K X₀) :=
      (Finset.mem_filter.mp he_bdry).1
    refine ⟨hEdgeInTet _ he_surf _ (by simp) _ (by simp), ?_⟩
    intro w hw
    rw [hEq_Bp]
    exact ⟨_, he_p, hw⟩
  have hComps := cut2sh_co_surf_comps_and_stokes_bdry_dichotomy
    K X₀ cyc_m cyc_p oriTris δ_y₂
    hVertsX hNodupX hOriMap hLen_m hNodup_m hLen_p hNodup_p
    hBdryEdges_eq hMem_m hMem_p hCycEdge_m hCycEdge_p hCard_m hCard_p
    hNoDupDir hIntDir hCoh_m hCoh_p hSkew hCocycOri hWind_m hWind_p
  exact ⟨cyc_m, cyc_p, oriTris, δ_y₂,
    hCont_ψ, hCont_y2, hCarrSub, hLvlSurf, hPi1Refl,
    hComp_Bm, hEq_Bm, hBij_Bm,
    hLen_m, hNodup_m, hLen_p, hNodup_p, hDisj_mp, hBdryEdges_eq,
    hMem_m, hMem_p, hCycEdge_m, hCycEdge_p, hCard_m, hCard_p,
    hNodupX, hOriMap, hNoDupDir, hIntDir, hCoh_m, hCoh_p,
    hSkew, hCocycOri, hSegSurf, hEdgeMultX, hVertLkX, hComps⟩


theorem cut2sh_rn_q_cycle_and_cocycle_loop : ∀ (K : ZHCombMan3)
      (T_K_m T_K_p : Set (Fin K.n → ℝ))
      (X₀ C₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (c₁ : ℝ)
      (cyc_m cyc_p : List (Fin K.n))
      (oriTris : List (Fin K.n × Fin K.n × Fin K.n))
      (δ_y₂ : Fin K.n → Fin K.n → ℝ),
      Cut2SHCoOrientAndBdrySpec K T_K_m T_K_p X₀ ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂ →
      C₀ ∈ fc1SurfComps K X₀ →
      0 < cut2CompWeight K X₀ C₀ →
      ∃ γ_init : ℝ → (Fin K.n → ℝ),
        ContinuousOn γ_init (Set.Icc (0 : ℝ) 1) ∧
        γ_init 0 = γ_init 1 ∧
        Set.MapsTo γ_init (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀)))) ∧
        IsZHNullhomotopicLoopIn K.carrier γ_init ∧
        ¬ IsZHNullhomotopicLoopIn
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))))
            γ_init :=
by
  classical
  intro K T_K_m T_K_p X₀ C₀ ψ_K y₂_K c₁ cyc_m cyc_p oriTris δ_y₂ hSpec hC₀ hW₀
  let trisX := fc1SurfTris K X₀
  let trisC₀ := trisX.filter (fun f => decide (f ⊆ C₀))
  let E₀ := surf2Edges K.n trisC₀
  let oriC₀ := oriTris.filter (fun τ => decide (pbtcTriFinset τ ⊆ C₀))

  
  
  
  have hStep1 :
      ∃ (φ : Fin K.n → ℝ) (m_int : Fin K.n → Fin K.n → ℤ),
        3 ≤ K.n ∧
        C₀.Nonempty ∧
        oriC₀ ≠ [] ∧
        oriC₀.Nodup ∧
        oriC₀.map pbtcTriFinset = trisC₀ ∧
        (∀ τ ∈ oriC₀,
          (pbtcTriFinset τ).card = 3 ∧
          pbtcTriFinset τ ⊆ C₀ ∧
          m_int τ.1 τ.2.1 + m_int τ.2.1 τ.2.2 + m_int τ.2.2 τ.1 = 0) ∧
        (∀ e : Finset (Fin K.n), e ∈ E₀ ↔ (e.card = 2 ∧ ∃ τ ∈ oriC₀, e ⊆ pbtcTriFinset τ)) ∧
        (∀ e ∈ E₀, e ⊆ C₀ ∧ e ∈ surf2Edges K.n trisX) ∧
        (∀ u ∈ C₀, ∀ v ∈ C₀,
          Relation.ReflTransGen (fun a b => ({a, b} : Finset (Fin K.n)) ∈ E₀) u v) ∧
        (∀ u v : Fin K.n, m_int v u = - m_int u v) ∧
        (∀ e ∈ E₀, ∀ u ∈ e, ∀ v ∈ e, (m_int u v : ℝ) = δ_y₂ u v + φ u - φ v) ∧
        ((C₀.card + oriC₀.length + 1 ≤ E₀.card) ∨
         (C₀.card + oriC₀.length ≤ E₀.card ∧
          ∀ e ∈ E₀, ∀ a ∈ e, ∀ b ∈ e, a ≠ b →
            ∃! j : Fin oriC₀.length, pbtcTriHasDirEdge (oriC₀[j.val]'j.isLt) a b = true)) := by
    rcases hSpec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hNodupX, hOriMap, hNoDupDir, hIntDir, _, _, hSkew_δ, hTri_δ, hEdge_y₂, _, _, hCompsX⟩
    obtain ⟨hC₀_ne, _, htrisC₀_ne, _, hConnC₀, hTrapC₀, _⟩ := hCompsX C₀ hC₀
    have hori_map : oriC₀.map pbtcTriFinset = trisC₀ := by
      dsimp only [oriC₀, trisC₀, trisX]
      rw [← hOriMap, List.filter_map]
      rfl
    have hori_ne : oriC₀ ≠ [] := by
      intro hNil
      apply htrisC₀_ne
      change trisC₀ = []
      rw [← hori_map, hNil]
      rfl
    have hori_nodup : oriC₀.Nodup := by
      refine List.Nodup.of_map pbtcTriFinset ?_
      rw [hori_map]
      exact hNodupX.filter _
    have hTriCardSub : ∀ τ ∈ oriC₀, (pbtcTriFinset τ).card = 3 ∧ pbtcTriFinset τ ⊆ C₀ := by
      intro τ hτ
      rcases List.mem_filter.mp hτ with ⟨hτ_ori, hτ_sub⟩
      have hf_in : pbtcTriFinset τ ∈ fc1SurfTris K X₀ := by
        rw [← hOriMap]
        exact List.mem_map_of_mem hτ_ori
      unfold fc1SurfTris at hf_in
      rcases List.mem_filter.mp hf_in with ⟨hf_pow, _⟩
      exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).2,
        of_decide_eq_true hτ_sub⟩
    have hN3 : 3 ≤ K.n := by
      have hpos : 0 < oriC₀.length := List.length_pos_of_ne_nil hori_ne
      let τ₀ := oriC₀[0]'hpos
      have h3 : (pbtcTriFinset τ₀).card = 3 := (hTriCardSub τ₀ (List.getElem_mem hpos)).1
      have hle : (pbtcTriFinset τ₀).card ≤ (Finset.univ : Finset (Fin K.n)).card :=
        Finset.card_le_univ _
      rw [h3, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hE₀_iff : ∀ e : Finset (Fin K.n),
        e ∈ E₀ ↔ (e.card = 2 ∧ ∃ τ ∈ oriC₀, e ⊆ pbtcTriFinset τ) := by
      intro e
      dsimp only [E₀, surf2Edges]
      rw [Finset.mem_filter, ← hori_map]
      simp only [Finset.mem_univ, true_and, List.mem_map]
      constructor
      · rintro ⟨hc, _, ⟨τ, hτ, rfl⟩, hsub⟩
        exact ⟨hc, τ, hτ, hsub⟩
      · rintro ⟨hc, τ, hτ, hsub⟩
        exact ⟨hc, pbtcTriFinset τ, ⟨τ, hτ, rfl⟩, hsub⟩
    have hE₀_sub : ∀ e ∈ E₀, e ⊆ C₀ ∧ e ∈ surf2Edges K.n trisX := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hc, f, hf, hef⟩
      rcases List.mem_filter.mp hf with ⟨hf_X, hf_C⟩
      exact ⟨Finset.Subset.trans hef (of_decide_eq_true hf_C),
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hc, f, hf_X, hef⟩⟩
    have hConn_E₀ : ∀ u ∈ C₀, ∀ v ∈ C₀,
        Relation.ReflTransGen (fun a b => ({a, b} : Finset (Fin K.n)) ∈ E₀) u v := by
      intro u hu v hv
      have hrt := hConnC₀.2 u hu v hv
      clear hv
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih =>
        by_cases heq : a = b
        · subst heq; exact ih
        · rcases hab with ⟨f, hf, ha, hb⟩
          have he_mem : ({a, b} : Finset (Fin K.n)) ∈ E₀ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair heq, f, hf, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha
            · rw [Finset.mem_singleton.mp hx']; exact hb
          exact Relation.ReflTransGen.tail ih he_mem
    let φ : Fin K.n → ℝ := fun u =>
      Classical.choose (QuotientAddGroup.mk_surjective (y₂_K (Pi.single u (1 : ℝ))))
    have hφ : ∀ u : Fin K.n,
        (QuotientAddGroup.mk (φ u) : AddCircle (1 : ℝ)) = y₂_K (Pi.single u (1 : ℝ)) :=
      fun u => Classical.choose_spec (QuotientAddGroup.mk_surjective (y₂_K (Pi.single u (1 : ℝ))))
    let m_int : Fin K.n → Fin K.n → ℤ := fun u v =>
      if ({u, v} : Finset (Fin K.n)) ∈ E₀ then Int.floor (δ_y₂ u v + φ u - φ v) else 0
    have hδ_diag : ∀ u : Fin K.n, δ_y₂ u u = 0 := by
      intro u
      linarith [hSkew_δ u u]
    have hm_edge_pair : ∀ u v : Fin K.n, ({u, v} : Finset (Fin K.n)) ∈ E₀ →
        (m_int u v : ℝ) = δ_y₂ u v + φ u - φ v := by
      intro u v huv_E₀
      dsimp only [m_int]
      rw [if_pos huv_E₀]
      have he_X : ({u, v} : Finset (Fin K.n)) ∈ surf2Edges K.n trisX := (hE₀_sub _ huv_E₀).2
      have hu_in : u ∈ ({u, v} : Finset (Fin K.n)) := by simp
      have hv_in : v ∈ ({u, v} : Finset (Fin K.n)) := by simp
      have h1 := hEdge_y₂ {u, v} he_X u hu_in v hv_in 1 ⟨by norm_num, by norm_num⟩
      have hvec : ((1 : ℝ) - 1) • (Pi.single u (1 : ℝ) : Fin K.n → ℝ) +
          (1 : ℝ) • Pi.single v (1 : ℝ) = Pi.single v (1 : ℝ) := by
        ext i; simp
      rw [hvec, one_mul, ← hφ u, ← hφ v, ← QuotientAddGroup.mk_add] at h1
      have hmk0 : (QuotientAddGroup.mk (δ_y₂ u v + φ u - φ v) : AddCircle (1 : ℝ)) = 0 := by
        calc (QuotientAddGroup.mk (δ_y₂ u v + φ u - φ v) : AddCircle (1 : ℝ))
            = QuotientAddGroup.mk ((φ u + δ_y₂ u v) - φ v) := by congr 1; ring
          _ = QuotientAddGroup.mk (φ u + δ_y₂ u v) - QuotientAddGroup.mk (φ v) := by
                rw [QuotientAddGroup.mk_sub]
          _ = 0 := by rw [← h1, sub_self]
      have hcoe0 : ((δ_y₂ u v + φ u - φ v : ℝ) : AddCircle (1 : ℝ)) = 0 := hmk0
      rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe0 with ⟨n, hn⟩
      rw [zsmul_one] at hn
      rw [← hn, Int.floor_intCast]
    have hm_skew : ∀ u v : Fin K.n, m_int v u = - m_int u v := by
      intro u v
      have hcomm : ({v, u} : Finset (Fin K.n)) = {u, v} := Finset.pair_comm v u
      by_cases huv : ({u, v} : Finset (Fin K.n)) ∈ E₀
      · have hvu : ({v, u} : Finset (Fin K.n)) ∈ E₀ := hcomm.symm ▸ huv
        apply Int.cast_inj (α := ℝ) |>.mp
        rw [hm_edge_pair v u hvu, Int.cast_neg, hm_edge_pair u v huv, hSkew_δ v u]
        ring
      · have hvu : ({v, u} : Finset (Fin K.n)) ∉ E₀ := fun h => huv (hcomm ▸ h)
        dsimp only [m_int]
        rw [if_neg hvu, if_neg huv]
        rfl
    have hm_cob : ∀ e ∈ E₀, ∀ u ∈ e, ∀ v ∈ e,
        (m_int u v : ℝ) = δ_y₂ u v + φ u - φ v := by
      intro e he u hu v hv
      by_cases huv : u = v
      · subst huv
        have hnot : ({u, u} : Finset (Fin K.n)) ∉ E₀ := by
          intro hh
          have hc := ((hE₀_iff _).mp hh).1
          simp at hc
        dsimp only [m_int]
        rw [if_neg hnot, Int.cast_zero, hδ_diag u]
        ring
      · have he_eq : ({u, v} : Finset (Fin K.n)) = e := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rw [Finset.mem_singleton.mp hx']; exact hv
          · rw [((hE₀_iff e).mp he).1, Finset.card_pair huv]
        exact hm_edge_pair u v (he_eq.symm ▸ he)
    have hTri_m : ∀ τ ∈ oriC₀,
        (pbtcTriFinset τ).card = 3 ∧
        pbtcTriFinset τ ⊆ C₀ ∧
        m_int τ.1 τ.2.1 + m_int τ.2.1 τ.2.2 + m_int τ.2.2 τ.1 = 0 := by
      intro τ hτ
      obtain ⟨hcard, hsub⟩ := hTriCardSub τ hτ
      refine ⟨hcard, hsub, ?_⟩
      rcases τ with ⟨a, b, c⟩
      have hab : a ≠ b := by
        rintro rfl
        have : ({a, a, c} : Finset (Fin K.n)).card ≤ 2 := by
          simpa using Finset.card_le_two (a := a) (b := c)
        dsimp [pbtcTriFinset] at hcard
        omega
      have hbc : b ≠ c := by
        rintro rfl
        have h1 : ({a, b, b} : Finset (Fin K.n)) = {a, b} := by ext x; simp
        dsimp [pbtcTriFinset] at hcard
        rw [h1] at hcard
        have := Finset.card_insert_le a ({b} : Finset (Fin K.n))
        simp at this
        omega
      have hca : c ≠ a := by
        rintro rfl
        have h1 : ({c, b, c} : Finset (Fin K.n)) = {c, b} := by ext x; simp [or_comm]
        dsimp [pbtcTriFinset] at hcard
        rw [h1] at hcard
        have := Finset.card_insert_le c ({b} : Finset (Fin K.n))
        simp at this
        omega
      have he_ab : ({a, b} : Finset (Fin K.n)) ∈ E₀ :=
        (hE₀_iff _).mpr ⟨Finset.card_pair hab, (a, b, c), hτ, by intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto⟩
      have he_bc : ({b, c} : Finset (Fin K.n)) ∈ E₀ :=
        (hE₀_iff _).mpr ⟨Finset.card_pair hbc, (a, b, c), hτ, by intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto⟩
      have he_ca : ({c, a} : Finset (Fin K.n)) ∈ E₀ :=
        (hE₀_iff _).mpr ⟨Finset.card_pair hca, (a, b, c), hτ, by intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto⟩
      apply Int.cast_eq_zero (α := ℝ) |>.mp
      push_cast
      rw [hm_edge_pair a b he_ab, hm_edge_pair b c he_bc, hm_edge_pair c a he_ca]
      have hδ_tri := hTri_δ (a, b, c) (List.mem_filter.mp hτ).1
      dsimp only at hδ_tri
      linarith
    
    have hDich :
        (C₀.card + oriC₀.length + 1 ≤ E₀.card) ∨
        (C₀.card + oriC₀.length ≤ E₀.card ∧
         ∀ e ∈ E₀, ∀ a ∈ e, ∀ b ∈ e, a ≠ b →
           ∃! j : Fin oriC₀.length, pbtcTriHasDirEdge (oriC₀[j.val]'j.isLt) a b = true) := by
      have hlen_eq : trisC₀.length = oriC₀.length := by
        rw [← hori_map, List.length_map]
      let chiC₀ : ℤ := (C₀.card : ℤ) - (E₀.card : ℤ) + (trisC₀.length : ℤ)
      have hW_eq : cut2CompWeight K X₀ C₀ =
          @ite _ (surf2BdryEdges K.n trisC₀).Nonempty (Classical.propDecidable _)
            (-chiC₀).toNat (1 - chiC₀).toNat := rfl
      rw [hW_eq] at hW₀
      by_cases hBdry : (surf2BdryEdges K.n trisC₀).Nonempty
      · simp only [hBdry, ↓reduceIte] at hW₀
        left
        omega
      · simp only [hBdry, ↓reduceIte] at hW₀
        right
        refine ⟨by omega, ?_⟩
        intro e he a ha b hb hab
        have he_sub : e ⊆ C₀ := (hE₀_sub e he).1
        have he_X : e ∈ surf2Edges K.n trisX := (hE₀_sub e he).2
        have hFEq : trisC₀.filter (fun f => decide (e ⊆ f)) =
            trisX.filter (fun f => decide (e ⊆ f)) := by
          dsimp only [trisC₀]
          rw [List.filter_filter]
          refine List.filter_congr (fun f hf => ?_)
          by_cases hef : e ⊆ f
          · have hf_sub : f ⊆ C₀ :=
              hTrapC₀ f hf ⟨a, Finset.mem_inter.mpr ⟨hef ha, he_sub ha⟩⟩
            simp [hef, hf_sub]
          · simp [hef]
        have he_not_bdryX : e ∉ surf2BdryEdges K.n trisX := by
          intro he_bX
          rcases Finset.mem_filter.mp he_bX with ⟨_, hlen1⟩
          apply hBdry
          refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
          rw [hFEq]
          exact hlen1
        obtain ⟨τ, hτ_ori, hτ_dir⟩ := hIntDir e he_X he_not_bdryX a ha b hb hab
        have ha_τ : a ∈ pbtcTriFinset τ := by
          dsimp [pbtcTriHasDirEdge] at hτ_dir
          rcases of_decide_eq_true hτ_dir with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            simp [pbtcTriFinset]
        have hf_X : pbtcTriFinset τ ∈ trisX := by
          dsimp only [trisX]
          rw [← hOriMap]
          exact List.mem_map_of_mem hτ_ori
        have hτ_sub : pbtcTriFinset τ ⊆ C₀ :=
          hTrapC₀ (pbtcTriFinset τ) hf_X ⟨a, Finset.mem_inter.mpr ⟨ha_τ, he_sub ha⟩⟩
        have hτ_oriC₀ : τ ∈ oriC₀ :=
          List.mem_filter.mpr ⟨hτ_ori, decide_eq_true hτ_sub⟩
        obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hτ_oriC₀
        refine ⟨⟨i₀, hi₀⟩, hτ_dir, ?_⟩
        intro j hj
        ext
        dsimp only
        by_contra hne
        have hτ_ne : oriC₀[j.val]'j.isLt ≠ oriC₀[i₀]'hi₀ := by
          intro heq_τ
          exact hne ((hori_nodup.getElem_inj_iff (hi := j.isLt) (hj := hi₀)).mp heq_τ)
        exact hNoDupDir _ (List.mem_filter.mp (List.getElem_mem j.isLt)).1
          _ hτ_ori hτ_ne a b ⟨hj, hτ_dir⟩
    exact ⟨φ, m_int, hN3, hC₀_ne, hori_ne, hori_nodup, hori_map, hTri_m,
      hE₀_iff, hE₀_sub, hConn_E₀, hm_skew, hm_cob, hDich⟩

  obtain ⟨φ, m_int, hN3, hC₀_ne, hori_ne, hori_nodup, hori_map, hTri_m,
    hE₀_iff, hE₀_sub, hConn_E₀, hm_skew, hm_cob, hDich⟩ := hStep1

  
  
  
  have hStep2 :
      ∃ (ε : Fin K.n → Fin K.n → ℚ) (cyc : List (Fin K.n)),
        (∀ u : Fin K.n, ε u u = 0) ∧
        (∀ u v : Fin K.n, ε v u = - ε u v) ∧
        (∀ f ∈ trisC₀, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε w u = 0) ∧
        cyc ≠ [] ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin K.n)) ∈ E₀) ∧
        (∑ k : Fin cyc.length,
          m_int (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 0 ∧
        (∑ k : Fin cyc.length,
          ε (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 1 := by
    clear hSpec hC₀ hW₀ hm_cob φ δ_y₂ ψ_K y₂_K T_K_m T_K_p cyc_m cyc_p c₁
    have he_ne : ∀ e : ↥E₀, e.1.Nonempty := fun e =>
      Finset.card_pos.mp (by have := (hE₀_iff e.1).mp e.2; omega)
    let uOf : ↥E₀ → Fin K.n := fun e => e.1.min' (he_ne e)
    let vOf : ↥E₀ → Fin K.n := fun e => e.1.max' (he_ne e)
    have huOf_mem : ∀ e : ↥E₀, uOf e ∈ e.1 := fun e => Finset.min'_mem e.1 (he_ne e)
    have hvOf_mem : ∀ e : ↥E₀, vOf e ∈ e.1 := fun e => Finset.max'_mem e.1 (he_ne e)
    have huv_lt : ∀ e : ↥E₀, uOf e < vOf e := by
      intro e
      have hle : uOf e ≤ vOf e := Finset.min'_le e.1 (vOf e) (hvOf_mem e)
      refine lt_of_le_of_ne hle (fun heq => ?_)
      have hsub : e.1 ⊆ {uOf e} := by
        intro x hx
        rw [Finset.mem_singleton]
        exact le_antisymm (heq ▸ Finset.le_max' e.1 x hx) (Finset.min'_le e.1 x hx)
      have hcard_le : e.1.card ≤ ({uOf e} : Finset (Fin K.n)).card := Finset.card_le_card hsub
      have hcard2 := ((hE₀_iff e.1).mp e.2).1
      simp [hcard2] at hcard_le
    have he_pair : ∀ e : ↥E₀, e.1 = {uOf e, vOf e} := by
      intro e
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huOf_mem e
        · rw [Finset.mem_singleton.mp hx']; exact hvOf_mem e
      · rw [((hE₀_iff e.1).mp e.2).1, Finset.card_pair (ne_of_lt (huv_lt e))]
    let uSub : ↥E₀ → ↥C₀ := fun e => ⟨uOf e, (hE₀_sub e.1 e.2).1 (huOf_mem e)⟩
    let vSub : ↥E₀ → ↥C₀ := fun e => ⟨vOf e, (hE₀_sub e.1 e.2).1 (hvOf_mem e)⟩
    let dirChain : Fin K.n → Fin K.n → (↥E₀ → ℚ) := fun x y e =>
      (if uOf e = x ∧ vOf e = y then (1 : ℚ) else 0) -
      (if vOf e = x ∧ uOf e = y then (1 : ℚ) else 0)
    let triEdgeSign : (Fin K.n × Fin K.n × Fin K.n) → (↥E₀ → ℚ) := fun τ e =>
      (if pbtcTriHasDirEdge τ (uOf e) (vOf e) = true then (1 : ℚ) else 0) -
      (if pbtcTriHasDirEdge τ (vOf e) (uOf e) = true then (1 : ℚ) else 0)
    have hdc_diag : ∀ x : Fin K.n, dirChain x x = 0 := by
      intro x; ext e; dsimp [dirChain]; simp [and_comm]
    have hdc_skew : ∀ x y : Fin K.n, dirChain y x = - dirChain x y := by
      intro x y; ext e; dsimp only [dirChain, Pi.neg_apply]
      have h1 : (if uOf e = y ∧ vOf e = x then (1 : ℚ) else 0) =
          (if vOf e = x ∧ uOf e = y then (1 : ℚ) else 0) := if_congr and_comm rfl rfl
      have h2 : (if vOf e = y ∧ uOf e = x then (1 : ℚ) else 0) =
          (if uOf e = x ∧ vOf e = y then (1 : ℚ) else 0) := if_congr and_comm rfl rfl
      rw [h1, h2]
      ring
    have hdc_lt : ∀ (x y : Fin K.n) (he : ({x, y} : Finset (Fin K.n)) ∈ E₀),
        x < y → dirChain x y = Pi.single ⟨{x, y}, he⟩ (1 : ℚ) := by
      intro x y he hxy
      let e₀ : ↥E₀ := ⟨{x, y}, he⟩
      have hu₀ : uOf e₀ = x := by
        have hmem : uOf e₀ ∈ ({x, y} : Finset (Fin K.n)) := huOf_mem e₀
        have hle_x : uOf e₀ ≤ x := Finset.min'_le e₀.1 x (by simp [e₀])
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact h1
        · exfalso
          have hy : uOf e₀ = y := Finset.mem_singleton.mp h2
          rw [hy] at hle_x
          exact not_lt_of_ge hle_x hxy
      have hv₀ : vOf e₀ = y := by
        have hmem : vOf e₀ ∈ ({x, y} : Finset (Fin K.n)) := hvOf_mem e₀
        have hle_y : y ≤ vOf e₀ := Finset.le_max' e₀.1 y (by simp [e₀])
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exfalso
          rw [h1] at hle_y
          exact not_lt_of_ge hle_y hxy
        · exact Finset.mem_singleton.mp h2
      ext e
      dsimp only [dirChain]
      have hfalse : ¬ (vOf e = x ∧ uOf e = y) := by
        rintro ⟨h1, h2⟩
        have hlt := huv_lt e
        rw [h1, h2] at hlt
        exact lt_asymm hxy hlt
      rw [if_neg hfalse, sub_zero]
      by_cases he_eq : e = e₀
      · subst he_eq
        simp [e₀, hu₀, hv₀]
      · have hne_uv : ¬ (uOf e = x ∧ vOf e = y) := by
          rintro ⟨h1, h2⟩
          apply he_eq
          apply Subtype.ext
          rw [he_pair e, h1, h2]
        rw [if_neg hne_uv, Pi.single_eq_of_ne he_eq]
    have hdc_canon : ∀ e : ↥E₀, dirChain (uOf e) (vOf e) = Pi.single e (1 : ℚ) := by
      intro e
      have he_mem : ({uOf e, vOf e} : Finset (Fin K.n)) ∈ E₀ := he_pair e ▸ e.2
      have h := hdc_lt (uOf e) (vOf e) he_mem (huv_lt e)
      have heq_sub : (⟨{uOf e, vOf e}, he_mem⟩ : ↥E₀) = e := Subtype.ext (he_pair e).symm
      rwa [heq_sub] at h
    have htri_eq_dc : ∀ τ ∈ oriC₀,
        triEdgeSign τ = dirChain τ.1 τ.2.1 + dirChain τ.2.1 τ.2.2 + dirChain τ.2.2 τ.1 := by
      rintro ⟨a, b, c⟩ hτ
      have hcard := (hTri_m (a, b, c) hτ).1
      have hab : a ≠ b := by
        rintro rfl
        have : ({a, a, c} : Finset (Fin K.n)).card ≤ 2 := by simpa using Finset.card_le_two (a := a) (b := c)
        dsimp [pbtcTriFinset] at hcard; omega
      have hbc : b ≠ c := by
        rintro rfl
        have h1 : ({a, b, b} : Finset (Fin K.n)) = {a, b} := by ext x; simp
        dsimp [pbtcTriFinset] at hcard; rw [h1] at hcard
        have := Finset.card_insert_le a ({b} : Finset (Fin K.n)); simp at this; omega
      have hca : c ≠ a := by
        rintro rfl
        have h1 : ({c, b, c} : Finset (Fin K.n)) = {c, b} := by ext x; simp [or_comm]
        dsimp [pbtcTriFinset] at hcard; rw [h1] at hcard
        have := Finset.card_insert_le c ({b} : Finset (Fin K.n)); simp at this; omega
      have hdisj : ∀ u v : Fin K.n,
          (if pbtcTriHasDirEdge (a, b, c) u v = true then (1 : ℚ) else 0) =
            (if u = a ∧ v = b then (1 : ℚ) else 0) +
            (if u = b ∧ v = c then (1 : ℚ) else 0) +
            (if u = c ∧ v = a then (1 : ℚ) else 0) := by
        intro u v
        dsimp only [pbtcTriHasDirEdge]
        simp only [decide_eq_true_eq]
        by_cases h1 : u = a ∧ v = b
        · have h2 : ¬ (u = b ∧ v = c) := fun h => hab (h1.1.symm.trans h.1)
          have h3 : ¬ (u = c ∧ v = a) := fun h => hca (h.1.symm.trans h1.1)
          rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, if_neg h3]; ring
        · by_cases h2 : u = b ∧ v = c
          · have h3 : ¬ (u = c ∧ v = a) := fun h => hbc (h2.1.symm.trans h.1)
            rw [if_pos (Or.inr (Or.inl h2)), if_neg h1, if_pos h2, if_neg h3]; ring
          · by_cases h3 : u = c ∧ v = a
            · rw [if_pos (Or.inr (Or.inr h3)), if_neg h1, if_neg h2, if_pos h3]; ring
            · have h0 : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)) := by tauto
              rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; ring
      ext e
      simp only [triEdgeSign, dirChain, Pi.add_apply]
      rw [hdisj (uOf e) (vOf e), hdisj (vOf e) (uOf e)]
      ring
    
    let d1 : (↥E₀ → ℚ) →ₗ[ℚ] (↥C₀ → ℚ) := {
      toFun := fun z w => ∑ e : ↥E₀, ((if vSub e = w then z e else 0) - (if uSub e = w then z e else 0))
      map_add' := fun z₁ z₂ => by
        ext w; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_); split_ifs <;> ring
      map_smul' := fun r z => by
        ext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_); split_ifs <;> ring
    }
    let d2 : (Fin oriC₀.length → ℚ) →ₗ[ℚ] (↥E₀ → ℚ) := {
      toFun := fun β => ∑ j : Fin oriC₀.length, β j • triEdgeSign (oriC₀[j.val]'j.isLt)
      map_add' := fun β₁ β₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r β => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    let W_ℚ : (↥E₀ → ℚ) →ₗ[ℚ] ℚ := {
      toFun := fun z => ∑ e : ↥E₀, z e * (m_int (uOf e) (vOf e) : ℚ)
      map_add' := fun z₁ z₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    }
    have hd1_W_dc : ∀ (x y : Fin K.n) (hx : x ∈ C₀) (hy : y ∈ C₀),
        ({x, y} : Finset (Fin K.n)) ∈ E₀ →
        d1 (dirChain x y) = Pi.single ⟨y, hy⟩ (1 : ℚ) - Pi.single ⟨x, hx⟩ (1 : ℚ) ∧
        W_ℚ (dirChain x y) = (m_int x y : ℚ) := by
      have haux_lt : ∀ (a b : Fin K.n) (ha : a ∈ C₀) (hb : b ∈ C₀)
          (he : ({a, b} : Finset (Fin K.n)) ∈ E₀), a < b →
          d1 (dirChain a b) = Pi.single ⟨b, hb⟩ (1 : ℚ) - Pi.single ⟨a, ha⟩ (1 : ℚ) ∧
          W_ℚ (dirChain a b) = (m_int a b : ℚ) := by
        intro a b ha hb he hab
        let e₀ : ↥E₀ := ⟨{a, b}, he⟩
        have h_eq := hdc_lt a b he hab
        have h_canon := hdc_canon e₀
        have heq_single : Pi.single e₀ (1 : ℚ) = dirChain (uOf e₀) (vOf e₀) := h_canon.symm
        have hu₀ : uOf e₀ = a := by
          have hmem : uOf e₀ ∈ ({a, b} : Finset (Fin K.n)) := huOf_mem e₀
          have hle_a : uOf e₀ ≤ a := Finset.min'_le e₀.1 a (by simp [e₀])
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact h1
          · exfalso
            have hb_eq : uOf e₀ = b := Finset.mem_singleton.mp h2
            rw [hb_eq] at hle_a
            exact not_lt_of_ge hle_a hab
        have hv₀ : vOf e₀ = b := by
          have hmem : vOf e₀ ∈ ({a, b} : Finset (Fin K.n)) := hvOf_mem e₀
          have hle_b : b ≤ vOf e₀ := Finset.le_max' e₀.1 b (by simp [e₀])
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exfalso
            rw [h1] at hle_b
            exact not_lt_of_ge hle_b hab
          · exact Finset.mem_singleton.mp h2
        have huS : uSub e₀ = ⟨a, ha⟩ := Subtype.ext hu₀
        have hvS : vSub e₀ = ⟨b, hb⟩ := Subtype.ext hv₀
        rw [h_eq]
        constructor
        · ext w
          change (∑ e : ↥E₀, ((if vSub e = w then (Pi.single e₀ (1 : ℚ) : ↥E₀ → ℚ) e else 0) -
            (if uSub e = w then (Pi.single e₀ (1 : ℚ) : ↥E₀ → ℚ) e else 0))) = _
          rw [Finset.sum_eq_single e₀]
          · simp only [e₀, Pi.single_eq_same, Pi.sub_apply, hvS, huS, Pi.single_apply, eq_comm]
          · intro e _ hne
            simp [Pi.single_eq_of_ne hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
        · change (∑ e : ↥E₀, (Pi.single e₀ (1 : ℚ) : ↥E₀ → ℚ) e * (m_int (uOf e) (vOf e) : ℚ)) = _
          rw [Finset.sum_eq_single e₀]
          · simp [e₀, hu₀, hv₀]
          · intro e _ hne
            simp [Pi.single_eq_of_ne hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
      intro x y hx hy he
      have hne : x ≠ y := by
        rintro rfl
        have hc := ((hE₀_iff _).mp he).1
        simp at hc
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux_lt x y hx hy he hlt
      · have he' : ({y, x} : Finset (Fin K.n)) ∈ E₀ := Finset.pair_comm x y ▸ he
        obtain ⟨hd, hw⟩ := haux_lt y x hy hx he' hgt
        rw [hdc_skew x y, map_neg] at hd
        rw [hdc_skew x y, map_neg] at hw
        constructor
        · calc d1 (dirChain x y) = - (- d1 (dirChain x y)) := (neg_neg _).symm
            _ = - (Pi.single ⟨x, hx⟩ 1 - Pi.single ⟨y, hy⟩ 1) := by rw [hd]
            _ = Pi.single ⟨y, hy⟩ 1 - Pi.single ⟨x, hx⟩ 1 := by abel
        · have hm : (m_int y x : ℚ) = - (m_int x y : ℚ) := by rw [hm_skew x y, Int.cast_neg]
          linarith
    have hRange_le : LinearMap.range d2 ≤ LinearMap.ker d1 ⊓ LinearMap.ker W_ℚ := by
      rintro _ ⟨β, rfl⟩
      have hτ_ker : ∀ τ ∈ oriC₀, d1 (triEdgeSign τ) = 0 ∧ W_ℚ (triEdgeSign τ) = 0 := by
        rintro ⟨a, b, c⟩ hτ
        obtain ⟨hcard, hsub, hm_sum⟩ := hTri_m (a, b, c) hτ
        have ha : a ∈ C₀ := hsub (by simp [pbtcTriFinset])
        have hb : b ∈ C₀ := hsub (by simp [pbtcTriFinset])
        have hc : c ∈ C₀ := hsub (by simp [pbtcTriFinset])
        have hab : a ≠ b := by
          rintro rfl; have : ({a, a, c} : Finset (Fin K.n)).card ≤ 2 := by simpa using Finset.card_le_two (a := a) (b := c)
          dsimp [pbtcTriFinset] at hcard; omega
        have hbc : b ≠ c := by
          rintro rfl; have h1 : ({a, b, b} : Finset (Fin K.n)) = {a, b} := by ext x; simp
          dsimp [pbtcTriFinset] at hcard; rw [h1] at hcard
          have := Finset.card_insert_le a ({b} : Finset (Fin K.n)); simp at this; omega
        have hca : c ≠ a := by
          rintro rfl; have h1 : ({c, b, c} : Finset (Fin K.n)) = {c, b} := by ext x; simp [or_comm]
          dsimp [pbtcTriFinset] at hcard; rw [h1] at hcard
          have := Finset.card_insert_le c ({b} : Finset (Fin K.n)); simp at this; omega
        have he_ab : ({a, b} : Finset (Fin K.n)) ∈ E₀ :=
          (hE₀_iff _).mpr ⟨Finset.card_pair hab, (a, b, c), hτ, by intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto⟩
        have he_bc : ({b, c} : Finset (Fin K.n)) ∈ E₀ :=
          (hE₀_iff _).mpr ⟨Finset.card_pair hbc, (a, b, c), hτ, by intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto⟩
        have he_ca : ({c, a} : Finset (Fin K.n)) ∈ E₀ :=
          (hE₀_iff _).mpr ⟨Finset.card_pair hca, (a, b, c), hτ, by intro x hx; simp [pbtcTriFinset] at hx ⊢; tauto⟩
        obtain ⟨hd_ab, hw_ab⟩ := hd1_W_dc a b ha hb he_ab
        obtain ⟨hd_bc, hw_bc⟩ := hd1_W_dc b c hb hc he_bc
        obtain ⟨hd_ca, hw_ca⟩ := hd1_W_dc c a hc ha he_ca
        rw [htri_eq_dc (a, b, c) hτ]
        constructor
        · rw [map_add, map_add, hd_ab, hd_bc, hd_ca]; abel
        · rw [map_add, map_add, hw_ab, hw_bc, hw_ca]
          exact_mod_cast hm_sum
      refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
      · dsimp [d2]
        rw [map_sum]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [map_smul, (hτ_ker _ (List.getElem_mem j.isLt)).1, smul_zero]
      · dsimp [d2]
        rw [map_sum]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [map_smul, (hτ_ker _ (List.getElem_mem j.isLt)).2, smul_zero]
    
    obtain ⟨v₀, hv₀⟩ := hC₀_ne
    let aug : (↥C₀ → ℚ) →ₗ[ℚ] ℚ := {
      toFun := fun f => ∑ w : ↥C₀, f w
      map_add' := fun f₁ f₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.mul_sum]
    }
    have haug_ne : aug ≠ 0 := by
      intro h0
      have h1 : aug (Pi.single ⟨v₀, hv₀⟩ (1 : ℚ)) = 0 := by rw [h0]; rfl
      change (∑ w : ↥C₀, Pi.single (⟨v₀, hv₀⟩ : ↥C₀) (1 : ℚ) w) = 0 at h1
      rw [Finset.sum_eq_single ⟨v₀, hv₀⟩] at h1
      · norm_num at h1
      · intro w _ hne; rw [Pi.single_eq_of_ne hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hfr_aug : Module.finrank ℚ (LinearMap.ker aug) + 1 = C₀.card := by
      rw [Module.Dual.finrank_ker_add_one_of_ne_zero haug_ne,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hRange_d1_aug : LinearMap.range d1 ≤ LinearMap.ker aug := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change (∑ w : ↥C₀, ∑ e : ↥E₀, ((if vSub e = w then z e else 0) -
        (if uSub e = w then z e else 0))) = 0
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [Finset.sum_sub_distrib]
      simp
    have hfr_d1_le : Module.finrank ℚ (LinearMap.range d1) ≤ Module.finrank ℚ (LinearMap.ker aug) :=
      Submodule.finrank_mono hRange_d1_aug
    have hfr_d1_rn : Module.finrank ℚ (LinearMap.range d1) + Module.finrank ℚ (LinearMap.ker d1) = E₀.card := by
      rw [LinearMap.finrank_range_add_finrank_ker d1,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    let K1 := LinearMap.ker d1
    let W_res : ↥K1 →ₗ[ℚ] ℚ := W_ℚ.domRestrict K1
    have hfr_Wres_rn : Module.finrank ℚ (LinearMap.range W_res) +
        Module.finrank ℚ (LinearMap.ker W_res) = Module.finrank ℚ ↥K1 :=
      LinearMap.finrank_range_add_finrank_ker W_res
    have hfr_Wres_le1 : Module.finrank ℚ (LinearMap.range W_res) ≤ 1 := by
      have h := Submodule.finrank_le (LinearMap.range W_res)
      rwa [Module.finrank_self] at h
    let eKer : ↥(LinearMap.ker W_res) ≃ₗ[ℚ] ↥(K1 ⊓ LinearMap.ker W_ℚ) := {
      toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hfr_ker_eq : Module.finrank ℚ (LinearMap.ker W_res) =
        Module.finrank ℚ ↥(K1 ⊓ LinearMap.ker W_ℚ) := eKer.finrank_eq
    have hfr_lower : E₀.card ≤ C₀.card + Module.finrank ℚ ↥(K1 ⊓ LinearMap.ker W_ℚ) := by
      dsimp only [K1] at hfr_Wres_rn hfr_ker_eq ⊢
      omega
    have hfr_d2_rn : Module.finrank ℚ (LinearMap.range d2) +
        Module.finrank ℚ (LinearMap.ker d2) = oriC₀.length := by
      rw [LinearMap.finrank_range_add_finrank_ker d2,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hfr_strict : Module.finrank ℚ (LinearMap.range d2) <
        Module.finrank ℚ ↥(K1 ⊓ LinearMap.ker W_ℚ) := by
      rcases hDich with hBdryCard | ⟨hClosedCard, hUniqDir⟩
      · omega
      · let β_fund : Fin oriC₀.length → ℚ := fun _ => 1
        have hori_pos : 0 < oriC₀.length := List.length_pos_of_ne_nil hori_ne
        have hβ_ker : β_fund ∈ LinearMap.ker d2 := by
          rw [LinearMap.mem_ker]
          ext e
          simp only [Pi.zero_apply]
          change (∑ j : Fin oriC₀.length, β_fund j • triEdgeSign (oriC₀[j.val]'j.isLt)) e = 0
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, β_fund, triEdgeSign, one_mul, Finset.sum_sub_distrib]
          obtain ⟨j₁, hj₁, hun₁⟩ := hUniqDir e.1 e.2 (uOf e) (huOf_mem e) (vOf e) (hvOf_mem e) (ne_of_lt (huv_lt e))
          obtain ⟨j₂, hj₂, hun₂⟩ := hUniqDir e.1 e.2 (vOf e) (hvOf_mem e) (uOf e) (huOf_mem e) (ne_of_gt (huv_lt e))
          have hs1 : (∑ j : Fin oriC₀.length, if pbtcTriHasDirEdge (oriC₀[j.val]'j.isLt) (uOf e) (vOf e) = true then (1 : ℚ) else 0) = 1 := by
            rw [Finset.sum_eq_single j₁]
            · simp [hj₁]
            · intro j _ hne
              have hf : pbtcTriHasDirEdge (oriC₀[j.val]'j.isLt) (uOf e) (vOf e) ≠ true :=
                fun ht => hne (hun₁ j ht)
              simp [hf]
            · intro hm; exact False.elim (hm (Finset.mem_univ j₁))
          have hs2 : (∑ j : Fin oriC₀.length, if pbtcTriHasDirEdge (oriC₀[j.val]'j.isLt) (vOf e) (uOf e) = true then (1 : ℚ) else 0) = 1 := by
            rw [Finset.sum_eq_single j₂]
            · simp [hj₂]
            · intro j _ hne
              have hf : pbtcTriHasDirEdge (oriC₀[j.val]'j.isLt) (vOf e) (uOf e) ≠ true :=
                fun ht => hne (hun₂ j ht)
              simp [hf]
            · intro hm; exact False.elim (hm (Finset.mem_univ j₂))
          rw [hs1, hs2, sub_self]
        have hβ_ne : (⟨β_fund, hβ_ker⟩ : ↥(LinearMap.ker d2)) ≠ 0 := by
          intro h0
          have h1 : β_fund ⟨0, hori_pos⟩ = 0 := congr_fun (congr_arg Subtype.val h0) ⟨0, hori_pos⟩
          norm_num [β_fund] at h1
        have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker d2) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨β_fund, hβ_ker⟩, hβ_ne⟩
        omega
    have hEx_zQ : ∃ z_ℚ : ↥E₀ → ℚ, z_ℚ ∈ K1 ⊓ LinearMap.ker W_ℚ ∧ z_ℚ ∉ LinearMap.range d2 := by
      by_contra hAll
      push_neg at hAll
      have hle := Submodule.finrank_mono (s := K1 ⊓ LinearMap.ker W_ℚ) (t := LinearMap.range d2) hAll
      omega
    obtain ⟨z_ℚ, hzQ_ker, hzQ_not_im⟩ := hEx_zQ
    
    let D : ℕ := ∏ e : ↥E₀, (z_ℚ e).den
    have hD_pos : 0 < D := Finset.prod_pos (fun e _ => Rat.den_pos (z_ℚ e))
    have hD_q_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let z_int : ↥E₀ → ℤ := fun e => (z_ℚ e).num * ((D / (z_ℚ e).den : ℕ) : ℤ)
    let z_vec : ↥E₀ → ℚ := fun e => (z_int e : ℚ)
    have hz_vec_eq : z_vec = (D : ℚ) • z_ℚ := by
      ext e
      dsimp only [z_vec, z_int, Pi.smul_apply, smul_eq_mul]
      have hdvd : (z_ℚ e).den ∣ D :=
        Finset.dvd_prod_of_mem (fun x => (z_ℚ x).den) (Finset.mem_univ e)
      have hmul : (z_ℚ e).den * (D / (z_ℚ e).den) = D := Nat.mul_div_cancel' hdvd
      calc (((z_ℚ e).num * ((D / (z_ℚ e).den : ℕ) : ℤ) : ℤ) : ℚ)
          = ((z_ℚ e).num : ℚ) * ((D / (z_ℚ e).den : ℕ) : ℚ) := by
              rw [Int.cast_mul, Int.cast_natCast]
        _ = (z_ℚ e * ((z_ℚ e).den : ℚ)) * ((D / (z_ℚ e).den : ℕ) : ℚ) := by
              rw [Rat.mul_den_eq_num]
        _ = (((z_ℚ e).den : ℚ) * ((D / (z_ℚ e).den : ℕ) : ℚ)) * z_ℚ e := by ring
        _ = (D : ℚ) * z_ℚ e := by rw [← Nat.cast_mul, hmul]
    have hz_vec_ker : z_vec ∈ K1 ⊓ LinearMap.ker W_ℚ := by
      rw [hz_vec_eq]
      exact Submodule.smul_mem _ (D : ℚ) hzQ_ker
    have hz_vec_not_im : z_vec ∉ LinearMap.range d2 := by
      intro him
      apply hzQ_not_im
      have hsmul := Submodule.smul_mem (LinearMap.range d2) (D : ℚ)⁻¹ him
      rwa [hz_vec_eq, inv_smul_smul₀ hD_q_ne] at hsmul
    
    let U := LinearMap.range d2
    let q := Submodule.mkQ U
    have hqz : q z_vec ≠ 0 := fun h0 =>
      hz_vec_not_im ((Submodule.Quotient.mk_eq_zero U).mp h0)
    let B := Module.Basis.ofVectorSpace ℚ ((↥E₀ → ℚ) ⧸ U)
    have hrepr : B.repr (q z_vec) ≠ 0 := fun hr =>
      hqz (B.repr.injective (by rw [hr, map_zero]))
    obtain ⟨idx_B, hidx_B⟩ := Finsupp.ne_iff.mp hrepr
    let ω₀ : (↥E₀ → ℚ) →ₗ[ℚ] ℚ := (B.coord idx_B).comp q
    have hω₀_ne : ω₀ z_vec ≠ 0 := hidx_B
    let ω : (↥E₀ → ℚ) →ₗ[ℚ] ℚ := (ω₀ z_vec)⁻¹ • ω₀
    have hω_im : ∀ y ∈ U, ω y = 0 := by
      intro y hy
      have hqy : q y = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hy
      simp [ω, ω₀, hqy]
    have hω_z : ω z_vec = 1 := by
      dsimp [ω]
      exact inv_mul_cancel₀ hω₀_ne
    let ε : Fin K.n → Fin K.n → ℚ := fun x y => ω (dirChain x y)
    have hε_diag : ∀ u : Fin K.n, ε u u = 0 := fun u => by simp [ε, hdc_diag]
    have hε_skew : ∀ u v : Fin K.n, ε v u = - ε u v := fun u v => by
      dsimp only [ε]
      rw [hdc_skew u v, map_neg]
    have hε_canon : ∀ e : ↥E₀, ε (uOf e) (vOf e) = ω (Pi.single e (1 : ℚ)) := fun e => by
      simp [ε, hdc_canon]
    have hε_tri : ∀ f ∈ trisC₀, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε w u = 0 := by
      intro f hf u hu v hv w hw
      rw [← hori_map] at hf
      rcases List.mem_map.mp hf with ⟨⟨a, b, c⟩, hτ, rfl⟩
      obtain ⟨i₀, hi₀, heq_τ⟩ := List.mem_iff_getElem.mp hτ
      have htri_in_U : triEdgeSign (a, b, c) ∈ U := by
        refine ⟨Pi.single ⟨i₀, hi₀⟩ (1 : ℚ), ?_⟩
        dsimp [d2]
        rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
        · simp [heq_τ]
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have habc : ε a b + ε b c + ε c a = 0 := by
        dsimp [ε]
        rw [← map_add, ← map_add, ← htri_eq_dc (a, b, c) hτ]
        exact hω_im _ htri_in_U
      have haa := hε_diag a; have hbb := hε_diag b; have hcc := hε_diag c
      have hba := hε_skew a b; have hcb := hε_skew b c; have hac := hε_skew c a
      simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;>
        linarith
    
    let IsEdgeChain : List (Fin K.n) → Fin K.n → Fin K.n → Prop :=
      fun l => List.rec (fun u v => u = v)
        (fun x _ ih u v => ({u, x} : Finset (Fin K.n)) ∈ E₀ ∧ ih x v) l
    let revChain : List (Fin K.n) → Fin K.n → List (Fin K.n) :=
      fun l => List.rec (fun _ => []) (fun x _ ih u => ih x ++ [u]) l
    let chainSum : (Fin K.n → Fin K.n → ℚ) → List (Fin K.n) → Fin K.n → ℚ :=
      fun g l => List.rec (fun _ => (0 : ℚ)) (fun x _ ih u => g u x + ih x) l
    have hEC_append : ∀ (p₁ p₂ : List (Fin K.n)) (u v w : Fin K.n),
        IsEdgeChain p₁ u v → IsEdgeChain p₂ v w → IsEdgeChain (p₁ ++ p₂) u w := by
      intro p₁
      induction p₁ with
      | nil =>
        intro p₂ u v w huv hvw
        change u = v at huv; subst huv; exact hvw
      | cons x xs ih =>
        intro p₂ u v w ⟨hux, hxs⟩ hvw
        exact ⟨hux, ih p₂ x v w hxs hvw⟩
    have hEC_rev : ∀ (p : List (Fin K.n)) (u v : Fin K.n),
        IsEdgeChain p u v → IsEdgeChain (revChain p u) v u := by
      intro p
      induction p with
      | nil =>
        intro u v huv; change u = v at huv; exact huv.symm
      | cons x xs ih =>
        intro u v ⟨hux, hxs⟩
        refine hEC_append (revChain xs x) [u] v x u (ih x v hxs) ?_
        exact ⟨Finset.pair_comm u x ▸ hux, rfl⟩
    have hCS_append : ∀ (g : Fin K.n → Fin K.n → ℚ) (p₁ p₂ : List (Fin K.n)) (u v w : Fin K.n),
        IsEdgeChain p₁ u v →
        chainSum g (p₁ ++ p₂) u = chainSum g p₁ u + chainSum g p₂ v := by
      intro g p₁
      induction p₁ with
      | nil =>
        intro p₂ u v _ huv
        change u = v at huv; subst huv
        change chainSum g p₂ u = 0 + chainSum g p₂ u
        ring
      | cons x xs ih =>
        intro p₂ u v w ⟨_, hxs⟩
        change g u x + chainSum g (xs ++ p₂) x = (g u x + chainSum g xs x) + chainSum g p₂ v
        rw [ih p₂ x v w hxs]
        ring
    have hCS_rev : ∀ (g : Fin K.n → Fin K.n → ℚ), (∀ a b, g b a = - g a b) →
        ∀ (p : List (Fin K.n)) (u v : Fin K.n),
          IsEdgeChain p u v → chainSum g (revChain p u) v = - chainSum g p u := by
      intro g hg p
      induction p with
      | nil =>
        intro u v _; change (0 : ℚ) = - 0; ring
      | cons x xs ih =>
        intro u v ⟨_, hxs⟩
        change chainSum g (revChain xs x ++ [u]) v = - (g u x + chainSum g xs x)
        rw [hCS_append g (revChain xs x) [u] v x u (hEC_rev xs x v hxs), ih x v hxs]
        change - chainSum g xs x + (g x u + 0) = - (g u x + chainSum g xs x)
        rw [hg u x]
        ring
    have hExPath : ∀ v ∈ C₀, ∃ p : List (Fin K.n), IsEdgeChain p v₀ v := by
      intro v hv
      have hrt := hConn_E₀ v₀ hv₀ v hv
      clear hv
      induction hrt with
      | refl => exact ⟨[], rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨p, hp⟩ := ih
        exact ⟨p ++ [b], hEC_append p [b] v₀ a b hp ⟨hab, rfl⟩⟩
    let p_of : Fin K.n → List (Fin K.n) := fun v =>
      if hv : v ∈ C₀ then Classical.choose (hExPath v hv) else []
    have hp_of : ∀ v (hv : v ∈ C₀), IsEdgeChain (p_of v) v₀ v := by
      intro v hv
      dsimp [p_of]
      rw [dif_pos hv]
      exact Classical.choose_spec (hExPath v hv)
    let W_e : ↥E₀ → List (Fin K.n) := fun e =>
      p_of (uOf e) ++ ([vOf e] ++ revChain (p_of (vOf e)) v₀)
    have hW_e_ec : ∀ e : ↥E₀, IsEdgeChain (W_e e) v₀ v₀ := by
      intro e
      have hu_c : uOf e ∈ C₀ := (uSub e).2
      have hv_c : vOf e ∈ C₀ := (vSub e).2
      have he_mem : ({uOf e, vOf e} : Finset (Fin K.n)) ∈ E₀ := he_pair e ▸ e.2
      refine hEC_append (p_of (uOf e)) ([vOf e] ++ revChain (p_of (vOf e)) v₀) v₀ (uOf e) v₀
        (hp_of (uOf e) hu_c) ?_
      exact hEC_append [vOf e] (revChain (p_of (vOf e)) v₀) (uOf e) (vOf e) v₀
        ⟨he_mem, rfl⟩ (hEC_rev (p_of (vOf e)) v₀ (vOf e) (hp_of (vOf e) hv_c))
    have hW_e_cs : ∀ (g : Fin K.n → Fin K.n → ℚ), (∀ a b, g b a = - g a b) →
        ∀ e : ↥E₀,
          chainSum g (W_e e) v₀ =
            g (uOf e) (vOf e) + (chainSum g (p_of (uOf e)) v₀ - chainSum g (p_of (vOf e)) v₀) := by
      intro g hg e
      have hu_c : uOf e ∈ C₀ := (uSub e).2
      have hv_c : vOf e ∈ C₀ := (vSub e).2
      have he_mem : ({uOf e, vOf e} : Finset (Fin K.n)) ∈ E₀ := he_pair e ▸ e.2
      dsimp only [W_e]
      rw [hCS_append g (p_of (uOf e)) _ v₀ (uOf e) v₀ (hp_of (uOf e) hu_c),
          hCS_append g [vOf e] _ (uOf e) (vOf e) v₀ ⟨he_mem, rfl⟩,
          hCS_rev g hg (p_of (vOf e)) v₀ (vOf e) (hp_of (vOf e) hv_c)]
      change chainSum g (p_of (uOf e)) v₀ + ((g (uOf e) (vOf e) + 0) + - chainSum g (p_of (vOf e)) v₀) = _
      ring
    have hFlat_ec_cs : ∀ (ws : List (List (Fin K.n))),
        (∀ w ∈ ws, IsEdgeChain w v₀ v₀) →
        IsEdgeChain ws.flatten v₀ v₀ ∧
        ∀ g : Fin K.n → Fin K.n → ℚ,
          chainSum g ws.flatten v₀ = (ws.map (fun w => chainSum g w v₀)).sum := by
      intro ws
      induction ws with
      | nil =>
        intro _
        exact ⟨rfl, fun _ => rfl⟩
      | cons w rest ih =>
        intro hmem
        have hw := hmem w (by simp)
        obtain ⟨hrest_ec, hrest_cs⟩ := ih (fun w' hw' => hmem w' (by simp [hw']))
        refine ⟨hEC_append w rest.flatten v₀ v₀ v₀ hw hrest_ec, fun g => ?_⟩
        simp only [List.flatten_cons, List.map_cons, List.sum_cons]
        rw [hCS_append g w rest.flatten v₀ v₀ v₀ hw, hrest_cs g]
    let piece : ↥E₀ → List (Fin K.n) := fun e =>
      (List.replicate (z_int e).natAbs
        (if 0 ≤ z_int e then W_e e else revChain (W_e e) v₀)).flatten
    have hpiece_ec : ∀ e : ↥E₀, IsEdgeChain (piece e) v₀ v₀ := by
      intro e
      refine (hFlat_ec_cs _ ?_).1
      intro w hw
      rw [List.mem_replicate.mp hw |>.2]
      split_ifs
      · exact hW_e_ec e
      · exact hEC_rev (W_e e) v₀ v₀ (hW_e_ec e)
    have hpiece_cs : ∀ (g : Fin K.n → Fin K.n → ℚ), (∀ a b, g b a = - g a b) →
        ∀ e : ↥E₀, chainSum g (piece e) v₀ = z_vec e * chainSum g (W_e e) v₀ := by
      intro g hg e
      let base := if 0 ≤ z_int e then W_e e else revChain (W_e e) v₀
      have hbase_ec : IsEdgeChain base v₀ v₀ := by
        dsimp [base]; split_ifs
        · exact hW_e_ec e
        · exact hEC_rev (W_e e) v₀ v₀ (hW_e_ec e)
      have hrep := (hFlat_ec_cs (List.replicate (z_int e).natAbs base)
        (fun w hw => (List.mem_replicate.mp hw).2 ▸ hbase_ec)).2 g
      change chainSum g (List.replicate (z_int e).natAbs base).flatten v₀ = _
      rw [hrep, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      dsimp [base, z_vec]
      by_cases hnonneg : 0 ≤ z_int e
      · rw [if_pos hnonneg]
        have hnat : ((z_int e).natAbs : ℤ) = z_int e := Int.natAbs_of_nonneg hnonneg
        have hq : ((z_int e).natAbs : ℚ) = (z_int e : ℚ) := by
          rw [← Int.cast_natCast, hnat]
        rw [hq]
      · rw [if_neg hnonneg, hCS_rev g hg (W_e e) v₀ v₀ (hW_e_ec e)]
        have hneg : ((z_int e).natAbs : ℤ) = - z_int e := by omega
        have hq : ((z_int e).natAbs : ℚ) = - (z_int e : ℚ) := by
          rw [← Int.cast_natCast, hneg, Int.cast_neg]
        rw [hq]
        ring
    let cyc : List (Fin K.n) := ((Finset.univ : Finset ↥E₀).toList.map piece).flatten
    have hcyc_ec : IsEdgeChain cyc v₀ v₀ := by
      refine (hFlat_ec_cs _ ?_).1
      intro w hw
      rcases List.mem_map.mp hw with ⟨e, _, rfl⟩
      exact hpiece_ec e
    have hcyc_cs : ∀ (g : Fin K.n → Fin K.n → ℚ), (∀ a b, g b a = - g a b) →
        chainSum g cyc v₀ = ∑ e : ↥E₀, z_vec e * g (uOf e) (vOf e) := by
      intro g hg
      have hflat := (hFlat_ec_cs ((Finset.univ : Finset ↥E₀).toList.map piece) (by
        intro w hw; rcases List.mem_map.mp hw with ⟨e, _, rfl⟩; exact hpiece_ec e)).2 g
      dsimp only [cyc]
      rw [hflat, List.map_map]
      have hlist_sum : (((Finset.univ : Finset ↥E₀).toList.map
          ((fun w => chainSum g w v₀) ∘ piece)).sum) =
          ∑ e : ↥E₀, chainSum g (piece e) v₀ := by
        have h1 := List.sum_toFinset (fun e : ↥E₀ => chainSum g (piece e) v₀)
          (Finset.nodup_toList (Finset.univ : Finset ↥E₀))
        rw [Finset.toList_toFinset] at h1
        exact h1.symm
      rw [hlist_sum]
      have hstep : ∑ e : ↥E₀, chainSum g (piece e) v₀ =
          (∑ e : ↥E₀, z_vec e * g (uOf e) (vOf e)) +
          ∑ e : ↥E₀, z_vec e * (chainSum g (p_of (uOf e)) v₀ - chainSum g (p_of (vOf e)) v₀) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [hpiece_cs g hg e, hW_e_cs g hg e, mul_add]
      rw [hstep]
      suffices hpot0 : ∑ e : ↥E₀, z_vec e *
          (chainSum g (p_of (uOf e)) v₀ - chainSum g (p_of (vOf e)) v₀) = 0 by
        rw [hpot0, add_zero]
      let ψ_g : ↥C₀ → ℚ := fun w => chainSum g (p_of w.1) v₀
      have hterm : ∀ e : ↥E₀,
          z_vec e * (chainSum g (p_of (uOf e)) v₀ - chainSum g (p_of (vOf e)) v₀) =
          - ∑ w : ↥C₀, ((if vSub e = w then z_vec e else 0) -
              (if uSub e = w then z_vec e else 0)) * ψ_g w := by
        intro e
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change z_vec e * (ψ_g (uSub e) - ψ_g (vSub e)) = - (z_vec e * ψ_g (vSub e) - z_vec e * ψ_g (uSub e))
        ring
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_comm]
      have hd1_zero : d1 z_vec = 0 := LinearMap.mem_ker.mp hz_vec_ker.1
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [← Finset.sum_mul]
      have hw0 : (d1 z_vec) w = 0 := by rw [hd1_zero]; rfl
      change (∑ e : ↥E₀, ((if vSub e = w then z_vec e else 0) -
        (if uSub e = w then z_vec e else 0))) = 0 at hw0
      rw [hw0, zero_mul]
    have hcs_ε : chainSum ε cyc v₀ = 1 := by
      rw [hcyc_cs ε hε_skew]
      have hz_exp : z_vec = ∑ e : ↥E₀, z_vec e • Pi.single e (1 : ℚ) := by
        ext e
        rw [Finset.sum_apply, Finset.sum_eq_single e]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro hm; exact False.elim (hm (Finset.mem_univ e))
      calc ∑ e : ↥E₀, z_vec e * ε (uOf e) (vOf e)
          = ∑ e : ↥E₀, z_vec e * ω (Pi.single e (1 : ℚ)) := by simp_rw [hε_canon]
        _ = ω (∑ e : ↥E₀, z_vec e • Pi.single e (1 : ℚ)) := by
              rw [map_sum]; simp [map_smul, smul_eq_mul]
        _ = ω z_vec := by rw [← hz_exp]
        _ = 1 := hω_z
    have hcyc_ne : cyc ≠ [] := by
      intro hnil
      rw [hnil] at hcs_ε
      change (0 : ℚ) = 1 at hcs_ε
      exact zero_ne_one hcs_ε
    have hcs_m : chainSum (fun a b => (m_int a b : ℚ)) cyc v₀ = 0 := by
      rw [hcyc_cs (fun a b => (m_int a b : ℚ)) (fun a b => by rw [hm_skew a b, Int.cast_neg])]
      exact LinearMap.mem_ker.mp hz_vec_ker.2
    
    have hEC_index : ∀ (l : List (Fin K.n)) (hl : 0 < l.length) (u v : Fin K.n),
        IsEdgeChain l u v →
        l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one) = v ∧
        ({u, l[0]'hl} : Finset (Fin K.n)) ∈ E₀ ∧
        (∀ (i : ℕ) (hi : i + 1 < l.length),
          ({l[i]'(Nat.lt_of_succ_lt hi), l[i + 1]'hi} : Finset (Fin K.n)) ∈ E₀) ∧
        (∀ g : Fin K.n → Fin K.n → ℚ,
          chainSum g l u = g u (l[0]'hl) +
            ∑ i ∈ Finset.range (l.length - 1),
              (if hi : i + 1 < l.length then
                g (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) else 0)) := by
      intro l
      induction l with
      | nil => intro hl; simp at hl
      | cons x xs ih =>
        intro hl u v ⟨hux, hxs⟩
        cases xs with
        | nil =>
          change x = v at hxs
          refine ⟨by simpa using hxs, hux, fun i hi => by simp at hi, fun g => ?_⟩
          change g u x + 0 = g u x + ∑ i ∈ Finset.range 0, _
          simp
        | cons y ys =>
          have hys_pos : 0 < (y :: ys).length := by simp
          obtain ⟨hlast, hxy, hcons, hsum⟩ := ih hys_pos x v hxs
          refine ⟨?_, hux, ?_, ?_⟩
          · exact (List.getElem_cons_succ x (y :: ys) ys.length _).trans hlast
          · intro i hi
            cases i with
            | zero => exact hxy
            | succ j =>
              have hj : j + 1 < (y :: ys).length := by simp at hi ⊢; omega
              exact hcons j hj
          · intro g
            have hlen_sub : (x :: y :: ys).length - 1 = ((y :: ys).length - 1) + 1 := by
              simp
            change g u x + chainSum g (y :: ys) x = g u x +
              ∑ i ∈ Finset.range ((x :: y :: ys).length - 1),
                (if hi : i + 1 < (x :: y :: ys).length then
                  g ((x :: y :: ys)[i]'(Nat.lt_of_succ_lt hi)) ((x :: y :: ys)[i + 1]'hi) else 0)
            rw [hsum g, hlen_sub, Finset.sum_range_succ']
            have h0 : (if hi : 0 + 1 < (x :: y :: ys).length then
                g ((x :: y :: ys)[0]'(Nat.lt_of_succ_lt hi)) ((x :: y :: ys)[0 + 1]'hi) else 0) =
                g x y := by
              have hi0 : 0 + 1 < (x :: y :: ys).length := by simp
              rw [dif_pos hi0]; rfl
            have hshift : (∑ k ∈ Finset.range ((y :: ys).length - 1),
                (if hi : (k + 1) + 1 < (x :: y :: ys).length then
                  g ((x :: y :: ys)[k + 1]'(Nat.lt_of_succ_lt hi))
                    ((x :: y :: ys)[(k + 1) + 1]'hi) else 0)) =
                ∑ k ∈ Finset.range ((y :: ys).length - 1),
                  (if hi : k + 1 < (y :: ys).length then
                    g ((y :: ys)[k]'(Nat.lt_of_succ_lt hi)) ((y :: ys)[k + 1]'hi) else 0) := by
              refine Finset.sum_congr rfl (fun k hk => ?_)
              have hk_lt : k < ys.length := by
                simp only [List.length_cons, Nat.add_sub_cancel] at hk
                exact Finset.mem_range.mp hk
              have hk1 : k + 1 < (y :: ys).length := by simp only [List.length_cons]; omega
              have hk2 : (k + 1) + 1 < (x :: y :: ys).length := by simp only [List.length_cons]; omega
              rw [dif_pos hk2, dif_pos hk1]; rfl
            rw [h0, hshift]
            change g u x + (g x y + _) = _
            ring
    have hL_pos : 0 < cyc.length := List.length_pos_of_ne_nil hcyc_ne
    obtain ⟨hcyc_last, hcyc_first, hcyc_cons, hcyc_sum⟩ :=
      hEC_index cyc hL_pos v₀ v₀ hcyc_ec
    have hGetEq : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < cyc.length) (h₂ : i₂ < cyc.length),
        i₁ = i₂ → cyc[i₁]'h₁ = cyc[i₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hcyc_edges : ∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K.n)) ∈ E₀ := by
      intro k
      by_cases hk1 : k.val + 1 < cyc.length
      · have hmod : (k.val + 1) % cyc.length = k.val + 1 := Nat.mod_eq_of_lt hk1
        rw [hGetEq _ _ _ hk1 hmod]
        exact hcyc_cons k.val hk1
      · have hkeq : k.val = cyc.length - 1 := by omega
        have hmod : (k.val + 1) % cyc.length = 0 := by
          rw [show k.val + 1 = cyc.length by omega, Nat.mod_self]
        rw [hGetEq _ _ _ (Nat.sub_lt hL_pos Nat.zero_lt_one) hkeq,
            hGetEq _ _ _ hL_pos hmod, hcyc_last]
        exact hcyc_first
    have hcyc_fin_sum : ∀ g : Fin K.n → Fin K.n → ℚ,
        (∑ k : Fin cyc.length,
          g (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
          chainSum g cyc v₀ := by
      intro g
      let F : ℕ → ℚ := fun i =>
        if hi : i < cyc.length then
          g (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ hL_pos))
        else 0
      have h1 : (∑ k : Fin cyc.length,
          g (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
          ∑ k : Fin cyc.length, F k.val := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [F]; rw [dif_pos k.isLt]
      rw [h1, Fin.sum_univ_eq_sum_range,
          show cyc.length = (cyc.length - 1) + 1 by omega,
          Finset.sum_range_succ, hcyc_sum g]
      have hlastF : F (cyc.length - 1) = g v₀ (cyc[0]'hL_pos) := by
        dsimp [F]
        have hlt : cyc.length - 1 < cyc.length := Nat.sub_lt hL_pos Nat.zero_lt_one
        rw [dif_pos hlt]
        have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
          rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
        rw [hcyc_last, hGetEq _ _ _ hL_pos hmod]
      have hinitF : (∑ x ∈ Finset.range (cyc.length - 1), F x) =
          ∑ i ∈ Finset.range (cyc.length - 1),
            (if hi : i + 1 < cyc.length then
              g (cyc[i]'(Nat.lt_of_succ_lt hi)) (cyc[i + 1]'hi) else 0) := by
        refine Finset.sum_congr rfl (fun i hi_mem => ?_)
        have hi1 : i + 1 < cyc.length := by
          have := Finset.mem_range.mp hi_mem; omega
        have hi0 : i < cyc.length := Nat.lt_of_succ_lt hi1
        dsimp [F]
        rw [dif_pos hi0, dif_pos hi1]
        have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt hi1
        rw [hGetEq _ _ _ hi1 hmod]
      rw [hlastF, hinitF, add_comm]
    have hSum_ε : (∑ k : Fin cyc.length,
        ε (cyc[k.val]'k.isLt)
          (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 1 := by
      rw [hcyc_fin_sum ε, hcs_ε]
    have hSum_m : (∑ k : Fin cyc.length,
        m_int (cyc[k.val]'k.isLt)
          (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 0 := by
      apply Int.cast_eq_zero (α := ℚ) |>.mp
      rw [Int.cast_sum, hcyc_fin_sum (fun a b => (m_int a b : ℚ)), hcs_m]
    exact ⟨ε, cyc, hε_diag, hε_skew, hε_tri, hcyc_ne, hcyc_edges, hSum_m, hSum_ε⟩

  obtain ⟨ε, cyc, hε_diag, hε_skew, hε_tri, hcyc_ne, hcyc_edges, hSum_m, hSum_ε⟩ := hStep2
  let L : ℕ := cyc.length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hcyc_ne

  
  have hSum_δ : (∑ k : Fin L,
      δ_y₂ (cyc[k.val]'k.isLt)
        (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) = 0 := by
    have hterm : ∀ k : Fin L,
        δ_y₂ (cyc[k.val]'k.isLt)
          (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
        (m_int (cyc[k.val]'k.isLt)
          (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) : ℝ) -
        (φ (cyc[k.val]'k.isLt) -
          φ (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
      intro k
      have he := hcyc_edges k
      have hm := hm_cob _ he (cyc[k.val]'k.isLt) (by dsimp [L]; simp)
        (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) (by dsimp [L]; simp)
      linarith
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Int.cast_sum, hSum_m, Int.cast_zero, zero_sub, neg_eq_zero]
    let f_φ : ℕ → ℝ := fun i => φ (cyc[i % L]'(Nat.mod_lt _ hL_pos))
    have hGetEq : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < L) (h₂ : i₂ < L),
        i₁ = i₂ → cyc[i₁]'h₁ = cyc[i₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hphi_eq : (∑ k : Fin L,
        (φ (cyc[k.val]'k.isLt) -
          φ (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))) =
        ∑ k : Fin L, (f_φ k.val - f_φ (k.val + 1)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [f_φ]
      rw [hGetEq _ _ _ k.isLt (Nat.mod_eq_of_lt k.isLt)]
    have h0L : f_φ 0 = f_φ L := by
      change φ (cyc[0 % L]'(Nat.mod_lt 0 hL_pos)) = φ (cyc[L % L]'(Nat.mod_lt L hL_pos))
      congr 1
      exact hGetEq (0 % L) (L % L) (Nat.mod_lt 0 hL_pos) (Nat.mod_lt L hL_pos)
        (by rw [Nat.zero_mod, Nat.mod_self])
    rw [hphi_eq, Fin.sum_univ_eq_sum_range (fun i => f_φ i - f_φ (i + 1)) L,
        Finset.sum_range_sub', h0L, sub_self]

  
  let segMap : (r : ℕ) → r < L → ℝ → (Fin K.n → ℝ) := fun r hr t =>
    let α_r : ℝ := (L : ℝ) * t - (r : ℝ)
    (1 - α_r) • Pi.single (cyc[r]'hr) (1 : ℝ) +
    α_r • Pi.single (cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos)) (1 : ℝ)

  have hSegEq : ∀ (r : ℕ) (hr : r < L) (t : ℝ),
      t ∈ Set.Icc ((r : ℝ) / (L : ℝ)) (((r : ℝ) + 1) / (L : ℝ)) →
      polyCycleLoop cyc t = segMap r hr t := by
    have hL_ne : cyc.length ≠ 0 := by dsimp [L] at hL_pos; omega
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hGetEq : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < cyc.length) (h₂ : i₂ < cyc.length),
        i₁ = i₂ → cyc[i₁]'h₁ = cyc[i₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    intro r hr t ⟨ht_lo, ht_hi⟩
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have ht0 : 0 ≤ t := le_trans (div_nonneg hr_nonneg (le_of_lt hL_rpos)) ht_lo
    have hr1_le : (r : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
    have ht1 : t ≤ 1 := le_trans ht_hi ((div_le_one hL_rpos).mpr hr1_le)
    rcases lt_or_eq_of_le ht_hi with ht_lt | ht_eq
    · have ht_lt1 : t < 1 := lt_of_lt_of_le ht_lt ((div_le_one hL_rpos).mpr hr1_le)
      have hfl_t : Int.floor t = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
      have hs_lo : (r : ℝ) ≤ (L : ℝ) * t := by
        have := (div_le_iff₀ hL_rpos).mp ht_lo; linarith
      have hs_hi : (L : ℝ) * t < (r : ℝ) + 1 := by
        have := (lt_div_iff₀ hL_rpos).mp ht_lt; linarith
      have hfl_s : Int.floor ((L : ℝ) * (t - (Int.floor t : ℝ))) = (r : ℤ) := by
        rw [hfl_t, Int.cast_zero, sub_zero]
        exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs_lo, by push_cast; exact hs_hi⟩
      have hk_eq : min (cyc.length - 1)
          (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat = r := by
        change min (L - 1) (Int.floor ((L : ℝ) * (t - (Int.floor t : ℝ)))).toNat = r
        rw [hfl_s, Int.toNat_natCast]
        exact min_eq_right (by omega)
      ext j
      dsimp only [polyCycleLoop, segMap]
      rw [dif_neg hL_ne]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      have hk0 : min (cyc.length - 1)
          (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat < cyc.length := by omega
      have hk1 : (min (cyc.length - 1)
          (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat + 1) % cyc.length <
          cyc.length := Nat.mod_lt _ hL_pos
      rw [hGetEq _ r hk0 hr hk_eq,
          hGetEq _ ((r + 1) % L) hk1 (Nat.mod_lt _ hL_pos)
            (congrArg (fun x => (x + 1) % cyc.length) hk_eq)]
      change _ = _
      rw [hk_eq, hfl_t, Int.cast_zero, sub_zero]
    · by_cases hr1 : r + 1 < L
      · have ht_lt1 : t < 1 := by
          rw [ht_eq]
          exact (div_lt_one hL_rpos).mpr (by exact_mod_cast hr1)
        have hfl_t : Int.floor t = 0 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
        have hs_eq : (cyc.length : ℝ) * (t - (Int.floor t : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
          change (L : ℝ) * (t - (Int.floor t : ℝ)) = ((r + 1 : ℕ) : ℝ)
          rw [hfl_t, Int.cast_zero, sub_zero, ht_eq, mul_div_cancel₀ _ (ne_of_gt hL_rpos),
              Nat.cast_add, Nat.cast_one]
        have hk_eq : min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat = r + 1 := by
          rw [hs_eq, Int.floor_natCast, Int.toNat_natCast]
          exact min_eq_right (by dsimp [L] at hr1; omega)
        have hmod : (r + 1) % L = r + 1 := Nat.mod_eq_of_lt hr1
        have hα_zero : (cyc.length : ℝ) * (t - (Int.floor t : ℝ)) -
            ((min (cyc.length - 1)
              (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat : ℕ) : ℝ) = 0 := by
          rw [hk_eq, hs_eq, sub_self]
        have hαr_one : (L : ℝ) * t - (r : ℝ) = 1 := by
          rw [ht_eq, mul_div_cancel₀ _ (ne_of_gt hL_rpos)]
          ring
        ext j
        dsimp only [polyCycleLoop, segMap]
        rw [dif_neg hL_ne]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        have hk0 : min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat < cyc.length := by omega
        rw [hGetEq _ (r + 1) hk0 hr1 hk_eq,
            hGetEq ((r + 1) % L) (r + 1) (Nat.mod_lt _ hL_pos) hr1 hmod]
        rw [hα_zero, hαr_one]
        simp only [sub_zero, sub_self, ite_self, zero_add, add_zero]
      · have hr_eq : r + 1 = L := by omega
        have ht_eq1 : t = 1 := by
          rw [ht_eq, show (r : ℝ) + 1 = (L : ℝ) by exact_mod_cast hr_eq,
              div_self (ne_of_gt hL_rpos)]
        have hs_eq : (cyc.length : ℝ) * (t - (Int.floor t : ℝ)) = 0 := by
          rw [ht_eq1, Int.floor_one, Int.cast_one, sub_self, mul_zero]
        have hk_eq : min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat = 0 := by
          rw [hs_eq, Int.floor_zero]
          simp
        have hmod : (r + 1) % L = 0 := by rw [hr_eq, Nat.mod_self]
        have hα_zero : (cyc.length : ℝ) * (t - (Int.floor t : ℝ)) -
            ((min (cyc.length - 1)
              (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat : ℕ) : ℝ) = 0 := by
          rw [hk_eq, hs_eq, Nat.cast_zero, sub_self]
        have hαr_one : (L : ℝ) * t - (r : ℝ) = 1 := by
          rw [ht_eq1, mul_one, show (L : ℝ) = (r : ℝ) + 1 by exact_mod_cast hr_eq.symm]
          ring
        ext j
        dsimp only [polyCycleLoop, segMap]
        rw [dif_neg hL_ne]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        have hk0 : min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * (t - (Int.floor t : ℝ)))).toNat < cyc.length := by omega
        rw [hGetEq _ 0 hk0 hL_pos hk_eq,
            hGetEq ((r + 1) % L) 0 (Nat.mod_lt _ hL_pos) hL_pos hmod]
        rw [hα_zero, hαr_one]
        simp only [sub_zero, sub_self, ite_self, zero_add, add_zero]

  have hSubIccCov : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ (r : ℕ) (_ : r < L), t ∈ Set.Icc ((r : ℝ) / (L : ℝ)) (((r : ℝ) + 1) / (L : ℝ)) := by
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hcov_m : ∀ (m : ℕ), 1 ≤ m → m ≤ L →
        ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ)),
          ∃ (r : ℕ) (_ : r < m), t ∈ Set.Icc ((r : ℝ) / (L : ℝ)) (((r : ℝ) + 1) / (L : ℝ)) := by
      intro m hm1 hmL
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          intro t ht
          refine ⟨0, Nat.zero_lt_one, ?_⟩
          simpa using ht
        · have hk1 : 1 ≤ k := by omega
          intro t ⟨ht0, htk1⟩
          rcases le_total t ((k : ℝ) / (L : ℝ)) with hle | hge
          · obtain ⟨r, hr, hrt⟩ := ih hk1 (by omega) t ⟨ht0, hle⟩
            exact ⟨r, Nat.lt_succ_of_lt hr, hrt⟩
          · refine ⟨k, Nat.lt_succ_self k, hge, ?_⟩
            simpa [Nat.cast_add, Nat.cast_one] using htk1
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) ((L : ℝ) / (L : ℝ)) := by
      rwa [div_self (ne_of_gt hL_rpos)]
    exact hcov_m L hL_pos le_rfl t ht'

  
  
  
  have hStep3 :
      ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) ∧
      polyCycleLoop cyc 0 = polyCycleLoop cyc 1 ∧
      Set.MapsTo (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n trisC₀) ∧
      IsZHNullhomotopicLoopIn K.carrier (polyCycleLoop cyc) := by
    rcases hSpec with ⟨_, _, hSubK, hψ_const, hReflK, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hEdge_y₂, _, _, _⟩
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hContSeg : ∀ (r : ℕ) (hr : r < L), Continuous (segMap r hr) := by
      intro r hr
      dsimp [segMap]
      exact ((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul
        continuous_const).add
        (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
    have hCont_m : ∀ (m : ℕ), 1 ≤ m → m ≤ L →
        ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ))) := by
      intro m hm1 hmL
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have hsub : ContinuousOn (segMap 0 hL_pos)
              (Set.Icc (((0 : ℕ) : ℝ) / (L : ℝ)) ((((0 : ℕ) : ℝ) + 1) / (L : ℝ))) :=
            (hContSeg 0 hL_pos).continuousOn
          have hcongr := hsub.congr (fun t ht => hSegEq 0 hL_pos t ht)
          simpa using hcongr
        · have hk1 : 1 ≤ k := by omega
          have hk_lt : k < L := by omega
          have hA : ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) ((k : ℝ) / (L : ℝ))) :=
            ih hk1 (by omega)
          have hB : ContinuousOn (polyCycleLoop cyc)
              (Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ))) :=
            (hContSeg k hk_lt).continuousOn.congr (fun t ht => hSegEq k hk_lt t ht)
          have hunion : Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / (L : ℝ)) =
              Set.Icc (0 : ℝ) ((k : ℝ) / (L : ℝ)) ∪
              Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ)) := by
            ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
            constructor
            · rintro ⟨h0, h1⟩
              rcases le_total t ((k : ℝ) / (L : ℝ)) with hle | hge
              · exact Or.inl ⟨h0, hle⟩
              · exact Or.inr ⟨hge, h1⟩
            · rintro (⟨h0, hle⟩ | ⟨hge, h1⟩)
              · refine ⟨h0, le_trans hle ?_⟩
                exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_rpos)
              · refine ⟨le_trans ?_ hge, h1⟩
                exact div_nonneg (Nat.cast_nonneg k) (le_of_lt hL_rpos)
          rw [hunion]
          exact hA.union_of_isClosed hB isClosed_Icc isClosed_Icc
    have hCont_loop : ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) := by
      have h := hCont_m L hL_pos le_rfl
      rwa [div_self (ne_of_gt hL_rpos)] at h
    have hClosed_loop : polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
      have h0 := hSegEq 0 hL_pos 0 ⟨by simp, by positivity⟩
      have hrL : L - 1 < L := Nat.sub_lt hL_pos Nat.zero_lt_one
      have h1_mem : (1 : ℝ) ∈ Set.Icc (((L - 1 : ℕ) : ℝ) / (L : ℝ))
          ((((L - 1 : ℕ) : ℝ) + 1) / (L : ℝ)) := by
        have htop : (((L - 1 : ℕ) : ℝ) + 1) / (L : ℝ) = 1 := by
          rw [show ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) by exact_mod_cast (Nat.sub_add_cancel hL_pos),
              div_self (ne_of_gt hL_rpos)]
        rw [htop]
        exact ⟨(div_le_one hL_rpos).mpr (by exact_mod_cast (Nat.sub_le L 1)), le_rfl⟩
      have h1 := hSegEq (L - 1) hrL 1 h1_mem
      rw [h0, h1]
      dsimp [segMap]
      have hα1 : (L : ℝ) * 1 - ((L - 1 : ℕ) : ℝ) = 1 := by
        have : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hL_pos)
        linarith
      have hmod : (L - 1 + 1) % L = 0 := by
        rw [Nat.sub_add_cancel hL_pos, Nat.mod_self]
      have hGet0 : cyc[(L - 1 + 1) % L]'(Nat.mod_lt _ hL_pos) = cyc[0]'hL_pos := by
        congr 1
      rw [mul_zero, Nat.cast_zero, sub_zero, sub_zero, one_smul, zero_smul, add_zero,
          hα1, sub_self, zero_smul, one_smul, zero_add, hGet0]
    have hMaps_surf : Set.MapsTo (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1)
        (surf2Carrier K.n trisC₀) := by
      intro t ht
      obtain ⟨r, hr, ht_r⟩ := hSubIccCov t ht
      rw [hSegEq r hr t ht_r]
      have he_mem : ({cyc[r]'hr, cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos)} : Finset (Fin K.n)) ∈ E₀ :=
        hcyc_edges ⟨r, hr⟩
      rcases Finset.mem_filter.mp he_mem with ⟨_, _, f, hf, hef⟩
      have hu_f : cyc[r]'hr ∈ f := hef (by simp)
      have hv_f : cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos) ∈ f := hef (by simp)
      refine ⟨f, hf, ?_, ?_, ?_⟩
      · intro i
        dsimp [segMap]
        have hα0 : 0 ≤ (L : ℝ) * t - (r : ℝ) := by
          have := (div_le_iff₀ hL_rpos).mp ht_r.1; linarith
        have hα1 : (L : ℝ) * t - (r : ℝ) ≤ 1 := by
          have := (le_div_iff₀ hL_rpos).mp ht_r.2; linarith
        have hp1 : 0 ≤ (Pi.single (cyc[r]'hr) (1 : ℝ) : Fin K.n → ℝ) i := by
          simp only [Pi.single_apply]; split_ifs <;> norm_num
        have hp2 : 0 ≤ (Pi.single (cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos)) (1 : ℝ) : Fin K.n → ℝ) i := by
          simp only [Pi.single_apply]; split_ifs <;> norm_num
        exact add_nonneg (mul_nonneg (by linarith) hp1) (mul_nonneg hα0 hp2)
      · have hsum_single : ∀ u : Fin K.n, ∑ i : Fin K.n, (Pi.single u (1 : ℝ) : Fin K.n → ℝ) i = 1 := by
          intro u
          rw [Finset.sum_eq_single u]
          · simp
          · intro i _ hne; rw [Pi.single_eq_of_ne hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ u))
        dsimp [segMap]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_single]
        ring
      · intro i hi_not
        dsimp [segMap]
        have hne1 : i ≠ cyc[r]'hr := fun h => hi_not (h ▸ hu_f)
        have hne2 : i ≠ cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos) := fun h => hi_not (h ▸ hv_f)
        simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    
    let step : ℕ → ℝ := fun i =>
      if hi : i < L then
        δ_y₂ (cyc[i]'hi) (cyc[(i + 1) % L]'(Nat.mod_lt _ hL_pos))
      else 0
    let pref : ℕ → ℝ := fun r => ∑ i ∈ Finset.range r, step i
    let Y_seg : ℕ → ℝ → ℝ := fun r t => pref r + ((L : ℝ) * t - (r : ℝ)) * step r
    let Y_lift : ℝ → ℝ := fun t => Y_seg (min (L - 1) (Int.floor ((L : ℝ) * t)).toNat) t
    have hY_eq : ∀ (r : ℕ) (_ : r < L) (t : ℝ),
        t ∈ Set.Icc ((r : ℝ) / (L : ℝ)) (((r : ℝ) + 1) / (L : ℝ)) →
        Y_lift t = Y_seg r t := by
      intro r hr t ⟨ht_lo, ht_hi⟩
      rcases lt_or_eq_of_le ht_hi with ht_lt | rfl
      · have hs_lo : (r : ℝ) ≤ (L : ℝ) * t := by
          have := (div_le_iff₀ hL_rpos).mp ht_lo; linarith
        have hs_hi : (L : ℝ) * t < (r : ℝ) + 1 := by
          have := (lt_div_iff₀ hL_rpos).mp ht_lt; linarith
        have hfl : Int.floor ((L : ℝ) * t) = (r : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs_lo, by push_cast; exact hs_hi⟩
        have hk : min (L - 1) (Int.floor ((L : ℝ) * t)).toNat = r := by
          rw [hfl, Int.toNat_natCast]; exact min_eq_right (by omega)
        dsimp [Y_lift]; rw [hk]
      · by_cases hr1 : r + 1 < L
        · have hs : (L : ℝ) * (((r : ℝ) + 1) / (L : ℝ)) = ((r + 1 : ℕ) : ℝ) := by
            rw [mul_div_cancel₀ _ (ne_of_gt hL_rpos), Nat.cast_add, Nat.cast_one]
          have hk : min (L - 1) (Int.floor ((L : ℝ) * (((r : ℝ) + 1) / (L : ℝ)))).toNat = r + 1 := by
            rw [hs, Int.floor_natCast, Int.toNat_natCast]; exact min_eq_right (by omega)
          dsimp [Y_lift]
          rw [hk]
          dsimp [Y_seg, pref]
          rw [Finset.sum_range_succ, mul_div_cancel₀ _ (ne_of_gt hL_rpos)]
          push_cast
          ring
        · have hr_eq : r + 1 = L := by omega
          have hs : (L : ℝ) * (((r : ℝ) + 1) / (L : ℝ)) = ((L : ℕ) : ℝ) := by
            rw [mul_div_cancel₀ _ (ne_of_gt hL_rpos)]; exact_mod_cast hr_eq
          have hk : min (L - 1) (Int.floor ((L : ℝ) * (((r : ℝ) + 1) / (L : ℝ)))).toNat = r := by
            rw [hs, Int.floor_natCast, Int.toNat_natCast, min_eq_left (by omega)]
            omega
          dsimp [Y_lift]; rw [hk]
    have hContY_m : ∀ (m : ℕ), 1 ≤ m → m ≤ L →
        ContinuousOn Y_lift (Set.Icc (0 : ℝ) ((m : ℝ) / (L : ℝ))) := by
      intro m hm1 hmL
      induction m with
      | zero => omega
      | succ k ih =>
        have hContYSeg : ∀ r : ℕ, Continuous (Y_seg r) := fun r =>
          continuous_const.add (((continuous_const.mul continuous_id).sub continuous_const).mul
            continuous_const)
        by_cases hk0 : k = 0
        · subst hk0
          have hsub : ContinuousOn (Y_seg 0)
              (Set.Icc (((0 : ℕ) : ℝ) / (L : ℝ)) ((((0 : ℕ) : ℝ) + 1) / (L : ℝ))) :=
            (hContYSeg 0).continuousOn
          have h := hsub.congr (fun t ht => hY_eq 0 hL_pos t ht)
          simpa using h
        · have hk1 : 1 ≤ k := by omega
          have hk_lt : k < L := by omega
          have hA := ih hk1 (by omega)
          have hB : ContinuousOn Y_lift
              (Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ))) :=
            (hContYSeg k).continuousOn.congr (fun t ht => hY_eq k hk_lt t ht)
          have hunion : Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / (L : ℝ)) =
              Set.Icc (0 : ℝ) ((k : ℝ) / (L : ℝ)) ∪
              Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ)) := by
            ext t; simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
            constructor
            · rintro ⟨h0, h1⟩
              rcases le_total t ((k : ℝ) / (L : ℝ)) with hle | hge
              · exact Or.inl ⟨h0, hle⟩
              · exact Or.inr ⟨hge, h1⟩
            · rintro (⟨h0, hle⟩ | ⟨hge, h1⟩)
              · exact ⟨h0, le_trans hle (div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_rpos))⟩
              · exact ⟨le_trans (div_nonneg (Nat.cast_nonneg k) (le_of_lt hL_rpos)) hge, h1⟩
          rw [hunion]
          exact hA.union_of_isClosed hB isClosed_Icc isClosed_Icc
    have hCont_Y : ContinuousOn Y_lift (Set.Icc (0 : ℝ) 1) := by
      have h := hContY_m L hL_pos le_rfl
      rwa [div_self (ne_of_gt hL_rpos)] at h
    have hY0 : Y_lift 0 = 0 := by
      rw [hY_eq 0 hL_pos 0 ⟨by simp, by positivity⟩]
      simp [Y_seg, pref]
    have hY1 : Y_lift 1 = 0 := by
      have hrL : L - 1 < L := Nat.sub_lt hL_pos Nat.zero_lt_one
      have h1_mem : (1 : ℝ) ∈ Set.Icc (((L - 1 : ℕ) : ℝ) / (L : ℝ))
          ((((L - 1 : ℕ) : ℝ) + 1) / (L : ℝ)) := by
        rw [show (((L - 1 : ℕ) : ℝ) + 1) / (L : ℝ) = 1 by
          rw [show ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) by exact_mod_cast (Nat.sub_add_cancel hL_pos),
              div_self (ne_of_gt hL_rpos)]]
        exact ⟨(div_le_one hL_rpos).mpr (by exact_mod_cast (Nat.sub_le L 1)), le_rfl⟩
      rw [hY_eq (L - 1) hrL 1 h1_mem]
      dsimp [Y_seg]
      have hα1 : (L : ℝ) * 1 - ((L - 1 : ℕ) : ℝ) = 1 := by
        have : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hL_pos)
        linarith
      have hprefL : pref (L - 1) + 1 * step (L - 1) = pref L := by
        dsimp [pref]
        rw [one_mul, ← Finset.sum_range_succ, Nat.sub_add_cancel hL_pos]
      rw [hα1, hprefL]
      dsimp [pref]
      rw [← Fin.sum_univ_eq_sum_range]
      have hcongr : (∑ i : Fin L, step i.val) = ∑ k : Fin L,
          δ_y₂ (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [step]; rw [dif_pos k.isLt]
      rw [hcongr, hSum_δ]
    have hy2_vert : ∀ (r : ℕ), r ≤ L →
        y₂_K (Pi.single (cyc[r % L]'(Nat.mod_lt _ hL_pos)) (1 : ℝ)) =
          y₂_K (Pi.single (cyc[0]'hL_pos) (1 : ℝ)) + QuotientAddGroup.mk (pref r) := by
      have hGetEq : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < L) (h₂ : i₂ < L),
          i₁ = i₂ → cyc[i₁]'h₁ = cyc[i₂]'h₂ := by
        rintro _ _ _ _ rfl; rfl
      intro r hr
      induction r with
      | zero =>
        simp [pref, Nat.zero_mod, QuotientAddGroup.mk_zero]
      | succ k ih =>
        have hk_lt : k < L := by omega
        have he_X : ({cyc[k]'hk_lt, cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos)} : Finset (Fin K.n)) ∈
            surf2Edges K.n trisX := (hE₀_sub _ (hcyc_edges ⟨k, hk_lt⟩)).2
        have hstep1 := hEdge_y₂ _ he_X (cyc[k]'hk_lt) (by simp)
          (cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) (by simp) 1 ⟨by norm_num, by norm_num⟩
        have hvec : ((1 : ℝ) - 1) • (Pi.single (cyc[k]'hk_lt) (1 : ℝ) : Fin K.n → ℝ) +
            (1 : ℝ) • Pi.single (cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) (1 : ℝ) =
            Pi.single (cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) (1 : ℝ) := by
          ext i; simp
        rw [hvec, one_mul] at hstep1
        have ih_k := ih (by omega)
        rw [hGetEq (k % L) k _ hk_lt (Nat.mod_eq_of_lt hk_lt)] at ih_k
        rw [hstep1, ih_k, add_assoc, ← QuotientAddGroup.mk_add]
        congr 2
        dsimp [pref, step]
        rw [Finset.sum_range_succ, dif_pos hk_lt]
    have hy2_loop : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        y₂_K (polyCycleLoop cyc t) =
          y₂_K (Pi.single (cyc[0]'hL_pos) (1 : ℝ)) + QuotientAddGroup.mk (Y_lift t) := by
      have hGetEq : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < L) (h₂ : i₂ < L),
          i₁ = i₂ → cyc[i₁]'h₁ = cyc[i₂]'h₂ := by
        rintro _ _ _ _ rfl; rfl
      intro t ht
      obtain ⟨r, hr, ht_r⟩ := hSubIccCov t ht
      rw [hSegEq r hr t ht_r, hY_eq r hr t ht_r]
      have hα_mem : (L : ℝ) * t - (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 := (div_le_iff₀ hL_rpos).mp ht_r.1
        have h2 := (le_div_iff₀ hL_rpos).mp ht_r.2
        exact ⟨by linarith, by linarith⟩
      have he_X : ({cyc[r]'hr, cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos)} : Finset (Fin K.n)) ∈
          surf2Edges K.n trisX := (hE₀_sub _ (hcyc_edges ⟨r, hr⟩)).2
      have hedge := hEdge_y₂ _ he_X (cyc[r]'hr) (by simp)
        (cyc[(r + 1) % L]'(Nat.mod_lt _ hL_pos)) (by simp) ((L : ℝ) * t - (r : ℝ)) hα_mem
      dsimp [segMap]
      have hv_r := hy2_vert r (le_of_lt hr)
      rw [hGetEq (r % L) r _ hr (Nat.mod_eq_of_lt hr)] at hv_r
      rw [hedge, hv_r, add_assoc, ← QuotientAddGroup.mk_add]
      congr 2
      dsimp [Y_seg, step]
      rw [dif_pos hr]
    have hSurfSubX : surf2Carrier K.n trisC₀ ⊆ surf2Carrier K.n trisX := by
      rintro w ⟨f, hf, hw⟩
      exact ⟨f, (List.mem_filter.mp hf).1, hw⟩
    have hMaps_K : Set.MapsTo (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) K.carrier :=
      fun t ht => hSubK (hSurfSubX (hMaps_surf ht))
    let p_tor : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
      (QuotientAddGroup.mk c₁, y₂_K (Pi.single (cyc[0]'hL_pos) (1 : ℝ)))
    let H_tor : ℝ × ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := fun p =>
      (QuotientAddGroup.mk c₁,
       y₂_K (Pi.single (cyc[0]'hL_pos) (1 : ℝ)) + QuotientAddGroup.mk ((1 - p.1) * Y_lift p.2))
    have hNull_tor : IsZHNullhomotopicLoopIn Set.univ
        (fun t => (ψ_K (polyCycleLoop cyc t), y₂_K (polyCycleLoop cyc t))) := by
      refine ⟨H_tor, p_tor, Set.mem_univ _, ?_, fun _ _ _ _ => Set.mem_univ _, ?_, ?_⟩
      · have hCont_Y2 : ContinuousOn (fun p : ℝ × ℝ => Y_lift p.2)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          hCont_Y.comp continuous_snd.continuousOn (fun p hp => hp.2)
        have hCont_prod : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * Y_lift p.2)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          (continuousOn_const.sub continuous_fst.continuousOn).mul hCont_Y2
        have hCont_snd : ContinuousOn
            (fun p : ℝ × ℝ => y₂_K (Pi.single (cyc[0]'hL_pos) (1 : ℝ)) +
              QuotientAddGroup.mk ((1 - p.1) * Y_lift p.2))
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuousOn_const.add
            ((continuous_quotient_mk' : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))).comp_continuousOn
              hCont_prod)
        exact continuousOn_const.prodMk hCont_snd
      · intro s _
        dsimp [H_tor]
        rw [hY0, hY1]
      · intro t ht
        refine ⟨?_, ?_⟩
        · dsimp [H_tor]
          rw [sub_zero, one_mul, hψ_const _ (hSurfSubX (hMaps_surf ht)), hy2_loop t ht]
        · dsimp [H_tor, p_tor]
          rw [sub_self, zero_mul, QuotientAddGroup.mk_zero, add_zero]
    exact ⟨hCont_loop, hClosed_loop, hMaps_surf,
      hReflK (polyCycleLoop cyc) hCont_loop hClosed_loop hMaps_K hNull_tor⟩

  
  
  
  have hStep4 : ¬ IsZHNullhomotopicLoopIn (surf2Carrier K.n trisC₀) (polyCycleLoop cyc) := by
    clear hSpec hStep3 hSum_δ hSum_m hTri_m hm_cob hm_skew hDich φ m_int δ_y₂ ψ_K y₂_K T_K_m T_K_p cyc_m cyc_p c₁
    rintro ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndsH⟩
    have hN_pos : 0 < K.n := by omega
    have hN_rpos : (0 : ℝ) < (K.n : ℝ) := Nat.cast_pos.mpr hN_pos
    have hExHeavy : ∀ w ∈ surf2Carrier K.n trisC₀, ∃ i : Fin K.n, 1 / (K.n : ℝ) ≤ w i := by
      rintro w ⟨f, _, _, hw_sum, _⟩
      by_contra hAllLt
      push_neg at hAllLt
      have hne_univ : (Finset.univ : Finset (Fin K.n)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
      have hlt_sum : ∑ i : Fin K.n, w i < ∑ _i : Fin K.n, (1 / (K.n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne_univ (fun i _ => hAllLt i)
      rw [hw_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hN_rpos)] at hlt_sum
      exact lt_irrefl _ hlt_sum
    let pickHeavy : (Fin K.n → ℝ) → Fin K.n := fun w =>
      if hw : w ∈ surf2Carrier K.n trisC₀ then Classical.choose (hExHeavy w hw) else ⟨0, hN_pos⟩
    have hPickHeavy : ∀ w (hw : w ∈ surf2Carrier K.n trisC₀),
        1 / (K.n : ℝ) ≤ w (pickHeavy w) := by
      intro w hw
      dsimp [pickHeavy]; rw [dif_pos hw]
      exact Classical.choose_spec (hExHeavy w hw)
    let v_star : Fin K.n := pickHeavy p₀
    have hv_star : 1 / (K.n : ℝ) ≤ p₀ v_star := hPickHeavy p₀ hp₀
    let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCompQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
    have hUnif : UniformContinuousOn H Q :=
      hCompQ.uniformContinuousOn_of_continuous hContH
    have hε0_pos : 0 < 1 / (2 * (K.n : ℝ)) := by positivity
    obtain ⟨η, hη_pos, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hUnif (1 / (2 * (K.n : ℝ))) hε0_pos
    let K_sub : ℕ := Nat.ceil (1 / η) + 1
    have hK_pos : 0 < K_sub := by dsimp [K_sub]; omega
    have hK_rpos : (0 : ℝ) < (K_sub : ℝ) := Nat.cast_pos.mpr hK_pos
    have h1_div_K_lt : 1 / (K_sub : ℝ) < η := by
      have hceil : 1 / η < (K_sub : ℝ) := by
        dsimp [K_sub]
        exact lt_of_le_of_lt (Nat.le_ceil (1 / η)) (by push_cast; linarith)
      have hmul : 1 < η * (K_sub : ℝ) := by
        have := (div_lt_iff₀ hη_pos).mp hceil
        linarith
      exact (div_lt_iff₀ hK_rpos).mpr (by linarith)
    let M : ℕ := L * K_sub
    have hM_pos : 0 < M := Nat.mul_pos hL_pos hK_pos
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have h1_div_M_lt : 1 / (M : ℝ) < η := by
      have hKM : K_sub ≤ M := Nat.le_mul_of_pos_left K_sub hL_pos
      have hle : 1 / (M : ℝ) ≤ 1 / (K_sub : ℝ) :=
        one_div_le_one_div_of_le hK_rpos (by exact_mod_cast hKM)
      exact lt_of_le_of_lt hle h1_div_K_lt
    let gridQ : ℕ → ℕ → ℝ × ℝ := fun a b => ((a : ℝ) / (M : ℝ), (b : ℝ) / (M : ℝ))
    have hgridQ_mem : ∀ a ≤ M, ∀ b ≤ M, gridQ a b ∈ Q := by
      intro a ha b hb
      exact ⟨⟨div_nonneg (Nat.cast_nonneg a) (le_of_lt hM_rpos),
              (div_le_one hM_rpos).mpr (by exact_mod_cast ha)⟩,
             ⟨div_nonneg (Nat.cast_nonneg b) (le_of_lt hM_rpos),
              (div_le_one hM_rpos).mpr (by exact_mod_cast hb)⟩⟩
    let V : ℕ → ℕ → Fin K.n := fun a b =>
      if a = M then v_star
      else if b = M then pickHeavy (H (gridQ a 0))
      else pickHeavy (H (gridQ a b))
    have hV_top : ∀ b : ℕ, V M b = v_star := fun b => if_pos rfl
    have hV_per : ∀ a : ℕ, V a M = V a 0 := by
      intro a
      dsimp [V]
      by_cases ha : a = M
      · simp [ha]
      · have h0M : (0 : ℕ) ≠ M := by omega
        simp [ha, h0M]
    have hV_heavy : ∀ a ≤ M, ∀ b ≤ M, 1 / (K.n : ℝ) ≤ H (gridQ a b) (V a b) := by
      intro a ha b hb
      dsimp [V]
      by_cases haM : a = M
      · subst haM
        rw [if_pos rfl]
        have hg1 : gridQ M b = (1, (b : ℝ) / (M : ℝ)) := by
          dsimp [gridQ]; rw [div_self (ne_of_gt hM_rpos)]
        have hb_mem : (b : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (hgridQ_mem M le_rfl b hb).2
        rw [hg1, (hEndsH _ hb_mem).2]
        exact hv_star
      · rw [if_neg haM]
        by_cases hbM : b = M
        · subst hbM
          rw [if_pos rfl]
          have hgM : gridQ a M = ((a : ℝ) / (M : ℝ), 1) := by
            dsimp [gridQ]; rw [div_self (ne_of_gt hM_rpos)]
          have hg0 : gridQ a 0 = ((a : ℝ) / (M : ℝ), 0) := by
            dsimp [gridQ]; rw [Nat.cast_zero, zero_div]
          have ha_mem : (a : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (hgridQ_mem a ha 0 (Nat.zero_le _)).1
          rw [hgM, ← hPerH _ ha_mem, ← hg0]
          refine hPickHeavy _ ?_
          rw [hg0]
          exact hMapsH _ ha_mem 0 ⟨le_rfl, zero_le_one⟩
        · rw [if_neg hbM]
          have hq := hgridQ_mem a ha b hb
          exact hPickHeavy _ (hMapsH _ hq.1 _ hq.2)
    
    have hSquare : ∀ a < M, ∀ b < M,
        ε (V a b) (V a (b + 1)) - ε (V (a + 1) b) (V (a + 1) (b + 1)) =
        ε (V a b) (V (a + 1) b) - ε (V a (b + 1)) (V (a + 1) (b + 1)) := by
      intro a ha b hb
      have hq0 := hgridQ_mem a (le_of_lt ha) b (le_of_lt hb)
      obtain ⟨f, hf_mem, _, _, hw_supp⟩ := hMapsH _ hq0.1 _ hq0.2
      have hCornerIn : ∀ da ≤ 1, ∀ db ≤ 1, V (a + da) (b + db) ∈ f := by
        intro da hda db hdb
        have ha' : a + da ≤ M := by omega
        have hb' : b + db ≤ M := by omega
        have hq' := hgridQ_mem (a + da) ha' (b + db) hb'
        have hdist_lt : dist (gridQ a b) (gridQ (a + da) (b + db)) < η := by
          dsimp [gridQ]
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hd1 : |(a : ℝ) / (M : ℝ) - ((a + da : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
            have hsub : (a : ℝ) / (M : ℝ) - ((a + da : ℕ) : ℝ) / (M : ℝ) = - ((da : ℝ) / (M : ℝ)) := by
              push_cast; ring
            rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg da) (le_of_lt hM_rpos))]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hda) (le_of_lt hM_rpos)
          have hd2 : |(b : ℝ) / (M : ℝ) - ((b + db : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
            have hsub : (b : ℝ) / (M : ℝ) - ((b + db : ℕ) : ℝ) / (M : ℝ) = - ((db : ℝ) / (M : ℝ)) := by
              push_cast; ring
            rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg db) (le_of_lt hM_rpos))]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hdb) (le_of_lt hM_rpos)
          exact max_lt (lt_of_le_of_lt hd1 h1_div_M_lt) (lt_of_le_of_lt hd2 h1_div_M_lt)
        have hH_dist : dist (H (gridQ a b)) (H (gridQ (a + da) (b + db))) < 1 / (2 * (K.n : ℝ)) :=
          hη_unif (gridQ a b) hq0 (gridQ (a + da) (b + db)) hq' hdist_lt
        let vc := V (a + da) (b + db)
        have hcoord : |H (gridQ a b) vc - H (gridQ (a + da) (b + db)) vc| < 1 / (2 * (K.n : ℝ)) := by
          rw [← Real.dist_eq]
          exact lt_of_le_of_lt (dist_le_pi_dist _ _ vc) hH_dist
        have hheavy := hV_heavy (a + da) ha' (b + db) hb'
        have hgap : 1 / (K.n : ℝ) - 1 / (2 * (K.n : ℝ)) = 1 / (2 * (K.n : ℝ)) := by
          field_simp; ring
        have hpos_val : 0 < H (gridQ a b) vc := by
          have habs := (abs_lt.mp hcoord).1
          linarith
        by_contra hnot_f
        have hzero := hw_supp vc hnot_f
        linarith
      have h00 : V a b ∈ f := by simpa using hCornerIn 0 (by omega) 0 (by omega)
      have h01 : V a (b + 1) ∈ f := by simpa using hCornerIn 0 (by omega) 1 (by omega)
      have h10 : V (a + 1) b ∈ f := by simpa using hCornerIn 1 (by omega) 0 (by omega)
      have h11 : V (a + 1) (b + 1) ∈ f := by simpa using hCornerIn 1 (by omega) 1 (by omega)
      have ht1 := hε_tri f hf_mem (V a b) h00 (V a (b + 1)) h01 (V (a + 1) (b + 1)) h11
      have ht2 := hε_tri f hf_mem (V a b) h00 (V (a + 1) (b + 1)) h11 (V (a + 1) b) h10
      have hs1 := hε_skew (V a b) (V (a + 1) (b + 1))
      have hs2 := hε_skew (V (a + 1) b) (V (a + 1) (b + 1))
      have hs3 := hε_skew (V a b) (V (a + 1) b)
      linarith
    let rowSum : ℕ → ℚ := fun a => ∑ b ∈ Finset.range M, ε (V a b) (V a (b + 1))
    have hRowEq : ∀ a < M, rowSum a = rowSum (a + 1) := by
      intro a ha
      apply sub_eq_zero.mp
      dsimp [rowSum]
      rw [← Finset.sum_sub_distrib]
      have hcongr : (∑ b ∈ Finset.range M,
          (ε (V a b) (V a (b + 1)) - ε (V (a + 1) b) (V (a + 1) (b + 1)))) =
          ∑ b ∈ Finset.range M,
          (ε (V a b) (V (a + 1) b) - ε (V a (b + 1)) (V (a + 1) (b + 1))) :=
        Finset.sum_congr rfl (fun b hb => hSquare a ha b (Finset.mem_range.mp hb))
      rw [hcongr, Finset.sum_range_sub' (fun b => ε (V a b) (V (a + 1) b)) M,
          hV_per a, hV_per (a + 1), sub_self]
    have hRow0_eq_M : rowSum 0 = rowSum M := by
      have hind : ∀ a ≤ M, rowSum 0 = rowSum a := by
        intro a ha
        induction a with
        | zero => rfl
        | succ m ih => rw [ih (by omega), hRowEq m (by omega)]
      exact hind M le_rfl
    have hRowM_zero : rowSum M = 0 := by
      dsimp [rowSum]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [hV_top b, hV_top (b + 1), hε_diag]
    have hRow0_zero : rowSum 0 = 0 := hRow0_eq_M.trans hRowM_zero
    
    have hBlockSum : ∀ (k : ℕ) (hk : k < L),
        (∑ r ∈ Finset.range K_sub, ε (V 0 (k * K_sub + r)) (V 0 (k * K_sub + (r + 1)))) =
          ε (cyc[k]'hk) (cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
      intro k hk
      let u := cyc[k]'hk
      let v := cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos)
      have hBotSeg : ∀ r ≤ K_sub,
          H (gridQ 0 (k * K_sub + r)) =
            (1 - (r : ℝ) / (K_sub : ℝ)) • Pi.single u (1 : ℝ) +
            ((r : ℝ) / (K_sub : ℝ)) • Pi.single v (1 : ℝ) := by
        intro r hr
        have hb_le : k * K_sub + r ≤ M := by
          calc k * K_sub + r ≤ k * K_sub + K_sub := Nat.add_le_add_left hr _
            _ = (k + 1) * K_sub := by ring
            _ ≤ L * K_sub := Nat.mul_le_mul_right K_sub (Nat.succ_le_of_lt hk)
        have hq := hgridQ_mem 0 (Nat.zero_le _) (k * K_sub + r) hb_le
        have hg0 : gridQ 0 (k * K_sub + r) = (0, ((k * K_sub + r : ℕ) : ℝ) / (M : ℝ)) := by
          dsimp [gridQ]; rw [Nat.cast_zero, zero_div]
        have ht_eq : ((k * K_sub + r : ℕ) : ℝ) / (M : ℝ) =
            ((k : ℝ) + (r : ℝ) / (K_sub : ℝ)) / (L : ℝ) := by
          dsimp [M]
          push_cast
          field_simp
        have hr_div0 : 0 ≤ (r : ℝ) / (K_sub : ℝ) :=
          div_nonneg (Nat.cast_nonneg r) (le_of_lt hK_rpos)
        have hr_div1 : (r : ℝ) / (K_sub : ℝ) ≤ 1 :=
          (div_le_one hK_rpos).mpr (by exact_mod_cast hr)
        have ht_sub : ((k * K_sub + r : ℕ) : ℝ) / (M : ℝ) ∈
            Set.Icc ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ)) := by
          rw [ht_eq]
          exact ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_rpos),
                 div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_rpos)⟩
        rw [hg0, (hEndsH _ hq.2).1, hSegEq k hk _ ht_sub]
        dsimp [segMap, u, v]
        have hα_eq : (L : ℝ) * (((k * K_sub + r : ℕ) : ℝ) / (M : ℝ)) - (k : ℝ) =
            (r : ℝ) / (K_sub : ℝ) := by
          rw [ht_eq, mul_div_cancel₀ _ (ne_of_gt hL_rpos)]
          ring
        rw [hα_eq]
      have hBotSupp : ∀ r ≤ K_sub, V 0 (k * K_sub + r) = u ∨ V 0 (k * K_sub + r) = v := by
        intro r hr
        have hb_le : k * K_sub + r ≤ M := by
          calc k * K_sub + r ≤ k * K_sub + K_sub := Nat.add_le_add_left hr _
            _ = (k + 1) * K_sub := by ring
            _ ≤ L * K_sub := Nat.mul_le_mul_right K_sub (Nat.succ_le_of_lt hk)
        have hpos : 0 < H (gridQ 0 (k * K_sub + r)) (V 0 (k * K_sub + r)) :=
          lt_of_lt_of_le (by positivity) (hV_heavy 0 (Nat.zero_le _) (k * K_sub + r) hb_le)
        rw [hBotSeg r hr] at hpos
        by_contra hneither
        push_neg at hneither
        simp [Pi.single_eq_of_ne hneither.1, Pi.single_eq_of_ne hneither.2] at hpos
      have hBot0 : V 0 (k * K_sub + 0) = u := by
        have hb0_le : k * K_sub + 0 ≤ M := by
          calc k * K_sub + 0 ≤ k * K_sub + K_sub := by omega
            _ = (k + 1) * K_sub := by ring
            _ ≤ L * K_sub := Nat.mul_le_mul_right K_sub (Nat.succ_le_of_lt hk)
        have hpos : 0 < H (gridQ 0 (k * K_sub + 0)) (V 0 (k * K_sub + 0)) :=
          lt_of_lt_of_le (by positivity)
            (hV_heavy 0 (Nat.zero_le _) (k * K_sub + 0) hb0_le)
        rw [hBotSeg 0 (Nat.zero_le _)] at hpos
        simp only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero] at hpos ⊢
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hpos
        exact lt_irrefl 0 hpos
      have hBotK : V 0 (k * K_sub + K_sub) = v := by
        have hb_le : k * K_sub + K_sub ≤ M := by
          calc k * K_sub + K_sub = (k + 1) * K_sub := by ring
            _ ≤ L * K_sub := Nat.mul_le_mul_right K_sub (Nat.succ_le_of_lt hk)
        have hpos : 0 < H (gridQ 0 (k * K_sub + K_sub)) (V 0 (k * K_sub + K_sub)) :=
          lt_of_lt_of_le (by positivity) (hV_heavy 0 (Nat.zero_le _) (k * K_sub + K_sub) hb_le)
        rw [hBotSeg K_sub le_rfl, div_self (ne_of_gt hK_rpos), sub_self, zero_smul, one_smul,
            zero_add] at hpos
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hpos
        exact lt_irrefl 0 hpos
      let ψ : Fin K.n → ℚ := fun x => if x = v then ε u v else 0
      have hψ_diff : ∀ x y : Fin K.n, (x = u ∨ x = v) → (y = u ∨ y = v) →
          ε x y = ψ y - ψ x := by
        intro x y hx hy
        dsimp [ψ]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · simp [hε_diag]
        · by_cases huv : u = v
          · rw [huv]; simp [hε_diag]
          · simp [huv]
        · by_cases huv : u = v
          · rw [huv]; simp [hε_diag]
          · simp [huv, hε_skew u v]
        · simp [hε_diag]
      have hcongr : (∑ r ∈ Finset.range K_sub,
          ε (V 0 (k * K_sub + r)) (V 0 (k * K_sub + (r + 1)))) =
          ∑ r ∈ Finset.range K_sub,
          (ψ (V 0 (k * K_sub + (r + 1))) - ψ (V 0 (k * K_sub + r))) := by
        refine Finset.sum_congr rfl (fun r hr_mem => ?_)
        have hr_lt : r < K_sub := Finset.mem_range.mp hr_mem
        exact hψ_diff _ _ (hBotSupp r (le_of_lt hr_lt)) (hBotSupp (r + 1) (Nat.succ_le_of_lt hr_lt))
      rw [hcongr]
      have htel := Finset.sum_range_sub (fun r => ψ (V 0 (k * K_sub + r))) K_sub
      rw [htel, hBotK, hBot0, ← hψ_diff u v (Or.inl rfl) (Or.inr rfl)]
    have hSplitBlocks : ∀ (m : ℕ),
        (∑ b ∈ Finset.range (m * K_sub), ε (V 0 b) (V 0 (b + 1))) =
        ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range K_sub,
          ε (V 0 (k * K_sub + r)) (V 0 (k * K_sub + (r + 1))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ _ m]
        congr 1
    have hRow0_one : rowSum 0 = 1 := by
      dsimp [rowSum, M]
      rw [hSplitBlocks L]
      let blkVal : ℕ → ℚ := fun k =>
        if hk : k < L then
          ε (cyc[k]'hk) (cyc[(k + 1) % L]'(Nat.mod_lt _ hL_pos))
        else 0
      have h1 : (∑ k ∈ Finset.range L, ∑ r ∈ Finset.range K_sub,
          ε (V 0 (k * K_sub + r)) (V 0 (k * K_sub + (r + 1)))) =
          ∑ k ∈ Finset.range L, blkVal k := by
        refine Finset.sum_congr rfl (fun k hk_mem => ?_)
        have hk : k < L := Finset.mem_range.mp hk_mem
        dsimp [blkVal]; rw [dif_pos hk, hBlockSum k hk]
      rw [h1, ← Fin.sum_univ_eq_sum_range]
      have h2 : (∑ k : Fin L, blkVal k.val) =
          ∑ k : Fin L, ε (cyc[k.val]'k.isLt)
            (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [blkVal]; rw [dif_pos k.isLt]
      rw [h2, hSum_ε]
    have h01 : (0 : ℚ) = 1 := hRow0_zero.symm.trans hRow0_one
    exact zero_ne_one h01

  exact ⟨polyCycleLoop cyc, hStep3.1, hStep3.2.1, hStep3.2.2.1, hStep3.2.2.2, hStep4⟩

