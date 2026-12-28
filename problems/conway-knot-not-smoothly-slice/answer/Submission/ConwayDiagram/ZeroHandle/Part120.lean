import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part119

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2adcf_carrier_surj_and_fullness : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid δ_surg : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      Cut2ADCFPosetAndSeamSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
        δ_surg K' ι_K' ι_ref →
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
      let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      let tris_ref := fc1SurfTris K' X₀_ref
      let tris' := fc1SurfTris K' X₀'
      ι_ref '' surf2Carrier K'.n tris_ref = S_all ∧
      ι_ref '' surf2Carrier K'.n tris' = (S_all \ A_open) ∪ D_neg ∪ D_pos ∧
      surf2Verts K'.n tris_ref = X₀_ref ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
        (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n tris_ref) ∧
      surf2Verts K'.n tris' = X₀' ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
        (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n tris') :=
by
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    _hSlice₁ hIso₁ hArrSpec hPS
    S_all A_open D_neg D_pos X₀_ref X₀' tris_ref tris'
  classical
  have hSimpEq : ∀ (N : ℕ) (f : Finset (Fin N)), simplexCarrier N f = zhSimplexCarrier N f :=
    fun _ _ => rfl
  obtain ⟨_, _, hSafe₁, hPartE, _⟩ := hIso₁
  obtain ⟨_, _, _, _, _, _, _, hContE, hInjE, hImgE_diff, _⟩ := hSafe₁
  have hImgE : E_box₁ '' closedCube3 1 ⊆ K₁.carrier := hImgE_diff.trans Set.sdiff_subset
  obtain ⟨hManK', _, _, _, _, _, _, hInj_ref, hSurj_carr, _⟩ := hArrSpec
  obtain ⟨_, _, hCard4', hVertInTet, _⟩ := hManK'
  obtain ⟨hNo4_ref, hNo4_post, hTri_ref, hTri_post, _, hRef_split,
      _, _, _, hSimp_sub, hRelInt, _⟩ := hPS

  
  have hAvoid2D : ∀ (lines : List ((ℝ × ℝ) × (ℝ × ℝ))) (p₁ : ℝ × ℝ) (r : ℝ),
      0 < r →
      ∃ p' : ℝ × ℝ, |p'.1 - p₁.1| < r ∧ |p'.2 - p₁.2| < r ∧
        ∀ ab ∈ lines, ∀ t : ℝ, p' ≠ (1 - t) • ab.1 + t • ab.2 := by
    intro lines p₁ r hr
    let det2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun u v => u.1 * v.2 - u.2 * v.1
    let slopes : List ℝ := lines.map (fun ab => |(ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1)|)
    have hSlopes_nn : ∀ x ∈ slopes, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨ab, _, rfl⟩
      exact abs_nonneg _
    let M_sl : ℝ := 1 + slopes.sum
    have hSum_nn : 0 ≤ slopes.sum := List.sum_nonneg hSlopes_nn
    have hM_ge1 : 1 ≤ M_sl := by dsimp [M_sl]; linarith only [hSum_nn]
    have hM_pos : 0 < M_sl := by linarith only [hM_ge1]
    let d : ℝ × ℝ := (1, M_sl)
    have hDet_ne : ∀ ab ∈ lines, ab.2 ≠ ab.1 → det2 d (ab.2 - ab.1) ≠ 0 := by
      intro ab hab hne hzero
      dsimp [det2, d] at hzero
      by_cases hdx : ab.2.1 = ab.1.1
      · have hdy : ab.2.2 = ab.1.2 := by
          have h1 : ab.2.1 - ab.1.1 = 0 := sub_eq_zero.mpr hdx
          rw [h1] at hzero
          linarith only [hzero]
        exact hne (Prod.ext hdx hdy)
      · have hdx' : ab.2.1 - ab.1.1 ≠ 0 := sub_ne_zero.mpr hdx
        have hdiv : (ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1) = M_sl := by
          rw [div_eq_iff hdx']
          linarith only [hzero]
        have hle_abs : M_sl ≤ |(ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1)| := by
          rw [hdiv]
          exact le_abs_self M_sl
        have hmem_sl : |(ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1)| ∈ slopes :=
          List.mem_map.mpr ⟨ab, hab, rfl⟩
        have hle_sum : |(ab.2.2 - ab.1.2) / (ab.2.1 - ab.1.1)| ≤ slopes.sum :=
          List.single_le_sum hSlopes_nn _ hmem_sl
        dsimp [M_sl] at hle_abs
        linarith only [hle_abs, hle_sum]
    let s_root : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun ab =>
      if ab.2 = ab.1 then ab.1.1 - p₁.1
      else -det2 (p₁ - ab.1) (ab.2 - ab.1) / det2 d (ab.2 - ab.1)
    have hHit_root : ∀ ab ∈ lines, ∀ s t : ℝ,
        (p₁.1 + s, p₁.2 + s * M_sl) = (1 - t) • ab.1 + t • ab.2 → s = s_root ab := by
      intro ab hab s t hEq
      have hx : p₁.1 + s = (1 - t) * ab.1.1 + t * ab.2.1 := congrArg Prod.fst hEq
      have hy : p₁.2 + s * M_sl = (1 - t) * ab.1.2 + t * ab.2.2 := congrArg Prod.snd hEq
      by_cases hSame : ab.2 = ab.1
      · simp only [s_root, hSame, ↓reduceIte]
        have hx' : p₁.1 + s = ab.1.1 := by
          rw [hSame] at hx
          linarith only [hx]
        linarith only [hx']
      · simp only [s_root, hSame, ↓reduceIte]
        have hdet : det2 d (ab.2 - ab.1) ≠ 0 := hDet_ne ab hab hSame
        rw [eq_div_iff hdet]
        dsimp [det2, d]
        have hx_sub : p₁.1 - ab.1.1 = t * (ab.2.1 - ab.1.1) - s := by linarith only [hx]
        have hy_sub : p₁.2 - ab.1.2 = t * (ab.2.2 - ab.1.2) - s * M_sl := by linarith only [hy]
        rw [hx_sub, hy_sub]
        ring
    let δ₁ : ℝ := r / (2 * (1 + M_sl))
    have hδ₁_pos : 0 < δ₁ := div_pos hr (by linarith only [hM_ge1])
    let S_bad : Finset ℝ := (lines.map s_root).toFinset
    let g : ℕ → ℝ := fun k => δ₁ / ((k : ℝ) + 2)
    have hEx_k : ∃ k ∈ Finset.range (S_bad.card + 1), g k ∉ S_bad := by
      by_contra hNo
      have hMaps : Set.MapsTo g ↑(Finset.range (S_bad.card + 1)) ↑S_bad :=
        fun k hk => by_contra fun hnk => hNo ⟨k, hk, hnk⟩
      have hCard_lt : S_bad.card < (Finset.range (S_bad.card + 1)).card := by
        rw [Finset.card_range]
        omega
      obtain ⟨k₁, _, k₂, _, hne_k, hg_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCard_lt hMaps
      dsimp [g] at hg_eq
      have hk1_pos : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
      have hk2_pos : (0 : ℝ) < (k₂ : ℝ) + 2 := by positivity
      rw [div_eq_div_iff (ne_of_gt hk1_pos) (ne_of_gt hk2_pos)] at hg_eq
      have hEq_real : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 :=
        mul_left_cancel₀ (ne_of_gt hδ₁_pos) hg_eq.symm
      have hEq_cast : (k₁ : ℝ) = (k₂ : ℝ) := by linarith only [hEq_real]
      exact hne_k (Nat.cast_inj.mp hEq_cast)
    obtain ⟨k_star, _, hs_not_bad⟩ := hEx_k
    let s_star : ℝ := g k_star
    have hk_nn : (0 : ℝ) ≤ (k_star : ℝ) := Nat.cast_nonneg k_star
    have hk_den_pos : (0 : ℝ) < (k_star : ℝ) + 2 := by linarith only [hk_nn]
    have hs_pos : 0 < s_star := div_pos hδ₁_pos hk_den_pos
    have hs_lt_δ₁ : s_star < δ₁ := by
      dsimp [s_star, g]
      rw [div_lt_iff₀ hk_den_pos]
      nlinarith only [hδ₁_pos, hk_nn]
    have hδ₁_eq : δ₁ * (2 * (1 + M_sl)) = r :=
      div_mul_cancel₀ r (by linarith only [hM_ge1])
    refine ⟨(p₁.1 + s_star, p₁.2 + s_star * M_sl), ?_, ?_, ?_⟩
    · have hsub1 : (p₁.1 + s_star) - p₁.1 = s_star := by ring
      rw [hsub1, abs_of_pos hs_pos]
      nlinarith only [hs_lt_δ₁, hδ₁_pos, hM_ge1, hδ₁_eq]
    · have hsub2 : (p₁.2 + s_star * M_sl) - p₁.2 = s_star * M_sl := by ring
      rw [hsub2, abs_of_pos (mul_pos hs_pos hM_pos)]
      nlinarith only [hs_lt_δ₁, hδ₁_pos, hM_ge1, hδ₁_eq]
    · intro ab hab t hColl
      have hs_eq : s_star = s_root ab := hHit_root ab hab s_star t hColl
      apply hs_not_bad
      change s_star ∈ S_bad
      rw [hs_eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨ab, hab, rfl⟩)

  
  have hClosedImg : ∀ (tris : List (Finset (Fin K'.n))),
      IsClosed (ι_ref '' surf2Carrier K'.n tris) := by
    have hCompSimp : ∀ (f : Finset (Fin K'.n)), IsCompact (simplexCarrier K'.n f) := by
      intro f
      rw [hSimpEq]
      let B : Set (Fin K'.n → ℝ) := Set.univ.pi (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)
      have hCompB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl1 : IsClosed {w : Fin K'.n → ℝ | ∀ i : Fin K'.n, 0 ≤ w i} := by
        have hEq : {w : Fin K'.n → ℝ | ∀ i : Fin K'.n, 0 ≤ w i} =
            ⋂ i : Fin K'.n, {w | 0 ≤ w i} := by ext w; simp
        rw [hEq]
        exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
      have hCl2 : IsClosed {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
      have hCl3 : IsClosed {w : Fin K'.n → ℝ | ∀ i : Fin K'.n, i ∉ f → w i = 0} := by
        have hEq : {w : Fin K'.n → ℝ | ∀ i : Fin K'.n, i ∉ f → w i = 0} =
            ⋂ i : Fin K'.n, if i ∈ f then Set.univ else {w : Fin K'.n → ℝ | w i = 0} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · intro hw i
            by_cases hif : i ∈ f
            · simp [hif]
            · simp [hif, hw i hif]
          · intro hw i hif
            simpa [hif] using hw i
        rw [hEq]
        refine isClosed_iInter (fun i => ?_)
        by_cases hif : i ∈ f
        · simp [hif]
        · simp only [hif, ↓reduceIte]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hCompB (hCl1.inter (hCl2.inter hCl3)) ?_
      intro w hw i _
      exact ⟨hw.1 i, by
        calc w i ≤ ∑ j : Fin K'.n, w j :=
              Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2.1⟩
    have hCompSurf : ∀ (tris : List (Finset (Fin K'.n))), IsCompact (surf2Carrier K'.n tris) := by
      intro tris
      induction tris with
      | nil =>
        have hEmpty : surf2Carrier K'.n [] = ∅ := by ext w; simp [surf2Carrier]
        rw [hEmpty]
        exact isCompact_empty
      | cons hd tl ih =>
        have hUnion : surf2Carrier K'.n (hd :: tl) =
            simplexCarrier K'.n hd ∪ surf2Carrier K'.n tl := by
          ext w; simp [surf2Carrier]
        rw [hUnion]
        exact (hCompSimp hd).union ih
    intro tris
    exact ((hCompSurf tris).image ι_ref.continuous_of_finiteDimensional).isClosed

  
  have hPosSupp : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (z' : Fin K'.n → ℝ),
      z' ∈ zhSimplexCarrier K'.n (zhTetFinset t') →
      let s' := (zhTetFinset t').filter (fun v => 0 < z' v)
      s' ⊆ zhTetFinset t' ∧ s'.Nonempty ∧ z' ∈ zhSimplexCarrier K'.n s' ∧
        ∀ v ∈ s', 0 < z' v := by
    intro t' z' hz'
    dsimp only
    let s' := (zhTetFinset t').filter (fun v => 0 < z' v)
    have hs'_sub : s' ⊆ zhTetFinset t' := Finset.filter_subset _ _
    have hs'_pos : ∀ v ∈ s', 0 < z' v := fun v hv => (Finset.mem_filter.mp hv).2
    have hz'_mem : z' ∈ zhSimplexCarrier K'.n s' := by
      refine ⟨hz'.1, hz'.2.1, fun i hi => ?_⟩
      by_cases hit : i ∈ zhTetFinset t'
      · have hnotpos : ¬ (0 < z' i) := fun hp => hi (Finset.mem_filter.mpr ⟨hit, hp⟩)
        exact le_antisymm (not_lt.mp hnotpos) (hz'.1 i)
      · exact hz'.2.2 i hit
    have hs'_ne : s'.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ i : Fin K'.n, z' i = 0 := by
        intro i
        apply hz'_mem.2.2 i
        simp [hne]
      have hsum0 : ∑ i : Fin K'.n, z' i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
      linarith only [hz'.2.1, hsum0]
    exact ⟨hs'_sub, hs'_ne, hz'_mem, hs'_pos⟩

  have hCardLe2 : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (s' : Finset (Fin K'.n)) (z' : Fin K'.n → ℝ),
      s' ⊆ zhTetFinset t' → s'.Nonempty → s'.card ≤ 2 →
      z' ∈ zhSimplexCarrier K'.n s' →
      ∃ a ∈ zhTetFinset t', ∃ b ∈ zhTetFinset t', ∃ lam : ℝ,
        z' = (1 - lam) • Pi.single a (1 : ℝ) + lam • Pi.single b (1 : ℝ) := by
    intro t' s' z' hs'_sub hs'_ne hs'_le2 hz'
    have hs'_pos : 0 < s'.card := Finset.card_pos.mpr hs'_ne
    have h12 : s'.card = 1 ∨ s'.card = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have ha_mem : a ∈ zhTetFinset t' := hs'_sub (Finset.mem_singleton_self a)
      have hza : z' a = 1 := by
        have hsum := hz'.2.1
        have hsingle : ∑ i : Fin K'.n, z' i = z' a :=
          Finset.sum_eq_single a
            (fun b _ hba => hz'.2.2 b (by simp [hba]))
            (fun ha_univ => absurd (Finset.mem_univ a) ha_univ)
        linarith only [hsum, hsingle]
      refine ⟨a, ha_mem, a, ha_mem, 0, ?_⟩
      ext i
      by_cases hia : i = a
      · subst hia; simp [hza]
      · have hi_zero : z' i = 0 := hz'.2.2 i (by simp [hia])
        simp [hia, hi_zero]
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have ha_mem : a ∈ zhTetFinset t' := hs'_sub (Finset.mem_insert_self a {b})
      have hb_mem : b ∈ zhTetFinset t' :=
        hs'_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hsum_ab : z' a + z' b = 1 := by
        have hsum := hz'.2.1
        have hsub : ∑ i ∈ ({a, b} : Finset (Fin K'.n)), z' i = ∑ i : Fin K'.n, z' i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz'.2.2 i hi)
        rw [Finset.sum_pair hab] at hsub
        linarith only [hsum, hsub]
      refine ⟨a, ha_mem, b, hb_mem, z' b, ?_⟩
      ext i
      by_cases hia : i = a
      · subst hia
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hab]
        linarith only [hsum_ab]
      · by_cases hib : i = b
        · subst hib
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne (Ne.symm hab)]
          ring
        · have hi_zero : z' i = 0 := hz'.2.2 i (by simp [hia, hib])
          simp [hia, hib, hi_zero]

  
  have hCarrRef : ι_ref '' surf2Carrier K'.n tris_ref = S_all := by
    apply Set.Subset.antisymm
    · rintro w ⟨z, ⟨f', hf', hz⟩, rfl⟩
      rw [hSimpEq] at hz
      exact ((hTri_ref f').mp hf').2.2 ⟨z, hz, rfl⟩
    · intro w₀ hw₀_S
      rcases hw₀_S with ⟨f_old, hf_old, hw₀⟩
      rw [hSimpEq] at hw₀
      have hf_filt := List.mem_filter.mp hf_old
      have hf_card : f_old.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_filt.1)).2
      obtain ⟨t_old, ht_old, hf_sub_t⟩ : ∃ t ∈ K₁.tets, f_old ⊆ zhTetFinset t :=
        of_decide_eq_true hf_filt.2
      obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, rfl⟩ := Finset.card_eq_three.mp hf_card
      let ψ_f : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        (1 - p.1 - p.2) • Pi.single v₀ (1 : ℝ) +
          p.1 • Pi.single v₁ (1 : ℝ) + p.2 • Pi.single v₂ (1 : ℝ)
      let π_f : (Fin K₁.n → ℝ) → (ℝ × ℝ) := fun w => (w v₁, w v₂)
      have hπ_ψ : ∀ p : ℝ × ℝ, π_f (ψ_f p) = p := by
        intro p
        ext
        · simp [π_f, ψ_f, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv01),
            Pi.single_eq_of_ne hv12]
        · simp [π_f, ψ_f, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv02),
            Pi.single_eq_of_ne (Ne.symm hv12)]
      have hψ_mem : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → p.1 + p.2 ≤ 1 →
          ψ_f p ∈ zhSimplexCarrier K₁.n {v₀, v₁, v₂} ∧ ψ_f p ∈ K₁.carrier := by
        intro p hp1 hp2 hp12
        have hp0 : 0 ≤ 1 - p.1 - p.2 := by linarith only [hp12]
        have hSimp : ψ_f p ∈ zhSimplexCarrier K₁.n {v₀, v₁, v₂} := by
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · by_cases h0 : i = v₀
            · subst h0
              simpa [ψ_f, hv01, hv02] using hp0
            · by_cases h1 : i = v₁
              · subst h1
                simpa [ψ_f, Ne.symm hv01, hv12] using hp1
              · by_cases h2 : i = v₂
                · subst h2
                  simpa [ψ_f, Ne.symm hv02, Ne.symm hv12] using hp2
                · simp [ψ_f, h0, h1, h2]
          · simp only [ψ_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
            ring
          · have h0 : i ≠ v₀ := fun h => hi (by simp [h])
            have h1 : i ≠ v₁ := fun h => hi (by simp [h])
            have h2 : i ≠ v₂ := fun h => hi (by simp [h])
            simp [ψ_f, h0, h1, h2]
        refine ⟨hSimp, ⟨t_old, ht_old, hSimp.1, hSimp.2.1, fun i hi => ?_⟩⟩
        exact hSimp.2.2 i (fun hmem => hi (hf_sub_t hmem))
      let p₀ : ℝ × ℝ := (w₀ v₁, w₀ v₂)
      have hp₀_1 : 0 ≤ p₀.1 := hw₀.1 v₁
      have hp₀_2 : 0 ≤ p₀.2 := hw₀.1 v₂
      have hw₀_0 : 0 ≤ w₀ v₀ := hw₀.1 v₀
      have hw₀_sum3 : w₀ v₀ + w₀ v₁ + w₀ v₂ = 1 := by
        have hsub : ∑ i ∈ ({v₀, v₁, v₂} : Finset (Fin K₁.n)), w₀ i = ∑ i : Fin K₁.n, w₀ i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw₀.2.2 i hi)
        have hnot0 : v₀ ∉ ({v₁, v₂} : Finset (Fin K₁.n)) := by simp [hv01, hv02]
        rw [Finset.sum_insert hnot0, Finset.sum_pair hv12, hw₀.2.1] at hsub
        linarith only [hsub]
      have hp₀_sum : p₀.1 + p₀.2 ≤ 1 := by
        dsimp [p₀]; linarith only [hw₀_sum3, hw₀_0]
      have hψ_p₀ : ψ_f p₀ = w₀ := by
        ext i
        by_cases h0 : i = v₀
        · subst h0
          simp only [ψ_f, p₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02]
          linarith only [hw₀_sum3]
        · by_cases h1 : i = v₁
          · subst h1
            simp [ψ_f, p₀, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv01),
              Pi.single_eq_of_ne hv12]
          · by_cases h2 : i = v₂
            · subst h2
              simp [ψ_f, p₀, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv02),
                Pi.single_eq_of_ne (Ne.symm hv12)]
            · have hw_zero : w₀ i = 0 := hw₀.2.2 i (by simp [h0, h1, h2])
              simp [ψ_f, h0, h1, h2, hw_zero]
      by_contra hnot_ref
      obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.isOpen_iff.mp (hClosedImg tris_ref).isOpen_compl w₀ hnot_ref
      let τ : ℝ := min (1 / 2) (ε / 16)
      have hτ_pos : 0 < τ := lt_min (by norm_num) (by linarith only [hε_pos])
      have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
      have hτ_le_ε : τ ≤ ε / 16 := min_le_right _ _
      let p₁ : ℝ × ℝ := ((1 - τ) * p₀.1 + τ / 3, (1 - τ) * p₀.2 + τ / 3)
      let r : ℝ := min (τ / 9) (ε / 16)
      have hr_pos : 0 < r := lt_min (by linarith only [hτ_pos]) (by linarith only [hε_pos])
      have hr_le_τ : r ≤ τ / 9 := min_le_left _ _
      have hr_le_ε : r ≤ ε / 16 := min_le_right _ _
      let lines_ref : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
        K'.tets.flatMap (fun t' =>
          (zhTetFinset t').toList.flatMap (fun a =>
            (zhTetFinset t').toList.map (fun b =>
              (π_f (ι_ref (Pi.single a 1)), π_f (ι_ref (Pi.single b 1))))))
      obtain ⟨p', hp'_x, hp'_y, hp'_av⟩ := hAvoid2D lines_ref p₁ r hr_pos
      have hp₁_1 : τ / 3 ≤ p₁.1 := by
        dsimp [p₁]; nlinarith only [hp₀_1, hτ_le_half]
      have hp₁_2 : τ / 3 ≤ p₁.2 := by
        dsimp [p₁]; nlinarith only [hp₀_2, hτ_le_half]
      have hp₁_sum : p₁.1 + p₁.2 ≤ 1 - τ / 3 := by
        dsimp [p₁]; nlinarith only [hp₀_sum, hτ_pos, hτ_le_half]
      have hp'_1_nn : 0 ≤ p'.1 := by
        have h1 := (abs_lt.mp hp'_x).1
        linarith only [h1, hp₁_1, hr_le_τ, hτ_pos]
      have hp'_2_nn : 0 ≤ p'.2 := by
        have h1 := (abs_lt.mp hp'_y).1
        linarith only [h1, hp₁_2, hr_le_τ, hτ_pos]
      have hp'_sum_le : p'.1 + p'.2 ≤ 1 := by
        have h1 := (abs_lt.mp hp'_x).2
        have h2 := (abs_lt.mp hp'_y).2
        linarith only [h1, h2, hp₁_sum, hr_le_τ, hτ_pos]
      have hdiff1 : |p'.1 - p₀.1| < ε / 8 := by
        have h1 : |p₁.1 - p₀.1| ≤ τ := by
          dsimp [p₁]
          rw [abs_le]
          constructor <;> nlinarith only [hp₀_1, hp₀_2, hp₀_sum, hτ_pos]
        obtain ⟨hx1, hx2⟩ := abs_lt.mp hp'_x
        obtain ⟨h1a, h1b⟩ := abs_le.mp h1
        rw [abs_lt]
        constructor <;> linarith only [hx1, hx2, h1a, h1b, hr_le_ε, hτ_le_ε]
      have hdiff2 : |p'.2 - p₀.2| < ε / 8 := by
        have h1 : |p₁.2 - p₀.2| ≤ τ := by
          dsimp [p₁]
          rw [abs_le]
          constructor <;> nlinarith only [hp₀_1, hp₀_2, hp₀_sum, hτ_pos]
        obtain ⟨hy1, hy2⟩ := abs_lt.mp hp'_y
        obtain ⟨h1a, h1b⟩ := abs_le.mp h1
        rw [abs_lt]
        constructor <;> linarith only [hy1, hy2, h1a, h1b, hr_le_ε, hτ_le_ε]
      have hdist_ψ : dist (ψ_f p') w₀ < ε := by
        rw [← hψ_p₀, dist_eq_norm, pi_norm_lt_iff hε_pos]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs]
        by_cases h0 : i = v₀
        · rw [h0]
          have heq : ψ_f p' v₀ - ψ_f p₀ v₀ = (p₀.1 - p'.1) + (p₀.2 - p'.2) := by
            simp only [ψ_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02]
            ring
          rw [heq, abs_lt]
          obtain ⟨hd1a, hd1b⟩ := abs_lt.mp hdiff1
          obtain ⟨hd2a, hd2b⟩ := abs_lt.mp hdiff2
          constructor <;> linarith only [hd1a, hd1b, hd2a, hd2b, hε_pos]
        · by_cases h1 : i = v₁
          · rw [h1]
            have heq : ψ_f p' v₁ - ψ_f p₀ v₁ = p'.1 - p₀.1 := by
              simp [ψ_f, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv01),
                Pi.single_eq_of_ne hv12]
            rw [heq]
            linarith only [hdiff1, hε_pos]
          · by_cases h2 : i = v₂
            · rw [h2]
              have heq : ψ_f p' v₂ - ψ_f p₀ v₂ = p'.2 - p₀.2 := by
                simp [ψ_f, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hv02),
                  Pi.single_eq_of_ne (Ne.symm hv12)]
              rw [heq]
              linarith only [hdiff2, hε_pos]
            · simp [ψ_f, h0, h1, h2, hε_pos]
      have hψ_not_ref : ψ_f p' ∉ ι_ref '' surf2Carrier K'.n tris_ref :=
        hε_ball hdist_ψ
      obtain ⟨hψ_f_old, hψ_carr⟩ := hψ_mem p' hp'_1_nn hp'_2_nn hp'_sum_le
      have hψ_Sall : ψ_f p' ∈ S_all :=
        ⟨{v₀, v₁, v₂}, hf_old, by rwa [hSimpEq]⟩
      rw [← hSurj_carr] at hψ_carr
      rcases hψ_carr with ⟨z', ⟨t', ht', hz'_tet⟩, hz'_eq⟩
      obtain ⟨hs'_sub, hs'_ne, hz'_s, hs'_pos⟩ := hPosSupp t' z' hz'_tet
      let s' := (zhTetFinset t').filter (fun v => 0 < z' v)
      have hι_Sall : ι_ref z' ∈ S_all := by rwa [hz'_eq]
      obtain ⟨hs'_X0ref, hs'_img⟩ :=
        (hRelInt t' ht' s' hs'_sub hs'_ne z' hz'_s hs'_pos).1 hι_Sall
      have hs'_le4 : s'.card ≤ 4 := by
        rw [← hCard4' t' ht']
        exact Finset.card_le_card hs'_sub
      have hs'_ne4 : s'.card ≠ 4 := by
        intro h4
        have hEq_tet : s' = zhTetFinset t' :=
          Finset.eq_of_subset_of_card_le hs'_sub (by rw [hCard4' t' ht', h4])
        exact hNo4_ref t' ht' (hEq_tet ▸ hs'_X0ref)
      have hs'_not_le2 : ¬ (s'.card ≤ 2) := by
        intro hle2
        obtain ⟨a, ha, b, hb, lam, hz'_lin⟩ := hCardLe2 t' s' z' hs'_sub hs'_ne hle2 hz'_s
        have hp'_eq : p' = (1 - lam) • π_f (ι_ref (Pi.single a 1)) +
            lam • π_f (ι_ref (Pi.single b 1)) := by
          calc p' = π_f (ψ_f p') := (hπ_ψ p').symm
            _ = π_f (ι_ref z') := by rw [hz'_eq]
            _ = π_f ((1 - lam) • ι_ref (Pi.single a 1) + lam • ι_ref (Pi.single b 1)) := by
                  rw [hz'_lin, map_add, map_smul, map_smul]
            _ = (1 - lam) • π_f (ι_ref (Pi.single a 1)) +
                  lam • π_f (ι_ref (Pi.single b 1)) := rfl
        have hmem_line :
            (π_f (ι_ref (Pi.single a 1)), π_f (ι_ref (Pi.single b 1))) ∈ lines_ref := by
          refine List.mem_flatMap.mpr ⟨t', ht', List.mem_flatMap.mpr ⟨a, ?_, ?_⟩⟩
          · exact Finset.mem_toList.mpr ha
          · exact List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩
        exact hp'_av _ hmem_line lam hp'_eq
      have hs'_card3 : s'.card = 3 := by omega
      have hs'_tri : s' ∈ tris_ref :=
        (hTri_ref s').mpr ⟨hs'_card3, ⟨t', ht', hs'_sub⟩, hs'_img⟩
      exact hψ_not_ref ⟨z', ⟨s', hs'_tri, by rwa [hSimpEq]⟩, hz'_eq⟩

  
  have hMkR3 : ∀ x y z : ℝ,
      BraidClosure.mkR3 x y z 0 = x ∧
      BraidClosure.mkR3 x y z 1 = y ∧
      BraidClosure.mkR3 x y z 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]

  have hCapSub : ∀ (z_cap : ℝ),
      let D_cap := E_box₁ ''
        {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = z_cap}
      |z_cap| ≤ 1 →
      (∀ f' : Finset (Fin K'.n), f'.card = 3 →
        (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_cap → f' ∈ tris') →
      (∀ t' ∈ K'.tets, ∀ s' ⊆ zhTetFinset t', s'.Nonempty →
        ∀ z ∈ zhSimplexCarrier K'.n s', (∀ v ∈ s', 0 < z v) →
        ι_ref z ∈ D_cap →
        s' ⊆ X₀' ∧ ι_ref '' zhSimplexCarrier K'.n s' ⊆ D_cap ∧
        ∃ H ∈ cells_E₁, ∀ w ∈ zhSimplexCarrier K'.n s',
          cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w) ∈ polyCellSet H ∧
          E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w)) = ι_ref w) →
      D_cap ⊆ ι_ref '' surf2Carrier K'.n tris' := by
    intro z_cap D_cap hz_cap hTri_cap hRel_cap
    let Φ_H : PolyCell3 → (Fin K'.n → ℝ) → (ℝ × ℝ) := fun H w =>
      let q := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w)
      (q 0, q 1)
    have hΦ_aff : ∀ (H : PolyCell3) (u v : Fin K'.n → ℝ) (lam : ℝ),
        Φ_H H ((1 - lam) • u + lam • v) = (1 - lam) • Φ_H H u + lam • Φ_H H v := by
      intro H u v lam
      let B := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      have hB0 : ∀ x : Fin K₁.n → ℝ, B x = B.linear x + B 0 := fun x => by
        simpa [vadd_eq_add] using B.map_vadd 0 x
      have hB_comb : B (ι_ref ((1 - lam) • u + lam • v)) =
          (1 - lam) • B (ι_ref u) + lam • B (ι_ref v) := by
        rw [map_add, map_smul, map_smul,
          hB0 ((1 - lam) • ι_ref u + lam • ι_ref v),
          hB0 (ι_ref u), hB0 (ι_ref v),
          map_add, map_smul, map_smul]
        ext i
        simp [PiLp.add_apply, PiLp.smul_apply]
        ring
      change (B (ι_ref ((1 - lam) • u + lam • v)) 0,
              B (ι_ref ((1 - lam) • u + lam • v)) 1) =
        ((1 - lam) * B (ι_ref u) 0 + lam * B (ι_ref v) 0,
         (1 - lam) * B (ι_ref u) 1 + lam * B (ι_ref v) 1)
      rw [hB_comb]
      ext <;> simp [PiLp.add_apply, PiLp.smul_apply]
    let pairs_K' : List (Fin K'.n × Fin K'.n) :=
      K'.tets.flatMap (fun t' =>
        (zhTetFinset t').toList.flatMap (fun a =>
          (zhTetFinset t').toList.map (fun b => (a, b))))
    let lines_cap : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      cells_E₁.flatMap (fun H =>
        pairs_K'.map (fun ab => (Φ_H H (Pi.single ab.1 1), Φ_H H (Pi.single ab.2 1))))
    rintro w₀ ⟨q₀, ⟨hq₀_cube, hq₀_xy, hq₀_z⟩, rfl⟩
    obtain ⟨hq₀_0, hq₀_1⟩ := max_le_iff.mp hq₀_xy
    by_contra hnot_post
    obtain ⟨ε, hε_pos, hε_ball⟩ :=
      Metric.isOpen_iff.mp (hClosedImg tris').isOpen_compl (E_box₁ q₀) hnot_post
    obtain ⟨δ_E, hδ_E_pos, hδ_E_cont⟩ :=
      Metric.continuousOn_iff.mp hContE q₀ hq₀_cube ε hε_pos
    let τ : ℝ := min (1 / 2) (δ_E / 8)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (by linarith only [hδ_E_pos])
    have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
    have hτ_le_dE : τ ≤ δ_E / 8 := min_le_right _ _
    let p₁ : ℝ × ℝ := ((1 - τ) * q₀ 0, (1 - τ) * q₀ 1)
    let r : ℝ := min (τ / 4) (δ_E / 8)
    have hr_pos : 0 < r := lt_min (by linarith only [hτ_pos]) (by linarith only [hδ_E_pos])
    have hr_le_τ : r ≤ τ / 4 := min_le_left _ _
    have hr_le_dE : r ≤ δ_E / 8 := min_le_right _ _
    obtain ⟨p', hp'_x, hp'_y, hp'_av⟩ := hAvoid2D lines_cap p₁ r hr_pos
    have h1mτ_nn : 0 ≤ 1 - τ := by linarith only [hτ_le_half]
    have hp'_x_lt : |p'.1| < 3 / 4 := by
      have hp₁_x : |p₁.1| ≤ (1 - τ) * (3 / 4) := by
        dsimp [p₁]
        rw [abs_mul, abs_of_nonneg h1mτ_nn]
        exact mul_le_mul_of_nonneg_left hq₀_0 h1mτ_nn
      obtain ⟨hx1, hx2⟩ := abs_lt.mp hp'_x
      obtain ⟨hp1a, hp1b⟩ := abs_le.mp hp₁_x
      rw [abs_lt]
      constructor <;> linarith only [hx1, hx2, hp1a, hp1b, hr_le_τ, hτ_pos]
    have hp'_y_lt : |p'.2| < 3 / 4 := by
      have hp₁_y : |p₁.2| ≤ (1 - τ) * (3 / 4) := by
        dsimp [p₁]
        rw [abs_mul, abs_of_nonneg h1mτ_nn]
        exact mul_le_mul_of_nonneg_left hq₀_1 h1mτ_nn
      obtain ⟨hy1, hy2⟩ := abs_lt.mp hp'_y
      obtain ⟨hp1a, hp1b⟩ := abs_le.mp hp₁_y
      rw [abs_lt]
      constructor <;> linarith only [hy1, hy2, hp1a, hp1b, hr_le_τ, hτ_pos]
    let q' : R3 := BraidClosure.mkR3 p'.1 p'.2 z_cap
    have hq'_cube : q' ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |q' 0| ≤ 1
        rw [(hMkR3 p'.1 p'.2 z_cap).1]
        linarith only [hp'_x_lt]
      · change |q' 1| ≤ 1
        rw [(hMkR3 p'.1 p'.2 z_cap).2.1]
        linarith only [hp'_y_lt]
      · change |q' 2| ≤ 1
        rw [(hMkR3 p'.1 p'.2 z_cap).2.2]
        exact hz_cap
    have hq'_xy : max (|q' 0|) (|q' 1|) ≤ 3 / 4 := by
      rw [(hMkR3 p'.1 p'.2 z_cap).1, (hMkR3 p'.1 p'.2 z_cap).2.1]
      exact max_le (le_of_lt hp'_x_lt) (le_of_lt hp'_y_lt)
    have hq'_z : q' 2 = z_cap := (hMkR3 p'.1 p'.2 z_cap).2.2
    have hEq'_Dcap : E_box₁ q' ∈ D_cap := ⟨q', ⟨hq'_cube, hq'_xy, hq'_z⟩, rfl⟩
    have hEq'_carr : E_box₁ q' ∈ K₁.carrier := hImgE ⟨q', hq'_cube, rfl⟩
    have hdist_q : dist q' q₀ < δ_E := by
      rw [dist_eq_norm]
      let u : R3 := q' - q₀
      have hu0 : |u 0| < δ_E / 4 := by
        have h1 : u 0 = (p'.1 - p₁.1) - τ * q₀ 0 := by
          dsimp [u, q', p₁]
          rw [(hMkR3 p'.1 p'.2 z_cap).1]
          ring
        have h2 : |τ * q₀ 0| ≤ (δ_E / 8) * (3 / 4) := by
          rw [abs_mul, abs_of_pos hτ_pos]
          exact mul_le_mul hτ_le_dE hq₀_0 (abs_nonneg _) (by linarith only [hδ_E_pos])
        obtain ⟨hx1, hx2⟩ := abs_lt.mp hp'_x
        obtain ⟨h2a, h2b⟩ := abs_le.mp h2
        rw [h1, abs_lt]
        constructor <;> linarith only [hx1, hx2, h2a, h2b, hr_le_dE, hδ_E_pos]
      have hu1 : |u 1| < δ_E / 4 := by
        have h1 : u 1 = (p'.2 - p₁.2) - τ * q₀ 1 := by
          dsimp [u, q', p₁]
          rw [(hMkR3 p'.1 p'.2 z_cap).2.1]
          ring
        have h2 : |τ * q₀ 1| ≤ (δ_E / 8) * (3 / 4) := by
          rw [abs_mul, abs_of_pos hτ_pos]
          exact mul_le_mul hτ_le_dE hq₀_1 (abs_nonneg _) (by linarith only [hδ_E_pos])
        obtain ⟨hy1, hy2⟩ := abs_lt.mp hp'_y
        obtain ⟨h2a, h2b⟩ := abs_le.mp h2
        rw [h1, abs_lt]
        constructor <;> linarith only [hy1, hy2, h2a, h2b, hr_le_dE, hδ_E_pos]
      have hu2 : u 2 = 0 := by
        dsimp [u, q']
        rw [(hMkR3 p'.1 p'.2 z_cap).2.2, hq₀_z, sub_self]
      have hnsq : ‖u‖ ^ 2 = |u 0| ^ 2 + |u 1| ^ 2 + |u 2| ^ 2 := by
        have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
        rw [Fin.sum_univ_three] at h
        simpa only [Real.norm_eq_abs, add_assoc] using h
      have hsq0 : |u 0| ^ 2 < (δ_E / 4) ^ 2 := by nlinarith only [hu0, abs_nonneg (u 0)]
      have hsq1 : |u 1| ^ 2 < (δ_E / 4) ^ 2 := by nlinarith only [hu1, abs_nonneg (u 1)]
      have hsq2 : |u 2| ^ 2 = 0 := by rw [hu2]; norm_num
      have hnorm_nn : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith only [hnsq, hsq0, hsq1, hsq2, hnorm_nn, hδ_E_pos]
    have hEq'_not_post : E_box₁ q' ∉ ι_ref '' surf2Carrier K'.n tris' :=
      hε_ball (hδ_E_cont q' hq'_cube hdist_q)
    rw [← hSurj_carr] at hEq'_carr
    rcases hEq'_carr with ⟨z', ⟨t', ht', hz'_tet⟩, hz'_eq⟩
    obtain ⟨hs'_sub, hs'_ne, hz'_s, hs'_pos⟩ := hPosSupp t' z' hz'_tet
    let s' := (zhTetFinset t').filter (fun v => 0 < z' v)
    have hι_Dcap : ι_ref z' ∈ D_cap := by rwa [hz'_eq]
    obtain ⟨hs'_X0', hs'_img, H, hH_mem, hH_inv⟩ :=
      hRel_cap t' ht' s' hs'_sub hs'_ne z' hz'_s hs'_pos hι_Dcap
    obtain ⟨hBH_cell, hEBH_eq⟩ := hH_inv z' hz'_s
    have hBH_cube : cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref z') ∈ closedCube3 1 := by
      rw [hPartE.2.2]
      exact ⟨H, hH_mem, hBH_cell⟩
    have hBH_eq_q' : cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref z') = q' :=
      hInjE hBH_cube hq'_cube (hEBH_eq.trans hz'_eq)
    have hΦ_z' : Φ_H H z' = p' := by
      dsimp [Φ_H]
      rw [hBH_eq_q']
      exact Prod.ext (hMkR3 p'.1 p'.2 z_cap).1 (hMkR3 p'.1 p'.2 z_cap).2.1
    have hs'_le4 : s'.card ≤ 4 := by
      rw [← hCard4' t' ht']
      exact Finset.card_le_card hs'_sub
    have hs'_ne4 : s'.card ≠ 4 := by
      intro h4
      have hEq_tet : s' = zhTetFinset t' :=
        Finset.eq_of_subset_of_card_le hs'_sub (by rw [hCard4' t' ht', h4])
      exact hNo4_post t' ht' (hEq_tet ▸ hs'_X0')
    have hs'_not_le2 : ¬ (s'.card ≤ 2) := by
      intro hle2
      obtain ⟨a, ha, b, hb, lam, hz'_lin⟩ := hCardLe2 t' s' z' hs'_sub hs'_ne hle2 hz'_s
      have hp'_eq : p' = (1 - lam) • Φ_H H (Pi.single a 1) +
          lam • Φ_H H (Pi.single b 1) := by
        calc p' = Φ_H H z' := hΦ_z'.symm
          _ = Φ_H H ((1 - lam) • Pi.single a 1 + lam • Pi.single b 1) := by rw [hz'_lin]
          _ = (1 - lam) • Φ_H H (Pi.single a 1) + lam • Φ_H H (Pi.single b 1) :=
                hΦ_aff H _ _ lam
      have hab_pairs : (a, b) ∈ pairs_K' := by
        refine List.mem_flatMap.mpr ⟨t', ht', List.mem_flatMap.mpr ⟨a, ?_, ?_⟩⟩
        · exact Finset.mem_toList.mpr ha
        · exact List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩
      have hmem_line :
          (Φ_H H (Pi.single a 1), Φ_H H (Pi.single b 1)) ∈ lines_cap :=
        List.mem_flatMap.mpr ⟨H, hH_mem, List.mem_map.mpr ⟨(a, b), hab_pairs, rfl⟩⟩
      exact hp'_av _ hmem_line lam hp'_eq
    have hs'_card3 : s'.card = 3 := by omega
    have hs'_tri : s' ∈ tris' := hTri_cap s' hs'_card3 ⟨t', ht', hs'_sub⟩ hs'_img
    exact hEq'_not_post ⟨z', ⟨s', hs'_tri, by rwa [hSimpEq]⟩, hz'_eq⟩

  
  have hDneg_sub : D_neg ⊆ ι_ref '' surf2Carrier K'.n tris' := by
    refine hCapSub (-(3 / 4 : ℝ)) (by norm_num) ?_ ?_
    · intro f' hf'3 hf't hf'img
      exact (hTri_post f').mpr ⟨hf'3, hf't, Or.inr (Or.inl hf'img)⟩
    · intro t' ht' s' hs' hs'ne z hz hpos hmem
      exact (hRelInt t' ht' s' hs' hs'ne z hz hpos).2.1 hmem

  have hDpos_sub : D_pos ⊆ ι_ref '' surf2Carrier K'.n tris' := by
    refine hCapSub (3 / 4 : ℝ) (by norm_num) ?_ ?_
    · intro f' hf'3 hf't hf'img
      exact (hTri_post f').mpr ⟨hf'3, hf't, Or.inr (Or.inr hf'img)⟩
    · intro t' ht' s' hs' hs'ne z hz hpos hmem
      exact (hRelInt t' ht' s' hs' hs'ne z hz hpos).2.2 hmem

  have hCarrPost : ι_ref '' surf2Carrier K'.n tris' = (S_all \ A_open) ∪ D_neg ∪ D_pos := by
    apply Set.Subset.antisymm
    · rintro w ⟨z, ⟨f', hf', hz⟩, rfl⟩
      rw [hSimpEq] at hz
      rcases ((hTri_post f').mp hf').2.2 with hSA | hDn | hDp
      · exact Or.inl (Or.inl (hSA ⟨z, hz, rfl⟩))
      · exact Or.inl (Or.inr (hDn ⟨z, hz, rfl⟩))
      · exact Or.inr (hDp ⟨z, hz, rfl⟩)
    · intro w₀ hw₀_union
      by_cases hw₀_D : w₀ ∈ D_neg ∪ D_pos
      · rcases hw₀_D with hDn | hDp
        · exact hDneg_sub hDn
        · exact hDpos_sub hDp
      · have hw₀_SA : w₀ ∈ S_all \ A_open := by
          rcases hw₀_union with (hSA | hDn) | hDp
          · exact hSA
          · exact False.elim (hw₀_D (Or.inl hDn))
          · exact False.elim (hw₀_D (Or.inr hDp))
        have hw₀_S : w₀ ∈ ι_ref '' surf2Carrier K'.n tris_ref := by
          rw [hCarrRef]; exact hw₀_SA.1
        rcases hw₀_S with ⟨z₀, ⟨f', hf'_ref, hz₀⟩, rfl⟩
        have hz₀_zh : z₀ ∈ zhSimplexCarrier K'.n f' := by rwa [← hSimpEq]
        have hNotCyl : ∀ q : R3, q ∈ closedCube3 1 →
            max (|q 0|) (|q 1|) = 3 / 4 → |q 2| ≤ 3 / 4 → E_box₁ q = ι_ref z₀ → False := by
          intro q hq_cube hq_xy hq_z hEq_q
          rcases lt_or_eq_of_le hq_z with hlt | heq
          · exact hw₀_SA.2 ⟨q, ⟨hq_cube, hq_xy, hlt⟩, hEq_q⟩
          · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4)).mp heq with hz_pos | hz_neg
            · exact hw₀_D (Or.inr ⟨q, ⟨hq_cube, le_of_eq hq_xy, hz_pos⟩, hEq_q⟩)
            · exact hw₀_D (Or.inl ⟨q, ⟨hq_cube, le_of_eq hq_xy, hz_neg⟩, hEq_q⟩)
        rcases hRef_split f' hf'_ref with hSub_SA | hSub_L | hSub_R
        · obtain ⟨hf'3, hf't, _⟩ := (hTri_ref f').mp hf'_ref
          have hf'_post : f' ∈ tris' := (hTri_post f').mpr ⟨hf'3, hf't, Or.inl hSub_SA⟩
          exact ⟨z₀, ⟨f', hf'_post, hz₀⟩, rfl⟩
        · rcases hSub_L ⟨z₀, hz₀_zh, rfl⟩ with ⟨q, ⟨hq1, hq2, hq3, _⟩, hEq_q⟩
          exact False.elim (hNotCyl q hq1 hq2 hq3 hEq_q)
        · rcases hSub_R ⟨z₀, hz₀_zh, rfl⟩ with ⟨q, ⟨hq1, hq2, hq3, _⟩, hEq_q⟩
          exact False.elim (hNotCyl q hq1 hq2 hq3 hEq_q)

  
  have hFullness : ∀ (X : Finset (Fin K'.n)) (M₂ : Set (Fin K₁.n → ℝ)),
      (∀ v : Fin K'.n, v ∈ X ↔ ι_ref (Pi.single v 1) ∈ M₂) →
      ι_ref '' surf2Carrier K'.n (fc1SurfTris K' X) = M₂ →
      (∀ t' ∈ K'.tets, ∀ e ⊆ zhTetFinset t', e.card = 2 → e ⊆ X →
        ι_ref '' zhSimplexCarrier K'.n e ⊆ M₂) →
      surf2Verts K'.n (fc1SurfTris K' X) = X ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X →
        (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') → e ∈ surf2Edges K'.n (fc1SurfTris K' X)) := by
    intro X M₂ hMemX hCarrEq hEdgeMaps
    have hSurfSubCarr : surf2Carrier K'.n (fc1SurfTris K' X) ⊆ K'.carrier := by
      rintro z ⟨f', hf', hzf'⟩
      rw [hSimpEq] at hzf'
      obtain ⟨t', ht', hf'_sub⟩ : ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' :=
        of_decide_eq_true (List.mem_filter.mp hf').2
      exact ⟨t', ht', hzf'.1, hzf'.2.1, fun i hi => hzf'.2.2 i (fun h => hi (hf'_sub h))⟩
    constructor
    · ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f', hf', hvf'⟩
        have hf'_subX : f' ⊆ X :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf').1)).1
        exact hf'_subX hvf'
      · intro hvX
        have hv_M₂ : ι_ref (Pi.single v 1) ∈ M₂ := (hMemX v).mp hvX
        rw [← hCarrEq] at hv_M₂
        rcases hv_M₂ with ⟨z, hz_surf, hz_eq⟩
        have hz_carr : z ∈ K'.carrier := hSurfSubCarr hz_surf
        obtain ⟨t'_v, ht'_v, hvt'⟩ := hVertInTet v
        have hev_carr : (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier := by
          refine ⟨t'_v, ht'_v, fun i => ?_, Fintype.sum_pi_single' v (1 : ℝ), fun i hi => ?_⟩
          · by_cases hiv : i = v
            · subst hiv; simp
            · simp [hiv]
          · have hne : i ≠ v := fun h => hi (h ▸ hvt')
            simp [hne]
        have hz_single : z = Pi.single v (1 : ℝ) := hInj_ref hz_carr hev_carr hz_eq
        rcases hz_surf with ⟨f', hf', hzf'⟩
        rw [hSimpEq] at hzf'
        refine ⟨f', hf', ?_⟩
        by_contra hvnf
        have hzv0 : z v = 0 := hzf'.2.2 v hvnf
        rw [hz_single, Pi.single_eq_same] at hzv0
        norm_num at hzv0
    · intro e he2 heX ⟨t', ht', het'⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
      let m_e : Fin K'.n → ℝ := (1 / 2 : ℝ) • Pi.single a (1 : ℝ) +
        (1 / 2 : ℝ) • Pi.single b (1 : ℝ)
      have hme_simp : m_e ∈ zhSimplexCarrier K'.n {a, b} := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · by_cases hia : i = a
          · rw [hia]
            simp [m_e, Pi.single_eq_same, Pi.single_eq_of_ne hab]
          · by_cases hib : i = b
            · rw [hib]
              simp [m_e, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab)]
            · simp [m_e, hia, hib]
        · simp only [m_e, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
          norm_num
        · have hia : i ≠ a := fun h => hi (by simp [h])
          have hib : i ≠ b := fun h => hi (by simp [h])
          simp [m_e, hia, hib]
      have hme_carr : m_e ∈ K'.carrier :=
        ⟨t', ht', hme_simp.1, hme_simp.2.1, fun i hi =>
          hme_simp.2.2 i (fun h => hi (het' h))⟩
      have hme_M₂ : ι_ref m_e ∈ M₂ :=
        hEdgeMaps t' ht' {a, b} het' he2 heX ⟨m_e, hme_simp, rfl⟩
      rw [← hCarrEq] at hme_M₂
      rcases hme_M₂ with ⟨z, hz_surf, hz_eq⟩
      have hz_me : z = m_e := hInj_ref (hSurfSubCarr hz_surf) hme_carr hz_eq
      rcases hz_surf with ⟨f', hf', hzf'⟩
      rw [hSimpEq] at hzf'
      have haf' : a ∈ f' := by
        by_contra hanf
        have hza0 : z a = 0 := hzf'.2.2 a hanf
        rw [hz_me] at hza0
        simp [m_e, Pi.single_eq_same, Pi.single_eq_of_ne hab] at hza0
      have hbf' : b ∈ f' := by
        by_contra hbnf
        have hzb0 : z b = 0 := hzf'.2.2 b hbnf
        rw [hz_me] at hzb0
        simp [m_e, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab)] at hzb0
      have hab_sub : ({a, b} : Finset (Fin K'.n)) ⊆ f' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact haf'
        · rw [Finset.mem_singleton.mp hxb]; exact hbf'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f', hf', hab_sub⟩

  
  obtain ⟨hVertsRef, hChordRef⟩ := hFullness X₀_ref S_all
    (fun v => by simp [X₀_ref, cut2adX0Ref, S_all])
    hCarrRef
    (fun t' ht' e het' he2 heX =>
      (hSimp_sub t' ht' e het' (Finset.card_pos.mp (by omega))).1 heX)

  have hMemX0' : ∀ v : Fin K'.n,
      v ∈ X₀' ↔ ι_ref (Pi.single v 1) ∈ (S_all \ A_open) ∪ D_neg ∪ D_pos := by
    intro v
    simp only [X₀', cut2adX0Prime, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hS, hnA⟩ | ⟨q, ⟨hq1, hq2, hq3 | hq3⟩, hEq⟩)
      · exact Or.inl (Or.inl ⟨hS, hnA⟩)
      · exact Or.inl (Or.inr ⟨q, ⟨hq1, hq2, hq3⟩, hEq⟩)
      · exact Or.inr ⟨q, ⟨hq1, hq2, hq3⟩, hEq⟩
    · rintro ((⟨hS, hnA⟩ | ⟨q, ⟨hq1, hq2, hq3⟩, hEq⟩) | ⟨q, ⟨hq1, hq2, hq3⟩, hEq⟩)
      · exact Or.inl ⟨hS, hnA⟩
      · exact Or.inr ⟨q, ⟨hq1, hq2, Or.inl hq3⟩, hEq⟩
      · exact Or.inr ⟨q, ⟨hq1, hq2, Or.inr hq3⟩, hEq⟩

  obtain ⟨hVertsPost, hChordPost⟩ := hFullness X₀' ((S_all \ A_open) ∪ D_neg ∪ D_pos)
    hMemX0'
    hCarrPost
    (fun t' ht' e het' he2 heX => by
      have hOr := (hSimp_sub t' ht' e het' (Finset.card_pos.mp (by omega))).2 heX
      intro w hw
      rcases hOr with hSA | hDn | hDp
      · exact Or.inl (Or.inl (hSA hw))
      · exact Or.inl (Or.inr (hDn hw))
      · exact Or.inr (hDp hw))

  exact ⟨hCarrRef, hCarrPost, hVertsRef, hChordRef, hVertsPost, hChordPost⟩


theorem cut2adcf_two_sided_caps_and_wall_lifting : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid δ_surg : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2AD1ScaleAndCellSpec W₁₁ t₀ r₃ c₁ K₁ ι_K₁ X₀₁ σ_attach α_mid
        E_box₁ u_box cells_E₁ t_of_cell₁ δ_surg →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      Cut2ADCFPosetAndSeamSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
        δ_surg K' ι_K' ι_ref →
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      let tris' := fc1SurfTris K' X₀'
      ∀ f' ∈ tris',
        ¬ K'.isBdryFace f' ∧
        (((ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos) ∧
          ∃ (t'_core t'_ext : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
            t'_core ∈ K'.tets ∧ f' ⊆ zhTetFinset t'_core ∧
            t'_ext ∈ K'.tets ∧ f' ⊆ zhTetFinset t'_ext ∧
            (∀ v' ∈ zhTetFinset t'_core \ f',
              ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
                max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ |q 2| < 3 / 4) ∧
            (∀ v' ∈ zhTetFinset t'_ext \ f',
              ∃ q ∈ closedCube3 (15 / 16), E_box₁ q = ι_ref (Pi.single v' 1) ∧
                max (|q 0|) (|q 1|) < 3 / 4 ∧ 3 / 4 < |q 2|)) ∨
         (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∧
          ∃ f_old ∈ fc1SurfTris K₁ X₀₁,
            ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old ∧
            ∀ t_old ∈ K₁.tets, f_old ⊆ zhTetFinset t_old →
              ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' ∧
                ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
                  zhSimplexCarrier K₁.n (zhTetFinset t_old) ∧
                ∀ v' ∈ zhTetFinset t' \ f', v' ∉ X₀' ∧ ι_ref (Pi.single v' 1) ∉ S_all)) :=
by
  classical
  have hSingleMem : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, Fintype.sum_pi_single' v (1 : ℝ), fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [Pi.single_eq_of_ne hne]
  have hConvMem : ∀ {n : ℕ} {s : Finset (Fin n)} {x y : Fin n → ℝ},
      x ∈ zhSimplexCarrier n s → y ∈ zhSimplexCarrier n s →
      ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → (1 - θ) • x + θ • y ∈ zhSimplexCarrier n s := by
    intro n s x y hx hy θ h0 h1
    have h10 : 0 ≤ 1 - θ := by linarith
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h10 (hx.1 i)) (mul_nonneg h0 (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx.2.2 i hi, hy.2.2 i hi]
      ring
  have hAffBary : ∀ {n' : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
      (v₀ v₁ v₂ : Fin n'), v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      ∀ (Φ : (Fin n' → ℝ) →ᵃ[ℝ] E) (y : Fin n' → ℝ),
        y ∈ zhSimplexCarrier n' {v₀, v₁, v₂} →
        Φ y = y v₀ • Φ (Pi.single v₀ 1) + y v₁ • Φ (Pi.single v₁ 1) +
          y v₂ • Φ (Pi.single v₂ 1) := by
    intro n' E _ _ v₀ v₁ v₂ h01 h02 h12 Φ y hy
    let e₀ : Fin n' → ℝ := Pi.single v₀ 1
    let e₁ : Fin n' → ℝ := Pi.single v₁ 1
    let e₂ : Fin n' → ℝ := Pi.single v₂ 1
    have hy_eq : y = y v₀ • e₀ + y v₁ • e₁ + y v₂ • e₂ := by
      ext i
      simp only [e₀, e₁, e₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = v₀
      · subst hi0; simp [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
      · by_cases hi1 : i = v₁
        · subst hi1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne h12]
        · by_cases hi2 : i = v₂
          · subst hi2; simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1]
          · have hnot : i ∉ ({v₀, v₁, v₂} : Finset (Fin n')) := by simp [hi0, hi1, hi2]
            rw [hy.2.2 i hnot]
            simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
    have hy_sum : y v₀ + y v₁ + y v₂ = 1 := by
      have hsum := hy.2.1
      rw [hy_eq] at hsum
      simp only [e₀, e₁, e₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single'] at hsum
      linarith
    have hv0 : y v₀ = 1 - y v₁ - y v₂ := by linarith
    have hy_vadd : y = (y v₁ • (e₁ - e₀) + y v₂ • (e₂ - e₀)) +ᵥ e₀ := by
      ext i
      have h1 := congr_fun hy_eq i
      simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [h1, hv0]
      ring
    have hlin1 : Φ.linear (e₁ - e₀) = Φ e₁ - Φ e₀ := by
      simpa only [vsub_eq_sub] using Φ.linear_apply_vsub e₁ e₀
    have hlin2 : Φ.linear (e₂ - e₀) = Φ e₂ - Φ e₀ := by
      simpa only [vsub_eq_sub] using Φ.linear_apply_vsub e₂ e₀
    calc Φ y
        = Φ ((y v₁ • (e₁ - e₀) + y v₂ • (e₂ - e₀)) +ᵥ e₀) := congrArg Φ hy_vadd
      _ = Φ.linear (y v₁ • (e₁ - e₀) + y v₂ • (e₂ - e₀)) +ᵥ Φ e₀ := Φ.map_vadd _ _
      _ = (y v₁ • (Φ e₁ - Φ e₀) + y v₂ • (Φ e₂ - Φ e₀)) + Φ e₀ := by
            rw [map_add, map_smul, map_smul, hlin1, hlin2, vadd_eq_add]
      _ = (1 - y v₁ - y v₂) • Φ e₀ + y v₁ • Φ e₁ + y v₂ • Φ e₂ := by module
      _ = y v₀ • Φ e₀ + y v₁ • Φ e₁ + y v₂ • Φ e₂ := by rw [← hv0]
  have hS1 : ∀ (n' : ℕ) (v₀ v₁ v₂ : Fin n'),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      let f_tri : Finset (Fin n') := {v₀, v₁, v₂}
      let z_b : Fin n' → ℝ :=
        (1 / 3 : ℝ) • Pi.single v₀ 1 + (1 / 3 : ℝ) • Pi.single v₁ 1 +
          (1 / 3 : ℝ) • Pi.single v₂ 1
      z_b ∈ zhSimplexCarrier n' f_tri ∧
      (∀ (n₁ : ℕ) (s₀ : Finset (Fin n₁)) (L : (Fin n' → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ)),
        Set.InjOn L (zhSimplexCarrier n' f_tri) →
        L '' zhSimplexCarrier n' f_tri ⊆ zhSimplexCarrier n₁ s₀ →
        3 ≤ s₀.card) ∧
      (∀ (Ψ : (Fin n' → ℝ) →ᵃ[ℝ] R3) (R z_const : ℝ),
        0 < R →
        Set.InjOn Ψ (zhSimplexCarrier n' f_tri) →
        (∀ y ∈ zhSimplexCarrier n' f_tri, max (|(Ψ y) 0|) (|(Ψ y) 1|) ≤ R ∧ (Ψ y) 2 = z_const) →
        max (|(Ψ z_b) 0|) (|(Ψ z_b) 1|) < R) := by
    intro n' v₀ v₁ v₂ h01 h02 h12 f_tri z_b
    have he0 : Pi.single v₀ (1 : ℝ) ∈ zhSimplexCarrier n' f_tri := hSingleMem (by simp [f_tri])
    have he1 : Pi.single v₁ (1 : ℝ) ∈ zhSimplexCarrier n' f_tri := hSingleMem (by simp [f_tri])
    have he2 : Pi.single v₂ (1 : ℝ) ∈ zhSimplexCarrier n' f_tri := hSingleMem (by simp [f_tri])
    have hzb_mem : z_b ∈ zhSimplexCarrier n' f_tri := by
      have h12_mid : (1 - (1 / 2 : ℝ)) • Pi.single v₁ (1 : ℝ) + (1 / 2 : ℝ) • Pi.single v₂ 1 ∈
          zhSimplexCarrier n' f_tri :=
        hConvMem he1 he2 (by norm_num) (by norm_num)
      have hzb_conv : (1 - (2 / 3 : ℝ)) • Pi.single v₀ (1 : ℝ) +
          (2 / 3 : ℝ) • ((1 - (1 / 2 : ℝ)) • Pi.single v₁ (1 : ℝ) + (1 / 2 : ℝ) • Pi.single v₂ 1) ∈
          zhSimplexCarrier n' f_tri :=
        hConvMem he0 h12_mid (by norm_num) (by norm_num)
      have hzb_eq : z_b = (1 - (2 / 3 : ℝ)) • Pi.single v₀ (1 : ℝ) +
          (2 / 3 : ℝ) • ((1 - (1 / 2 : ℝ)) • Pi.single v₁ (1 : ℝ) + (1 / 2 : ℝ) • Pi.single v₂ 1) := by
        ext i; simp [z_b]; ring
      rwa [hzb_eq]
    have hNoAffInj1D : ∀ g : (Fin n' → ℝ) →ᵃ[ℝ] ℝ, ¬ Set.InjOn g (zhSimplexCarrier n' f_tri) := by
      intro g hInj
      have hSorted : ∀ a b c : Fin n', a ∈ f_tri → b ∈ f_tri → c ∈ f_tri →
          a ≠ b → b ≠ c →
          g (Pi.single a 1) ≤ g (Pi.single b 1) →
          g (Pi.single b 1) ≤ g (Pi.single c 1) → False := by
        intro a b c ha hb hc hab hbc hle1 hle2
        let ea : Fin n' → ℝ := Pi.single a 1
        let eb : Fin n' → ℝ := Pi.single b 1
        let ec : Fin n' → ℝ := Pi.single c 1
        have hea_mem : ea ∈ zhSimplexCarrier n' f_tri := hSingleMem ha
        have heb_mem : eb ∈ zhSimplexCarrier n' f_tri := hSingleMem hb
        have hec_mem : ec ∈ zhSimplexCarrier n' f_tri := hSingleMem hc
        have hne_ab : g ea ≠ g eb := by
          intro heq
          have he_eq := hInj hea_mem heb_mem heq
          have hval := congr_fun he_eq a
          simp [ea, eb, Pi.single_eq_same, Pi.single_eq_of_ne hab] at hval
        have hne_bc : g eb ≠ g ec := by
          intro heq
          have he_eq := hInj heb_mem hec_mem heq
          have hval := congr_fun he_eq b
          simp [eb, ec, Pi.single_eq_same, Pi.single_eq_of_ne hbc] at hval
        have hlt1 : g ea < g eb := lt_of_le_of_ne hle1 hne_ab
        have hlt2 : g eb < g ec := lt_of_le_of_ne hle2 hne_bc
        let θ : ℝ := (g eb - g ea) / (g ec - g ea)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        let zac : Fin n' → ℝ := (1 - θ) • ea + θ • ec
        have hzac_mem : zac ∈ zhSimplexCarrier n' f_tri := hConvMem hea_mem hec_mem hθ0 hθ1
        have hzac_vadd : zac = (θ • (ec - ea)) +ᵥ ea := by
          ext i; simp [zac, vadd_eq_add]; ring
        have hlin_ac : g.linear (ec - ea) = g ec - g ea := by
          simpa only [vsub_eq_sub] using g.linear_apply_vsub ec ea
        have hgzac : g zac = g eb := by
          calc g zac = g ((θ • (ec - ea)) +ᵥ ea) := congrArg g hzac_vadd
            _ = g.linear (θ • (ec - ea)) +ᵥ g ea := g.map_vadd _ _
            _ = θ * (g ec - g ea) + g ea := by rw [map_smul, hlin_ac, smul_eq_mul, vadd_eq_add]
            _ = g eb := by
                  dsimp [θ]
                  have hden : g ec - g ea ≠ 0 := by linarith
                  field_simp [hden]
                  ring
        have hzac_eq : zac = eb := hInj hzac_mem heb_mem hgzac
        have hb_val := congr_fun hzac_eq b
        simp [zac, ea, eb, ec, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm,
          Pi.single_eq_of_ne hbc] at hb_val
      have hv0_in : v₀ ∈ f_tri := by simp [f_tri]
      have hv1_in : v₁ ∈ f_tri := by simp [f_tri]
      have hv2_in : v₂ ∈ f_tri := by simp [f_tri]
      rcases le_total (g (Pi.single v₀ 1)) (g (Pi.single v₁ 1)) with h_01 | h_10
      · rcases le_total (g (Pi.single v₁ 1)) (g (Pi.single v₂ 1)) with h_12 | h_21
        · exact hSorted v₀ v₁ v₂ hv0_in hv1_in hv2_in h01 h12 h_01 h_12
        · rcases le_total (g (Pi.single v₀ 1)) (g (Pi.single v₂ 1)) with h_02 | h_20
          · exact hSorted v₀ v₂ v₁ hv0_in hv2_in hv1_in h02 h12.symm h_02 h_21
          · exact hSorted v₂ v₀ v₁ hv2_in hv0_in hv1_in h02.symm h01 h_20 h_01
      · rcases le_total (g (Pi.single v₁ 1)) (g (Pi.single v₂ 1)) with h_12 | h_21
        · rcases le_total (g (Pi.single v₀ 1)) (g (Pi.single v₂ 1)) with h_02 | h_20
          · exact hSorted v₁ v₀ v₂ hv1_in hv0_in hv2_in h01.symm h02 h_10 h_02
          · exact hSorted v₁ v₂ v₀ hv1_in hv2_in hv0_in h12 h02.symm h_12 h_20
        · exact hSorted v₂ v₁ v₀ hv2_in hv1_in hv0_in h12.symm h01.symm h_21 h_10
    refine ⟨hzb_mem, ?_, ?_⟩
    · intro n₁ s₀ L hInjL hSubL
      by_contra hlt
      have hcard : s₀.card = 0 ∨ s₀.card = 1 ∨ s₀.card = 2 := by omega
      rcases hcard with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero] at hc0
        subst hc0
        have hLzb : L z_b ∈ zhSimplexCarrier n₁ ∅ := hSubL ⟨z_b, hzb_mem, rfl⟩
        have hz0 : ∀ j : Fin n₁, (L z_b) j = 0 := fun j => hLzb.2.2 j (Finset.notMem_empty j)
        have hsum := hLzb.2.1
        simp [hz0] at hsum
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        have hConst : ∀ y ∈ zhSimplexCarrier n' f_tri, L y = Pi.single a (1 : ℝ) := by
          intro y hy
          have hLy : L y ∈ zhSimplexCarrier n₁ {a} := hSubL ⟨y, hy, rfl⟩
          ext j
          by_cases hja : j = a
          · subst hja
            have hsum := hLy.2.1
            have hrest : ∑ i ∈ Finset.univ.erase j, (L y) i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              exact hLy.2.2 i (by simp [(Finset.mem_erase.mp hi).1])
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hrest, add_zero] at hsum
            simp [hsum]
          · rw [hLy.2.2 j (by simp [hja]), Pi.single_eq_of_ne hja]
        have he01 := hInjL he0 he1 (by rw [hConst _ he0, hConst _ he1])
        have hv := congr_fun he01 v₀
        simp [Pi.single_eq_same, Pi.single_eq_of_ne h01] at hv
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
        let g : (Fin n' → ℝ) →ᵃ[ℝ] ℝ := ((LinearMap.proj a).comp L).toAffineMap
        refine hNoAffInj1D g ?_
        intro y₁ hy₁ y₂ hy₂ hgy
        have hLy₁ : L y₁ ∈ zhSimplexCarrier n₁ {a, b} := hSubL ⟨y₁, hy₁, rfl⟩
        have hLy₂ : L y₂ ∈ zhSimplexCarrier n₁ {a, b} := hSubL ⟨y₂, hy₂, rfl⟩
        have ha_eq : (L y₁) a = (L y₂) a := hgy
        have hsum2 : ∀ w ∈ zhSimplexCarrier n₁ {a, b}, w a + w b = 1 := by
          intro w hw
          have hsub : ({a, b} : Finset (Fin n₁)) ⊆ Finset.univ := Finset.subset_univ _
          have hzero : ∀ j ∈ Finset.univ, j ∉ ({a, b} : Finset (Fin n₁)) → w j = 0 :=
            fun j _ hj => hw.2.2 j hj
          have hs := Finset.sum_subset hsub hzero
          rw [Finset.sum_pair hab, hw.2.1] at hs
          exact hs
        have hb_eq : (L y₁) b = (L y₂) b := by
          linarith [hsum2 (L y₁) hLy₁, hsum2 (L y₂) hLy₂]
        have hL_eq : L y₁ = L y₂ := by
          ext j
          by_cases hja : j = a
          · subst hja; exact ha_eq
          · by_cases hjb : j = b
            · subst hjb; exact hb_eq
            · rw [hLy₁.2.2 j (by simp [hja, hjb]), hLy₂.2.2 j (by simp [hja, hjb])]
        exact hInjL hy₁ hy₂ hL_eq
    · intro Ψ R z_const hR hInjΨ hBnd
      have hCoordLt : ∀ i₀ : Fin 3, (i₀ = 0 ∨ i₀ = 1) → |(Ψ z_b) i₀| < R := by
        intro i₀ hi₀
        have hzb_le : |(Ψ z_b) i₀| ≤ R := by
          rcases hi₀ with rfl | rfl
          · exact le_trans (le_max_left _ _) (hBnd z_b hzb_mem).1
          · exact le_trans (le_max_right _ _) (hBnd z_b hzb_mem).1
        rcases lt_or_eq_of_le hzb_le with hlt | heq
        · exact hlt
        · exfalso
          have hk_le : ∀ y ∈ zhSimplexCarrier n' f_tri, |(Ψ y) i₀| ≤ R := by
            intro y hy
            rcases hi₀ with rfl | rfl
            · exact le_trans (le_max_left _ _) (hBnd y hy).1
            · exact le_trans (le_max_right _ _) (hBnd y hy).1
          have he0_bd := abs_le.mp (hk_le _ he0)
          have he1_bd := abs_le.mp (hk_le _ he1)
          have he2_bd := abs_le.mp (hk_le _ he2)
          have hzb_bary : Ψ z_b =
              (1 / 3 : ℝ) • Ψ (Pi.single v₀ 1) +
              (1 / 3 : ℝ) • Ψ (Pi.single v₁ 1) +
              (1 / 3 : ℝ) • Ψ (Pi.single v₂ 1) := by
            have hb := hAffBary v₀ v₁ v₂ h01 h02 h12 Ψ z_b hzb_mem
            have hz0 : z_b v₀ = 1 / 3 := by
              simp [z_b, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
            have hz1 : z_b v₁ = 1 / 3 := by
              simp [z_b, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12]
            have hz2 : z_b v₂ = 1 / 3 := by
              simp [z_b, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm]
            rwa [hz0, hz1, hz2] at hb
          have hzb_coord : (Ψ z_b) i₀ =
              (1 / 3 : ℝ) * (Ψ (Pi.single v₀ 1)) i₀ +
              (1 / 3 : ℝ) * (Ψ (Pi.single v₁ 1)) i₀ +
              (1 / 3 : ℝ) * (Ψ (Pi.single v₂ 1)) i₀ := by
            rw [hzb_bary]
            simp [PiLp.add_apply, PiLp.smul_apply]
          have he_all : (Ψ (Pi.single v₀ 1)) i₀ = (Ψ z_b) i₀ ∧
              (Ψ (Pi.single v₁ 1)) i₀ = (Ψ z_b) i₀ ∧
              (Ψ (Pi.single v₂ 1)) i₀ = (Ψ z_b) i₀ := by
            rcases (abs_eq (le_of_lt hR)).mp heq with hpos | hneg
            · exact ⟨by linarith, by linarith, by linarith⟩
            · exact ⟨by linarith, by linarith, by linarith⟩
          have hy_const : ∀ y ∈ zhSimplexCarrier n' f_tri, (Ψ y) i₀ = (Ψ z_b) i₀ := by
            intro y hy
            have hb := hAffBary v₀ v₁ v₂ h01 h02 h12 Ψ y hy
            have hsum : y v₀ + y v₁ + y v₂ = 1 := by
              have hy_eq : y = y v₀ • Pi.single v₀ 1 + y v₁ • Pi.single v₁ 1 +
                  y v₂ • Pi.single v₂ 1 :=
                hAffBary v₀ v₁ v₂ h01 h02 h12 (AffineMap.id ℝ (Fin n' → ℝ)) y hy
              have hs := hy.2.1
              rw [hy_eq] at hs
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single'] at hs
              linarith
            have hc : (Ψ y) i₀ =
                y v₀ * (Ψ (Pi.single v₀ 1)) i₀ +
                y v₁ * (Ψ (Pi.single v₁ 1)) i₀ +
                y v₂ * (Ψ (Pi.single v₂ 1)) i₀ := by
              rw [hb]; simp [PiLp.add_apply, PiLp.smul_apply]
            rw [hc, he_all.1, he_all.2.1, he_all.2.2]
            calc y v₀ * (Ψ z_b) i₀ + y v₁ * (Ψ z_b) i₀ + y v₂ * (Ψ z_b) i₀
                = (y v₀ + y v₁ + y v₂) * (Ψ z_b) i₀ := by ring
              _ = (Ψ z_b) i₀ := by rw [hsum, one_mul]
          let i₁ : Fin 3 := if i₀ = 0 then 1 else 0
          let π_i1 : R3 →ₗ[ℝ] ℝ := {
            toFun := fun q => q i₁
            map_add' := fun x y => by simp [PiLp.add_apply]
            map_smul' := fun r x => by simp [PiLp.smul_apply]
          }
          let g : (Fin n' → ℝ) →ᵃ[ℝ] ℝ := π_i1.toAffineMap.comp Ψ
          refine hNoAffInj1D g ?_
          intro y₁ hy₁ y₂ hy₂ hgy
          have hΨ_eq : Ψ y₁ = Ψ y₂ := by
            ext j
            have hg_eq : (Ψ y₁) i₁ = (Ψ y₂) i₁ := hgy
            have hi0_eq : (Ψ y₁) i₀ = (Ψ y₂) i₀ := by rw [hy_const y₁ hy₁, hy_const y₂ hy₂]
            have h2_eq : (Ψ y₁) 2 = (Ψ y₂) 2 := by rw [(hBnd y₁ hy₁).2, (hBnd y₂ hy₂).2]
            rcases hi₀ with rfl | rfl
            · fin_cases j
              · exact hi0_eq
              · simpa [i₁] using hg_eq
              · exact h2_eq
            · fin_cases j
              · simpa [i₁] using hg_eq
              · exact hi0_eq
              · exact h2_eq
          exact hInjΨ hy₁ hy₂ hΨ_eq
      exact max_lt (hCoordLt 0 (Or.inl rfl)) (hCoordLt 1 (Or.inr rfl))
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    hSlice₁ hIso₁ hScale hArrSpec hPS
    S_all A_open D_neg D_pos X₀' tris'
  obtain ⟨_, _, _, _, _, hFC1_K1, _, _, _,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hNo4_K1, _, _, _, _,
      ⟨_, _, _, hTwoSided_K1⟩, _, _⟩ := id hSlice₁
  have hCard_K1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K1.2.2.1
  have hNotBdry_K1 : ∀ f ∈ fc1SurfTris K₁ X₀₁, ¬ K₁.isBdryFace f :=
    fun f hf => (hTwoSided_K1 f hf).1
  have hHandle₁ := hIso₁.2.2.1
  have hCont_E : ContinuousOn E_box₁ (closedCube3 1) := hHandle₁.2.2.2.2.2.2.2.1
  have hInj_E : Set.InjOn E_box₁ (closedCube3 1) := hHandle₁.2.2.2.2.2.2.2.2.1
  have hInt_E : E_box₁ '' closedCube3 1 ⊆ K₁.carrier \ K₁.bdryCarrier :=
    hHandle₁.2.2.2.2.2.2.2.2.2.1
  have hPart_E : IsPolyCellPartition (closedCube3 1) cells_E₁ := hIso₁.2.2.2.1
  have hSurf_supp : ∀ w ∈ K₁.carrier, w ∈ S_all ↔ ∀ j : Fin K₁.n, j ∉ X₀₁ → w j = 0 :=
    hScale.2.2.1
  obtain ⟨hFC1_K', _, _, _, _, _, _, hInj_ref, hImg_ref, _,
      _, _, _, _, _, _, _, _, _, _, _,
      hBdry_bridge, hTet_sub, _, _, _⟩ := id hArrSpec
  have hCard_K' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := hFC1_K'.2.2.1
  obtain ⟨hPS1, hPS2, _, hPS4, _, _, _, hPS8, _, _, _, hPS12⟩ := id hPS
  
  have hComp_K' : IsCompact K'.carrier := by
    have hComp_simp : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier K'.n s) := by
        have hEq_s : zhSimplexCarrier K'.n s =
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1} ∩
            (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq_i]; exact isClosed_univ
        · have hEq_i : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = {w : Fin K'.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin K'.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : K'.carrier =
        ⋃ t ∈ K'.tets.toFinset, zhSimplexCarrier K'.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact K'.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))
  have hCont_ref : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
  have : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hComp_K'
  let e_ref : ↥K'.carrier ≃ ↥K₁.carrier :=
    Equiv.ofBijective
      (fun w => ⟨ι_ref w.1, hImg_ref ▸ ⟨w.1, w.2, rfl⟩⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ref w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, hy⟩ => by
         rw [← hImg_ref] at hy
         rcases hy with ⟨w, hw, hwy⟩
         exact ⟨⟨w, hw⟩, Subtype.ext hwy⟩⟩
  have hCont_eref : Continuous ⇑e_ref :=
    (hCont_ref.comp continuous_subtype_val).subtype_mk (fun w => hImg_ref ▸ ⟨w.1, w.2, rfl⟩)
  have hCont_eref_symm : Continuous ⇑e_ref.symm :=
    hCont_eref.continuous_symm_of_equiv_compact_to_t2
  let s_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun y =>
    if hy : y ∈ K₁.carrier then (e_ref.symm ⟨y, hy⟩).1 else 0
  have hCont_sinv : ContinuousOn s_inv K₁.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K₁.carrier.domRestrict s_inv = fun y : ↥K₁.carrier => (e_ref.symm y).1 := by
      funext ⟨y, hy⟩
      simp [s_inv, hy]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eref_symm
  have hMaps_sinv : Set.MapsTo s_inv K₁.carrier K'.carrier := by
    intro y hy
    simp only [s_inv, hy, ↓reduceDIte]
    exact (e_ref.symm ⟨y, hy⟩).2
  have hRight_sinv : ∀ y ∈ K₁.carrier, ι_ref (s_inv y) = y := by
    intro y hy
    simp only [s_inv, hy, ↓reduceDIte]
    exact Subtype.ext_iff.mp (e_ref.apply_symm_apply ⟨y, hy⟩)
  have hLeft_sinv : ∀ w ∈ K'.carrier, s_inv (ι_ref w) = w := by
    intro w hw
    have hy : ι_ref w ∈ K₁.carrier := hImg_ref ▸ ⟨w, hw, rfl⟩
    exact hInj_ref (hMaps_sinv hy) hw (hRight_sinv (ι_ref w) hy)
  have hS3 : ∀ (v₀ v₁ v₂ : Fin K'.n)
      (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (I_dom : Set ℝ)
      (w_path : ℝ → (Fin K₁.n → ℝ)),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      let f_tri : Finset (Fin K'.n) := {v₀, v₁, v₂}
      let z_b : Fin K'.n → ℝ :=
        (1 / 3 : ℝ) • Pi.single v₀ 1 + (1 / 3 : ℝ) • Pi.single v₁ 1 +
          (1 / 3 : ℝ) • Pi.single v₂ 1
      t'_0 ∈ K'.tets →
      f_tri ⊆ zhTetFinset t'_0 →
      (0 : ℝ) ∈ I_dom →
      ContinuousOn w_path I_dom →
      Set.MapsTo w_path I_dom K₁.carrier →
      w_path 0 = ι_ref z_b →
      ∃ r : ℝ, 0 < r ∧
        ∀ s ∈ I_dom, |s| < r →
          w_path s ∉ ι_ref '' zhSimplexCarrier K'.n f_tri →
          ∃ (t'_s : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
            (u_s : Fin K'.n) (z_s : Fin K'.n → ℝ),
            t'_s ∈ K'.tets ∧
            f_tri ⊆ zhTetFinset t'_s ∧
            zhTetFinset t'_s \ f_tri = {u_s} ∧
            z_s ∈ zhSimplexCarrier K'.n (zhTetFinset t'_s) ∧
            (∀ v ∈ zhTetFinset t'_s, 0 < z_s v) ∧
            ι_ref z_s = w_path s := by
    intro v₀ v₁ v₂ t'_0 I_dom w_path h01 h02 h12 f_tri z_b
      ht'_0 hf'_sub0 h0_dom hw_cont hw_maps hw_zero
    have hzb_f' : z_b ∈ zhSimplexCarrier K'.n f_tri := (hS1 K'.n v₀ v₁ v₂ h01 h02 h12).1
    have hzb_carr : z_b ∈ K'.carrier :=
      ⟨t'_0, ht'_0, hzb_f'.1, hzb_f'.2.1, fun i hi => hzb_f'.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
    let γ : ℝ → (Fin K'.n → ℝ) := s_inv ∘ w_path
    have hCont_γ : ContinuousOn γ I_dom := hCont_sinv.comp hw_cont hw_maps
    have hγ0 : γ 0 = z_b := by
      dsimp [γ]
      rw [hw_zero]
      exact hLeft_sinv z_b hzb_carr
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont_γ 0 h0_dom) (1 / 6 : ℝ) (by norm_num)
    refine ⟨r, hr_pos, ?_⟩
    intro s hs_dom hs_lt hw_out
    have hdist_s : dist s (0 : ℝ) < r := by simpa [Real.dist_eq] using hs_lt
    have hdist_γ : dist (γ s) z_b < 1 / 6 := by simpa [hγ0] using hr_ball hs_dom hdist_s
    rw [dist_eq_norm] at hdist_γ
    let z_s : Fin K'.n → ℝ := γ s
    have hzs_carr : z_s ∈ K'.carrier := hMaps_sinv (hw_maps hs_dom)
    have hzs_img : ι_ref z_s = w_path s := hRight_sinv (w_path s) (hw_maps hs_dom)
    obtain ⟨t'_s, ht'_s, hzs_tet⟩ := hzs_carr
    have hpos_v : ∀ v ∈ f_tri, (1 / 6 : ℝ) < z_s v := by
      intro v hv
      have hzb_v : z_b v = 1 / 3 := by
        simp only [f_tri, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · simp [z_b, Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
        · simp [z_b, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12]
        · simp [z_b, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm]
      have hcoord : |z_s v - z_b v| ≤ ‖z_s - z_b‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z_s - z_b) v
      have hlt : |z_s v - 1 / 3| < 1 / 6 := by rw [← hzb_v]; exact lt_of_le_of_lt hcoord hdist_γ
      linarith [(abs_lt.mp hlt).1]
    have hf'_sub_ts : f_tri ⊆ zhTetFinset t'_s := by
      intro v hv
      by_contra hnv
      have h0 := hzs_tet.2.2 v hnv
      linarith [hpos_v v hv]
    have hf'_card : f_tri.card = 3 := Finset.card_eq_three.mpr ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩
    have hsdiff_card : (zhTetFinset t'_s \ f_tri).card = 1 := by
      have hunion := Finset.sdiff_union_of_subset hf'_sub_ts
      have hdisj : Disjoint (zhTetFinset t'_s \ f_tri) f_tri := Finset.sdiff_disjoint
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion, hCard_K' t'_s ht'_s, hf'_card] at hcard_u
      omega
    obtain ⟨u_s, hus_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have htet_ins : zhTetFinset t'_s = insert u_s f_tri := by
      calc zhTetFinset t'_s = (zhTetFinset t'_s \ f_tri) ∪ f_tri :=
            (Finset.sdiff_union_of_subset hf'_sub_ts).symm
        _ = {u_s} ∪ f_tri := by rw [hus_eq]
        _ = insert u_s f_tri := Finset.singleton_union u_s f_tri
    have hpos_us : 0 < z_s u_s := by
      rcases lt_or_eq_of_le (hzs_tet.1 u_s) with hpos | hzero
      · exact hpos
      · exfalso
        have hzs_f' : z_s ∈ zhSimplexCarrier K'.n f_tri := by
          refine ⟨hzs_tet.1, hzs_tet.2.1, fun i hi => ?_⟩
          by_cases hiu : i = u_s
          · subst hiu; exact hzero.symm
          · refine hzs_tet.2.2 i ?_
            rw [htet_ins]
            simp [hiu, hi]
        exact hw_out ⟨z_s, hzs_f', hzs_img⟩
    refine ⟨t'_s, u_s, z_s, ht'_s, hf'_sub_ts, hus_eq, hzs_tet, ?_, hzs_img⟩
    intro v hv
    rw [htet_ins, Finset.mem_insert] at hv
    rcases hv with rfl | hvf
    · exact hpos_us
    · linarith [hpos_v v hvf]
  
  have hS4 : ∀ (v₀ v₁ v₂ : Fin K'.n)
      (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
      (t_0 : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      let f_tri : Finset (Fin K'.n) := {v₀, v₁, v₂}
      let z_b : Fin K'.n → ℝ :=
        (1 / 3 : ℝ) • Pi.single v₀ 1 + (1 / 3 : ℝ) • Pi.single v₁ 1 +
          (1 / 3 : ℝ) • Pi.single v₂ 1
      let b_f : Fin K₁.n → ℝ := ι_ref z_b
      let f_old : Finset (Fin K₁.n) := X₀₁.filter (fun j => 0 < b_f j)
      (∀ y ∈ zhSimplexCarrier K'.n f_tri,
        ι_ref y ∈ zhSimplexCarrier K₁.n (zhTetFinset t_0) ∧
        ∀ j : Fin K₁.n, j ∉ X₀₁ → (ι_ref y) j = 0) →
      (f_old ⊆ zhTetFinset t_0 ∧ f_old ⊆ X₀₁ ∧
        ι_ref '' zhSimplexCarrier K'.n f_tri ⊆ zhSimplexCarrier K₁.n f_old) ∧
      (f_old.card = 3 →
        ∀ t_old ∈ K₁.tets, f_old ⊆ zhTetFinset t_old →
          ∃ u_opp ∈ zhTetFinset t_old \ f_old,
            let w_ray : ℝ → (Fin K₁.n → ℝ) := fun s => (1 - s) • b_f + s • Pi.single u_opp 1
            Continuous w_ray ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, w_ray s ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old)) ∧
            w_ray 0 = b_f ∧
            (∀ s ∈ Set.Ioo (0 : ℝ) 1,
              w_ray s ∉ ι_ref '' zhSimplexCarrier K'.n f_tri ∧
              ∀ t₂ ∈ K₁.tets, w_ray s ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
                zhTetFinset t₂ = zhTetFinset t_old)) := by
    intro v₀ v₁ v₂ h01 h02 h12 t_0 f_tri z_b b_f f_old hHyp
    have he0 : Pi.single v₀ (1 : ℝ) ∈ zhSimplexCarrier K'.n f_tri := hSingleMem (by simp [f_tri])
    have he1 : Pi.single v₁ (1 : ℝ) ∈ zhSimplexCarrier K'.n f_tri := hSingleMem (by simp [f_tri])
    have he2 : Pi.single v₂ (1 : ℝ) ∈ zhSimplexCarrier K'.n f_tri := hSingleMem (by simp [f_tri])
    have hzb_mem : z_b ∈ zhSimplexCarrier K'.n f_tri := (hS1 K'.n v₀ v₁ v₂ h01 h02 h12).1
    have hbf_t0 : b_f ∈ zhSimplexCarrier K₁.n (zhTetFinset t_0) := (hHyp z_b hzb_mem).1
    have hfold_X01 : f_old ⊆ X₀₁ := Finset.filter_subset _ _
    have hfold_t0 : f_old ⊆ zhTetFinset t_0 := by
      intro j hj
      have hpos : 0 < b_f j := (Finset.mem_filter.mp hj).2
      by_contra hnj
      linarith [hbf_t0.2.2 j hnj]
    have hImg_fold : ι_ref '' zhSimplexCarrier K'.n f_tri ⊆ zhSimplexCarrier K₁.n f_old := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_t0 := (hHyp y hy).1
      refine ⟨hy_t0.1, hy_t0.2.1, fun j hj => ?_⟩
      by_cases hjX : j ∈ X₀₁
      · have hnot_pos : ¬ (0 < b_f j) := fun hp => hj (Finset.mem_filter.mpr ⟨hjX, hp⟩)
        have hbf_nonpos : b_f j ≤ 0 := not_lt.mp hnot_pos
        have he0_nn : 0 ≤ (ι_ref (Pi.single v₀ 1)) j := (hHyp _ he0).1.1 j
        have he1_nn : 0 ≤ (ι_ref (Pi.single v₁ 1)) j := (hHyp _ he1).1.1 j
        have he2_nn : 0 ≤ (ι_ref (Pi.single v₂ 1)) j := (hHyp _ he2).1.1 j
        have hbf_exp : b_f j =
            (1 / 3 : ℝ) * (ι_ref (Pi.single v₀ 1)) j +
            (1 / 3 : ℝ) * (ι_ref (Pi.single v₁ 1)) j +
            (1 / 3 : ℝ) * (ι_ref (Pi.single v₂ 1)) j := by
          dsimp [b_f, z_b]
          rw [map_add, map_add, map_smul, map_smul, map_smul]
          simp [Pi.add_apply, Pi.smul_apply]
        have hz0 : (ι_ref (Pi.single v₀ 1)) j = 0 := by linarith
        have hz1 : (ι_ref (Pi.single v₁ 1)) j = 0 := by linarith
        have hz2 : (ι_ref (Pi.single v₂ 1)) j = 0 := by linarith
        have hy_bary := hAffBary v₀ v₁ v₂ h01 h02 h12 ι_ref.toAffineMap y hy
        change (ι_ref.toAffineMap y) j = 0
        rw [hy_bary]
        simp [Pi.add_apply, Pi.smul_apply, hz0, hz1, hz2]
      · exact (hHyp y hy).2 j hjX
    refine ⟨⟨hfold_t0, hfold_X01, hImg_fold⟩, ?_⟩
    intro hfold_card t_old ht_old hfold_sub
    have hcard_old : (zhTetFinset t_old).card = 4 := hCard_K1 t_old ht_old
    have hsdiff_card : (zhTetFinset t_old \ f_old).card = 1 := by
      have hunion := Finset.sdiff_union_of_subset hfold_sub
      have hdisj : Disjoint (zhTetFinset t_old \ f_old) f_old := Finset.sdiff_disjoint
      have hcard_u := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_old, hfold_card] at hcard_u
      omega
    obtain ⟨u_opp, hu_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hu_mem : u_opp ∈ zhTetFinset t_old \ f_old := by rw [hu_eq]; exact Finset.mem_singleton_self _
    have hu_in_told : u_opp ∈ zhTetFinset t_old := (Finset.mem_sdiff.mp hu_mem).1
    have hu_not_fold : u_opp ∉ f_old := (Finset.mem_sdiff.mp hu_mem).2
    have htold_ins : zhTetFinset t_old = insert u_opp f_old := by
      calc zhTetFinset t_old = (zhTetFinset t_old \ f_old) ∪ f_old :=
            (Finset.sdiff_union_of_subset hfold_sub).symm
        _ = {u_opp} ∪ f_old := by rw [hu_eq]
        _ = insert u_opp f_old := Finset.singleton_union u_opp f_old
    refine ⟨u_opp, hu_mem, ?_⟩
    intro w_ray
    have hCont_ray : Continuous w_ray :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hbf_fold : b_f ∈ zhSimplexCarrier K₁.n f_old := hImg_fold ⟨z_b, hzb_mem, rfl⟩
    have hbf_told : b_f ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old) :=
      ⟨hbf_fold.1, hbf_fold.2.1, fun j hj => hbf_fold.2.2 j (fun hf => hj (hfold_sub hf))⟩
    have he_opp : Pi.single u_opp (1 : ℝ) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old) :=
      hSingleMem hu_in_told
    refine ⟨hCont_ray, fun s hs => hConvMem hbf_told he_opp hs.1 hs.2, ?_, ?_⟩
    · simp [w_ray]
    · intro s hs
      have hs0 : 0 < s := hs.1
      have hs1 : s < 1 := hs.2
      have hbf_u0 : b_f u_opp = 0 := hbf_fold.2.2 u_opp hu_not_fold
      have hw_u : w_ray s u_opp = s := by
        simp [w_ray, hbf_u0, Pi.single_eq_same]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, hy_eq⟩
        have hiy : ι_ref y ∈ zhSimplexCarrier K₁.n f_old := hImg_fold ⟨y, hy, rfl⟩
        have h0 : (ι_ref y) u_opp = 0 := hiy.2.2 u_opp hu_not_fold
        rw [hy_eq] at h0
        linarith [hw_u]
      · intro t₂ ht₂ hw_t2
        have hcard_t2 : (zhTetFinset t₂).card = 4 := hCard_K1 t₂ ht₂
        have hsub_old_t2 : zhTetFinset t_old ⊆ zhTetFinset t₂ := by
          intro j hj
          have hpos_j : 0 < w_ray s j := by
            rw [htold_ins, Finset.mem_insert] at hj
            rcases hj with rfl | hj_fold
            · linarith [hw_u]
            · have hne_ju : j ≠ u_opp := fun h => hu_not_fold (h ▸ hj_fold)
              have hbf_pos : 0 < b_f j := (Finset.mem_filter.mp hj_fold).2
              have hw_j : w_ray s j = (1 - s) * b_f j := by
                simp [w_ray, Pi.single_eq_of_ne hne_ju]
              rw [hw_j]
              exact mul_pos (by linarith) hbf_pos
          by_contra hnj
          linarith [hw_t2.2.2 j hnj]
        exact (Finset.eq_of_subset_of_card_le hsub_old_t2 (by rw [hcard_t2, hcard_old])).symm
  
  intro f' hf'
  obtain ⟨hCard_f', ⟨t'_0, ht'_0, hf'_sub0⟩, hTri⟩ := (hPS4 f').mp hf'
  have hf'_X0' : f' ⊆ X₀' := by
    have hm : f' ∈ (X₀'.powersetCard 3).toList := (List.mem_filter.mp hf').1
    exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hm)).1
  obtain ⟨v₀, v₁, v₂, h01, h02, h12, hfeq⟩ := Finset.card_eq_three.mp hCard_f'
  let z_b : Fin K'.n → ℝ :=
    (1 / 3 : ℝ) • Pi.single v₀ 1 + (1 / 3 : ℝ) • Pi.single v₁ 1 + (1 / 3 : ℝ) • Pi.single v₂ 1
  obtain ⟨hzb_tri, hCard_ge3_tri, hCap_cent_tri⟩ := hS1 K'.n v₀ v₁ v₂ h01 h02 h12
  have hzb_f' : z_b ∈ zhSimplexCarrier K'.n f' := by rwa [hfeq]
  have hCard_ge3 : ∀ (n₁ : ℕ) (s₀ : Finset (Fin n₁)) (L : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ)),
      Set.InjOn L (zhSimplexCarrier K'.n f') →
      L '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier n₁ s₀ →
      3 ≤ s₀.card := by
    rw [hfeq]; exact hCard_ge3_tri
  have hCap_cent : ∀ (Ψ : (Fin K'.n → ℝ) →ᵃ[ℝ] R3) (R z_const : ℝ),
      0 < R →
      Set.InjOn Ψ (zhSimplexCarrier K'.n f') →
      (∀ y ∈ zhSimplexCarrier K'.n f', max (|(Ψ y) 0|) (|(Ψ y) 1|) ≤ R ∧ (Ψ y) 2 = z_const) →
      max (|(Ψ z_b) 0|) (|(Ψ z_b) 1|) < R := by
    rw [hfeq]; exact hCap_cent_tri
  have hInj_f' : Set.InjOn ι_ref (zhSimplexCarrier K'.n f') := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hc₁ : y₁ ∈ K'.carrier :=
      ⟨t'_0, ht'_0, hy₁.1, hy₁.2.1, fun i hi => hy₁.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
    have hc₂ : y₂ ∈ K'.carrier :=
      ⟨t'_0, ht'_0, hy₂.1, hy₂.2.1, fun i hi => hy₂.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
    exact hInj_ref hc₁ hc₂ hEq
  have hNotBdry_f' : ¬ K'.isBdryFace f' := by
    intro hBdry
    obtain ⟨_, _, f_b, hf_b, hSub_fb⟩ := (hBdry_bridge f').mp hBdry
    obtain ⟨hf_b_card, hlen_fb⟩ := hf_b
    have hex_tb : ∃ t_b ∈ K₁.tets, f_b ⊆ zhTetFinset t_b := by
      cases hfl : K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) with
      | nil => rw [hfl] at hlen_fb; contradiction
      | cons t_b rest =>
        have ht_mem : t_b ∈ K₁.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
        exact ⟨t_b, ht_tets, of_decide_eq_true hf_sub_dec⟩
    obtain ⟨t_b, ht_b, hf_b_sub⟩ := hex_tb
    rcases hTri with hWall | hCap
    · have hSub_inter : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n (f_b ∩ X₀₁) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy_fb : ι_ref y ∈ zhSimplexCarrier K₁.n f_b := hSub_fb ⟨y, hy, rfl⟩
        have hy_carr : ι_ref y ∈ K₁.carrier :=
          ⟨t_b, ht_b, hy_fb.1, hy_fb.2.1, fun i hi => hy_fb.2.2 i (fun hf => hi (hf_b_sub hf))⟩
        have hy_Sall : ι_ref y ∈ S_all := (hWall ⟨y, hy, rfl⟩).1
        have hy_X01 : ∀ j : Fin K₁.n, j ∉ X₀₁ → (ι_ref y) j = 0 :=
          (hSurf_supp (ι_ref y) hy_carr).mp hy_Sall
        refine ⟨hy_fb.1, hy_fb.2.1, fun j hj => ?_⟩
        by_cases hj_fb : j ∈ f_b
        · exact hy_X01 j (fun hjX => hj (Finset.mem_inter.mpr ⟨hj_fb, hjX⟩))
        · exact hy_fb.2.2 j hj_fb
      have hge3 : 3 ≤ (f_b ∩ X₀₁).card := hCard_ge3 K₁.n (f_b ∩ X₀₁) ι_ref hInj_f' hSub_inter
      have heq_fb : f_b ∩ X₀₁ = f_b :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hf_b_card]; exact hge3)
      have hfb_X01 : f_b ⊆ X₀₁ := by rw [← heq_fb]; exact Finset.inter_subset_right
      have hfb_tris : f_b ∈ fc1SurfTris K₁ X₀₁ := by
        simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard,
          decide_eq_true_eq]
        exact ⟨⟨hfb_X01, hf_b_card⟩, t_b, ht_b, hf_b_sub⟩
      exact hNotBdry_K1 f_b hfb_tris ⟨hf_b_card, hlen_fb⟩
    · have hzb_img : ι_ref z_b ∈ E_box₁ '' closedCube3 1 := by
        rcases hCap with hNeg | hPos
        · rcases hNeg ⟨z_b, hzb_f', rfl⟩ with ⟨q, hq, heq⟩; exact ⟨q, hq.1, heq⟩
        · rcases hPos ⟨z_b, hzb_f', rfl⟩ with ⟨q, hq, heq⟩; exact ⟨q, hq.1, heq⟩
      have hzb_not_bdry : ι_ref z_b ∉ K₁.bdryCarrier := (hInt_E hzb_img).2
      have hzb_bdry : ι_ref z_b ∈ K₁.bdryCarrier :=
        ⟨f_b, ⟨hf_b_card, hlen_fb⟩, hSub_fb ⟨z_b, hzb_f', rfl⟩⟩
      exact hzb_not_bdry hzb_bdry
  refine ⟨hNotBdry_f', ?_⟩
  rcases hTri with hWall | hCap
  · 
    right
    refine ⟨hWall, ?_⟩
    obtain ⟨t_0, ht_0, hSub_t0⟩ := hTet_sub t'_0 ht'_0
    have hHyp_s4 : ∀ y ∈ zhSimplexCarrier K'.n {v₀, v₁, v₂},
        ι_ref y ∈ zhSimplexCarrier K₁.n (zhTetFinset t_0) ∧
        ∀ j : Fin K₁.n, j ∉ X₀₁ → (ι_ref y) j = 0 := by
      intro y hy
      have hy_f' : y ∈ zhSimplexCarrier K'.n f' := by rwa [hfeq]
      have hy_tet0 : y ∈ zhSimplexCarrier K'.n (zhTetFinset t'_0) :=
        ⟨hy_f'.1, hy_f'.2.1, fun i hi => hy_f'.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
      have hiy_t0 : ι_ref y ∈ zhSimplexCarrier K₁.n (zhTetFinset t_0) := hSub_t0 ⟨y, hy_tet0, rfl⟩
      have hiy_carr : ι_ref y ∈ K₁.carrier := ⟨t_0, ht_0, hiy_t0⟩
      have hiy_Sall : ι_ref y ∈ S_all := (hWall ⟨y, hy_f', rfl⟩).1
      exact ⟨hiy_t0, (hSurf_supp (ι_ref y) hiy_carr).mp hiy_Sall⟩
    obtain ⟨⟨hfold_t0, hfold_X01, hImg_fold_tri⟩, hRayGen⟩ :=
      hS4 v₀ v₁ v₂ h01 h02 h12 t_0 hHyp_s4
    let f_old : Finset (Fin K₁.n) := X₀₁.filter (fun j => 0 < (ι_ref z_b) j)
    have hImg_fold : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old := by
      rw [hfeq]; exact hImg_fold_tri
    have hfold_ge3 : 3 ≤ f_old.card := hCard_ge3 K₁.n f_old ι_ref hInj_f' hImg_fold
    have hfold_le4 : f_old.card ≤ 4 := by
      rw [← hCard_K1 t_0 ht_0]; exact Finset.card_le_card hfold_t0
    have hfold_ne4 : f_old.card ≠ 4 := by
      intro hc4
      have heq : f_old = zhTetFinset t_0 :=
        Finset.eq_of_subset_of_card_le hfold_t0 (by rw [hCard_K1 t_0 ht_0, hc4])
      exact hNo4_K1 t_0 ht_0 (by rw [← heq]; exact hfold_X01)
    have hfold_card : f_old.card = 3 := by omega
    have hfold_tris : f_old ∈ fc1SurfTris K₁ X₀₁ := by
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard,
        decide_eq_true_eq]
      exact ⟨⟨hfold_X01, hfold_card⟩, t_0, ht_0, hfold_t0⟩
    refine ⟨f_old, hfold_tris, hImg_fold, ?_⟩
    intro t_old ht_old hfold_told
    obtain ⟨u_opp, _, hCont_ray, hRay_tet, hRay_0, hRay_pin⟩ :=
      hRayGen hfold_card t_old ht_old hfold_told
    let w_ray : ℝ → (Fin K₁.n → ℝ) := fun s => (1 - s) • (ι_ref z_b) + s • Pi.single u_opp 1
    have hf_sub0_tri : ({v₀, v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'_0 := by
      rwa [← hfeq]
    have hMaps_ray : Set.MapsTo w_ray (Set.Icc (0 : ℝ) 1) K₁.carrier :=
      fun s hs => ⟨t_old, ht_old, hRay_tet s hs⟩
    obtain ⟨r, hr_pos, hPull_r⟩ :=
      hS3 v₀ v₁ v₂ t'_0 (Set.Icc (0 : ℝ) 1) w_ray h01 h02 h12
        ht'_0 hf_sub0_tri (by simp) hCont_ray.continuousOn hMaps_ray hRay_0
    let δ_r : ℝ := min (r / 2) (1 / 4)
    have hδr_pos : 0 < δ_r := lt_min (by linarith) (by norm_num)
    have hδr_le : δ_r ≤ 1 / 4 := min_le_right _ _
    have hδr_Icc : δ_r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hδr_pos, by linarith⟩
    have hδr_Ioo : δ_r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδr_pos, by linarith⟩
    have hδr_abs : |δ_r| < r := by
      rw [abs_of_pos hδr_pos]
      linarith [min_le_left (r / 2) (1 / 4)]
    obtain ⟨hw_out_tri, hPin_r⟩ := hRay_pin δ_r hδr_Ioo
    obtain ⟨t', u_s, z_r, ht', hf_sub_t'_tri, hus_eq_tri, hzr_tet, _, hzr_img⟩ :=
      hPull_r δ_r hδr_Icc hδr_abs hw_out_tri
    have hf'_sub_t' : f' ⊆ zhTetFinset t' := by rwa [hfeq]
    have hus_eq : zhTetFinset t' \ f' = {u_s} := by rwa [hfeq]
    obtain ⟨t₂, ht₂, hSub_t2⟩ := hTet_sub t' ht'
    have hzr_t2 : w_ray δ_r ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) :=
      hSub_t2 ⟨z_r, hzr_tet, hzr_img⟩
    have ht2_eq : zhTetFinset t₂ = zhTetFinset t_old := hPin_r t₂ ht₂ hzr_t2
    have hSub_told : ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t_old) := by
      rwa [← ht2_eq]
    refine ⟨t', ht', hf'_sub_t', hSub_told, ?_⟩
    intro v' hv'
    have hv'_eq : v' = u_s := Finset.mem_singleton.mp (hus_eq ▸ hv')
    subst hv'_eq
    have htet_ins : zhTetFinset t' = insert v' f' := by
      calc zhTetFinset t' = (zhTetFinset t' \ f') ∪ f' :=
            (Finset.sdiff_union_of_subset hf'_sub_t').symm
        _ = {v'} ∪ f' := by rw [hus_eq]
        _ = insert v' f' := Finset.singleton_union v' f'
    refine ⟨?_, ?_⟩
    · intro hv'_in
      exact hPS2 t' ht' (by rw [htet_ins]; exact Finset.insert_subset_iff.mpr ⟨hv'_in, hf'_X0'⟩)
    · intro hv'_Sall
      have hv'_ref : v' ∈ cut2adX0Ref K₁ X₀₁ K' ι_ref :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'_Sall⟩
      have hf'_ref : f' ⊆ cut2adX0Ref K₁ X₀₁ K' ι_ref := by
        intro x hx
        have hex_mem : Pi.single x (1 : ℝ) ∈ zhSimplexCarrier K'.n f' := hSingleMem hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (hWall ⟨Pi.single x 1, hex_mem, rfl⟩).1⟩
      exact hPS1 t' ht' (by rw [htet_ins]; exact Finset.insert_subset_iff.mpr ⟨hv'_ref, hf'_ref⟩)
  · 
    left
    refine ⟨hCap, ?_⟩
    have hCapUnified : ∃ z_cap : ℝ, (z_cap = -(3 / 4 : ℝ) ∨ z_cap = (3 / 4 : ℝ)) ∧
        ∀ y ∈ zhSimplexCarrier K'.n f',
          ∃ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = z_cap ∧ E_box₁ q = ι_ref y := by
      rcases hCap with hNeg | hPos
      · refine ⟨-(3 / 4 : ℝ), Or.inl rfl, fun y hy => ?_⟩
        rcases hNeg ⟨y, hy, rfl⟩ with ⟨q, ⟨hq1, hq_max, hq2⟩, hEq⟩
        exact ⟨q, hq1, hq_max, hq2, hEq⟩
      · refine ⟨(3 / 4 : ℝ), Or.inr rfl, fun y hy => ?_⟩
        rcases hPos ⟨y, hy, rfl⟩ with ⟨q, ⟨hq1, hq_max, hq2⟩, hEq⟩
        exact ⟨q, hq1, hq_max, hq2, hEq⟩
    obtain ⟨z_cap, hz_cap_cases, hCapPts⟩ := hCapUnified
    obtain ⟨q_zb0, _, hqzb_max, hqzb_2, hqzb_eq⟩ := hCapPts z_b hzb_f'
    have hqzb_1516 : q_zb0 ∈ closedCube3 (15 / 16) := by
      intro i
      fin_cases i
      · change |q_zb0 0| ≤ 15 / 16
        linarith [le_trans (le_max_left (|q_zb0 0|) (|q_zb0 1|)) hqzb_max]
      · change |q_zb0 1| ≤ 15 / 16
        linarith [le_trans (le_max_right (|q_zb0 0|) (|q_zb0 1|)) hqzb_max]
      · change |q_zb0 2| ≤ 15 / 16
        rw [hqzb_2]
        rcases hz_cap_cases with hzn | hzp
        · rw [hzn]; norm_num
        · rw [hzp]; norm_num
    have hzb_tet0 : z_b ∈ zhSimplexCarrier K'.n (zhTetFinset t'_0) :=
      ⟨hzb_f'.1, hzb_f'.2.1, fun i hi => hzb_f'.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
    have hInter_t0 : (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'_0) ∩
        (E_box₁ '' closedCube3 (15 / 16))).Nonempty :=
      ⟨ι_ref z_b, ⟨z_b, hzb_tet0, rfl⟩, ⟨q_zb0, hqzb_1516, hqzb_eq⟩⟩
    obtain ⟨_, H₀, hH₀_mem, hBH₀_tet, _⟩ := hPS8 t'_0 ht'_0 hInter_t0
    let B_H0 := cut2adCellInvAff E_box₁ (t_of_cell₁ H₀) H₀
    let Ψ_f : (Fin K'.n → ℝ) →ᵃ[ℝ] R3 := B_H0.comp ι_ref.toAffineMap
    have hΨ_cube : ∀ y ∈ zhSimplexCarrier K'.n f', Ψ_f y ∈ closedCube3 1 := by
      intro y hy
      have hy_tet0 : y ∈ zhSimplexCarrier K'.n (zhTetFinset t'_0) :=
        ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
      have hcell : Ψ_f y ∈ polyCellSet H₀ := (hBH₀_tet y hy_tet0).1
      rw [hPart_E.2.2]
      exact ⟨H₀, hH₀_mem, hcell⟩
    have hΨ_inv : ∀ y ∈ zhSimplexCarrier K'.n f', E_box₁ (Ψ_f y) = ι_ref y := by
      intro y hy
      have hy_tet0 : y ∈ zhSimplexCarrier K'.n (zhTetFinset t'_0) :=
        ⟨hy.1, hy.2.1, fun i hi => hy.2.2 i (fun hf => hi (hf'_sub0 hf))⟩
      exact (hBH₀_tet y hy_tet0).2
    have hΨ_bnd : ∀ y ∈ zhSimplexCarrier K'.n f',
        max (|(Ψ_f y) 0|) (|(Ψ_f y) 1|) ≤ 3 / 4 ∧ (Ψ_f y) 2 = z_cap := by
      intro y hy
      obtain ⟨q_y, hqy_1, hqy_max, hqy_2, hqy_eq⟩ := hCapPts y hy
      have hEq_q : Ψ_f y = q_y := hInj_E (hΨ_cube y hy) hqy_1 (by rw [hΨ_inv y hy, hqy_eq])
      rw [hEq_q]
      exact ⟨hqy_max, hqy_2⟩
    have hInj_Ψ : Set.InjOn Ψ_f (zhSimplexCarrier K'.n f') := by
      intro y₁ hy₁ y₂ hy₂ hEq
      apply hInj_f' hy₁ hy₂
      rw [← hΨ_inv y₁ hy₁, ← hΨ_inv y₂ hy₂, hEq]
    let q_b : R3 := Ψ_f z_b
    have hqb_max : max (|q_b 0|) (|q_b 1|) < 3 / 4 :=
      hCap_cent Ψ_f (3 / 4) z_cap (by norm_num) hInj_Ψ hΨ_bnd
    have hqb_2 : q_b 2 = z_cap := (hΨ_bnd z_b hzb_f').2
    have hqb_E : E_box₁ q_b = ι_ref z_b := hΨ_inv z_b hzb_f'
    let q_vert : ℝ → R3 := fun s => q_b + s • BraidClosure.mkR3 0 0 1
    let w_vert : ℝ → (Fin K₁.n → ℝ) := fun s => E_box₁ (q_vert s)
    let I_v : Set ℝ := Set.Icc (-(1 / 8 : ℝ)) (1 / 8)
    have hqv_0 : ∀ s : ℝ, (q_vert s) 0 = q_b 0 := by
      intro s; simp [q_vert, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
    have hqv_1 : ∀ s : ℝ, (q_vert s) 1 = q_b 1 := by
      intro s; simp [q_vert, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
    have hqv_2 : ∀ s : ℝ, (q_vert s) 2 = z_cap + s := by
      intro s; simp [q_vert, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, hqb_2]
    have hqv_open1516 : ∀ s ∈ I_v, q_vert s ∈ openCube3 (15 / 16) := by
      intro s hs i
      rcases hs with ⟨hs_lo, hs_hi⟩
      fin_cases i
      · change |(q_vert s) 0| < 15 / 16
        rw [hqv_0 s]
        linarith [le_max_left (|q_b 0|) (|q_b 1|)]
      · change |(q_vert s) 1| < 15 / 16
        rw [hqv_1 s]
        linarith [le_max_right (|q_b 0|) (|q_b 1|)]
      · change |(q_vert s) 2| < 15 / 16
        rw [hqv_2 s]
        rcases hz_cap_cases with hzn | hzp
        · rw [hzn]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · rw [hzp]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hqv_cube1 : ∀ s ∈ I_v, q_vert s ∈ closedCube3 1 :=
      fun s hs i => le_trans (le_of_lt (hqv_open1516 s hs i)) (by norm_num)
    have hCont_qv : Continuous q_vert :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hCont_wv : ContinuousOn w_vert I_v := hCont_E.comp hCont_qv.continuousOn hqv_cube1
    have hMaps_wv : Set.MapsTo w_vert I_v K₁.carrier :=
      fun s hs => (hInt_E ⟨q_vert s, hqv_cube1 s hs, rfl⟩).1
    have hwv_0 : w_vert 0 = ι_ref z_b := by
      dsimp [w_vert, q_vert]; rw [zero_smul, add_zero, hqb_E]
    have hf_sub0_tri : ({v₀, v₁, v₂} : Finset (Fin K'.n)) ⊆ zhTetFinset t'_0 := by
      rwa [← hfeq]
    obtain ⟨r, hr_pos, hPull_v⟩ :=
      hS3 v₀ v₁ v₂ t'_0 I_v w_vert h01 h02 h12
        ht'_0 hf_sub0_tri (by simp [I_v]) hCont_wv hMaps_wv hwv_0
    let δ₀ : ℝ := min (r / 2) (1 / 16)
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
    have hδ₀_le : δ₀ ≤ 1 / 16 := min_le_right _ _
    have hδ₀_lt_r : δ₀ < r := by linarith [min_le_left (r / 2) (1 / 16)]
    have hStepPull : ∀ s : ℝ, |s| = δ₀ →
        ∃ (t'_s : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (z_s : Fin K'.n → ℝ),
          t'_s ∈ K'.tets ∧
          f' ⊆ zhTetFinset t'_s ∧
          z_s ∈ zhSimplexCarrier K'.n (zhTetFinset t'_s) ∧
          (∀ v ∈ zhTetFinset t'_s, 0 < z_s v) ∧
          E_box₁ (q_vert s) = ι_ref z_s ∧
          q_vert s ∈ openCube3 (15 / 16) ∧
          max (|(q_vert s) 0|) (|(q_vert s) 1|) < 3 / 4 := by
      intro s hs_abs
      have hs_Iv : s ∈ I_v := by
        have hle : |s| ≤ 1 / 8 := by linarith
        exact abs_le.mp hle
      have hs_lt_r : |s| < r := by rw [hs_abs]; exact hδ₀_lt_r
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, abs_zero] at hs_abs; linarith
      have hw_out_tri : w_vert s ∉ ι_ref '' zhSimplexCarrier K'.n {v₀, v₁, v₂} := by
        rw [← hfeq]
        rintro ⟨y, hy, hy_eq⟩
        have hq_eq : Ψ_f y = q_vert s :=
          hInj_E (hΨ_cube y hy) (hqv_cube1 s hs_Iv) (by rw [hΨ_inv y hy, hy_eq])
        have h2 := congrArg (fun q : R3 => q 2) hq_eq
        change (Ψ_f y) 2 = (q_vert s) 2 at h2
        rw [(hΨ_bnd y hy).2, hqv_2 s] at h2
        exact hs_ne (by linarith)
      obtain ⟨t'_s, _, z_s, ht'_s, hf_sub_tri, _, hz_s, hpos_s, hEq_s⟩ :=
        hPull_v s hs_Iv hs_lt_r hw_out_tri
      have hf'_sub_ts : f' ⊆ zhTetFinset t'_s := by rwa [hfeq]
      have hmax_s : max (|(q_vert s) 0|) (|(q_vert s) 1|) < 3 / 4 := by
        rw [hqv_0 s, hqv_1 s]; exact hqb_max
      exact ⟨t'_s, z_s, ht'_s, hf'_sub_ts, hz_s, hpos_s, hEq_s.symm,
        hqv_open1516 s hs_Iv, hmax_s⟩
    let s_core : ℝ := if z_cap = -(3 / 4 : ℝ) then δ₀ else -δ₀
    let s_ext : ℝ := if z_cap = -(3 / 4 : ℝ) then -δ₀ else δ₀
    have hs_core_abs : |s_core| = δ₀ := by
      rcases hz_cap_cases with hzn | hzp
      · simp [s_core, hzn, abs_of_pos hδ₀_pos]
      · have hne : z_cap ≠ -(3 / 4 : ℝ) := by linarith
        simp [s_core, hne, abs_of_pos hδ₀_pos]
    have hs_ext_abs : |s_ext| = δ₀ := by
      rcases hz_cap_cases with hzn | hzp
      · simp [s_ext, hzn, abs_of_pos hδ₀_pos]
      · have hne : z_cap ≠ -(3 / 4 : ℝ) := by linarith
        simp [s_ext, hne, abs_of_pos hδ₀_pos]
    have hz_core_lt : |(q_vert s_core) 2| < 3 / 4 := by
      rw [hqv_2 s_core]
      rcases hz_cap_cases with hzn | hzp
      · simp only [s_core, hzn, ↓reduceIte]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · have hne : z_cap ≠ -(3 / 4 : ℝ) := by linarith
        simp only [s_core, hne, ↓reduceIte]
        rw [hzp]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hz_ext_gt : 3 / 4 < |(q_vert s_ext) 2| := by
      rw [hqv_2 s_ext]
      rcases hz_cap_cases with hzn | hzp
      · simp only [s_ext, hzn, ↓reduceIte]
        linarith [neg_le_abs (-(3 / 4 : ℝ) + -δ₀)]
      · have hne : z_cap ≠ -(3 / 4 : ℝ) := by linarith
        simp only [s_ext, hne, ↓reduceIte]
        rw [hzp]
        linarith [le_abs_self ((3 / 4 : ℝ) + δ₀)]
    obtain ⟨t'_core, z_core, ht'_core, hf'_core, hz_core, hpos_core, hEq_core, hopen_core, hmax_core⟩ :=
      hStepPull s_core hs_core_abs
    obtain ⟨t'_ext, z_ext, ht'_ext, hf'_ext, hz_ext, hpos_ext, hEq_ext, hopen_ext, hmax_ext⟩ :=
      hStepPull s_ext hs_ext_abs
    have hCoreVerts :=
      (hPS12 t'_core ht'_core f' hf'_core hCard_f' hCap z_core hz_core hpos_core
        (q_vert s_core) hopen_core hEq_core hmax_core).1 hz_core_lt
    have hExtVerts :=
      (hPS12 t'_ext ht'_ext f' hf'_ext hCard_f' hCap z_ext hz_ext hpos_ext
        (q_vert s_ext) hopen_ext hEq_ext hmax_ext).2 hz_ext_gt
    refine ⟨t'_core, t'_ext, ht'_core, hf'_core, ht'_ext, hf'_ext, ?_, hExtVerts⟩
    intro v' hv'
    obtain ⟨q, hq_1516, hq_E, hq_max, hq_2⟩ := hCoreVerts v' hv'
    exact ⟨q, hq_1516, hq_E, le_of_lt hq_max, hq_2⟩


theorem cut2ad_closed_face_core_and_chamber_spec : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid δ_surg : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2AD1ScaleAndCellSpec W₁₁ t₀ r₃ c₁ K₁ ι_K₁ X₀₁ σ_attach α_mid
        E_box₁ u_box cells_E₁ t_of_cell₁ δ_surg →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      Cut2AD1ClosedFaceAndFullnessSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
        δ_surg K' ι_K' ι_ref :=
by
  intro hArr W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    hSlice₁ hIso₁ hScale hArrSpec
  have hPS : Cut2ADCFPosetAndSeamSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
      δ_surg K' ι_K' ι_ref :=
    cut2adcf_poset_trapping_and_seam_dichotomy hArr
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hSlice₁ hIso₁ hScale hArrSpec
  obtain ⟨hCF5, hCF12, hCF1, hCF3, hCF9, hCF11⟩ :=
    cut2adcf_carrier_surj_and_fullness
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hSlice₁ hIso₁ hArrSpec hPS
  have hCF16 :=
    cut2adcf_two_sided_caps_and_wall_lifting
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hSlice₁ hIso₁ hScale hArrSpec hPS
  obtain ⟨hCF2, hCF10, hCF4, hCF6, hCF7, hCF8, hCF13, hCF14, hCF15, _, _, _⟩ := hPS
  exact ⟨hCF1, hCF2, hCF3, hCF4, hCF5, hCF6, hCF7, hCF8,
    hCF9, hCF10, hCF11, hCF12, hCF13, hCF14, hCF15, hCF16⟩


theorem cut2ad_proper_vertex_link_cycle_or_path_hat_section : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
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
    ∀ (N : ℕ) (tris : List (Finset (Fin N))) (x₀ : Fin N),
      let starSet : Set (Fin N → ℝ) :=
        {w : Fin N → ℝ | ∃ f ∈ tris, x₀ ∈ f ∧ w ∈ zhSimplexCarrier N f}
      let lkEdges := (tris.filter (fun f => decide (x₀ ∈ f))).map (fun f => f \ {x₀})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      x₀ ∈ surf2Verts N tris →
      IsSimpleGraphConn lkVerts lkEdges →
      ((∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        ∃ (L : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ)) (Φ : ℝ × ℝ → (Fin N → ℝ)),
          Continuous Φ ∧
          L (Pi.single x₀ 1) = (0, 0) ∧
          Φ (0, 0) = Pi.single x₀ 1 ∧
          (∀ w ∈ starSet, Φ (L w) = w) ∧
          (∀ p : ℝ × ℝ, |p.1| < 1 / 4 → |p.2| < 1 / 4 → Φ p ∈ starSet ∧ L (Φ p) = p)) ∧
      (((lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        (∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
        ∃ (L : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ)) (Φ : ℝ × ℝ → (Fin N → ℝ)),
          Continuous Φ ∧
          L (Pi.single x₀ 1) = (0, 0) ∧
          Φ (0, 0) = Pi.single x₀ 1 ∧
          (∀ w ∈ starSet, 0 ≤ (L w).1 ∧ 0 ≤ (L w).2 ∧ Φ (L w) = w) ∧
          (∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → |p.1| < 1 / 4 → |p.2| < 1 / 4 →
            Φ p ∈ starSet ∧ L (Φ p) = p) ∧
          (∀ w ∈ starSet,
            (((L w).1 = 0 ∧ 0 ≤ (L w).2) ∨ ((L w).2 = 0 ∧ 0 ≤ (L w).1)) ↔
              ∃ e₁ ∈ surf2BdryEdges N tris, x₀ ∈ e₁ ∧ w ∈ zhSimplexCarrier N e₁)) :=
by
  intro hTwoRegCyc N tris x₀ starSet lkEdges lkVerts hNodup hCard3 hx₀ hConn

  
  
  
  obtain ⟨_, f₀, hf₀_tris, hx₀_f₀⟩ := Finset.mem_filter.mp hx₀
  let s₀ : Finset (Fin N) := f₀ \ {x₀}
  have hs₀_lk : s₀ ∈ lkEdges :=
    List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_tris, decide_eq_true hx₀_f₀⟩, rfl⟩
  have hlkNodup : lkEdges.Nodup := by
    refine List.Nodup.map_on ?_ (hNodup.filter _)
    intro f₁ hf₁ f₂ hf₂ hEq
    have hx₁ : x₀ ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hx₂ : x₀ ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
    calc f₁ = insert x₀ (f₁.erase x₀) := (Finset.insert_erase hx₁).symm
      _ = insert x₀ (f₂.erase x₀) := by rw [hEq]
      _ = f₂ := Finset.insert_erase hx₂
  have hlkProps : ∀ s ∈ lkEdges, s.card = 2 ∧ x₀ ∉ s ∧ insert x₀ s ∈ tris := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨f, hf_L, rfl⟩
    obtain ⟨hf_tris, hx_dec⟩ := List.mem_filter.mp hf_L
    have hx_f : x₀ ∈ f := of_decide_eq_true hx_dec
    rw [Finset.sdiff_singleton_eq_erase]
    refine ⟨?_, Finset.notMem_erase x₀ f, ?_⟩
    · rw [Finset.card_erase_of_mem hx_f, hCard3 f hf_tris]
    · rw [Finset.insert_erase hx_f]; exact hf_tris
  have hStarTriIff : ∀ f : Finset (Fin N),
      (f ∈ tris ∧ x₀ ∈ f) ↔ (f \ {x₀} ∈ lkEdges ∧ f = insert x₀ (f \ {x₀})) := by
    intro f
    constructor
    · rintro ⟨hf_tris, hx_f⟩
      refine ⟨List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_tris, decide_eq_true hx_f⟩, rfl⟩, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hx_f]
    · rintro ⟨hs_lk, hf_eq⟩
      rw [hf_eq]
      exact ⟨(hlkProps _ hs_lk).2.2, Finset.mem_insert_self x₀ _⟩
  have hx₀_not_lkVerts : x₀ ∉ lkVerts := by
    intro hx_lk
    obtain ⟨_, s, hs, hx_s⟩ := Finset.mem_filter.mp hx_lk
    exact (hlkProps s hs).2.1 hx_s
  let deg : Fin N → ℕ := fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length
  have hToFinset_deg : ∀ u : Fin N,
      (lkEdges.toFinset.filter (fun s => u ∈ s)).card = deg u := by
    intro u
    have hEq : lkEdges.toFinset.filter (fun s => u ∈ s) =
        (lkEdges.filter (fun s => decide (u ∈ s))).toFinset := by
      ext s
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rw [hEq, List.toFinset_card_of_nodup (hlkNodup.filter _)]
  have hTwoElemSum : ∀ {ι M_t : Type} [DecidableEq ι] [Fintype ι] [AddCommMonoid M_t]
      {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (g : ι → M_t),
      (∀ i : ι, i ≠ i₀ → i ≠ i₁ → g i = 0) →
      (∑ i : ι, g i) = g i₀ + g i₁ := by
    intro ι M_t _ _ _ i₀ i₁ hne g hzero
    have h1 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)).symm
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    have h2 := (Finset.add_sum_erase (Finset.univ.erase i₀) g hi₁_mem).symm
    have hrest : (∑ i ∈ (Finset.univ.erase i₀).erase i₁, g i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hi1, hi_er0⟩ := Finset.mem_erase.mp hi
      exact hzero i (Finset.mem_erase.mp hi_er0).1 hi1
    rw [h1, h2, hrest, add_zero]

  
  
  
  let e_std : Fin N → (Fin N → ℝ) := fun u => Pi.single u 1
  have he_same : ∀ u : Fin N, e_std u u = 1 := fun u => by simp [e_std]
  have he_ne : ∀ {u v : Fin N}, v ≠ u → e_std u v = 0 :=
    fun hne => by simp [e_std, Pi.single_eq_of_ne hne]
  have he_nn : ∀ u v : Fin N, 0 ≤ e_std u v := by
    intro u v
    by_cases huv : v = u
    · subst huv; simp [e_std]
    · simp [e_std, Pi.single_eq_of_ne huv]
  have he_sum : ∀ u : Fin N, (∑ v : Fin N, e_std u v) = 1 := by
    intro u
    rw [Finset.sum_eq_single u]
    · exact he_same u
    · intro v _ hvu; exact he_ne hvu
    · intro hu; exact absurd (Finset.mem_univ u) hu

  let phiVec : (xs : List (Fin N)) → (Fin xs.length → ℝ) → (Fin N → ℝ) :=
    fun xs α =>
      (1 - ∑ i : Fin xs.length, α i) • e_std x₀ +
        ∑ i : Fin xs.length, α i • e_std (xs[i.val]'i.isLt)

  have hPhiEval : ∀ {xs : List (Fin N)} (hnd : xs.Nodup) (hx₀_not : x₀ ∉ xs)
      (α : Fin xs.length → ℝ),
      phiVec xs α x₀ = 1 - (∑ i : Fin xs.length, α i) ∧
      (∀ k : Fin xs.length, phiVec xs α (xs[k.val]'k.isLt) = α k) ∧
      (∀ v : Fin N, v ≠ x₀ → v ∉ xs → phiVec xs α v = 0) := by
    intro xs hnd hx₀_not α
    have hne_x₀ : ∀ i : Fin xs.length, xs[i.val]'i.isLt ≠ x₀ :=
      fun i h => hx₀_not (h ▸ List.getElem_mem i.isLt)
    refine ⟨?_, ?_, ?_⟩
    · simp only [phiVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        he_same, mul_one]
      have h0 : (∑ i : Fin xs.length, α i * e_std (xs[i.val]'i.isLt) x₀) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [he_ne (hne_x₀ i).symm, mul_zero]
      rw [h0, add_zero]
    · intro k
      simp only [phiVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        he_ne (hne_x₀ k), mul_zero, zero_add]
      rw [Finset.sum_eq_single k]
      · rw [he_same, mul_one]
      · intro i _ hik
        have hne_ik : xs[k.val]'k.isLt ≠ xs[i.val]'i.isLt := by
          intro hEq
          exact hik (Fin.ext ((hnd.getElem_inj_iff).mp hEq.symm))
        rw [he_ne hne_ik, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro v hv0 hv_not
      simp only [phiVec, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        he_ne hv0, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne_vi : v ≠ xs[i.val]'i.isLt := fun h => hv_not (h ▸ List.getElem_mem i.isLt)
      rw [he_ne hne_vi, mul_zero]

  have hSimpTriDecomp : ∀ {xs : List (Fin N)} (hnd : xs.Nodup) (hx₀_not : x₀ ∉ xs)
      (V : Fin xs.length → ℝ × ℝ) {i₀ i₁ : Fin xs.length} (hne : i₀ ≠ i₁)
      {w : Fin N → ℝ}
      (hw : w ∈ zhSimplexCarrier N {x₀, xs[i₀.val]'i₀.isLt, xs[i₁.val]'i₁.isLt}),
      0 ≤ w (xs[i₀.val]'i₀.isLt) ∧
      0 ≤ w (xs[i₁.val]'i₁.isLt) ∧
      (∀ i : Fin xs.length, i ≠ i₀ → i ≠ i₁ → w (xs[i.val]'i.isLt) = 0) ∧
      (∑ i : Fin xs.length, w (xs[i.val]'i.isLt) • V i) =
        w (xs[i₀.val]'i₀.isLt) • V i₀ + w (xs[i₁.val]'i₁.isLt) • V i₁ ∧
      (∀ α : Fin xs.length → ℝ,
        (∀ i : Fin xs.length, α i = w (xs[i.val]'i.isLt)) → phiVec xs α = w) := by
    intro xs hnd hx₀_not V i₀ i₁ hne w hw
    have hne_x₀ : ∀ i : Fin xs.length, xs[i.val]'i.isLt ≠ x₀ :=
      fun i h => hx₀_not (h ▸ List.getElem_mem i.isLt)
    have hne_val : xs[i₀.val]'i₀.isLt ≠ xs[i₁.val]'i₁.isLt :=
      fun h => hne (Fin.ext ((hnd.getElem_inj_iff).mp h))
    have hOther0 : ∀ i : Fin xs.length, i ≠ i₀ → i ≠ i₁ → w (xs[i.val]'i.isLt) = 0 := by
      intro i hi0 hi1
      refine hw.2.2 _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_x₀ i,
        fun h => hi0 (Fin.ext ((hnd.getElem_inj_iff).mp h)),
        fun h => hi1 (Fin.ext ((hnd.getElem_inj_iff).mp h))⟩
    have hSumV : (∑ i : Fin xs.length, w (xs[i.val]'i.isLt) • V i) =
        w (xs[i₀.val]'i₀.isLt) • V i₀ + w (xs[i₁.val]'i₁.isLt) • V i₁ := by
      refine hTwoElemSum hne _ fun i hi0 hi1 => ?_
      rw [hOther0 i hi0 hi1, zero_smul]
    have hSumW : (∑ i : Fin xs.length, w (xs[i.val]'i.isLt)) =
        w (xs[i₀.val]'i₀.isLt) + w (xs[i₁.val]'i₁.isLt) :=
      hTwoElemSum hne _ hOther0
    have hTriSum : w x₀ + (w (xs[i₀.val]'i₀.isLt) + w (xs[i₁.val]'i₁.isLt)) = 1 := by
      have hSub := Finset.sum_subset
        (Finset.subset_univ ({x₀, xs[i₀.val]'i₀.isLt, xs[i₁.val]'i₁.isLt} : Finset (Fin N)))
        (fun v _ hv => hw.2.2 v hv)
      have hx₀_not_pair : x₀ ∉ ({xs[i₀.val]'i₀.isLt, xs[i₁.val]'i₁.isLt} : Finset (Fin N)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne_x₀ i₀).symm, (hne_x₀ i₁).symm⟩
      rw [Finset.sum_insert hx₀_not_pair, Finset.sum_pair hne_val, hw.2.1] at hSub
      exact hSub
    refine ⟨hw.1 _, hw.1 _, hOther0, hSumV, fun α hα => ?_⟩
    obtain ⟨hP0, hPk, hPout⟩ := hPhiEval hnd hx₀_not α
    have hSumα : (∑ i : Fin xs.length, α i) =
        w (xs[i₀.val]'i₀.isLt) + w (xs[i₁.val]'i₁.isLt) := by
      rw [Finset.sum_congr rfl fun i _ => hα i, hSumW]
    ext v
    by_cases hv0 : v = x₀
    · subst hv0; rw [hP0, hSumα]; linarith
    · by_cases hv_xs : v ∈ xs
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_xs
        rw [hPk ⟨k, hk⟩, hα ⟨k, hk⟩]
      · rw [hPout v hv0 hv_xs]
        symm
        refine hw.2.2 v ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hv0,
          fun h => hv_xs (h ▸ List.getElem_mem i₀.isLt),
          fun h => hv_xs (h ▸ List.getElem_mem i₁.isLt)⟩

  have hMkTri : ∀ {xs : List (Fin N)} (hnd : xs.Nodup) (hx₀_not : x₀ ∉ xs)
      (V : Fin xs.length → ℝ × ℝ) {i₀ i₁ : Fin xs.length} (hne : i₀ ≠ i₁)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1),
      let w : Fin N → ℝ :=
        (1 - a - b) • e_std x₀ +
          a • e_std (xs[i₀.val]'i₀.isLt) +
          b • e_std (xs[i₁.val]'i₁.isLt)
      w ∈ zhSimplexCarrier N {x₀, xs[i₀.val]'i₀.isLt, xs[i₁.val]'i₁.isLt} ∧
      (∑ i : Fin xs.length, w (xs[i.val]'i.isLt) • V i) = a • V i₀ + b • V i₁ := by
    intro xs hnd hx₀_not V i₀ i₁ hne a b ha hb hab w
    have hne_x₀ : ∀ i : Fin xs.length, xs[i.val]'i.isLt ≠ x₀ :=
      fun i h => hx₀_not (h ▸ List.getElem_mem i.isLt)
    have hne_val : xs[i₀.val]'i₀.isLt ≠ xs[i₁.val]'i₁.isLt :=
      fun h => hne (Fin.ext ((hnd.getElem_inj_iff).mp h))
    have hw_mem : w ∈ zhSimplexCarrier N {x₀, xs[i₀.val]'i₀.isLt, xs[i₁.val]'i₁.isLt} := by
      refine ⟨?_, ?_, ?_⟩
      · intro v
        dsimp only [w]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg (mul_nonneg (by linarith) (he_nn _ _))
            (mul_nonneg ha (he_nn _ _)))
          (mul_nonneg hb (he_nn _ _))
      · dsimp only [w]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, he_sum, mul_one]
        ring
      · intro v hv_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
        dsimp only [w]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          he_ne hv_not.1, he_ne hv_not.2.1, he_ne hv_not.2.2, mul_zero, add_zero]
    obtain ⟨_, _, _, hSumV, _⟩ := hSimpTriDecomp hnd hx₀_not V hne hw_mem
    have hwi₀ : w (xs[i₀.val]'i₀.isLt) = a := by
      dsimp only [w]
      simp [he_same, he_ne (hne_x₀ i₀), he_ne hne_val]
    have hwi₁ : w (xs[i₁.val]'i₁.isLt) = b := by
      dsimp only [w]
      simp [he_same, he_ne (hne_x₀ i₁), he_ne hne_val.symm]
    rw [hwi₀, hwi₁] at hSumV
    exact ⟨hw_mem, hSumV⟩

  constructor

  
  
  
  · intro hDeg2
    
    let E_c : Finset (Finset (Fin N)) := lkEdges.toFinset
    let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
    have hVc_eq : V_c = lkVerts := by
      ext v; simp [V_c, lkVerts, E_c]
    have hEc_ne : E_c.Nonempty := ⟨s₀, List.mem_toFinset.mpr hs₀_lk⟩
    have hEc_card2 : ∀ e ∈ E_c, e.card = 2 :=
      fun e he => (hlkProps e (List.mem_toFinset.mp he)).1
    have hEc_conn : ∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v := by
      intro u hu v hv
      rw [hVc_eq] at hu hv
      have hw := hConn.2 u hu v hv
      clear hu hv
      induction hw with
      | refl => exact .refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs, ha, hb⟩
        exact Relation.ReflTransGen.tail ih ⟨s, List.mem_toFinset.mpr hs, ha, hb⟩
    have hEc_deg2 : ∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv
      rw [hVc_eq] at hv
      change (lkEdges.toFinset.filter (fun e => v ∈ e)).card = 2
      rw [hToFinset_deg v]
      exact hDeg2 v hv
    obtain ⟨cyc, hm3, hCycNodup, hCycMem, hCycEdge⟩ :=
      hTwoRegCyc N E_c hEc_ne hEc_card2 hEc_conn hEc_deg2
    let m : ℕ := cyc.length
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hx₀_cyc : x₀ ∉ cyc := by
      intro hx_in
      have hx_Vc : x₀ ∈ V_c := (hCycMem x₀).mp hx_in
      rw [hVc_eq] at hx_Vc
      exact hx₀_not_lkVerts hx_Vc

    
    have hIntTriIff : ∀ f : Finset (Fin N),
        (f ∈ tris ∧ x₀ ∈ f) ↔
          ∃ k : Fin m,
            f = {x₀, cyc[k.val]'k.isLt,
              cyc[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)} := by
      intro f
      constructor
      · intro hf_star
        obtain ⟨hs_lk, hf_eq⟩ := (hStarTriIff f).mp hf_star
        let s := f \ {x₀}
        have hs_Ec : s ∈ E_c := List.mem_toFinset.mpr hs_lk
        have hs_pos : 0 < s.card := by rw [(hlkProps s hs_lk).1]; omega
        obtain ⟨u, hu_s⟩ := Finset.card_pos.mp hs_pos
        have hu_Vc : u ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_Ec, hu_s⟩
        have hu_cyc : u ∈ cyc := (hCycMem u).mpr hu_Vc
        obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hu_cyc
        have hi_m : i < m := hi
        let k₁ : Fin m := ⟨i, hi_m⟩
        let k₂ : Fin m := ⟨(i + m - 1) % m, Nat.mod_lt _ hm_pos⟩
        have hk₂_next : (k₂.val + 1) % m = i := by
          dsimp only [k₂]
          rw [Nat.mod_add_mod]
          have hsum : i + m - 1 + 1 = i + m := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi_m]
        let e₁ : Finset (Fin N) :=
          {cyc[k₁.val]'k₁.isLt, cyc[(k₁.val + 1) % m]'(Nat.mod_lt _ hm_pos)}
        let e₂ : Finset (Fin N) :=
          {cyc[k₂.val]'k₂.isLt, cyc[(k₂.val + 1) % m]'(Nat.mod_lt _ hm_pos)}
        have he₁_fil : e₁ ∈ E_c.filter (fun e => u ∈ e) := by
          refine Finset.mem_filter.mpr ⟨hCycEdge k₁, ?_⟩
          dsimp only [e₁, k₁]
          rw [hui]; exact Finset.mem_insert_self u _
        have he₂_fil : e₂ ∈ E_c.filter (fun e => u ∈ e) := by
          refine Finset.mem_filter.mpr ⟨hCycEdge k₂, ?_⟩
          have hget : cyc[(k₂.val + 1) % m]'(Nat.mod_lt _ hm_pos) = u := by
            simp only [hk₂_next, hui]
          dsimp only [e₂]
          rw [hget]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
        have hidx_ne1 : (i + 1) % m ≠ i := by
          by_cases hlast : i + 1 = m
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hidx_ne2 : (i + 1) % m ≠ (i + m - 1) % m := by
          by_cases hi0 : i = 0
          · subst hi0
            have hm1 : 0 + m - 1 = m - 1 := by omega
            rw [Nat.zero_add, hm1, Nat.mod_eq_of_lt (by omega : 1 < m),
              Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            omega
          · have hiprev : i + m - 1 = (i - 1) + m := by omega
            rw [hiprev, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < m)]
            by_cases hlast : i + 1 = m
            · rw [hlast, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega : i + 1 < m)]; omega
        have he12_ne : e₁ ≠ e₂ := by
          intro hEq
          have hmem : cyc[(i + 1) % m]'(Nat.mod_lt _ hm_pos) ∈ e₂ := by
            rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          dsimp only [e₂] at hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact hidx_ne2 ((hCycNodup.getElem_inj_iff).mp h1)
          · have h2' : cyc[(i + 1) % m]'(Nat.mod_lt _ hm_pos) =
                cyc[(k₂.val + 1) % m]'(Nat.mod_lt _ hm_pos) := Finset.mem_singleton.mp h2
            have hidx := (hCycNodup.getElem_inj_iff).mp h2'
            rw [hk₂_next] at hidx
            exact hidx_ne1 hidx
        have hSub : ({e₁, e₂} : Finset (Finset (Fin N))) ⊆ E_c.filter (fun e => u ∈ e) := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact he₁_fil
          · rw [Finset.mem_singleton.mp he']; exact he₂_fil
        have hSetEq : ({e₁, e₂} : Finset (Finset (Fin N))) = E_c.filter (fun e => u ∈ e) := by
          refine Finset.eq_of_subset_of_card_le hSub ?_
          rw [Finset.card_pair he12_ne, hEc_deg2 u hu_Vc]
        have hs_fil : s ∈ E_c.filter (fun e => u ∈ e) :=
          Finset.mem_filter.mpr ⟨hs_Ec, hu_s⟩
        rw [← hSetEq] at hs_fil
        rcases Finset.mem_insert.mp hs_fil with hs1 | hs2
        · refine ⟨k₁, ?_⟩
          rw [hf_eq]; change insert x₀ s = _; rw [hs1]
        · refine ⟨k₂, ?_⟩
          rw [hf_eq]; change insert x₀ s = _; rw [Finset.mem_singleton.mp hs2]
      · rintro ⟨k, rfl⟩
        have hs_Ec := hCycEdge k
        have hs_lk : ({cyc[k.val]'k.isLt, cyc[(k.val + 1) % m]'(Nat.mod_lt _ hm_pos)} :
            Finset (Fin N)) ∈ lkEdges := List.mem_toFinset.mp hs_Ec
        exact ⟨(hlkProps _ hs_lk).2.2, Finset.mem_insert_self x₀ _⟩

    
    let M : ℕ := m - 2
    have hM_pos : 1 ≤ M := by dsimp [M]; omega
    let MR : ℝ := (M : ℝ)
    have hMR_pos : 0 < MR := Nat.cast_pos.mpr (by omega)
    have hMR_ne : MR ≠ 0 := ne_of_gt hMR_pos
    let Q_vert : Fin m → ℝ × ℝ := fun k =>
      if k.val = 0 then (0, -1)
      else (1 - 2 * ((k.val - 1 : ℕ) : ℝ) / MR, 1)
    let L : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun w => ∑ k : Fin m, w (cyc[k.val]'k.isLt) • Q_vert k
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    let y_top : ℝ × ℝ → ℝ := fun p => max p.2 |p.1|
    let c_bot : ℝ × ℝ → ℝ := fun p => y_top p - p.2
    let S_val : ℝ × ℝ → ℝ := fun p => (MR / 2) * (y_top p - p.1)
    let w_cyc : Fin m → ℝ × ℝ → ℝ := fun k p =>
      if k.val = 0 then c_bot p
      else max 0 (y_top p - |S_val p - ((k.val - 1 : ℕ) : ℝ) * y_top p|)
    let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p => phiVec cyc (fun k => w_cyc k p)

    have hCont_ytop : Continuous y_top := continuous_snd.max continuous_fst.abs
    have hCont_cbot : Continuous c_bot := hCont_ytop.sub continuous_snd
    have hCont_Sval : Continuous S_val :=
      continuous_const.mul (hCont_ytop.sub continuous_fst)
    have hCont_wcyc : ∀ k : Fin m, Continuous (w_cyc k) := by
      intro k
      by_cases hk0 : k.val = 0
      · have hEq : w_cyc k = c_bot := by ext p; simp [w_cyc, hk0]
        rw [hEq]; exact hCont_cbot
      · have hEq : w_cyc k = fun p =>
            max 0 (y_top p - |S_val p - ((k.val - 1 : ℕ) : ℝ) * y_top p|) := by
          ext p; simp [w_cyc, hk0]
        rw [hEq]
        exact continuous_const.max
          (hCont_ytop.sub ((hCont_Sval.sub (continuous_const.mul hCont_ytop)).abs))
    have hCont_Φ : Continuous Φ := by
      dsimp only [Φ, phiVec]
      exact ((continuous_const.sub
          (continuous_finsetSum Finset.univ fun k _ => hCont_wcyc k)).smul continuous_const).add
        (continuous_finsetSum Finset.univ fun k _ => (hCont_wcyc k).smul continuous_const)

    have hL_x₀ : L (Pi.single x₀ 1) = (0, 0) := by
      change (∑ k : Fin m, (e_std x₀ (cyc[k.val]'k.isLt)) • Q_vert k) = (0, 0)
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : cyc[k.val]'k.isLt ≠ x₀ := fun h => hx₀_cyc (h ▸ List.getElem_mem k.isLt)
      rw [he_ne hne, zero_smul]

    have hΦ_zero : Φ (0, 0) = Pi.single x₀ 1 := by
      have hw0 : ∀ k : Fin m, w_cyc k (0, 0) = 0 := by
        intro k
        by_cases hk0 : k.val = 0 <;> simp [w_cyc, hk0, c_bot, y_top, S_val]
      dsimp only [Φ, phiVec, e_std]
      simp [hw0]

    
    have hLeft_int : ∀ w ∈ starSet, Φ (L w) = w := by
      rintro w ⟨f, hf_tris, hx₀_f, hw_f⟩
      obtain ⟨k₀, rfl⟩ := (hIntTriIff f).mp ⟨hf_tris, hx₀_f⟩
      let k₁ : Fin m := ⟨(k₀.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      have hk_ne : k₀ ≠ k₁ := by
        intro hEq
        have hval : k₀.val = (k₀.val + 1) % m := congrArg Fin.val hEq
        by_cases hlast : k₀.val + 1 = m
        · rw [hlast, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      obtain ⟨ha_nn, hb_nn, hOther0, hLw_eq, hPhi_eq⟩ :=
        hSimpTriDecomp hCycNodup hx₀_cyc Q_vert hk_ne hw_f
      let a : ℝ := w (cyc[k₀.val]'k₀.isLt)
      let b : ℝ := w (cyc[k₁.val]'k₁.isLt)
      change phiVec cyc (fun i => w_cyc i (L w)) = w
      refine hPhi_eq (fun i => w_cyc i (L w)) fun i => ?_
      have hLw : L w = a • Q_vert k₀ + b • Q_vert k₁ := hLw_eq
      by_cases hk0 : k₀.val = 0
      · 
        have hk1 : k₁.val = 1 := by
          dsimp [k₁]; rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
        have hQ0 : Q_vert k₀ = (0, -1) := by simp [Q_vert, hk0]
        have hQ1 : Q_vert k₁ = (1, 1) := by simp [Q_vert, hk1]
        have hLw_coords : L w = (b, b - a) := by
          rw [hLw, hQ0, hQ1]; ext <;> simp; ring
        have hy : y_top (L w) = b := by
          rw [hLw_coords]; dsimp [y_top]
          rw [abs_of_nonneg hb_nn, max_eq_right (by linarith)]
        have hc : c_bot (L w) = a := by
          dsimp [c_bot]; rw [hy, hLw_coords]; simp
        have hS : S_val (L w) = 0 := by
          dsimp [S_val]; rw [hy, hLw_coords]; simp
        by_cases hi0 : i.val = 0
        · have hik₀ : i = k₀ := Fin.ext (hi0.trans hk0.symm)
          rw [hik₀]; simp [w_cyc, hk0, hc, a]
        · by_cases hi1 : i.val = 1
          · have hik₁ : i = k₁ := Fin.ext (hi1.trans hk1.symm)
            rw [hik₁]
            have hk1_ne0 : k₁.val ≠ 0 := by omega
            dsimp only [w_cyc]
            simp only [hk1_ne0, ↓reduceIte, hy, hS]
            have hsub0 : k₁.val - 1 = 0 := by omega
            rw [hsub0]
            have h0 : |(0 : ℝ) - ((0 : ℕ) : ℝ) * b| = 0 := by simp
            rw [h0, sub_zero]
            exact max_eq_right hb_nn
          · have hi_ge2 : 2 ≤ i.val := by omega
            have hik₀ : i ≠ k₀ := fun h => hi0 (by rw [h, hk0])
            have hik₁ : i ≠ k₁ := fun h => hi1 (by rw [h, hk1])
            rw [hOther0 i hik₀ hik₁]
            simp only [w_cyc, hi0, ↓reduceIte, hy, hS, zero_sub, abs_neg]
            have hj_ge1 : (1 : ℝ) ≤ ((i.val - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val - 1 by omega)
            have hprod_nn : 0 ≤ ((i.val - 1 : ℕ) : ℝ) * b :=
              mul_nonneg (by linarith) hb_nn
            rw [abs_of_nonneg hprod_nn, max_eq_left]
            nlinarith
      · by_cases hkm1 : k₀.val = m - 1
        · 
          have hk1 : k₁.val = 0 := by
            dsimp [k₁]
            have hsum : k₀.val + 1 = m := by omega
            rw [hsum, Nat.mod_self]
          have hsubM : k₀.val - 1 = M := by dsimp [M]; omega
          have hQ0 : Q_vert k₀ = (-1, 1) := by
            dsimp only [Q_vert]
            simp only [hk0, ↓reduceIte, hsubM]
            ext
            · dsimp [MR] at hMR_ne ⊢; field_simp [hMR_ne]; ring
            · rfl
          have hQ1 : Q_vert k₁ = (0, -1) := by simp [Q_vert, hk1]
          have hLw_coords : L w = (-a, a - b) := by
            rw [hLw, hQ0, hQ1]; ext <;> simp; ring
          have hy : y_top (L w) = a := by
            rw [hLw_coords]; dsimp [y_top]
            rw [abs_neg, abs_of_nonneg ha_nn, max_eq_right (by linarith)]
          have hc : c_bot (L w) = b := by
            dsimp [c_bot]; rw [hy, hLw_coords]; simp
          have hS : S_val (L w) = MR * a := by
            dsimp [S_val]; rw [hy, hLw_coords]; simp; ring
          by_cases hi0 : i.val = 0
          · have hik₁ : i = k₁ := Fin.ext (hi0.trans hk1.symm)
            rw [hik₁]; simp [w_cyc, hk1, hc, b]
          · by_cases him1 : i.val = m - 1
            · have hik₀ : i = k₀ := Fin.ext (him1.trans hkm1.symm)
              rw [hik₀]
              simp only [w_cyc, hk0, ↓reduceIte, hy, hS, hsubM]
              have h0 : |MR * a - (M : ℝ) * a| = 0 := by dsimp [MR]; rw [sub_self, abs_zero]
              rw [h0, sub_zero]
              exact max_eq_right ha_nn
            · have hik₀ : i ≠ k₀ := fun h => him1 (by rw [h, hkm1])
              have hik₁ : i ≠ k₁ := fun h => hi0 (by rw [h, hk1])
              rw [hOther0 i hik₀ hik₁]
              simp only [w_cyc, hi0, ↓reduceIte, hy, hS]
              have hj_lt_M : i.val - 1 < M := by have := i.isLt; dsimp [M]; omega
              have hj_le : ((i.val - 1 : ℕ) : ℝ) + 1 ≤ MR := by
                dsimp [MR]; exact_mod_cast (show (i.val - 1) + 1 ≤ M by omega)
              have hdiff_nn : 0 ≤ MR * a - ((i.val - 1 : ℕ) : ℝ) * a := by nlinarith
              rw [abs_of_nonneg hdiff_nn, max_eq_left]
              nlinarith
        · 
          have hk₀_pos : 0 < k₀.val := Nat.pos_of_ne_zero hk0
          have hk₀_lt : k₀.val < m - 1 := by have := k₀.isLt; omega
          have hk1 : k₁.val = k₀.val + 1 := by
            dsimp [k₁]; exact Nat.mod_eq_of_lt (by omega)
          have hk1_ne0 : k₁.val ≠ 0 := by omega
          let r : ℕ := k₀.val - 1
          have hr_lt_M : r < M := by dsimp [r, M]; omega
          have hr_le : (r : ℝ) + 1 ≤ MR := by
            dsimp [MR]; exact_mod_cast (show r + 1 ≤ M by omega)
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hk1_sub : k₁.val - 1 = r + 1 := by dsimp [r]; omega
          have hQ0 : Q_vert k₀ = (1 - 2 * (r : ℝ) / MR, 1) := by
            simp [Q_vert, hk0, r]
          have hQ1 : Q_vert k₁ = (1 - 2 * ((r : ℝ) + 1) / MR, 1) := by
            simp [Q_vert, hk1_ne0, hk1_sub]
          let T : ℝ := (r : ℝ) * (a + b) + b
          have hT_nn : 0 ≤ T := by dsimp [T]; nlinarith
          have hT_ub : T ≤ MR * (a + b) := by dsimp [T]; nlinarith
          have hLw2 : (L w).2 = a + b := by
            rw [hLw, hQ0, hQ1]; simp
          have hLw1 : (L w).1 = (a + b) - 2 * T / MR := by
            rw [hLw, hQ0, hQ1]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            dsimp [T]; field_simp [hMR_ne]; ring
          have hAbsLw1 : |(L w).1| ≤ a + b := by
            rw [hLw1, abs_le]
            have hdiv_nn : 0 ≤ 2 * T / MR := div_nonneg (by linarith) (le_of_lt hMR_pos)
            have hdiv_ub : 2 * T / MR ≤ 2 * (a + b) := by
              rw [div_le_iff₀ hMR_pos]; linarith
            exact ⟨by linarith, by linarith⟩
          have hy : y_top (L w) = a + b := by
            dsimp [y_top]; rw [hLw2, max_eq_left hAbsLw1]
          have hc : c_bot (L w) = 0 := by
            dsimp [c_bot]; rw [hy, hLw2, sub_self]
          have hS : S_val (L w) = T := by
            dsimp [S_val]; rw [hy, hLw1]
            field_simp [hMR_ne]; ring
          by_cases hi0 : i.val = 0
          · have hik₀ : i ≠ k₀ := fun h => hk0 (by rw [← h, hi0])
            have hik₁ : i ≠ k₁ := fun h => hk1_ne0 (by rw [← h, hi0])
            rw [hOther0 i hik₀ hik₁]
            simp [w_cyc, hi0, hc]
          · let j : ℕ := i.val - 1
            have hij_eq : i.val = j + 1 := by dsimp [j]; omega
            simp only [w_cyc, hi0, ↓reduceIte, hy, hS]
            change max 0 ((a + b) - |T - (j : ℝ) * (a + b)|) = w (cyc[i.val]'i.isLt)
            have hDiff : T - (j : ℝ) * (a + b) = ((r : ℝ) - (j : ℝ)) * (a + b) + b := by
              dsimp [T]; ring
            rw [hDiff]
            by_cases hjr : j = r
            · have hik₀ : i = k₀ := Fin.ext (by omega)
              subst hik₀
              rw [hjr, sub_self, zero_mul, zero_add, abs_of_nonneg hb_nn]
              have hsub : (a + b) - b = a := by ring
              rw [hsub, max_eq_right ha_nn]
            · by_cases hjr1 : j = r + 1
              · have hik₁ : i = k₁ := Fin.ext (by omega)
                subst hik₁
                have hcast : (r : ℝ) - (j : ℝ) = -1 := by
                  rw [hjr1, Nat.cast_add, Nat.cast_one]; ring
                rw [hcast]
                have hval : (-1 : ℝ) * (a + b) + b = -a := by ring
                rw [hval, abs_neg, abs_of_nonneg ha_nn]
                have hsub : (a + b) - a = b := by ring
                rw [hsub, max_eq_right hb_nn]
              · have hik₀ : i ≠ k₀ := fun h => hjr (by have := congrArg Fin.val h; omega)
                have hik₁ : i ≠ k₁ := fun h => hjr1 (by have := congrArg Fin.val h; omega)
                rw [hOther0 i hik₀ hik₁]
                by_cases hj_lt : j < r
                · have hge1 : (1 : ℝ) ≤ (r : ℝ) - (j : ℝ) := by
                    have hle : j + 1 ≤ r := by omega
                    have hle' : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hle
                    linarith
                  have hge_ab : a + b ≤ ((r : ℝ) - (j : ℝ)) * (a + b) + b := by nlinarith
                  have hpos_val : 0 ≤ ((r : ℝ) - (j : ℝ)) * (a + b) + b := by linarith
                  rw [abs_of_nonneg hpos_val, max_eq_left (by linarith)]
                · have hgt : r + 2 ≤ j := by omega
                  have hle_m2 : (r : ℝ) - (j : ℝ) ≤ -2 := by
                    have hgt' : (r : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hgt
                    linarith
                  have hle_neg : ((r : ℝ) - (j : ℝ)) * (a + b) + b ≤ -(a + b) := by nlinarith
                  have hneg_val : ((r : ℝ) - (j : ℝ)) * (a + b) + b ≤ 0 := by linarith
                  rw [abs_of_nonpos hneg_val, max_eq_left (by linarith)]

    
    have hRight_int : ∀ p : ℝ × ℝ, |p.1| < 1 / 4 → |p.2| < 1 / 4 →
        Φ p ∈ starSet ∧ L (Φ p) = p := by
      intro p hp1 hp2
      rcases abs_lt.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_lt.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      have hExW : ∃ w_p ∈ starSet, L w_p = p := by
        have hBuild : ∀ (k₀ : Fin m) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
            a • Q_vert k₀ + b • Q_vert ⟨(k₀.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = p →
            ∃ w_p ∈ starSet, L w_p = p := by
          intro k₀ a b ha hb hab hLp
          let k₁ : Fin m := ⟨(k₀.val + 1) % m, Nat.mod_lt _ hm_pos⟩
          have hk_ne : k₀ ≠ k₁ := by
            intro hEq
            have hval : k₀.val = (k₀.val + 1) % m := congrArg Fin.val hEq
            by_cases hlast : k₀.val + 1 = m
            · rw [hlast, Nat.mod_self] at hval; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
          obtain ⟨hw_mem, hSumV⟩ := hMkTri hCycNodup hx₀_cyc Q_vert hk_ne ha hb hab
          let f_k : Finset (Fin N) := {x₀, cyc[k₀.val]'k₀.isLt, cyc[k₁.val]'k₁.isLt}
          have hf_star : f_k ∈ tris ∧ x₀ ∈ f_k := (hIntTriIff f_k).mpr ⟨k₀, rfl⟩
          exact ⟨_, ⟨f_k, hf_star.1, hf_star.2, hw_mem⟩, hSumV.trans hLp⟩
        by_cases hReg : p.2 ≤ |p.1|
        · by_cases hp1_nn : 0 ≤ p.1
          · 
            have hp2_le : p.2 ≤ p.1 := by rwa [abs_of_nonneg hp1_nn] at hReg
            let k₀ : Fin m := ⟨0, hm_pos⟩
            have hk1_eq : (⟨(k₀.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
                ⟨1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m))
            refine hBuild k₀ (a := p.1 - p.2) (b := p.1) (by linarith) hp1_nn (by linarith) ?_
            rw [hk1_eq]
            have hQ0 : Q_vert k₀ = (0, -1) := by simp [Q_vert, k₀]
            have hQ1 : Q_vert ⟨1, by omega⟩ = (1, 1) := by simp [Q_vert]
            rw [hQ0, hQ1]; ext <;> simp
          · 
            have hp1_neg : p.1 < 0 := not_le.mp hp1_nn
            have hp2_le : p.2 ≤ -p.1 := by rwa [abs_of_neg hp1_neg] at hReg
            let k₀ : Fin m := ⟨m - 1, by omega⟩
            have hk1_eq : (⟨(k₀.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
                ⟨0, hm_pos⟩ := by
              ext; dsimp [k₀]
              have hsum : m - 1 + 1 = m := by omega
              rw [hsum, Nat.mod_self]
            refine hBuild k₀ (a := -p.1) (b := -p.1 - p.2) (by linarith) (by linarith)
              (by linarith) ?_
            rw [hk1_eq]
            have hsubM : m - 1 - 1 = M := by dsimp [M]; omega
            have hm1_ne0 : m - 1 ≠ 0 := by omega
            have hQ0 : Q_vert k₀ = (-1, 1) := by
              dsimp only [Q_vert, k₀]
              simp only [hm1_ne0, ↓reduceIte, hsubM]
              ext
              · dsimp [MR] at hMR_ne ⊢; field_simp [hMR_ne]; ring
              · rfl
            have hQ1 : Q_vert ⟨0, hm_pos⟩ = (0, -1) := by simp [Q_vert]
            rw [hQ0, hQ1]; ext <;> simp
        · 
          have hlt_p2 : |p.1| < p.2 := not_le.mp hReg
          rcases abs_lt.mp hlt_p2 with ⟨hp1_gt, hp1_lt⟩
          have hp2_pos : 0 < p.2 := lt_of_le_of_lt (abs_nonneg p.1) hlt_p2
          have hp2_ne : p.2 ≠ 0 := ne_of_gt hp2_pos
          let u : ℝ := MR * (p.2 - p.1) / (2 * p.2)
          have hu_nn : 0 ≤ u :=
            div_nonneg (mul_nonneg (le_of_lt hMR_pos) (by linarith)) (by linarith)
          have hu_lt_MR : u < MR := by
            dsimp [u]
            rw [div_lt_iff₀ (by linarith : 0 < 2 * p.2)]
            nlinarith
          let r : ℕ := (Int.floor u).toNat
          have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu_nn
          have hr_int : (r : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nn
          have hr_real : (r : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hr_int
          have hr_le_u : (r : ℝ) ≤ u := by rw [hr_real]; exact Int.floor_le u
          have hu_lt_r1 : u < (r : ℝ) + 1 := by rw [hr_real]; exact Int.lt_floor_add_one u
          have hr_lt_M : r < M := by
            have hlt : (r : ℝ) < (M : ℝ) := lt_of_le_of_lt hr_le_u hu_lt_MR
            exact Nat.cast_lt.mp hlt
          let θ : ℝ := u - (r : ℝ)
          have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
          have h1θ0 : 0 ≤ 1 - θ := by dsimp [θ]; linarith
          let k₀ : Fin m := ⟨r + 1, by dsimp [M] at hr_lt_M; omega⟩
          have hk1_eq : (⟨(k₀.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
              ⟨r + 2, by dsimp [M] at hr_lt_M; omega⟩ := by
            ext; dsimp [k₀]
            exact Nat.mod_eq_of_lt (by dsimp [M] at hr_lt_M; omega)
          refine hBuild k₀ (a := (1 - θ) * p.2) (b := θ * p.2)
            (mul_nonneg h1θ0 (le_of_lt hp2_pos))
            (mul_nonneg hθ0 (le_of_lt hp2_pos))
            (by linarith) ?_
          rw [hk1_eq]
          have hQ0 : Q_vert k₀ = (1 - 2 * (r : ℝ) / MR, 1) := by simp [Q_vert, k₀]
          have hQ1 : Q_vert ⟨r + 2, by dsimp [M] at hr_lt_M; omega⟩ =
              (1 - 2 * ((r : ℝ) + 1) / MR, 1) := by
            have hsub : r + 2 - 1 = r + 1 := by omega
            simp [Q_vert, hsub]
          rw [hQ0, hQ1]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            dsimp only [θ, u]
            field_simp [hMR_ne, hp2_ne]
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            ring
      obtain ⟨w_p, hw_p_star, hLw_p⟩ := hExW
      have hΦ_eq : Φ p = w_p := by rw [← hLw_p]; exact hLeft_int w_p hw_p_star
      rw [hΦ_eq]
      exact ⟨hw_p_star, hLw_p⟩

    exact ⟨L, Φ, hCont_Φ, hL_x₀, hΦ_zero, hLeft_int, hRight_int⟩

  
  
  
  · rintro ⟨hCardD1, hDeg12⟩
    let D₁ : Finset (Fin N) := lkVerts.filter (fun u => deg u = 1)
    have hCardD1' : D₁.card = 2 := hCardD1

    
    have hEdgeMultEq : ∀ u : Fin N, u ≠ x₀ →
        (tris.filter (fun f => decide (({x₀, u} : Finset (Fin N)) ⊆ f))).length = deg u := by
      intro u hux
      dsimp only [deg, lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · intro hsub
        exact ⟨⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), hux⟩,
          hsub (Finset.mem_insert_self x₀ {u})⟩
      · rintro ⟨⟨hu_f, _⟩, hx_f⟩ z hz
        rcases Finset.mem_insert.mp hz with hzx | hz'
        · rw [hzx]; exact hx_f
        · rw [Finset.mem_singleton.mp hz']; exact hu_f

    have hBdryD1Iff : ∀ e₁ : Finset (Fin N),
        (e₁ ∈ surf2BdryEdges N tris ∧ x₀ ∈ e₁) ↔ ∃ u ∈ D₁, e₁ = {x₀, u} := by
      intro e₁
      constructor
      · rintro ⟨he_bdry, hx₀_e⟩
        obtain ⟨he_edges, he_len1⟩ := Finset.mem_filter.mp he_bdry
        obtain ⟨_, he_card2, f, hf_tris, he_sub_f⟩ := Finset.mem_filter.mp he_edges
        have hcard_er : (e₁.erase x₀).card = 1 := by
          rw [Finset.card_erase_of_mem hx₀_e, he_card2]
        obtain ⟨u, hu_er_eq⟩ := Finset.card_eq_one.mp hcard_er
        have hu_mem_er : u ∈ e₁.erase x₀ := by rw [hu_er_eq]; exact Finset.mem_singleton_self u
        obtain ⟨hux, hu_e⟩ := Finset.mem_erase.mp hu_mem_er
        have he₁_eq : e₁ = {x₀, u} := by
          calc e₁ = insert x₀ (e₁.erase x₀) := (Finset.insert_erase hx₀_e).symm
            _ = {x₀, u} := by rw [hu_er_eq]
        have hx₀_f : x₀ ∈ f := he_sub_f hx₀_e
        have hu_f : u ∈ f := he_sub_f hu_e
        have hs_lk : f \ {x₀} ∈ lkEdges :=
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_tris, decide_eq_true hx₀_f⟩, rfl⟩
        have hu_s : u ∈ f \ {x₀} :=
          Finset.mem_sdiff.mpr ⟨hu_f, Finset.notMem_singleton.mpr hux⟩
        have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u, f \ {x₀}, hs_lk, hu_s⟩
        have hu_deg1 : deg u = 1 := by
          rw [← hEdgeMultEq u hux, ← he₁_eq]; exact he_len1
        exact ⟨u, Finset.mem_filter.mpr ⟨hu_lk, hu_deg1⟩, he₁_eq⟩
      · rintro ⟨u, hu_D1, rfl⟩
        obtain ⟨hu_lk, hu_deg1⟩ := Finset.mem_filter.mp hu_D1
        obtain ⟨_, s, hs_lk, hu_s⟩ := Finset.mem_filter.mp hu_lk
        have hux : u ≠ x₀ := fun h => (hlkProps s hs_lk).2.1 (h ▸ hu_s)
        have hcard2 : ({x₀, u} : Finset (Fin N)).card = 2 := Finset.card_pair hux.symm
        let f := insert x₀ s
        have hf_tris : f ∈ tris := (hlkProps s hs_lk).2.2
        have hsub_f : ({x₀, u} : Finset (Fin N)) ⊆ f := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzx | hz'
          · rw [hzx]; exact Finset.mem_insert_self x₀ s
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem hu_s
        have he_edges : ({x₀, u} : Finset (Fin N)) ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, f, hf_tris, hsub_f⟩
        have he_bdry : ({x₀, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris :=
          Finset.mem_filter.mpr ⟨he_edges, (hEdgeMultEq u hux).trans hu_deg1⟩
        exact ⟨he_bdry, Finset.mem_insert_self x₀ {u}⟩

    
    obtain ⟨w_start, w_end, hw_ne, hD1_eq⟩ := Finset.card_eq_two.mp hCardD1'
    have hw_start_D1 : w_start ∈ D₁ := by rw [hD1_eq]; simp
    have hw_end_D1 : w_end ∈ D₁ := by rw [hD1_eq]; simp
    have hw_start_lk : w_start ∈ lkVerts := (Finset.mem_filter.mp hw_start_D1).1
    have hw_end_lk : w_end ∈ lkVerts := (Finset.mem_filter.mp hw_end_D1).1

    let emb : Fin N → Fin (N + 1) := Fin.castSucc
    let apex : Fin (N + 1) := Fin.last N
    let E_lift : Finset (Finset (Fin (N + 1))) :=
      lkEdges.toFinset.image (fun s => s.image emb)
    let e_start : Finset (Fin (N + 1)) := {emb w_start, apex}
    let e_end : Finset (Fin (N + 1)) := {emb w_end, apex}
    let E_cone : Finset (Finset (Fin (N + 1))) := E_lift ∪ {e_start, e_end}
    let V_cone : Finset (Fin (N + 1)) :=
      Finset.univ.filter (fun y => ∃ e ∈ E_cone, y ∈ e)

    have hemb_ne_apex : ∀ u : Fin N, emb u ≠ apex := Fin.castSucc_ne_last
    have hemb_inj : Function.Injective emb := Fin.castSucc_injective N
    have hApex_not_Elift : ∀ e ∈ E_lift, apex ∉ e := by
      intro e he h_in
      rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
      rcases Finset.mem_image.mp h_in with ⟨u, _, hu_eq⟩
      exact hemb_ne_apex u hu_eq
    have hDisj_cone : Disjoint E_lift ({e_start, e_end} : Finset (Finset (Fin (N + 1)))) := by
      rw [Finset.disjoint_left]
      intro e he hpair
      have hapex_in : apex ∈ e := by
        rcases Finset.mem_insert.mp hpair with rfl | he'
        · simp [e_start]
        · rw [Finset.mem_singleton.mp he']; simp [e_end]
      exact hApex_not_Elift e he hapex_in
    have he_se_ne : e_start ≠ e_end := by
      intro hEq
      have hm : emb w_start ∈ e_end := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hw_ne (hemb_inj h1)
      · exact hemb_ne_apex w_start (Finset.mem_singleton.mp h2)

    have hEcone_ne : E_cone.Nonempty :=
      ⟨e_start, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    have hEcone_card2 : ∀ e ∈ E_cone, e.card = 2 := by
      intro e he
      rcases Finset.mem_union.mp he with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨s, hs, rfl⟩
        rw [Finset.card_image_of_injective s hemb_inj]
        exact (hlkProps s (List.mem_toFinset.mp hs)).1
      · rcases Finset.mem_insert.mp hR with rfl | hR'
        · exact Finset.card_pair (hemb_ne_apex w_start)
        · rw [Finset.mem_singleton.mp hR']
          exact Finset.card_pair (hemb_ne_apex w_end)

    have hVcone_iff : ∀ y : Fin (N + 1),
        y ∈ V_cone ↔ y = apex ∨ ∃ u ∈ lkVerts, y = emb u := by
      intro y
      simp only [V_cone, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, he, hy_e⟩
        rcases Finset.mem_union.mp he with hL | hR
        · rcases Finset.mem_image.mp hL with ⟨s, hs_fin, rfl⟩
          rcases Finset.mem_image.mp hy_e with ⟨u, hu_s, rfl⟩
          exact Or.inr ⟨u, Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, s, List.mem_toFinset.mp hs_fin, hu_s⟩, rfl⟩
        · rcases Finset.mem_insert.mp hR with rfl | hR'
          · rcases Finset.mem_insert.mp hy_e with rfl | hy'
            · exact Or.inr ⟨w_start, hw_start_lk, rfl⟩
            · exact Or.inl (Finset.mem_singleton.mp hy')
          · rw [Finset.mem_singleton.mp hR'] at hy_e
            rcases Finset.mem_insert.mp hy_e with rfl | hy'
            · exact Or.inr ⟨w_end, hw_end_lk, rfl⟩
            · exact Or.inl (Finset.mem_singleton.mp hy')
      · rintro (rfl | ⟨u, hu_lk, rfl⟩)
        · exact ⟨e_start, Finset.mem_union_right _ (Finset.mem_insert_self _ _), by simp [e_start]⟩
        · obtain ⟨_, s, hs_lk, hu_s⟩ := Finset.mem_filter.mp hu_lk
          refine ⟨s.image emb, Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs_lk)),
            Finset.mem_image_of_mem emb hu_s⟩

    have hEcone_conn : ∀ y₁ ∈ V_cone, ∀ y₂ ∈ V_cone,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_cone, a ∈ e ∧ b ∈ e) y₁ y₂ := by
      let R_cone : Fin (N + 1) → Fin (N + 1) → Prop :=
        fun a b => ∃ e ∈ E_cone, a ∈ e ∧ b ∈ e
      have hSymm : ∀ {a b : Fin (N + 1)},
          Relation.ReflTransGen R_cone a b → Relation.ReflTransGen R_cone b a := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he, h1, h2⟩
          exact Relation.ReflTransGen.head ⟨e, he, h2, h1⟩ ih
      have hFromApex : ∀ y ∈ V_cone, Relation.ReflTransGen R_cone apex y := by
        intro y hy
        rcases (hVcone_iff y).mp hy with rfl | ⟨u, hu_lk, rfl⟩
        · exact .refl
        · have hStep0 : Relation.ReflTransGen R_cone apex (emb w_start) :=
            Relation.ReflTransGen.single
              ⟨e_start, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
                by simp [e_start], by simp [e_start]⟩
          have hw := hConn.2 w_start hw_start_lk u hu_lk
          have hLiftWalk : Relation.ReflTransGen R_cone (emb w_start) (emb u) := by
            clear hy hu_lk
            induction hw with
            | refl => exact .refl
            | tail _ hstep ih =>
              rcases hstep with ⟨s, hs_lk, ha, hb⟩
              exact Relation.ReflTransGen.tail ih
                ⟨s.image emb, Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs_lk)),
                 Finset.mem_image_of_mem emb ha, Finset.mem_image_of_mem emb hb⟩
          exact Relation.ReflTransGen.trans hStep0 hLiftWalk
      intro y₁ hy₁ y₂ hy₂
      exact Relation.ReflTransGen.trans (hSymm (hFromApex y₁ hy₁)) (hFromApex y₂ hy₂)

    have hEcone_deg2 : ∀ y ∈ V_cone, (E_cone.filter (fun e => y ∈ e)).card = 2 := by
      intro y hy
      rcases (hVcone_iff y).mp hy with hy_ap | ⟨u, hu_lk, hy_emb⟩
      · rw [hy_ap]
        have hFilApex : E_cone.filter (fun e => apex ∈ e) = {e_start, e_end} := by
          ext e
          simp only [Finset.mem_filter, E_cone, Finset.mem_union]
          constructor
          · rintro ⟨hL | hR, hap⟩
            · exact False.elim (hApex_not_Elift e hL hap)
            · exact hR
          · intro hR
            refine ⟨Or.inr hR, ?_⟩
            rcases Finset.mem_insert.mp hR with h1 | hR'
            · rw [h1]; simp [e_start]
            · rw [Finset.mem_singleton.mp hR']; simp [e_end]
        rw [hFilApex, Finset.card_pair he_se_ne]
      · rw [hy_emb]
        have hSplitFil : E_cone.filter (fun e => emb u ∈ e) =
            E_lift.filter (fun e => emb u ∈ e) ∪
            ({e_start, e_end} : Finset _).filter (fun e => emb u ∈ e) := by
          ext e
          simp only [E_cone, Finset.mem_filter, Finset.mem_union]
          tauto
        have hDisjFil : Disjoint (E_lift.filter (fun e => emb u ∈ e))
            (({e_start, e_end} : Finset _).filter (fun e => emb u ∈ e)) :=
          Finset.disjoint_filter_filter hDisj_cone
        rw [hSplitFil, Finset.card_union_of_disjoint hDisjFil]
        have hImgFil : E_lift.filter (fun e => emb u ∈ e) =
            (lkEdges.toFinset.filter (fun s => u ∈ s)).image (fun s => s.image emb) := by
          ext e
          simp only [Finset.mem_filter, E_lift, Finset.mem_image]
          constructor
          · rintro ⟨⟨s, hs, rfl⟩, hu_img⟩
            rcases Finset.mem_image.mp hu_img with ⟨u', hu'_s, hu'_eq⟩
            have hu_eq : u' = u := hemb_inj hu'_eq
            rw [← hu_eq]
            exact ⟨s, ⟨hs, hu'_s⟩, rfl⟩
          · rintro ⟨s, ⟨hs, hu_s⟩, rfl⟩
            exact ⟨⟨s, hs, rfl⟩, Finset.mem_image_of_mem emb hu_s⟩
        have hCardLift : (E_lift.filter (fun e => emb u ∈ e)).card = deg u := by
          rw [hImgFil, Finset.card_image_of_injective _ (Finset.image_injective hemb_inj),
            hToFinset_deg u]
        rw [hCardLift]
        have hMemPair : ∀ w : Fin N, emb u ∈ ({emb w, apex} : Finset (Fin (N + 1))) ↔ u = w := by
          intro w
          simp only [Finset.mem_insert, Finset.mem_singleton, hemb_ne_apex u, or_false]
          exact ⟨fun h => hemb_inj h, fun h => congrArg emb h⟩
        by_cases hu_D1 : u ∈ D₁
        · have hdeg1 : deg u = 1 := (Finset.mem_filter.mp hu_D1).2
          rw [hdeg1]
          rw [hD1_eq] at hu_D1
          rcases Finset.mem_insert.mp hu_D1 with hu_st | hu_end
          · have hPairFil : ({e_start, e_end} : Finset _).filter (fun e => emb u ∈ e) =
                {e_start} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, hm⟩
                · exact h1
                · exfalso
                  rw [h2] at hm
                  exact hw_ne (hu_st ▸ (hMemPair w_end).mp hm)
              · intro h1
                rw [h1]
                exact ⟨Or.inl rfl, (hMemPair w_start).mpr hu_st⟩
            rw [hPairFil, Finset.card_singleton]
          · have hu_eq : u = w_end := Finset.mem_singleton.mp hu_end
            have hPairFil : ({e_start, e_end} : Finset _).filter (fun e => emb u ∈ e) =
                {e_end} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1 | h2, hm⟩
                · exfalso
                  rw [h1] at hm
                  exact hw_ne.symm (hu_eq ▸ (hMemPair w_start).mp hm)
                · exact h2
              · intro h2
                rw [h2]
                exact ⟨Or.inr rfl, (hMemPair w_end).mpr hu_eq⟩
            rw [hPairFil, Finset.card_singleton]
        · have hdeg_ne1 : deg u ≠ 1 := fun h1 => hu_D1 (Finset.mem_filter.mpr ⟨hu_lk, h1⟩)
          have hdeg2_u : deg u = 2 := by
            rcases hDeg12 u hu_lk with h1 | h2
            · exact absurd h1 hdeg_ne1
            · exact h2
          have hu_not_pair : u ∉ ({w_start, w_end} : Finset (Fin N)) := by
            rwa [← hD1_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not_pair
          have hPairEmpty : ({e_start, e_end} : Finset _).filter (fun e => emb u ∈ e) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            obtain ⟨he_in, hm⟩ := Finset.mem_filter.mp he
            rcases Finset.mem_insert.mp he_in with rfl | he'
            · exact hu_not_pair.1 ((hMemPair w_start).mp hm)
            · rw [Finset.mem_singleton.mp he'] at hm
              exact hu_not_pair.2 ((hMemPair w_end).mp hm)
          rw [hdeg2_u, hPairEmpty, Finset.card_empty]

    
    obtain ⟨cyc, hL3, hCycNodup, hCycMem, hCycEdge⟩ :=
      hTwoRegCyc (N + 1) E_cone hEcone_ne hEcone_card2 hEcone_conn hEcone_deg2
    have hapex_cyc : apex ∈ cyc := (hCycMem apex).mpr ((hVcone_iff apex).mpr (Or.inl rfl))
    obtain ⟨pre, suf, hcyc_eq⟩ := List.mem_iff_append.mp hapex_cyc
    let L_len : ℕ := cyc.length
    have hL_pos : 0 < L_len := by dsimp [L_len]; omega
    let a_idx : ℕ := pre.length
    have hL_split : L_len = a_idx + 1 + suf.length := by
      dsimp [L_len, a_idx]; rw [hcyc_eq, List.length_append, List.length_cons]; omega
    let pts_lift : List (Fin (N + 1)) := suf ++ pre
    have hnd_split : (pre ++ (apex :: suf)).Nodup := hcyc_eq ▸ hCycNodup
    obtain ⟨hpre_nd, hcons_nd, hdisj_ps⟩ := List.nodup_append.mp hnd_split
    obtain ⟨hapex_not_suf, hsuf_nd⟩ := List.nodup_cons.mp hcons_nd
    have hapex_not_pre : apex ∉ pre :=
      fun hm => hdisj_ps apex hm apex List.mem_cons_self rfl
    have hpts_lift_nd : pts_lift.Nodup := by
      refine List.nodup_append.mpr ⟨hsuf_nd, hpre_nd, ?_⟩
      intro y hy x hx hEq
      exact hdisj_ps x hx y (List.mem_cons_of_mem apex hy) hEq.symm
    have hapex_not_lift : apex ∉ pts_lift := by
      simp [pts_lift, hapex_not_suf, hapex_not_pre]

    let unlift : Fin (N + 1) → Fin N := fun y =>
      if h : y.val < N then ⟨y.val, h⟩ else x₀
    have hunlift_emb : ∀ u : Fin N, unlift (emb u) = u := by
      intro u; simp [unlift, emb, u.isLt]
    have hemb_unlift : ∀ y : Fin (N + 1), y ≠ apex → emb (unlift y) = y := by
      intro y hy
      have hy_ne : y.val ≠ N := fun h => hy (Fin.ext h)
      have hy_lt : y.val < N := by have := y.isLt; omega
      simp [unlift, hy_lt, emb]

    let pts : List (Fin N) := pts_lift.map unlift
    have hpts_len_eq : pts.length = pts_lift.length := List.length_map _
    have hlift_len : pts_lift.length = suf.length + a_idx := by
      dsimp [pts_lift, a_idx]; exact List.length_append
    have hLen : 2 ≤ pts.length := by
      rw [hpts_len_eq, hlift_len]; omega
    let nL : ℕ := pts.length
    let m : ℕ := nL - 1
    have hm_ge1 : 1 ≤ m := by dsimp [m, nL]; omega
    have hm_pos : 0 < m := by omega
    have hnL_eq : nL = m + 1 := by dsimp [m, nL]; omega
    have hL_m2 : L_len = m + 2 := by
      have : pts.length = suf.length + a_idx := hpts_len_eq.trans hlift_len
      dsimp [nL] at hnL_eq; omega

    have hPtsNodup : pts.Nodup := by
      refine List.Nodup.map_on ?_ hpts_lift_nd
      intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁_ne : y₁ ≠ apex := fun h => hapex_not_lift (h ▸ hy₁)
      have hy₂_ne : y₂ ≠ apex := fun h => hapex_not_lift (h ▸ hy₂)
      calc y₁ = emb (unlift y₁) := (hemb_unlift y₁ hy₁_ne).symm
        _ = emb (unlift y₂) := congrArg emb hEq
        _ = y₂ := hemb_unlift y₂ hy₂_ne

    have hPtsMemIff : ∀ u : Fin N, u ∈ pts ↔ u ∈ lkVerts := by
      intro u
      constructor
      · intro hu_pts
        rcases List.mem_map.mp hu_pts with ⟨y, hy_lift, rfl⟩
        have hy_ne : y ≠ apex := fun h => hapex_not_lift (h ▸ hy_lift)
        have hy_cyc : y ∈ cyc := by
          rw [hcyc_eq]
          rcases List.mem_append.mp hy_lift with hs | hp
          · exact List.mem_append_right _ (List.mem_cons_of_mem apex hs)
          · exact List.mem_append_left _ hp
        have hy_Vc : y ∈ V_cone := (hCycMem y).mp hy_cyc
        rcases (hVcone_iff y).mp hy_Vc with rfl | ⟨u', hu'_lk, hy_eq⟩
        · exact False.elim (hy_ne rfl)
        · rw [hy_eq, hunlift_emb]; exact hu'_lk
      · intro hu_lk
        have hy_Vc : emb u ∈ V_cone := (hVcone_iff (emb u)).mpr (Or.inr ⟨u, hu_lk, rfl⟩)
        have hy_cyc : emb u ∈ cyc := (hCycMem (emb u)).mpr hy_Vc
        rw [hcyc_eq] at hy_cyc
        have hy_lift : emb u ∈ pts_lift := by
          rcases List.mem_append.mp hy_cyc with hp | hcons
          · exact List.mem_append_right _ hp
          · rcases List.mem_cons.mp hcons with hEq | hs
            · exact False.elim (hemb_ne_apex u hEq)
            · exact List.mem_append_left _ hs
        have hmap := List.mem_map_of_mem (f := unlift) hy_lift
        rwa [hunlift_emb] at hmap

    have hx₀_pts : x₀ ∉ pts := fun h => hx₀_not_lkVerts ((hPtsMemIff x₀).mp h)

    
    have ha_lt_L : a_idx < L_len := by omega
    have hcyc_at_a : cyc[a_idx]'ha_lt_L = apex := by
      have hget : cyc[a_idx]'ha_lt_L = (pre ++ (apex :: suf))[a_idx]'(hcyc_eq ▸ ha_lt_L) := by
        congr 1
      rw [hget, List.getElem_append_right (le_rfl : pre.length ≤ a_idx)]
      simp

    have hLiftIdx : ∀ (j : ℕ) (hj : j < pts_lift.length),
        pts_lift[j]'hj = cyc[(a_idx + 1 + j) % L_len]'(Nat.mod_lt _ hL_pos) := by
      intro j hj
      by_cases hjs : j < suf.length
      · have hlt : a_idx + 1 + j < L_len := by omega
        have hmod : (a_idx + 1 + j) % L_len = a_idx + 1 + j := Nat.mod_eq_of_lt hlt
        have hlhs : pts_lift[j]'hj = suf[j]'hjs := List.getElem_append_left hjs
        have hrhs : cyc[(a_idx + 1 + j) % L_len]'(Nat.mod_lt _ hL_pos) =
            (pre ++ (apex :: suf))[a_idx + 1 + j]'(hcyc_eq ▸ hlt) := by
          simp only [hmod]; congr 1
        rw [hlhs, hrhs, List.getElem_append_right (by dsimp [a_idx]; omega)]
        have hsub : a_idx + 1 + j - pre.length = j + 1 := by dsimp [a_idx]; omega
        simp only [hsub, List.getElem_cons_succ]
      · have hle : suf.length ≤ j := Nat.le_of_not_lt hjs
        have hj_pre : j - suf.length < pre.length := by dsimp [a_idx] at hlift_len; omega
        have hj_lt_L : j - suf.length < L_len := by omega
        have hwrap : a_idx + 1 + j = (j - suf.length) + L_len := by omega
        have hmod : (a_idx + 1 + j) % L_len = j - suf.length := by
          rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt_L]
        have hlhs : pts_lift[j]'hj = pre[j - suf.length]'hj_pre :=
          List.getElem_append_right hle
        have hrhs : cyc[(a_idx + 1 + j) % L_len]'(Nat.mod_lt _ hL_pos) =
            (pre ++ (apex :: suf))[j - suf.length]'(hcyc_eq ▸ hj_lt_L) := by
          simp only [hmod]; congr 1
        rw [hlhs, hrhs, List.getElem_append_left hj_pre]

    have hEmbPtsGet : ∀ (j : ℕ) (hj : j < nL),
        emb (pts[j]'hj) = pts_lift[j]'(hpts_len_eq ▸ hj) := by
      intro j hj
      have hget : pts[j]'hj = unlift (pts_lift[j]'(hpts_len_eq ▸ hj)) := List.getElem_map _
      rw [hget]
      refine hemb_unlift _ fun hEq => hapex_not_lift ?_
      rw [← hEq]; exact List.getElem_mem _

    
    let g_edge : Fin m → Finset (Fin N) := fun k =>
      {pts[k.val]'(by omega), pts[k.val + 1]'(by omega)}

    have hg_mem_lk : ∀ k : Fin m, g_edge k ∈ lkEdges := by
      intro k
      let idx : ℕ := (a_idx + 1 + k.val) % L_len
      have hidx_lt : idx < L_len := Nat.mod_lt _ hL_pos
      have hnext_mod : (idx + 1) % L_len = (a_idx + 1 + (k.val + 1)) % L_len := by
        dsimp [idx]
        rw [Nat.mod_add_mod]
        have hadd : a_idx + 1 + k.val + 1 = a_idx + 1 + (k.val + 1) := by omega
        rw [hadd]
      have hedge_cone := hCycEdge ⟨idx, hidx_lt⟩
      have hk0_lift : k.val < pts_lift.length := by omega
      have hk1_lift : k.val + 1 < pts_lift.length := by omega
      have hc0 : cyc[idx]'hidx_lt = emb (pts[k.val]'(by omega)) := by
        rw [hEmbPtsGet k.val (by omega), hLiftIdx k.val hk0_lift]
      have hc1 : cyc[(idx + 1) % L_len]'(Nat.mod_lt _ hL_pos) =
          emb (pts[k.val + 1]'(by omega)) := by
        rw [hEmbPtsGet (k.val + 1) (by omega), hLiftIdx (k.val + 1) hk1_lift]
        simp only [hnext_mod]
      change ({cyc[idx]'hidx_lt, cyc[(idx + 1) % L_len]'(Nat.mod_lt _ hL_pos)} :
          Finset (Fin (N + 1))) ∈ E_cone at hedge_cone
      rw [hc0, hc1] at hedge_cone
      rcases Finset.mem_union.mp hedge_cone with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨s, hs_fin, hs_img⟩
        have himg_g : (g_edge k).image emb =
            ({emb (pts[k.val]'(by omega)), emb (pts[k.val + 1]'(by omega))} :
              Finset (Fin (N + 1))) := by
          simp [g_edge]
        rw [← himg_g] at hs_img
        have hs_eq : s = g_edge k := Finset.image_injective hemb_inj hs_img
        rw [← hs_eq]
        exact List.mem_toFinset.mp hs_fin
      · exfalso
        have hapex_in : apex ∈ ({emb (pts[k.val]'(by omega)),
            emb (pts[k.val + 1]'(by omega))} : Finset (Fin (N + 1))) := by
          rcases Finset.mem_insert.mp hR with h1 | h2
          · rw [h1]; simp [e_start]
          · rw [Finset.mem_singleton.mp h2]; simp [e_end]
        rcases Finset.mem_insert.mp hapex_in with h1 | h2
        · exact hemb_ne_apex _ h1.symm
        · exact hemb_ne_apex _ (Finset.mem_singleton.mp h2).symm

    
    have hApexEdgeToD1 : ∀ u : Fin N,
        ({emb u, apex} : Finset (Fin (N + 1))) ∈ E_cone → u ∈ D₁ := by
      intro u he_cone
      rcases Finset.mem_union.mp he_cone with hL | hR
      · exfalso
        exact hApex_not_Elift _ hL (Finset.mem_insert_of_mem (Finset.mem_singleton_self apex))
      · rw [hD1_eq]
        rcases Finset.mem_insert.mp hR with h1 | h2
        · have hm : emb u ∈ e_start := by rw [← h1]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hm with h_eq | h_ap
          · rw [hemb_inj h_eq]; exact Finset.mem_insert_self _ _
          · exact False.elim (hemb_ne_apex u (Finset.mem_singleton.mp h_ap))
        · have h2_eq : ({emb u, apex} : Finset (Fin (N + 1))) = e_end := Finset.mem_singleton.mp h2
          have hm : emb u ∈ e_end := by rw [← h2_eq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hm with h_eq | h_ap
          · rw [hemb_inj h_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact False.elim (hemb_ne_apex u (Finset.mem_singleton.mp h_ap))

    have hpts0_D1 : pts[0]'(Nat.zero_lt_of_lt hLen) ∈ D₁ := by
      have hedge0 := hCycEdge ⟨a_idx, ha_lt_L⟩
      change ({cyc[a_idx]'ha_lt_L, cyc[(a_idx + 1) % L_len]'(Nat.mod_lt _ hL_pos)} :
          Finset (Fin (N + 1))) ∈ E_cone at hedge0
      have hc1 : cyc[(a_idx + 1) % L_len]'(Nat.mod_lt _ hL_pos) =
          emb (pts[0]'(Nat.zero_lt_of_lt hLen)) := by
        rw [hEmbPtsGet 0 (Nat.zero_lt_of_lt hLen), hLiftIdx 0 (by omega)]
      rw [hcyc_at_a, hc1, Finset.pair_comm] at hedge0
      exact hApexEdgeToD1 _ hedge0

    have hptsm_D1 : pts[m]'(by omega) ∈ D₁ := by
      let idx_m : ℕ := (a_idx + 1 + m) % L_len
      have hidx_lt : idx_m < L_len := Nat.mod_lt _ hL_pos
      have hedge_m := hCycEdge ⟨idx_m, hidx_lt⟩
      change ({cyc[idx_m]'hidx_lt, cyc[(idx_m + 1) % L_len]'(Nat.mod_lt _ hL_pos)} :
          Finset (Fin (N + 1))) ∈ E_cone at hedge_m
      have hc0 : cyc[idx_m]'hidx_lt = emb (pts[m]'(by omega)) := by
        rw [hEmbPtsGet m (by omega), hLiftIdx m (by omega)]
      have hnext_a : (idx_m + 1) % L_len = a_idx := by
        dsimp [idx_m]
        rw [Nat.mod_add_mod]
        have hsum : a_idx + 1 + m + 1 = a_idx + L_len := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt_L]
      have hc1 : cyc[(idx_m + 1) % L_len]'(Nat.mod_lt _ hL_pos) = apex := by
        simp only [hnext_a, hcyc_at_a]
      rw [hc0, hc1] at hedge_m
      exact hApexEdgeToD1 _ hedge_m

    have hpts0m_ne : pts[0]'(Nat.zero_lt_of_lt hLen) ≠ pts[m]'(by omega) :=
      fun hEq => (by omega : 0 ≠ m) ((hPtsNodup.getElem_inj_iff).mp hEq)

    have hD1_pts_eq : ({pts[0]'(Nat.zero_lt_of_lt hLen), pts[m]'(by omega)} :
        Finset (Fin N)) = D₁ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hpts0_D1
        · rw [Finset.mem_singleton.mp hu']; exact hptsm_D1
      · rw [Finset.card_pair hpts0m_ne, hCardD1']

    
    have hBdryTriIff : ∀ f : Finset (Fin N),
        (f ∈ tris ∧ x₀ ∈ f) ↔
          ∃ k : Fin m, f = insert x₀ (g_edge k) := by
      intro f
      constructor
      · intro hf_star
        obtain ⟨hs_lk, hf_eq⟩ := (hStarTriIff f).mp hf_star
        let s := f \ {x₀}
        have hs_pos : 0 < s.card := by rw [(hlkProps s hs_lk).1]; omega
        obtain ⟨u, hu_s⟩ := Finset.card_pos.mp hs_pos
        have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_lk, hu_s⟩
        have hu_pts : u ∈ pts := (hPtsMemIff u).mpr hu_lk
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu_pts
        let F_u : Finset (Finset (Fin N)) := lkEdges.toFinset.filter (fun e => u ∈ e)
        have hFu_card : F_u.card = deg u := hToFinset_deg u
        have hs_Fu : s ∈ F_u := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_lk, hu_s⟩
        by_cases hj0 : j = 0
        · have hu_D1 : u ∈ D₁ := by rw [← hj_eq]; subst hj0; exact hpts0_D1
          have hcard1 : F_u.card = 1 := hFu_card.trans (Finset.mem_filter.mp hu_D1).2
          obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
          let k₀ : Fin m := ⟨0, hm_pos⟩
          have hg0_Fu : g_edge k₀ ∈ F_u := by
            refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hg_mem_lk k₀), ?_⟩
            dsimp [g_edge, k₀]
            rw [← hj_eq]; subst hj0; exact Finset.mem_insert_self _ _
          rw [he₀] at hs_Fu hg0_Fu
          have hs_eq : s = g_edge k₀ :=
            (Finset.mem_singleton.mp hs_Fu).trans (Finset.mem_singleton.mp hg0_Fu).symm
          exact ⟨k₀, by rw [hf_eq]; change insert x₀ s = _; rw [hs_eq]⟩
        · by_cases hjm : j = m
          · have hu_D1 : u ∈ D₁ := by rw [← hj_eq]; subst hjm; exact hptsm_D1
            have hcard1 : F_u.card = 1 := hFu_card.trans (Finset.mem_filter.mp hu_D1).2
            obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard1
            let k₀ : Fin m := ⟨m - 1, by omega⟩
            have hgm_Fu : g_edge k₀ ∈ F_u := by
              refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hg_mem_lk k₀), ?_⟩
              have hm_idx : k₀.val + 1 = m := by dsimp [k₀]; omega
              dsimp [g_edge]
              simp only [hm_idx]
              rw [← hj_eq]; subst hjm
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rw [he₀] at hs_Fu hgm_Fu
            have hs_eq : s = g_edge k₀ :=
              (Finset.mem_singleton.mp hs_Fu).trans (Finset.mem_singleton.mp hgm_Fu).symm
            exact ⟨k₀, by rw [hf_eq]; change insert x₀ s = _; rw [hs_eq]⟩
          · have hj_lt_m : j < m := by dsimp [nL] at hnL_eq; omega
            have hu_not_D1 : u ∉ D₁ := by
              rw [← hD1_pts_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hj0 ((hPtsNodup.getElem_inj_iff).mp (hj_eq.trans h)),
                fun h => hjm ((hPtsNodup.getElem_inj_iff).mp (hj_eq.trans h))⟩
            have hdeg_ne1 : deg u ≠ 1 := fun h1 => hu_not_D1 (Finset.mem_filter.mpr ⟨hu_lk, h1⟩)
            have hcard2 : F_u.card = 2 := by
              rw [hFu_card]
              rcases hDeg12 u hu_lk with h1 | h2
              · exact absurd h1 hdeg_ne1
              · exact h2
            let k₁ : Fin m := ⟨j - 1, by omega⟩
            let k₂ : Fin m := ⟨j, hj_lt_m⟩
            have hk₁_succ : k₁.val + 1 = j := by dsimp [k₁]; omega
            have hg₁_Fu : g_edge k₁ ∈ F_u := by
              refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hg_mem_lk k₁), ?_⟩
              dsimp [g_edge]
              simp only [hk₁_succ, hj_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
            have hg₂_Fu : g_edge k₂ ∈ F_u := by
              refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hg_mem_lk k₂), ?_⟩
              dsimp [g_edge, k₂]
              simp only [hj_eq]
              exact Finset.mem_insert_self u _
            have hg12_ne : g_edge k₁ ≠ g_edge k₂ := by
              intro hEq
              have hmem : pts[j + 1]'(by omega) ∈ g_edge k₁ := by
                rw [hEq]; dsimp [g_edge, k₂]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              dsimp [g_edge] at hmem
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · have hidx := (hPtsNodup.getElem_inj_iff).mp h1
                dsimp [k₁] at hidx; omega
              · have hidx := (hPtsNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h2)
                omega
            have hSetEq : ({g_edge k₁, g_edge k₂} : Finset (Finset (Fin N))) = F_u := by
              refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hg12_ne, hcard2])
              intro e he
              rcases Finset.mem_insert.mp he with rfl | he'
              · exact hg₁_Fu
              · rw [Finset.mem_singleton.mp he']; exact hg₂_Fu
            rw [← hSetEq] at hs_Fu
            rcases Finset.mem_insert.mp hs_Fu with hs1 | hs2
            · exact ⟨k₁, by rw [hf_eq]; change insert x₀ s = _; rw [hs1]⟩
            · exact ⟨k₂, by rw [hf_eq]; change insert x₀ s = _; rw [Finset.mem_singleton.mp hs2]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨(hlkProps _ (hg_mem_lk k)).2.2, Finset.mem_insert_self x₀ _⟩

    
    let mR : ℝ := (m : ℝ)
    have hmR_pos : 0 < mR := Nat.cast_pos.mpr hm_pos
    have hmR_ne : mR ≠ 0 := ne_of_gt hmR_pos
    let P_vert : Fin nL → ℝ × ℝ := fun k =>
      (1 - (k.val : ℝ) / mR, (k.val : ℝ) / mR)
    have hP_nn : ∀ k : Fin nL, 0 ≤ (P_vert k).1 ∧ 0 ≤ (P_vert k).2 := by
      intro k
      have hk_le : (k.val : ℝ) ≤ mR := by
        dsimp [mR]; exact_mod_cast (show k.val ≤ m by have := k.isLt; omega)
      refine ⟨?_, div_nonneg (Nat.cast_nonneg k.val) (le_of_lt hmR_pos)⟩
      dsimp [P_vert]
      have hdiv_le : (k.val : ℝ) / mR ≤ 1 := (div_le_one hmR_pos).mpr hk_le
      linarith
    have hP_sum1 : ∀ k : Fin nL, (P_vert k).1 + (P_vert k).2 = 1 :=
      fun k => sub_add_cancel 1 ((k.val : ℝ) / mR)

    let L : (Fin N → ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun w => ∑ k : Fin nL, w (pts[k.val]'k.isLt) • P_vert k
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    let x_pos : ℝ × ℝ → ℝ := fun p => max 0 p.1
    let y_pos : ℝ × ℝ → ℝ := fun p => max 0 p.2
    let rho : ℝ × ℝ → ℝ := fun p => x_pos p + y_pos p
    let S_q : ℝ × ℝ → ℝ := fun p => mR * y_pos p
    let alpha_hat : Fin nL → ℝ × ℝ → ℝ := fun k p =>
      max 0 (rho p - |S_q p - (k.val : ℝ) * rho p|)
    let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p => phiVec pts (fun k => alpha_hat k p)

    have hCont_rho : Continuous rho :=
      (continuous_const.max continuous_fst).add (continuous_const.max continuous_snd)
    have hCont_Sq : Continuous S_q :=
      continuous_const.mul (continuous_const.max continuous_snd)
    have hCont_alpha : ∀ k : Fin nL, Continuous (alpha_hat k) :=
      fun k => continuous_const.max
        (hCont_rho.sub ((hCont_Sq.sub (continuous_const.mul hCont_rho)).abs))
    have hCont_Φ : Continuous Φ := by
      dsimp only [Φ, phiVec]
      exact ((continuous_const.sub
          (continuous_finsetSum Finset.univ fun k _ => hCont_alpha k)).smul continuous_const).add
        (continuous_finsetSum Finset.univ fun k _ => (hCont_alpha k).smul continuous_const)

    have hL_x₀ : L (Pi.single x₀ 1) = (0, 0) := by
      change (∑ k : Fin nL, (e_std x₀ (pts[k.val]'k.isLt)) • P_vert k) = (0, 0)
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : pts[k.val]'k.isLt ≠ x₀ := fun h => hx₀_pts (h ▸ List.getElem_mem k.isLt)
      rw [he_ne hne, zero_smul]

    have hΦ_zero : Φ (0, 0) = Pi.single x₀ 1 := by
      have ha0 : ∀ k : Fin nL, alpha_hat k (0, 0) = 0 := by
        intro k; simp [alpha_hat, rho, x_pos, y_pos, S_q]
      dsimp only [Φ, phiVec, e_std]
      simp [ha0]

    
    have hLeft_bdry : ∀ w ∈ starSet, 0 ≤ (L w).1 ∧ 0 ≤ (L w).2 ∧ Φ (L w) = w := by
      rintro w ⟨f, hf_tris, hx₀_f, hw_f⟩
      obtain ⟨k₀, rfl⟩ := (hBdryTriIff f).mp ⟨hf_tris, hx₀_f⟩
      let i₀ : Fin nL := ⟨k₀.val, by omega⟩
      let i₁ : Fin nL := ⟨k₀.val + 1, by omega⟩
      have hi_ne : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
      have hw_f' : w ∈ zhSimplexCarrier N {x₀, pts[i₀.val]'i₀.isLt, pts[i₁.val]'i₁.isLt} := hw_f
      obtain ⟨ha_nn, hb_nn, hOther0, hLw_eq, hPhi_eq⟩ :=
        hSimpTriDecomp hPtsNodup hx₀_pts P_vert hi_ne hw_f'
      let a : ℝ := w (pts[i₀.val]'i₀.isLt)
      let b : ℝ := w (pts[i₁.val]'i₁.isLt)
      have hLw : L w = a • P_vert i₀ + b • P_vert i₁ := hLw_eq
      have hLw1_nn : 0 ≤ (L w).1 := by
        rw [hLw]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha_nn (hP_nn i₀).1) (mul_nonneg hb_nn (hP_nn i₁).1)
      have hLw2_nn : 0 ≤ (L w).2 := by
        rw [hLw]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha_nn (hP_nn i₀).2) (mul_nonneg hb_nn (hP_nn i₁).2)
      refine ⟨hLw1_nn, hLw2_nn, ?_⟩
      change phiVec pts (fun k => alpha_hat k (L w)) = w
      refine hPhi_eq (fun k => alpha_hat k (L w)) fun k => ?_
      have hrho : rho (L w) = a + b := by
        dsimp [rho, x_pos, y_pos]
        rw [max_eq_right hLw1_nn, max_eq_right hLw2_nn, hLw]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc a * (P_vert i₀).1 + b * (P_vert i₁).1 + (a * (P_vert i₀).2 + b * (P_vert i₁).2)
            = a * ((P_vert i₀).1 + (P_vert i₀).2) + b * ((P_vert i₁).1 + (P_vert i₁).2) := by ring
          _ = a + b := by rw [hP_sum1 i₀, hP_sum1 i₁]; ring
      have hSq : S_q (L w) = (k₀.val : ℝ) * (a + b) + b := by
        dsimp [S_q, y_pos]
        rw [max_eq_right hLw2_nn, hLw]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        dsimp [P_vert, i₀, i₁]
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hmR_ne]; ring
      dsimp only [alpha_hat]
      rw [hrho, hSq]
      have hDiff : (k₀.val : ℝ) * (a + b) + b - (k.val : ℝ) * (a + b) =
          ((k₀.val : ℝ) - (k.val : ℝ)) * (a + b) + b := by ring
      rw [hDiff]
      by_cases hk0_eq : k.val = k₀.val
      · have hki₀ : k = i₀ := Fin.ext hk0_eq
        subst hki₀
        dsimp [i₀]
        rw [sub_self, zero_mul, zero_add, abs_of_nonneg hb_nn]
        have hsub : (a + b) - b = a := by ring
        rw [hsub, max_eq_right ha_nn]
      · by_cases hk1_eq : k.val = k₀.val + 1
        · have hki₁ : k = i₁ := Fin.ext hk1_eq
          subst hki₁
          dsimp [i₁]
          rw [Nat.cast_add, Nat.cast_one]
          have hval : ((k₀.val : ℝ) - ((k₀.val : ℝ) + 1)) * (a + b) + b = -a := by ring
          rw [hval, abs_neg, abs_of_nonneg ha_nn]
          have hsub : (a + b) - a = b := by ring
          rw [hsub, max_eq_right hb_nn]
        · have hki₀ : k ≠ i₀ := fun h => hk0_eq (congrArg Fin.val h)
          have hki₁ : k ≠ i₁ := fun h => hk1_eq (congrArg Fin.val h)
          rw [hOther0 k hki₀ hki₁]
          by_cases hk_lt : k.val < k₀.val
          · have hge1 : (1 : ℝ) ≤ (k₀.val : ℝ) - (k.val : ℝ) := by
              have hle : k.val + 1 ≤ k₀.val := by omega
              have hle' : (k.val : ℝ) + 1 ≤ (k₀.val : ℝ) := by exact_mod_cast hle
              linarith
            have hge_ab : a + b ≤ ((k₀.val : ℝ) - (k.val : ℝ)) * (a + b) + b := by nlinarith
            have hpos_val : 0 ≤ ((k₀.val : ℝ) - (k.val : ℝ)) * (a + b) + b := by linarith
            rw [abs_of_nonneg hpos_val, max_eq_left (by linarith)]
          · have hgt : k₀.val + 2 ≤ k.val := by omega
            have hle_m2 : (k₀.val : ℝ) - (k.val : ℝ) ≤ -2 := by
              have hgt' : (k₀.val : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast hgt
              linarith
            have hle_neg : ((k₀.val : ℝ) - (k.val : ℝ)) * (a + b) + b ≤ -(a + b) := by nlinarith
            have hneg_val : ((k₀.val : ℝ) - (k.val : ℝ)) * (a + b) + b ≤ 0 := by linarith
            rw [abs_of_nonpos hneg_val, max_eq_left (by linarith)]

    
    have hRight_bdry : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → |p.1| < 1 / 4 → |p.2| < 1 / 4 →
        Φ p ∈ starSet ∧ L (Φ p) = p := by
      intro p hp1_nn hp2_nn hp1_abs hp2_abs
      have hp1_lt : p.1 < 1 / 4 := (abs_lt.mp hp1_abs).2
      have hp2_lt : p.2 < 1 / 4 := (abs_lt.mp hp2_abs).2
      have hExW : ∃ w_p ∈ starSet, L w_p = p := by
        have hBuild : ∀ (k₀ : Fin m) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
            a • P_vert ⟨k₀.val, by omega⟩ + b • P_vert ⟨k₀.val + 1, by omega⟩ = p →
            ∃ w_p ∈ starSet, L w_p = p := by
          intro k₀ a b ha hb hab hLp
          let i₀ : Fin nL := ⟨k₀.val, by omega⟩
          let i₁ : Fin nL := ⟨k₀.val + 1, by omega⟩
          have hi_ne : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
          obtain ⟨hw_mem, hSumV⟩ := hMkTri hPtsNodup hx₀_pts P_vert hi_ne ha hb hab
          let f_k : Finset (Fin N) := insert x₀ (g_edge k₀)
          have hf_star : f_k ∈ tris ∧ x₀ ∈ f_k := (hBdryTriIff f_k).mpr ⟨k₀, rfl⟩
          exact ⟨_, ⟨f_k, hf_star.1, hf_star.2, hw_mem⟩, hSumV.trans hLp⟩
        by_cases hp1_0 : p.1 = 0
        · let k₀ : Fin m := ⟨m - 1, by omega⟩
          have hk1_eq : (⟨k₀.val + 1, by omega⟩ : Fin nL) = ⟨m, by omega⟩ := by
            ext; dsimp [k₀]; omega
          refine hBuild k₀ (a := 0) (b := p.2) le_rfl hp2_nn (by linarith) ?_
          rw [hk1_eq, zero_smul, zero_add]
          have hPm : P_vert ⟨m, by omega⟩ = (0, 1) := by
            dsimp [P_vert]; rw [div_self hmR_ne, sub_self]
          rw [hPm]; ext <;> simp [hp1_0]
        · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp1_nn (Ne.symm hp1_0)
          let r_sum : ℝ := p.1 + p.2
          have hr_pos : 0 < r_sum := by dsimp [r_sum]; linarith
          have hr_ne : r_sum ≠ 0 := ne_of_gt hr_pos
          let u : ℝ := mR * p.2 / r_sum
          have hu_nn : 0 ≤ u :=
            div_nonneg (mul_nonneg (le_of_lt hmR_pos) hp2_nn) (le_of_lt hr_pos)
          have hu_lt_mR : u < mR := by
            dsimp [u]
            rw [div_lt_iff₀ hr_pos]
            dsimp [r_sum]; nlinarith
          let r : ℕ := (Int.floor u).toNat
          have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu_nn
          have hr_int : (r : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nn
          have hr_real : (r : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hr_int
          have hr_le_u : (r : ℝ) ≤ u := by rw [hr_real]; exact Int.floor_le u
          have hu_lt_r1 : u < (r : ℝ) + 1 := by rw [hr_real]; exact Int.lt_floor_add_one u
          have hr_lt_m : r < m := Nat.cast_lt.mp (lt_of_le_of_lt hr_le_u hu_lt_mR)
          let θ : ℝ := u - (r : ℝ)
          have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
          have h1θ0 : 0 ≤ 1 - θ := by dsimp [θ]; linarith
          refine hBuild ⟨r, hr_lt_m⟩ (a := (1 - θ) * r_sum) (b := θ * r_sum)
            (mul_nonneg h1θ0 (le_of_lt hr_pos))
            (mul_nonneg hθ0 (le_of_lt hr_pos))
            (by dsimp [r_sum]; linarith) ?_
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, P_vert, Nat.cast_add, Nat.cast_one]
            dsimp only [θ, u, r_sum]
            field_simp [hmR_ne, hr_ne]
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, P_vert, Nat.cast_add, Nat.cast_one]
            dsimp only [θ, u, r_sum]
            field_simp [hmR_ne, hr_ne]
            ring
      obtain ⟨w_p, hw_p_star, hLw_p⟩ := hExW
      have hΦ_eq : Φ p = w_p := by rw [← hLw_p]; exact (hLeft_bdry w_p hw_p_star).2.2
      rw [hΦ_eq]
      exact ⟨hw_p_star, hLw_p⟩

    
    have hRayIff : ∀ w ∈ starSet,
        (((L w).1 = 0 ∧ 0 ≤ (L w).2) ∨ ((L w).2 = 0 ∧ 0 ≤ (L w).1)) ↔
          ∃ e₁ ∈ surf2BdryEdges N tris, x₀ ∈ e₁ ∧ w ∈ zhSimplexCarrier N e₁ := by
      intro w hw_star
      obtain ⟨hLw1_nn, hLw2_nn, _⟩ := hLeft_bdry w hw_star
      rcases hw_star with ⟨f, hf_tris, hx₀_f, hw_f⟩
      obtain ⟨k₀, rfl⟩ := (hBdryTriIff f).mp ⟨hf_tris, hx₀_f⟩
      have hw_out_pts : ∀ v : Fin N, v ≠ x₀ → v ∉ pts → w v = 0 := by
        intro v hv0 hv_not
        refine hw_f.2.2 v ?_
        simp only [g_edge, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hv0,
          fun h => hv_not (h ▸ List.getElem_mem _),
          fun h => hv_not (h ▸ List.getElem_mem _)⟩
      let u_first : Fin N := pts[0]'(Nat.zero_lt_of_lt hLen)
      let u_last : Fin N := pts[m]'(by omega)
      have hLw1_sum : (L w).1 = ∑ k : Fin nL, w (pts[k.val]'k.isLt) * (P_vert k).1 := by
        change (∑ k : Fin nL, w (pts[k.val]'k.isLt) • P_vert k).1 = _
        rw [Prod.fst_sum]
        rfl
      have hLw2_sum : (L w).2 = ∑ k : Fin nL, w (pts[k.val]'k.isLt) * (P_vert k).2 := by
        change (∑ k : Fin nL, w (pts[k.val]'k.isLt) • P_vert k).2 = _
        rw [Prod.snd_sum]
        rfl
      have hAxis1 : ((L w).1 = 0 ∧ 0 ≤ (L w).2) ↔ w ∈ zhSimplexCarrier N {x₀, u_last} := by
        constructor
        · rintro ⟨h1_zero, _⟩
          refine ⟨hw_f.1, hw_f.2.1, fun v hv_not => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
          by_cases hv_pts : v ∈ pts
          · obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hv_pts
            have hj_ne_m : j ≠ m := fun h => hv_not.2 (by dsimp [u_last]; congr 1)
            have hj_lt_m : j < m := by dsimp [nL] at hnL_eq; omega
            rw [hLw1_sum] at h1_zero
            have hall := (Finset.sum_eq_zero_iff_of_nonneg
              (fun k _ => mul_nonneg (hw_f.1 _) (hP_nn k).1)).mp h1_zero
            have hterm := hall ⟨j, hj_lt⟩ (Finset.mem_univ _)
            have hP1_pos : 0 < (P_vert ⟨j, hj_lt⟩).1 := by
              dsimp [P_vert]
              have hdiv_lt : (j : ℝ) / mR < 1 :=
                (div_lt_one hmR_pos).mpr (Nat.cast_lt.mpr hj_lt_m)
              linarith
            rcases mul_eq_zero.mp hterm with hw0 | hP0
            · exact hw0
            · linarith
          · exact hw_out_pts v hv_not.1 hv_pts
        · intro hw_last
          refine ⟨?_, hLw2_nn⟩
          rw [hLw1_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hkm : k.val = m
          · have hP0 : (P_vert k).1 = 0 := by
              dsimp [P_vert]; rw [hkm]; simp [mR, div_self hmR_ne]
            rw [hP0, mul_zero]
          · have hw0 : w (pts[k.val]'k.isLt) = 0 := by
              refine hw_last.2.2 _ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hx₀_pts (h ▸ List.getElem_mem k.isLt),
                fun h => hkm ((hPtsNodup.getElem_inj_iff).mp h)⟩
            rw [hw0, zero_mul]
      have hAxis2 : ((L w).2 = 0 ∧ 0 ≤ (L w).1) ↔ w ∈ zhSimplexCarrier N {x₀, u_first} := by
        constructor
        · rintro ⟨h2_zero, _⟩
          refine ⟨hw_f.1, hw_f.2.1, fun v hv_not => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
          by_cases hv_pts : v ∈ pts
          · obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hv_pts
            have hj_ne_0 : j ≠ 0 := fun h => hv_not.2 (by dsimp [u_first]; congr 1)
            have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne_0
            rw [hLw2_sum] at h2_zero
            have hall := (Finset.sum_eq_zero_iff_of_nonneg
              (fun k _ => mul_nonneg (hw_f.1 _) (hP_nn k).2)).mp h2_zero
            have hterm := hall ⟨j, hj_lt⟩ (Finset.mem_univ _)
            have hP2_pos : 0 < (P_vert ⟨j, hj_lt⟩).2 :=
              div_pos (Nat.cast_pos.mpr hj_pos) hmR_pos
            rcases mul_eq_zero.mp hterm with hw0 | hP0
            · exact hw0
            · linarith
          · exact hw_out_pts v hv_not.1 hv_pts
        · intro hw_first
          refine ⟨?_, hLw1_nn⟩
          rw [hLw2_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk0 : k.val = 0
          · have hP0 : (P_vert k).2 = 0 := by
              dsimp [P_vert]; rw [hk0]; simp
            rw [hP0, mul_zero]
          · have hw0 : w (pts[k.val]'k.isLt) = 0 := by
              refine hw_first.2.2 _ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hx₀_pts (h ▸ List.getElem_mem k.isLt),
                fun h => hk0 ((hPtsNodup.getElem_inj_iff).mp h)⟩
            rw [hw0, zero_mul]
      have hBdryExIff : (∃ e₁ ∈ surf2BdryEdges N tris, x₀ ∈ e₁ ∧ w ∈ zhSimplexCarrier N e₁) ↔
          (w ∈ zhSimplexCarrier N {x₀, u_last} ∨ w ∈ zhSimplexCarrier N {x₀, u_first}) := by
        constructor
        · rintro ⟨e₁, he₁_bdry, hx₀_e₁, hw_e₁⟩
          obtain ⟨u, hu_D1, rfl⟩ := (hBdryD1Iff e₁).mp ⟨he₁_bdry, hx₀_e₁⟩
          rw [← hD1_pts_eq] at hu_D1
          rcases Finset.mem_insert.mp hu_D1 with rfl | hu'
          · exact Or.inr hw_e₁
          · rw [Finset.mem_singleton.mp hu'] at hw_e₁
            exact Or.inl hw_e₁
        · rintro (hw_last | hw_first)
          · obtain ⟨he_bdry, hx₀_e⟩ := (hBdryD1Iff {x₀, u_last}).mpr ⟨u_last, hptsm_D1, rfl⟩
            exact ⟨{x₀, u_last}, he_bdry, hx₀_e, hw_last⟩
          · obtain ⟨he_bdry, hx₀_e⟩ := (hBdryD1Iff {x₀, u_first}).mpr ⟨u_first, hpts0_D1, rfl⟩
            exact ⟨{x₀, u_first}, he_bdry, hx₀_e, hw_first⟩
      rw [hBdryExIff]
      exact or_congr hAxis1 hAxis2

    exact ⟨L, Φ, hCont_Φ, hL_x₀, hΦ_zero, hLeft_bdry, hRight_bdry, hRayIff⟩


theorem cut2ad_ambient_proper_star_sections_and_bdry_iff : ∀ (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n)),
      let tris₁ := fc1SurfTris K₁ X₀₁
      let S_all := surf2Carrier K₁.n tris₁
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      surf2Verts K₁.n tris₁ = X₀₁ →
      (∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀₁)) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
        (∃ t ∈ K₁.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K₁.n tris₁) →
      (∀ v ∈ X₀₁,
        (∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ v ∈ f_b) ↔
          ∃ e ∈ surf2BdryEdges K₁.n tris₁, v ∈ e) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
        ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K₁.n tris₁)) →
      (∀ f ∈ tris₁, ¬ K₁.isBdryFace f) →
      (∀ e ∈ surf2Edges K₁.n tris₁,
        (tris₁.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris₁.filter (fun f => decide (e ⊆ f))).length = 2) →
      (S_all ∩ K₁.bdryCarrier = surf2BdryCarrier K₁.n tris₁ ∧
       ∀ z₀ ∈ S_all, ∀ w ∈ S_all,
         (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ S_all →
         (((1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ K₁.bdryCarrier) ↔
           ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁,
             z₀ ∈ zhSimplexCarrier K₁.n e₁ ∧ w ∈ zhSimplexCarrier K₁.n e₁)) ∧
      (∀ z₀ ∈ S_all,
        (∃ x₀ ∈ X₀₁, z₀ = Pi.single x₀ 1 ∧
          ∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
            C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) → C ⊆ S_all → z₀ ∈ C →
            C ⊆ {w : Fin K₁.n → ℝ | ∃ f ∈ tris₁, x₀ ∈ f ∧ w ∈ zhSimplexCarrier K₁.n f}) ∨
        ((¬ ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁, z₀ ∈ zhSimplexCarrier K₁.n e₁) ∧
          ∃ (U₀ : Set (Fin K₁.n → ℝ)) (A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ))
            (Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ)) (r₀ : ℝ),
            U₀ ⊆ S_all ∧
            (∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
              C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) → C ⊆ S_all → z₀ ∈ C → C ⊆ U₀) ∧
            0 < r₀ ∧ Continuous Φ₀ ∧ A₀ z₀ = (0, 0) ∧ Φ₀ (0, 0) = z₀ ∧
            (∀ w ∈ U₀, Φ₀ (A₀ w) = w) ∧
            (∀ p : ℝ × ℝ, |p.1| < r₀ → |p.2| < r₀ → Φ₀ p ∈ U₀ ∧ A₀ (Φ₀ p) = p)) ∨
        (∃ (U₀ : Set (Fin K₁.n → ℝ)) (A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ))
            (Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ)) (r₀ : ℝ),
            U₀ ⊆ S_all ∧
            (∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
              C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) → C ⊆ S_all → z₀ ∈ C → C ⊆ U₀) ∧
            0 < r₀ ∧ Continuous Φ₀ ∧ A₀ z₀ = (0, 0) ∧ Φ₀ (0, 0) = z₀ ∧
            (∀ w ∈ U₀, 0 ≤ (A₀ w).2 ∧ Φ₀ (A₀ w) = w) ∧
            (∀ p : ℝ × ℝ, 0 ≤ p.2 → |p.1| < r₀ → |p.2| < r₀ → Φ₀ p ∈ U₀ ∧ A₀ (Φ₀ p) = p) ∧
            (∀ w ∈ U₀, (A₀ w).2 = 0 ↔
              ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁,
                z₀ ∈ zhSimplexCarrier K₁.n e₁ ∧ w ∈ zhSimplexCarrier K₁.n e₁))) :=
by
  intro K₁ X₀₁ tris₁ S_all hTetCard hVerts hNo4 hNoChord hBdryVert hBdryEdge hNotBdry hMult
  have hNodup : tris₁.Nodup := (Finset.nodup_toList _).filter _
  have hTrisProps : ∀ f ∈ tris₁,
      f.card = 3 ∧ f ⊆ X₀₁ ∧ ∃ t ∈ K₁.tets, f ⊆ zhTetFinset t := by
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hf_pow, hf_tet⟩
    rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hf_sub, hf_card⟩
    exact ⟨hf_card, hf_sub, of_decide_eq_true hf_tet⟩

  let suppOf : (Fin K₁.n → ℝ) → Finset (Fin K₁.n) := fun w =>
    @Finset.filter (Fin K₁.n) (fun j => 0 < w j) (Classical.decPred _) Finset.univ
  have hMemSupp : ∀ (w : Fin K₁.n → ℝ) (j : Fin K₁.n), j ∈ suppOf w ↔ 0 < w j := by
    intro w j
    letI : DecidablePred (fun i : Fin K₁.n => 0 < w i) := Classical.decPred _
    simp [suppOf]

  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier K₁.n s₁ ⊆ zhSimplexCarrier K₁.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs1 => hi (hsub hs1))⟩

  have hSum_single : ∀ (x : Fin K₁.n),
      (∑ i : Fin K₁.n, (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) i) = 1 := by
    intro x
    rw [Finset.sum_eq_single x (fun b _ hb => Pi.single_eq_of_ne hb 1)
      (fun hx => False.elim (hx (Finset.mem_univ x))), Pi.single_eq_same]

  have hSupp_props : ∀ {s : Finset (Fin K₁.n)} {w : Fin K₁.n → ℝ},
      w ∈ zhSimplexCarrier K₁.n s →
      (suppOf w).Nonempty ∧
      w ∈ zhSimplexCarrier K₁.n (suppOf w) ∧
      ∀ (t : Finset (Fin K₁.n)), w ∈ zhSimplexCarrier K₁.n t ↔ suppOf w ⊆ t := by
    intro s w hw
    have hw_supp : w ∈ zhSimplexCarrier K₁.n (suppOf w) := by
      refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
      have hle : w i ≤ 0 := not_lt.mp ((hMemSupp w i).not.mp hi)
      exact le_antisymm hle (hw.1 i)
    have hne : (suppOf w).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hall0 : ∀ i : Fin K₁.n, w i = 0 := by
        intro i
        exact hw_supp.2.2 i (by simp [hemp])
      have hsum0 : (∑ i : Fin K₁.n, w i) = 0 :=
        Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith [hw.2.1]
    refine ⟨hne, hw_supp, fun t => ⟨fun hwt j hj => ?_, fun hsub => hSimp_mono hsub hw_supp⟩⟩
    have hpos : 0 < w j := (hMemSupp w j).mp hj
    by_contra hjt
    have h0 : w j = 0 := hwt.2.2 j hjt
    linarith

  have hSall_sub_X : ∀ w ∈ S_all, w ∈ zhSimplexCarrier K₁.n X₀₁ := by
    rintro w ⟨f, hf, hw⟩
    exact hSimp_mono (hTrisProps f hf).2.1 hw

  have hBdryEq : S_all ∩ K₁.bdryCarrier = surf2BdryCarrier K₁.n tris₁ := by
    ext w
    constructor
    · rintro ⟨⟨f₁, hf₁, hw_f₁⟩, ⟨f_b, hfb, hw_fb⟩⟩
      obtain ⟨hf₁_card, hf₁_sub, _⟩ := hTrisProps f₁ hf₁
      have hfb_card : f_b.card = 3 := hfb.1
      obtain ⟨hSw_ne, hw_Sw, hSw_iff⟩ := hSupp_props hw_f₁
      have hSw_f₁ : suppOf w ⊆ f₁ := (hSw_iff f₁).mp hw_f₁
      have hSw_fb : suppOf w ⊆ f_b := (hSw_iff f_b).mp hw_fb
      have hSw_X : suppOf w ⊆ X₀₁ := Finset.Subset.trans hSw_f₁ hf₁_sub
      have hSw_pos : 1 ≤ (suppOf w).card := Finset.card_pos.mpr hSw_ne
      have hSw_le3 : (suppOf w).card ≤ 3 := by
        calc (suppOf w).card ≤ f₁.card := Finset.card_le_card hSw_f₁
          _ = 3 := hf₁_card
      have hcases : (suppOf w).card = 1 ∨ (suppOf w).card = 2 ∨ (suppOf w).card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hv₀_X : v₀ ∈ X₀₁ := hSw_X (hv₀_eq ▸ Finset.mem_singleton_self v₀)
        have hv₀_fb : v₀ ∈ f_b := hSw_fb (hv₀_eq ▸ Finset.mem_singleton_self v₀)
        obtain ⟨e₀, he₀_bdry, hv₀_e₀⟩ := (hBdryVert v₀ hv₀_X).mp ⟨f_b, hfb, hv₀_fb⟩
        have hSw_e₀ : suppOf w ⊆ e₀ := by
          rw [hv₀_eq, Finset.singleton_subset_iff]
          exact hv₀_e₀
        exact ⟨e₀, he₀_bdry, hSimp_mono hSw_e₀ hw_Sw⟩
      · have hSw_bdry : suppOf w ∈ surf2BdryEdges K₁.n tris₁ :=
          (hBdryEdge (suppOf w) hc2 hSw_X).mp ⟨f_b, hfb, hSw_fb⟩
        exact ⟨suppOf w, hSw_bdry, hw_Sw⟩
      · exfalso
        have hEq1 : suppOf w = f₁ :=
          Finset.eq_of_subset_of_card_le hSw_f₁ (by omega)
        have hEq2 : suppOf w = f_b :=
          Finset.eq_of_subset_of_card_le hSw_fb (by omega)
        have hf1_eq_fb : f₁ = f_b := hEq1.symm.trans hEq2
        exact hNotBdry f₁ hf₁ (hf1_eq_fb ▸ hfb)
    · rintro ⟨e₁, he₁_bdry, hw_e₁⟩
      have he₁_edge : e₁ ∈ surf2Edges K₁.n tris₁ := (Finset.mem_filter.mp he₁_bdry).1
      rcases (Finset.mem_filter.mp he₁_edge).2 with ⟨he₁_card, f₁, hf₁, he₁_sub_f₁⟩
      have hf₁_sub_X : f₁ ⊆ X₀₁ := (hTrisProps f₁ hf₁).2.1
      obtain ⟨f_b, hfb, he₁_sub_fb⟩ :=
        (hBdryEdge e₁ he₁_card (Finset.Subset.trans he₁_sub_f₁ hf₁_sub_X)).mpr he₁_bdry
      exact ⟨⟨f₁, hf₁, hSimp_mono he₁_sub_f₁ hw_e₁⟩, ⟨f_b, hfb, hSimp_mono he₁_sub_fb hw_e₁⟩⟩

  have hMidIff : ∀ z₀ ∈ S_all, ∀ w ∈ S_all,
      (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ S_all →
      (((1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ K₁.bdryCarrier) ↔
        ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁,
          z₀ ∈ zhSimplexCarrier K₁.n e₁ ∧ w ∈ zhSimplexCarrier K₁.n e₁) := by
    intro z₀ hz₀_S w hw_S hm_S
    have hz₀_X := hSall_sub_X z₀ hz₀_S
    have hw_X := hSall_sub_X w hw_S
    have hm_X := hSall_sub_X _ hm_S
    have hmem_inter : ((1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ K₁.bdryCarrier) ↔
        ((1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ S_all ∩ K₁.bdryCarrier) :=
      ⟨fun hb => ⟨hm_S, hb⟩, fun h => h.2⟩
    rw [hmem_inter, hBdryEq]
    change (∃ e₁ ∈ surf2BdryEdges K₁.n tris₁,
        (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • w ∈ zhSimplexCarrier K₁.n e₁) ↔ _
    refine exists_congr fun e₁ => and_congr_right fun _ => ?_
    constructor
    · intro hm_e₁
      refine ⟨⟨hz₀_X.1, hz₀_X.2.1, fun i hi => ?_⟩, ⟨hw_X.1, hw_X.2.1, fun i hi => ?_⟩⟩
      · have hm0 : (1 / 2 : ℝ) * z₀ i + (1 / 2 : ℝ) * w i = 0 := hm_e₁.2.2 i hi
        linarith [hz₀_X.1 i, hw_X.1 i]
      · have hm0 : (1 / 2 : ℝ) * z₀ i + (1 / 2 : ℝ) * w i = 0 := hm_e₁.2.2 i hi
        linarith [hz₀_X.1 i, hw_X.1 i]
    · rintro ⟨hz₀_e₁, hw_e₁⟩
      refine ⟨hm_X.1, hm_X.2.1, fun i hi => ?_⟩
      change (1 / 2 : ℝ) * z₀ i + (1 / 2 : ℝ) * w i = 0
      rw [hz₀_e₁.2.2 i hi, hw_e₁.2.2 i hi]
      ring

  have hMakeSimp3 : ∀ (a b c : Fin K₁.n) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
      β • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
      γ • (Pi.single c (1 : ℝ) : Fin K₁.n → ℝ) ∈ zhSimplexCarrier K₁.n {a, b, c} := by
    intro a b c α β γ hα hβ hγ hsum
    have hsingle_nonneg : ∀ (x i : Fin K₁.n), 0 ≤ (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) i := by
      intro x i
      rcases eq_or_ne i x with rfl | hne
      · rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne hne]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hα (hsingle_nonneg a i))
        (mul_nonneg hβ (hsingle_nonneg b i))) (mul_nonneg hγ (hsingle_nonneg c i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSum_single]
      linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2.1, Pi.single_eq_of_ne hi.2.2]

  have hSimp2 : ∀ {a b : Fin K₁.n} (hab : a ≠ b) {w : Fin K₁.n → ℝ},
      w ∈ zhSimplexCarrier K₁.n {a, b} →
      w a + w b = 1 ∧
      w = w a • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
          w b • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) := by
    intro a b hab w hw
    have hsum : w a + w b = 1 := by
      have hs := Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin K₁.n)))
        (fun i _ hi => hw.2.2 i hi)
      rw [Finset.sum_pair hab, hw.2.1] at hs
      exact hs
    refine ⟨hsum, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i a with rfl | hia
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne hab]
    · rcases eq_or_ne i b with rfl | hib
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]
      · have hnot : i ∉ ({a, b} : Finset (Fin K₁.n)) := by simp [hia, hib]
        simp [hw.2.2 i hnot, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]

  have hSimp3 : ∀ {a b c : Fin K₁.n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      {w : Fin K₁.n → ℝ},
      w ∈ zhSimplexCarrier K₁.n {a, b, c} →
      w a + w b + w c = 1 ∧
      w = w a • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
          w b • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
          w c • (Pi.single c (1 : ℝ) : Fin K₁.n → ℝ) := by
    intro a b c hab hac hbc w hw
    have hsum : w a + w b + w c = 1 := by
      have hs := Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin K₁.n)))
        (fun i _ hi => hw.2.2 i hi)
      have ha_not : a ∉ ({b, c} : Finset (Fin K₁.n)) := by simp [hab, hac]
      rw [Finset.sum_insert ha_not, Finset.sum_pair hbc, hw.2.1] at hs
      linarith
    refine ⟨hsum, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i a with rfl | hia
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac]
    · rcases eq_or_ne i b with rfl | hib
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbc]
      · rcases eq_or_ne i c with rfl | hic
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hbc.symm]
        · have hnot : i ∉ ({a, b, c} : Finset (Fin K₁.n)) := by simp [hia, hib, hic]
          simp [hw.2.2 i hnot, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic]

  refine ⟨⟨hBdryEq, hMidIff⟩, ?_⟩
  intro z₀ hz₀_Sall
  rcases hz₀_Sall with ⟨f₀, hf₀, hz₀_f₀⟩
  obtain ⟨hf₀_card, hf₀_sub, _⟩ := hTrisProps f₀ hf₀
  let S₀ : Finset (Fin K₁.n) := suppOf z₀
  obtain ⟨hS₀_ne, hz₀_S₀, hS₀_iff⟩ := hSupp_props hz₀_f₀
  have hS₀_f₀ : S₀ ⊆ f₀ := (hS₀_iff f₀).mp hz₀_f₀
  have hS₀_X : S₀ ⊆ X₀₁ := Finset.Subset.trans hS₀_f₀ hf₀_sub
  let U₀ : Set (Fin K₁.n → ℝ) :=
    {w : Fin K₁.n → ℝ | ∃ f ∈ tris₁, S₀ ⊆ f ∧ w ∈ zhSimplexCarrier K₁.n f}
  have hU₀_sub : U₀ ⊆ S_all := by
    rintro w ⟨f, hf, _, hw⟩
    exact ⟨f, hf, hw⟩

  have hTrap : ∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
      C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) → C ⊆ S_all → z₀ ∈ C → C ⊆ U₀ := by
    intro t₁ ht₁ C hC_tet hC_S hz₀_C
    let F₁ : Finset (Fin K₁.n) := zhTetFinset t₁ ∩ X₀₁
    have hC_F₁ : ∀ w ∈ C, w ∈ zhSimplexCarrier K₁.n F₁ := by
      intro w hw
      have hw_tet := hC_tet hw
      have hw_X := hSall_sub_X w (hC_S hw)
      refine ⟨hw_tet.1, hw_tet.2.1, fun i hi => ?_⟩
      rw [Finset.mem_inter, not_and_or] at hi
      rcases hi with hi_tet | hi_X
      · exact hw_tet.2.2 i hi_tet
      · exact hw_X.2.2 i hi_X
    have hS₀_F₁ : S₀ ⊆ F₁ := (hS₀_iff F₁).mp (hC_F₁ z₀ hz₀_C)
    have hF₁_pos : 1 ≤ F₁.card :=
      le_trans (Finset.card_pos.mpr hS₀_ne) (Finset.card_le_card hS₀_F₁)
    have hF₁_le4 : F₁.card ≤ 4 := by
      calc F₁.card ≤ (zhTetFinset t₁).card := Finset.card_le_card Finset.inter_subset_left
        _ = 4 := hTetCard t₁ ht₁
    have hF₁_ne4 : F₁.card ≠ 4 := by
      intro hc4
      have hEq : F₁ = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hTetCard t₁ ht₁]; exact le_of_eq hc4.symm)
      have hSub : zhTetFinset t₁ ⊆ X₀₁ := hEq ▸ Finset.inter_subset_right
      exact hNo4 t₁ ht₁ hSub
    have hF₁_cases : F₁.card = 1 ∨ F₁.card = 2 ∨ F₁.card = 3 := by omega
    have hEx_fold : ∃ f_old ∈ tris₁, F₁ ⊆ f_old := by
      rcases hF₁_cases with hc1 | hc2 | hc3
      · obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hc1
        have hv₁_X : v₁ ∈ X₀₁ :=
          Finset.inter_subset_right (hv₁_eq ▸ Finset.mem_singleton_self v₁)
        rw [← hVerts] at hv₁_X
        obtain ⟨f_old, hf_old, hv₁_f⟩ := (Finset.mem_filter.mp hv₁_X).2
        exact ⟨f_old, hf_old, hv₁_eq.symm ▸ Finset.singleton_subset_iff.mpr hv₁_f⟩
      · have hEdge : F₁ ∈ surf2Edges K₁.n tris₁ :=
          hNoChord F₁ hc2 Finset.inter_subset_right ⟨t₁, ht₁, Finset.inter_subset_left⟩
        obtain ⟨f_old, hf_old, hF₁_sub⟩ := (Finset.mem_filter.mp hEdge).2.2
        exact ⟨f_old, hf_old, hF₁_sub⟩
      · have hPow : F₁ ∈ (X₀₁.powersetCard 3).toList :=
          Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc3⟩)
        have hMem : F₁ ∈ tris₁ :=
          List.mem_filter.mpr ⟨hPow, decide_eq_true ⟨t₁, ht₁, Finset.inter_subset_left⟩⟩
        exact ⟨F₁, hMem, Finset.Subset.rfl⟩
    obtain ⟨f_old, hf_old, hF₁_sub⟩ := hEx_fold
    intro w hw
    exact ⟨f_old, hf_old, Finset.Subset.trans hS₀_F₁ hF₁_sub, hSimp_mono hF₁_sub (hC_F₁ w hw)⟩

  have hS₀_pos : 1 ≤ S₀.card := Finset.card_pos.mpr hS₀_ne
  have hS₀_le3 : S₀.card ≤ 3 := by
    calc S₀.card ≤ f₀.card := Finset.card_le_card hS₀_f₀
      _ = 3 := hf₀_card
  have hS₀_cases : S₀.card = 1 ∨ S₀.card = 2 ∨ S₀.card = 3 := by omega
  rcases hS₀_cases with hS1 | hS2 | hS3
  · left
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hS1
    have hx₀_X : x₀ ∈ X₀₁ := hS₀_X (hx₀_eq ▸ Finset.mem_singleton_self x₀)
    have hz₀_single : z₀ = Pi.single x₀ 1 := by
      have hz₀_x₀ : z₀ ∈ zhSimplexCarrier K₁.n {x₀} := hx₀_eq ▸ hz₀_S₀
      have hsum1 : z₀ x₀ = 1 := by
        have hs := Finset.sum_eq_single x₀
          (fun b _ hb => hz₀_x₀.2.2 b (by simp [hb]))
          (fun hx => False.elim (hx (Finset.mem_univ x₀)))
        linarith [hz₀_x₀.2.1]
      ext i
      rcases eq_or_ne i x₀ with rfl | hne
      · rw [Pi.single_eq_same]; exact hsum1
      · rw [Pi.single_eq_of_ne hne]
        exact hz₀_x₀.2.2 i (by simp [hne])
    refine ⟨x₀, hx₀_X, hz₀_single, fun t₁ ht₁ C hC_tet hC_S hz₀_C w hw => ?_⟩
    obtain ⟨f, hf, hS₀_f, hw_f⟩ := hTrap t₁ ht₁ C hC_tet hC_S hz₀_C hw
    rw [hx₀_eq, Finset.singleton_subset_iff] at hS₀_f
    exact ⟨f, hf, hS₀_f, hw_f⟩
  · obtain ⟨a, b, hab, hS₀_ab⟩ := Finset.card_eq_two.mp hS2
    have hza_pos : 0 < z₀ a := (hMemSupp z₀ a).mp (by change a ∈ S₀; rw [hS₀_ab]; simp)
    have hzb_pos : 0 < z₀ b := (hMemSupp z₀ b).mp (by change b ∈ S₀; rw [hS₀_ab]; simp)
    have hz₀_ab : z₀ ∈ zhSimplexCarrier K₁.n {a, b} := hS₀_ab ▸ hz₀_S₀
    obtain ⟨hz₀_sum, hz₀_decomp⟩ := hSimp2 hab hz₀_ab
    have hS₀_edge : S₀ ∈ surf2Edges K₁.n tris₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS2, f₀, hf₀, hS₀_f₀⟩
    have hBdryEdge_eq_S₀ : ∀ e₁ ∈ surf2BdryEdges K₁.n tris₁,
        z₀ ∈ zhSimplexCarrier K₁.n e₁ → e₁ = S₀ := by
      intro e₁ he₁_bdry hz₀_e₁
      have he₁_card : e₁.card = 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp he₁_bdry).1).2.1
      exact (Finset.eq_of_subset_of_card_le ((hS₀_iff e₁).mp hz₀_e₁)
        (by rw [he₁_card]; exact le_of_eq hS2.symm)).symm
    have hThirdVert : ∀ f ∈ tris₁, S₀ ⊆ f →
        ∃ c : Fin K₁.n, a ≠ c ∧ b ≠ c ∧ z₀ c = 0 ∧ f = {a, b, c} := by
      intro f hf hS₀_f
      have hcard_sdiff : (f \ S₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hS₀_f, (hTrisProps f hf).1, hS2]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hc_mem : c ∈ f \ S₀ := hc_eq ▸ Finset.mem_singleton_self c
      rcases Finset.mem_sdiff.mp hc_mem with ⟨_, hc_not_S₀⟩
      have hzc0 : z₀ c = 0 := hz₀_S₀.2.2 c hc_not_S₀
      rw [hS₀_ab] at hc_not_S₀
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not_S₀
      have hf_eq : f = {a, b, c} := by
        have hunion : f \ S₀ ∪ S₀ = f := Finset.sdiff_union_of_subset hS₀_f
        rw [hc_eq, hS₀_ab] at hunion
        ext x
        rw [← hunion]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact ⟨c, Ne.symm hc_not_S₀.1, Ne.symm hc_not_S₀.2, hzc0, hf_eq⟩
    let r₀ : ℝ := (1 / 3 : ℝ) * min (z₀ a) (z₀ b)
    have hr₀_pos : 0 < r₀ := by
      have hm : 0 < min (z₀ a) (z₀ b) := lt_min hza_pos hzb_pos
      dsimp only [r₀]; linarith
    have hr₀_a : 3 * r₀ ≤ z₀ a := by
      have hle : min (z₀ a) (z₀ b) ≤ z₀ a := min_le_left _ _
      dsimp only [r₀]; linarith
    have hr₀_b : 3 * r₀ ≤ z₀ b := by
      have hle : min (z₀ a) (z₀ b) ≤ z₀ b := min_le_right _ _
      dsimp only [r₀]; linarith
    let L_S : List (Finset (Fin K₁.n)) := tris₁.filter (fun f => decide (S₀ ⊆ f))
    have hLS_nodup : L_S.Nodup := hNodup.filter _
    have hLS_mem : ∀ f : Finset (Fin K₁.n), f ∈ L_S ↔ f ∈ tris₁ ∧ S₀ ⊆ f := by
      intro f
      simp [L_S]
    rcases hMult S₀ hS₀_edge with hlen1 | hlen2
    · right; right
      have hS₀_bdry : S₀ ∈ surf2BdryEdges K₁.n tris₁ :=
        Finset.mem_filter.mpr ⟨hS₀_edge, hlen1⟩
      obtain ⟨f₁, hLS_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hf₁_in : f₁ ∈ L_S := by change f₁ ∈ tris₁.filter _; rw [hLS_eq]; simp
      obtain ⟨hf₁_tris, hS₀_f₁⟩ := (hLS_mem f₁).mp hf₁_in
      obtain ⟨c, hac, hbc, hzc0, hf₁_abc⟩ := hThirdVert f₁ hf₁_tris hS₀_f₁
      let L₀ : (Fin K₁.n → ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun w => (w a, w c)
        map_add' := fun x y => by ext <;> simp
        map_smul' := fun r x => by ext <;> simp
      }
      let A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
        L₀.toAffineMap - AffineMap.const ℝ (Fin K₁.n → ℝ) (z₀ a, (0 : ℝ))
      have hA₀_eval : ∀ w : Fin K₁.n → ℝ, A₀ w = (w a - z₀ a, w c) := by
        intro w
        change L₀ w - (z₀ a, (0 : ℝ)) = _
        ext <;> simp [L₀]
      let Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        (z₀ a + p.1) • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
        (z₀ b - p.1 - p.2) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
        p.2 • (Pi.single c (1 : ℝ) : Fin K₁.n → ℝ)
      have hCont_Φ₀ : Continuous Φ₀ :=
        ((((continuous_const.add continuous_fst).smul continuous_const).add
          (((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const)).add
          (continuous_snd.smul continuous_const))
      refine ⟨U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap, hr₀_pos, hCont_Φ₀, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hA₀_eval, hzc0]; simp
      · dsimp only [Φ₀]
        simp only [add_zero, sub_zero, zero_smul]
        exact hz₀_decomp.symm
      · intro w hw
        rcases hw with ⟨f, hf, hS₀_f, hw_f⟩
        have hf_in : f ∈ tris₁.filter (fun f => decide (S₀ ⊆ f)) := (hLS_mem f).mpr ⟨hf, hS₀_f⟩
        rw [hLS_eq, List.mem_singleton] at hf_in
        have hw_abc : w ∈ zhSimplexCarrier K₁.n {a, b, c} := by rwa [← hf₁_abc, ← hf_in]
        obtain ⟨hw_sum, hw_decomp⟩ := hSimp3 hab hac hbc hw_abc
        rw [hA₀_eval]
        refine ⟨hw_abc.1 c, ?_⟩
        dsimp only [Φ₀]
        have h1 : z₀ a + (w a - z₀ a) = w a := by ring
        have h2 : z₀ b - (w a - z₀ a) - w c = w b := by linarith
        rw [h1, h2]
        exact hw_decomp.symm
      · intro p hp2_nonneg hp1 hp2
        rcases abs_lt.mp hp1 with ⟨hp1_lo, hp1_hi⟩
        rcases abs_lt.mp hp2 with ⟨hp2_lo, hp2_hi⟩
        have hΦ_abc : Φ₀ p ∈ zhSimplexCarrier K₁.n {a, b, c} :=
          hMakeSimp3 a b c (z₀ a + p.1) (z₀ b - p.1 - p.2) p.2
            (by linarith) (by linarith) hp2_nonneg (by linarith)
        have hΦ_U₀ : Φ₀ p ∈ U₀ :=
          ⟨f₁, hf₁_tris, hS₀_f₁, hf₁_abc.symm ▸ hΦ_abc⟩
        refine ⟨hΦ_U₀, ?_⟩
        rw [hA₀_eval]
        have hpa : Φ₀ p a = z₀ a + p.1 := by
          dsimp only [Φ₀]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac]
        have hpc : Φ₀ p c = p.2 := by
          dsimp only [Φ₀]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hbc.symm]
        rw [hpa, hpc]
        ext <;> dsimp <;> ring
      · intro w hw
        rcases hw with ⟨f, hf, hS₀_f, hw_f⟩
        have hf_in : f ∈ tris₁.filter (fun f => decide (S₀ ⊆ f)) := (hLS_mem f).mpr ⟨hf, hS₀_f⟩
        rw [hLS_eq, List.mem_singleton] at hf_in
        have hw_abc : w ∈ zhSimplexCarrier K₁.n {a, b, c} := by rwa [← hf₁_abc, ← hf_in]
        rw [hA₀_eval]
        dsimp only
        constructor
        · intro hwc0
          refine ⟨S₀, hS₀_bdry, hz₀_S₀, ⟨hw_abc.1, hw_abc.2.1, fun i hi => ?_⟩⟩
          rw [hS₀_ab] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases eq_or_ne i c with rfl | hic
          · exact hwc0
          · exact hw_abc.2.2 i (by simp [hi.1, hi.2, hic])
        · rintro ⟨e₁, he₁_bdry, hz₀_e₁, hw_e₁⟩
          have he₁_eq : e₁ = S₀ := hBdryEdge_eq_S₀ e₁ he₁_bdry hz₀_e₁
          rw [he₁_eq, hS₀_ab] at hw_e₁
          exact hw_e₁.2.2 c (by simp [hac.symm, hbc.symm])
    · right; left
      have hNoBdry : ¬ ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁, z₀ ∈ zhSimplexCarrier K₁.n e₁ := by
        rintro ⟨e₁, he₁_bdry, hz₀_e₁⟩
        have he₁_eq : e₁ = S₀ := hBdryEdge_eq_S₀ e₁ he₁_bdry hz₀_e₁
        have hlen1 : (tris₁.filter (fun f => decide (S₀ ⊆ f))).length = 1 := by
          rw [← he₁_eq]
          exact (Finset.mem_filter.mp he₁_bdry).2
        omega
      obtain ⟨f₁, f₂, hLS_eq⟩ := List.length_eq_two.mp hlen2
      have hnodup12 : ([f₁, f₂] : List (Finset (Fin K₁.n))).Nodup := hLS_eq ▸ hLS_nodup
      have hf12_ne : f₁ ≠ f₂ := by
        intro hEq
        rw [List.nodup_cons] at hnodup12
        exact hnodup12.1 (by simp [hEq])
      have hf₁_in : f₁ ∈ L_S := by change f₁ ∈ tris₁.filter _; rw [hLS_eq]; simp
      have hf₂_in : f₂ ∈ L_S := by change f₂ ∈ tris₁.filter _; rw [hLS_eq]; simp
      obtain ⟨hf₁_tris, hS₀_f₁⟩ := (hLS_mem f₁).mp hf₁_in
      obtain ⟨hf₂_tris, hS₀_f₂⟩ := (hLS_mem f₂).mp hf₂_in
      obtain ⟨c₁, hac₁, hbc₁, hzc₁0, hf₁_abc₁⟩ := hThirdVert f₁ hf₁_tris hS₀_f₁
      obtain ⟨c₂, hac₂, hbc₂, hzc₂0, hf₂_abc₂⟩ := hThirdVert f₂ hf₂_tris hS₀_f₂
      have hc12_ne : c₁ ≠ c₂ := by
        intro hEq
        apply hf12_ne
        rw [hf₁_abc₁, hf₂_abc₂, hEq]
      let L₀ : (Fin K₁.n → ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun w => (w a, w c₁ - w c₂)
        map_add' := fun x y => Prod.ext (by simp) (by simp; ring)
        map_smul' := fun r x => Prod.ext (by simp) (by simp; ring)
      }
      let A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
        L₀.toAffineMap - AffineMap.const ℝ (Fin K₁.n → ℝ) (z₀ a, (0 : ℝ))
      have hA₀_eval : ∀ w : Fin K₁.n → ℝ, A₀ w = (w a - z₀ a, w c₁ - w c₂) := by
        intro w
        change L₀ w - (z₀ a, (0 : ℝ)) = _
        ext <;> simp [L₀]
      let Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        (z₀ a + p.1) • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
        (z₀ b - p.1 - |p.2|) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
        max (0 : ℝ) p.2 • (Pi.single c₁ (1 : ℝ) : Fin K₁.n → ℝ) +
        max (0 : ℝ) (-p.2) • (Pi.single c₂ (1 : ℝ) : Fin K₁.n → ℝ)
      have hCont_Φ₀ : Continuous Φ₀ :=
        (((((continuous_const.add continuous_fst).smul continuous_const).add
          (((continuous_const.sub continuous_fst).sub continuous_snd.abs).smul continuous_const)).add
          ((continuous_const.max continuous_snd).smul continuous_const)).add
          ((continuous_const.max continuous_snd.neg).smul continuous_const))
      refine ⟨hNoBdry, U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap, hr₀_pos, hCont_Φ₀, ?_, ?_, ?_, ?_⟩
      · rw [hA₀_eval, hzc₁0, hzc₂0]; simp
      · dsimp only [Φ₀]
        simp only [add_zero, sub_zero, abs_zero, neg_zero, max_self, zero_smul]
        exact hz₀_decomp.symm
      · intro w hw
        rcases hw with ⟨f, hf, hS₀_f, hw_f⟩
        have hf_in : f ∈ tris₁.filter (fun f => decide (S₀ ⊆ f)) := (hLS_mem f).mpr ⟨hf, hS₀_f⟩
        rw [hLS_eq] at hf_in
        rcases List.mem_cons.mp hf_in with rfl | hf_in2
        · have hw_abc₁ : w ∈ zhSimplexCarrier K₁.n {a, b, c₁} := by rwa [← hf₁_abc₁]
          obtain ⟨hw_sum, hw_decomp⟩ := hSimp3 hab hac₁ hbc₁ hw_abc₁
          have hwc₂0 : w c₂ = 0 :=
            hw_abc₁.2.2 c₂ (by simp [hac₂.symm, hbc₂.symm, hc12_ne.symm])
          have hwc₁_nonneg : 0 ≤ w c₁ := hw_abc₁.1 c₁
          rw [hA₀_eval]
          dsimp only [Φ₀]
          rw [hwc₂0, sub_zero, abs_of_nonneg hwc₁_nonneg, max_eq_right hwc₁_nonneg,
            max_eq_left (by linarith : -w c₁ ≤ 0), zero_smul, add_zero]
          have h1 : z₀ a + (w a - z₀ a) = w a := by ring
          have h2 : z₀ b - (w a - z₀ a) - w c₁ = w b := by linarith
          rw [h1, h2]
          exact hw_decomp.symm
        · have hf_eq : f = f₂ := by simpa using hf_in2
          have hw_abc₂ : w ∈ zhSimplexCarrier K₁.n {a, b, c₂} := by rwa [← hf₂_abc₂, ← hf_eq]
          obtain ⟨hw_sum, hw_decomp⟩ := hSimp3 hab hac₂ hbc₂ hw_abc₂
          have hwc₁0 : w c₁ = 0 :=
            hw_abc₂.2.2 c₁ (by simp [hac₁.symm, hbc₁.symm, hc12_ne])
          have hwc₂_nonneg : 0 ≤ w c₂ := hw_abc₂.1 c₂
          rw [hA₀_eval]
          dsimp only [Φ₀]
          rw [hwc₁0, zero_sub, abs_of_nonpos (by linarith : -w c₂ ≤ 0), neg_neg,
            max_eq_left (by linarith : -w c₂ ≤ 0), max_eq_right hwc₂_nonneg, zero_smul, add_zero]
          have h1 : z₀ a + (w a - z₀ a) = w a := by ring
          have h2 : z₀ b - (w a - z₀ a) - w c₂ = w b := by linarith
          rw [h1, h2]
          exact hw_decomp.symm
      · intro p hp1 hp2
        rcases abs_lt.mp hp1 with ⟨hp1_lo, hp1_hi⟩
        rcases abs_lt.mp hp2 with ⟨hp2_lo, hp2_hi⟩
        have hΦ_U₀ : Φ₀ p ∈ U₀ := by
          by_cases hp2_sign : 0 ≤ p.2
          · have hΦ_eq : Φ₀ p =
                (z₀ a + p.1) • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
                (z₀ b - p.1 - p.2) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
                p.2 • (Pi.single c₁ (1 : ℝ) : Fin K₁.n → ℝ) := by
              dsimp only [Φ₀]
              rw [abs_of_nonneg hp2_sign, max_eq_right hp2_sign,
                max_eq_left (by linarith : -p.2 ≤ 0), zero_smul, add_zero]
            have hΦ_abc₁ : Φ₀ p ∈ zhSimplexCarrier K₁.n {a, b, c₁} := by
              rw [hΦ_eq]
              exact hMakeSimp3 a b c₁ (z₀ a + p.1) (z₀ b - p.1 - p.2) p.2
                (by linarith) (by linarith) hp2_sign (by linarith)
            exact ⟨f₁, hf₁_tris, hS₀_f₁, hf₁_abc₁.symm ▸ hΦ_abc₁⟩
          · have hp2_neg : p.2 ≤ 0 := le_of_not_ge hp2_sign
            have hΦ_eq : Φ₀ p =
                (z₀ a + p.1) • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
                (z₀ b - p.1 + p.2) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
                (-p.2) • (Pi.single c₂ (1 : ℝ) : Fin K₁.n → ℝ) := by
              dsimp only [Φ₀]
              rw [abs_of_nonpos hp2_neg, sub_neg_eq_add, max_eq_left hp2_neg,
                max_eq_right (by linarith : 0 ≤ -p.2), zero_smul, add_zero]
            have hΦ_abc₂ : Φ₀ p ∈ zhSimplexCarrier K₁.n {a, b, c₂} := by
              rw [hΦ_eq]
              exact hMakeSimp3 a b c₂ (z₀ a + p.1) (z₀ b - p.1 + p.2) (-p.2)
                (by linarith) (by linarith) (by linarith) (by linarith)
            exact ⟨f₂, hf₂_tris, hS₀_f₂, hf₂_abc₂.symm ▸ hΦ_abc₂⟩
        refine ⟨hΦ_U₀, ?_⟩
        rw [hA₀_eval]
        have hpa : Φ₀ p a = z₀ a + p.1 := by
          dsimp only [Φ₀]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac₁,
            Pi.single_eq_of_ne hac₂]
        have hpc₁ : Φ₀ p c₁ = max 0 p.2 := by
          dsimp only [Φ₀]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hac₁.symm, Pi.single_eq_of_ne hbc₁.symm,
            Pi.single_eq_of_ne hc12_ne]
        have hpc₂ : Φ₀ p c₂ = max 0 (-p.2) := by
          dsimp only [Φ₀]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hac₂.symm, Pi.single_eq_of_ne hbc₂.symm,
            Pi.single_eq_of_ne hc12_ne.symm]
        rw [hpa, hpc₁, hpc₂]
        ext
        · dsimp; ring
        · dsimp
          by_cases hp2_sign : 0 ≤ p.2
          · rw [max_eq_right hp2_sign, max_eq_left (by linarith : -p.2 ≤ 0), sub_zero]
          · rw [max_eq_left (le_of_not_ge hp2_sign),
              max_eq_right (by linarith : 0 ≤ -p.2), zero_sub, neg_neg]
  · right; left
    have hS₀_eq_f₀ : S₀ = f₀ := Finset.eq_of_subset_of_card_le hS₀_f₀ (by omega)
    have hS₀_mem : S₀ ∈ tris₁ := hS₀_eq_f₀ ▸ hf₀
    have hNoBdry : ¬ ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁, z₀ ∈ zhSimplexCarrier K₁.n e₁ := by
      rintro ⟨e₁, he₁_bdry, hz₀_e₁⟩
      have he₁_card : e₁.card = 2 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp he₁_bdry).1).2.1
      have hle : S₀.card ≤ e₁.card := Finset.card_le_card ((hS₀_iff e₁).mp hz₀_e₁)
      omega
    obtain ⟨a, b, c, hab, hac, hbc, hS₀_abc⟩ := Finset.card_eq_three.mp hS3
    have hza_pos : 0 < z₀ a := (hMemSupp z₀ a).mp (by change a ∈ S₀; rw [hS₀_abc]; simp)
    have hzb_pos : 0 < z₀ b := (hMemSupp z₀ b).mp (by change b ∈ S₀; rw [hS₀_abc]; simp)
    have hzc_pos : 0 < z₀ c := (hMemSupp z₀ c).mp (by change c ∈ S₀; rw [hS₀_abc]; simp)
    have hz₀_abc : z₀ ∈ zhSimplexCarrier K₁.n {a, b, c} := hS₀_abc ▸ hz₀_S₀
    obtain ⟨hz₀_sum, hz₀_decomp⟩ := hSimp3 hab hac hbc hz₀_abc
    let r₀ : ℝ := (1 / 3 : ℝ) * min (z₀ a) (min (z₀ b) (z₀ c))
    have hr₀_pos : 0 < r₀ := by
      have hm1 : 0 < min (z₀ b) (z₀ c) := lt_min hzb_pos hzc_pos
      have hm2 : 0 < min (z₀ a) (min (z₀ b) (z₀ c)) := lt_min hza_pos hm1
      dsimp only [r₀]; linarith
    have hr₀_a : 3 * r₀ ≤ z₀ a := by
      have hle : min (z₀ a) (min (z₀ b) (z₀ c)) ≤ z₀ a := min_le_left _ _
      dsimp only [r₀]; linarith
    have hr₀_b : 3 * r₀ ≤ z₀ b := by
      have hle : min (z₀ a) (min (z₀ b) (z₀ c)) ≤ z₀ b :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [r₀]; linarith
    have hr₀_c : 3 * r₀ ≤ z₀ c := by
      have hle : min (z₀ a) (min (z₀ b) (z₀ c)) ≤ z₀ c :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [r₀]; linarith
    let L₀ : (Fin K₁.n → ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun w => (w a, w b)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp
    }
    let A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
      L₀.toAffineMap - AffineMap.const ℝ (Fin K₁.n → ℝ) (z₀ a, z₀ b)
    have hA₀_eval : ∀ w : Fin K₁.n → ℝ, A₀ w = (w a - z₀ a, w b - z₀ b) := by
      intro w
      change L₀ w - (z₀ a, z₀ b) = _
      ext <;> simp [L₀]
    let Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
      (z₀ a + p.1) • (Pi.single a (1 : ℝ) : Fin K₁.n → ℝ) +
      (z₀ b + p.2) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) +
      (z₀ c - p.1 - p.2) • (Pi.single c (1 : ℝ) : Fin K₁.n → ℝ)
    have hCont_Φ₀ : Continuous Φ₀ :=
      ((((continuous_const.add continuous_fst).smul continuous_const).add
        ((continuous_const.add continuous_snd).smul continuous_const)).add
        (((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const))
    refine ⟨hNoBdry, U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap, hr₀_pos, hCont_Φ₀, ?_, ?_, ?_, ?_⟩
    · rw [hA₀_eval]; simp
    · dsimp only [Φ₀]
      simp only [add_zero, sub_zero]
      exact hz₀_decomp.symm
    · intro w hw
      rcases hw with ⟨f, hf, hS₀_f, hw_f⟩
      have hf_eq : f = S₀ :=
        (Finset.eq_of_subset_of_card_le hS₀_f (by rw [(hTrisProps f hf).1, hS3])).symm
      have hw_abc : w ∈ zhSimplexCarrier K₁.n {a, b, c} := by rwa [← hS₀_abc, ← hf_eq]
      obtain ⟨hw_sum, hw_decomp⟩ := hSimp3 hab hac hbc hw_abc
      rw [hA₀_eval]
      dsimp only [Φ₀]
      have h1 : z₀ a + (w a - z₀ a) = w a := by ring
      have h2 : z₀ b + (w b - z₀ b) = w b := by ring
      have h3 : z₀ c - (w a - z₀ a) - (w b - z₀ b) = w c := by linarith
      rw [h1, h2, h3]
      exact hw_decomp.symm
    · intro p hp1 hp2
      rcases abs_lt.mp hp1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_lt.mp hp2 with ⟨hp2_lo, hp2_hi⟩
      have hΦ_abc : Φ₀ p ∈ zhSimplexCarrier K₁.n {a, b, c} :=
        hMakeSimp3 a b c (z₀ a + p.1) (z₀ b + p.2) (z₀ c - p.1 - p.2)
          (by linarith) (by linarith) (by linarith) (by linarith)
      have hΦ_U₀ : Φ₀ p ∈ U₀ :=
        ⟨S₀, hS₀_mem, Finset.Subset.rfl, hS₀_abc.symm ▸ hΦ_abc⟩
      refine ⟨hΦ_U₀, ?_⟩
      rw [hA₀_eval]
      have hpa : Φ₀ p a = z₀ a + p.1 := by
        dsimp only [Φ₀]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac]
      have hpb : Φ₀ p b = z₀ b + p.2 := by
        dsimp only [Φ₀]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbc]
      rw [hpa, hpb]
      ext <;> dsimp <;> ring


theorem cut2ad_r3_rim_unfold_38_inj_and_right_inv : ∀ (q₀ : R3),
      q₀ ∈ closedCube3 1 →
      max (|q₀ 0|) (|q₀ 1|) ≤ 3 / 4 →
      (q₀ 2 = -(3 / 4 : ℝ) ∨ q₀ 2 = (3 / 4 : ℝ)) →
      let Ω : Set R3 :=
        {q : R3 | q ∈ closedCube3 1 ∧ (∀ i : Fin 3, |q i - q₀ i| < 1 / 16) ∧
          ((max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = q₀ 2) ∨
           (max (|q 0|) (|q 1|) = 3 / 4 ∧ 3 / 4 ≤ |q 2|))}
      cut2ad1UnfoldAff q₀ q₀ = (0, 0) ∧
      Set.InjOn (cut2ad1UnfoldAff q₀) Ω ∧
      ∃ Φ_inv : ℝ × ℝ → R3,
        Continuous Φ_inv ∧
        Φ_inv (0, 0) = q₀ ∧
        ∀ p : ℝ × ℝ, |p.1| < 1 / 16 → |p.2| < 1 / 16 →
          Φ_inv p ∈ closedCube3 1 ∧
          ((max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) ≤ 3 / 4 ∧
            ((Φ_inv p) 2 = -(3 / 4 : ℝ) ∨ (Φ_inv p) 2 = (3 / 4 : ℝ))) ∨
           (max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) = 3 / 4 ∧ 3 / 4 < |(Φ_inv p) 2|)) ∧
          cut2ad1UnfoldAff q₀ (Φ_inv p) = p :=
by
  intro q₀ _hq₀_cube hq₀_xy hq₀_z Ω
  have hq₀_0 : |q₀ 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq₀_xy
  have hq₀_1 : |q₀ 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq₀_xy
  let z₀ : ℝ := q₀ 2
  let ε_z : ℝ := if q₀ 2 = -(3 / 4 : ℝ) then 1 else -1
  let s₀ : ℝ := cut2ad1RimSign (q₀ 0)
  let s₁ : ℝ := cut2ad1RimSign (q₀ 1)

  have hε_cases : (z₀ = -(3 / 4 : ℝ) ∧ ε_z = 1) ∨ (z₀ = (3 / 4 : ℝ) ∧ ε_z = -1) := by
    rcases hq₀_z with hz | hz
    · left
      exact ⟨hz, by simp only [ε_z, hz, ↓reduceIte]⟩
    · right
      have hz_ne : q₀ 2 ≠ -(3 / 4 : ℝ) := by rw [hz]; norm_num
      exact ⟨hz, by simp only [ε_z, hz_ne, ↓reduceIte]⟩

  have hUnfold_eval : ∀ q : R3,
      cut2ad1UnfoldAff q₀ q = cut2ad1UnfoldLin q₀ q + (-(cut2ad1UnfoldLin q₀ q₀)) := by
    intro q
    unfold cut2ad1UnfoldAff
    rw [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply]

  have hUnfold0 : cut2ad1UnfoldAff q₀ q₀ = (0, 0) := by
    rw [hUnfold_eval q₀, add_neg_cancel]
    rfl

  have hUnfold_comp : ∀ q : R3,
      (cut2ad1UnfoldAff q₀ q).1 = (q 0 - q₀ 0) - ε_z * s₀ * (q 2 - z₀) ∧
      (cut2ad1UnfoldAff q₀ q).2 = (q 1 - q₀ 1) - ε_z * s₁ * (q 2 - z₀) := by
    intro q
    rw [hUnfold_eval q]
    rcases hq₀_z with hz | hz
    · have hε : ε_z = 1 := by simp only [ε_z, hz, ↓reduceIte]
      unfold cut2ad1UnfoldLin
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, s₀, s₁, z₀]
      simp only [hz, ↓reduceIte, hε, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      constructor <;> ring
    · have hz_ne : q₀ 2 ≠ -(3 / 4 : ℝ) := by rw [hz]; norm_num
      have hε : ε_z = -1 := by simp only [ε_z, hz_ne, ↓reduceIte]
      unfold cut2ad1UnfoldLin
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, s₀, s₁, z₀]
      simp only [hz_ne, ↓reduceIte, hε, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      constructor <;> ring

  have hFwdLe : ∀ (c v u : ℝ), |v| ≤ 3 / 4 → 0 ≤ u →
      cut2ad1RimSign c * (v + cut2ad1RimSign c * u) - 3 / 4 ≤ u := by
    intro c v u hv hu
    rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
    unfold cut2ad1RimSign
    split_ifs <;> linarith

  have hFwdEq : ∀ (c v u : ℝ), |v| = 3 / 4 → |v - c| < 1 / 16 →
      cut2ad1RimSign c * (v + cut2ad1RimSign c * u) - 3 / 4 = u := by
    intro c v u hv hd
    rcases abs_lt.mp hd with ⟨hd_lo, hd_hi⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4)).mp hv with rfl | rfl
    · have hc1 : 3 / 8 ≤ c := by linarith
      unfold cut2ad1RimSign
      simp only [hc1, ↓reduceIte]
      ring
    · have hc1 : ¬ (3 / 8 ≤ c) := by linarith
      have hc2 : c ≤ -(3 / 8 : ℝ) := by linarith
      unfold cut2ad1RimSign
      simp only [hc1, hc2, ↓reduceIte]
      ring

  have hRec_Ω : ∀ q ∈ Ω,
      let X := (cut2ad1UnfoldAff q₀ q).1 + q₀ 0
      let Y := (cut2ad1UnfoldAff q₀ q).2 + q₀ 1
      let u := max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4))
      q 0 = X - s₀ * u ∧ q 1 = Y - s₁ * u ∧ q 2 = z₀ - ε_z * u := by
    intro q hq
    dsimp only
    rcases hq with ⟨_, hq_dist, hq_str⟩
    let u₀ : ℝ := -ε_z * (q 2 - z₀)
    let X : ℝ := (cut2ad1UnfoldAff q₀ q).1 + q₀ 0
    let Y : ℝ := (cut2ad1UnfoldAff q₀ q).2 + q₀ 1
    obtain ⟨hU1, hU2⟩ := hUnfold_comp q
    have hX_eq : X = q 0 + s₀ * u₀ := by
      dsimp [X, u₀]; rw [hU1]; ring
    have hY_eq : Y = q 1 + s₁ * u₀ := by
      dsimp [Y, u₀]; rw [hU2]; ring
    have hq2_eq : q 2 = z₀ - ε_z * u₀ := by
      dsimp [u₀]
      rcases hε_cases with ⟨_, hε⟩ | ⟨_, hε⟩ <;> rw [hε] <;> ring
    have hu_eq : max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4)) = u₀ := by
      rcases hq_str with ⟨hq_xy, hq_z⟩ | ⟨hq_xy, hq_z⟩
      · have hu₀_zero : u₀ = 0 := by dsimp [u₀, z₀]; rw [hq_z]; ring
        have hq0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq_xy
        have hq1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq_xy
        have hle0 : s₀ * X - 3 / 4 ≤ 0 := by
          rw [hX_eq, hu₀_zero]
          exact hFwdLe (q₀ 0) (q 0) 0 hq0 le_rfl
        have hle1 : s₁ * Y - 3 / 4 ≤ 0 := by
          rw [hY_eq, hu₀_zero]
          exact hFwdLe (q₀ 1) (q 1) 0 hq1 le_rfl
        rw [hu₀_zero]
        exact le_antisymm (max_le le_rfl (max_le hle0 hle1)) (le_max_left _ _)
      · have hu₀_nonneg : 0 ≤ u₀ := by
          rcases abs_lt.mp (hq_dist 2) with ⟨hd2_lo, hd2_hi⟩
          rcases hε_cases with ⟨hz₀, hε⟩ | ⟨hz₀, hε⟩
          · have hq2_neg : q 2 < 0 := by change q 2 - z₀ < 1 / 16 at hd2_hi; linarith
            have habs2 : |q 2| = -q 2 := abs_of_neg hq2_neg
            dsimp [u₀]; rw [hz₀, hε]; linarith
          · have hq2_pos : 0 < q 2 := by change -(1 / 16 : ℝ) < q 2 - z₀ at hd2_lo; linarith
            have habs2 : |q 2| = q 2 := abs_of_pos hq2_pos
            dsimp [u₀]; rw [hz₀, hε]; linarith
        have hq0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) (le_of_eq hq_xy)
        have hq1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) (le_of_eq hq_xy)
        have hle0 : s₀ * X - 3 / 4 ≤ u₀ := by
          rw [hX_eq]
          exact hFwdLe (q₀ 0) (q 0) u₀ hq0 hu₀_nonneg
        have hle1 : s₁ * Y - 3 / 4 ≤ u₀ := by
          rw [hY_eq]
          exact hFwdLe (q₀ 1) (q 1) u₀ hq1 hu₀_nonneg
        have hUpper : max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4)) ≤ u₀ :=
          max_le hu₀_nonneg (max_le hle0 hle1)
        have hLower : u₀ ≤ max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4)) := by
          rcases max_choice (|q 0|) (|q 1|) with hm | hm
          · have hv0 : |q 0| = 3 / 4 := hm.symm.trans hq_xy
            have heq0 : s₀ * X - 3 / 4 = u₀ := by
              rw [hX_eq]
              exact hFwdEq (q₀ 0) (q 0) u₀ hv0 (hq_dist 0)
            rw [← heq0]
            exact le_trans (le_max_left _ _) (le_max_right 0 _)
          · have hv1 : |q 1| = 3 / 4 := hm.symm.trans hq_xy
            have heq1 : s₁ * Y - 3 / 4 = u₀ := by
              rw [hY_eq]
              exact hFwdEq (q₀ 1) (q 1) u₀ hv1 (hq_dist 1)
            rw [← heq1]
            exact le_trans (le_max_right _ _) (le_max_right 0 _)
        exact le_antisymm hUpper hLower
    change q 0 = X - s₀ * max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4)) ∧
      q 1 = Y - s₁ * max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4)) ∧
      q 2 = z₀ - ε_z * max 0 (max (s₀ * X - 3 / 4) (s₁ * Y - 3 / 4))
    rw [hu_eq]
    exact ⟨by linarith [hX_eq], by linarith [hY_eq], hq2_eq⟩

  have hInjΩ : Set.InjOn (cut2ad1UnfoldAff q₀) Ω := by
    intro q₁ hq₁ q₂ hq₂ hEq
    obtain ⟨h10, h11, h12⟩ := hRec_Ω q₁ hq₁
    obtain ⟨h20, h21, h22⟩ := hRec_Ω q₂ hq₂
    rw [hEq] at h10 h11 h12
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h10.trans h20.symm
    · exact h11.trans h21.symm
    · exact h12.trans h22.symm

  have hInvLt16 : ∀ (c d : ℝ), |c| ≤ 3 / 4 → |d| < 1 / 16 →
      cut2ad1RimSign c * (c + d) - 3 / 4 < 1 / 16 := by
    intro c d hc hd
    rcases abs_le.mp hc with ⟨hc_lo, hc_hi⟩
    rcases abs_lt.mp hd with ⟨hd_lo, hd_hi⟩
    unfold cut2ad1RimSign
    split_ifs <;> linarith

  have hInvAbsLe : ∀ (c d u : ℝ), |c| ≤ 3 / 4 → |d| < 1 / 16 → u < 1 / 16 →
      cut2ad1RimSign c * (c + d) - 3 / 4 ≤ u →
      |(c + d) - cut2ad1RimSign c * u| ≤ 3 / 4 := by
    intro c d u hc hd hu hle
    rcases abs_le.mp hc with ⟨hc_lo, hc_hi⟩
    rcases abs_lt.mp hd with ⟨hd_lo, hd_hi⟩
    rw [abs_le]
    unfold cut2ad1RimSign at hle ⊢
    split_ifs at hle ⊢ <;> constructor <;> linarith

  have hInvAbsEq : ∀ (c d u : ℝ), 0 < u →
      cut2ad1RimSign c * (c + d) - 3 / 4 = u →
      |(c + d) - cut2ad1RimSign c * u| = 3 / 4 := by
    intro c d u hu heq
    unfold cut2ad1RimSign at heq ⊢
    split_ifs at heq ⊢
    · have hval : (c + d) - 1 * u = 3 / 4 := by linarith
      rw [hval]; norm_num
    · have hval : (c + d) - (-1) * u = -(3 / 4 : ℝ) := by linarith
      rw [hval]; norm_num
    · exfalso; linarith

  let X_fn : ℝ × ℝ → ℝ := fun p => q₀ 0 + p.1
  let Y_fn : ℝ × ℝ → ℝ := fun p => q₀ 1 + p.2
  let u_fn : ℝ × ℝ → ℝ := fun p =>
    max 0 (max (s₀ * X_fn p - 3 / 4) (s₁ * Y_fn p - 3 / 4))
  let Φ_inv : ℝ × ℝ → R3 := fun p =>
    WithLp.toLp 2 (fun i : Fin 3 =>
      if i.val = 0 then X_fn p - s₀ * u_fn p
      else if i.val = 1 then Y_fn p - s₁ * u_fn p
      else z₀ - ε_z * u_fn p)
  have hΦ0 : ∀ p : ℝ × ℝ, (Φ_inv p) 0 = X_fn p - s₀ * u_fn p := fun _ => rfl
  have hΦ1 : ∀ p : ℝ × ℝ, (Φ_inv p) 1 = Y_fn p - s₁ * u_fn p := fun _ => rfl
  have hΦ2 : ∀ p : ℝ × ℝ, (Φ_inv p) 2 = z₀ - ε_z * u_fn p := fun _ => rfl

  have hCont_X : Continuous X_fn := continuous_const.add continuous_fst
  have hCont_Y : Continuous Y_fn := continuous_const.add continuous_snd
  have hCont_u : Continuous u_fn :=
    continuous_const.max
      (((continuous_const.mul hCont_X).sub continuous_const).max
        ((continuous_const.mul hCont_Y).sub continuous_const))
  have hCont_Φ : Continuous Φ_inv := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact hCont_X.sub (continuous_const.mul hCont_u)
    · dsimp; exact hCont_Y.sub (continuous_const.mul hCont_u)
    · dsimp; exact continuous_const.sub (continuous_const.mul hCont_u)

  have hΦ_zero : Φ_inv (0, 0) = q₀ := by
    have hu00 : u_fn (0, 0) = 0 := by
      have h0 : s₀ * X_fn (0, 0) - 3 / 4 ≤ 0 := by
        have hEqX : X_fn (0, 0) = q₀ 0 + s₀ * 0 := by dsimp [X_fn]; ring
        rw [hEqX]
        exact hFwdLe (q₀ 0) (q₀ 0) 0 hq₀_0 le_rfl
      have h1 : s₁ * Y_fn (0, 0) - 3 / 4 ≤ 0 := by
        have hEqY : Y_fn (0, 0) = q₀ 1 + s₁ * 0 := by dsimp [Y_fn]; ring
        rw [hEqY]
        exact hFwdLe (q₀ 1) (q₀ 1) 0 hq₀_1 le_rfl
      exact le_antisymm (max_le le_rfl (max_le h0 h1)) (le_max_left _ _)
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change (Φ_inv (0, 0)) 0 = q₀ 0
      rw [hΦ0, hu00]; dsimp [X_fn]; ring
    · change (Φ_inv (0, 0)) 1 = q₀ 1
      rw [hΦ1, hu00]; dsimp [Y_fn]; ring
    · change (Φ_inv (0, 0)) 2 = q₀ 2
      rw [hΦ2, hu00]; dsimp [z₀]; ring

  refine ⟨hUnfold0, hInjΩ, Φ_inv, hCont_Φ, hΦ_zero, ?_⟩
  intro p hp1 hp2
  let u : ℝ := u_fn p
  have hu_nonneg : 0 ≤ u := le_max_left _ _
  have ha0_lt16 : s₀ * X_fn p - 3 / 4 < 1 / 16 := hInvLt16 (q₀ 0) p.1 hq₀_0 hp1
  have ha1_lt16 : s₁ * Y_fn p - 3 / 4 < 1 / 16 := hInvLt16 (q₀ 1) p.2 hq₀_1 hp2
  have hu_lt16 : u < 1 / 16 := max_lt (by norm_num) (max_lt ha0_lt16 ha1_lt16)
  have ha0_le : s₀ * X_fn p - 3 / 4 ≤ u := le_trans (le_max_left _ _) (le_max_right 0 _)
  have ha1_le : s₁ * Y_fn p - 3 / 4 ≤ u := le_trans (le_max_right _ _) (le_max_right 0 _)
  have hAbs0 : |(Φ_inv p) 0| ≤ 3 / 4 := by
    rw [hΦ0]
    exact hInvAbsLe (q₀ 0) p.1 u hq₀_0 hp1 hu_lt16 ha0_le
  have hAbs1 : |(Φ_inv p) 1| ≤ 3 / 4 := by
    rw [hΦ1]
    exact hInvAbsLe (q₀ 1) p.2 u hq₀_1 hp2 hu_lt16 ha1_le
  have hMaxLe : max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) ≤ 3 / 4 := max_le hAbs0 hAbs1
  have hAbs2_eq : |(Φ_inv p) 2| = 3 / 4 + u := by
    rw [hΦ2]
    change |z₀ - ε_z * u| = 3 / 4 + u
    rcases hε_cases with ⟨hz₀, hε⟩ | ⟨hz₀, hε⟩
    · rw [hz₀, hε]
      have hneg : -(3 / 4 : ℝ) - 1 * u < 0 := by linarith
      rw [abs_of_neg hneg]; ring
    · rw [hz₀, hε]
      have hpos : 0 < (3 / 4 : ℝ) - (-1) * u := by linarith
      rw [abs_of_pos hpos]; ring
  have hCube : Φ_inv p ∈ closedCube3 1 := by
    intro i
    fin_cases i
    · change |(Φ_inv p) 0| ≤ 1; linarith
    · change |(Φ_inv p) 1| ≤ 1; linarith
    · change |(Φ_inv p) 2| ≤ 1; linarith
  have hStrat :
      (max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) ≤ 3 / 4 ∧
        ((Φ_inv p) 2 = -(3 / 4 : ℝ) ∨ (Φ_inv p) 2 = (3 / 4 : ℝ))) ∨
      (max (|(Φ_inv p) 0|) (|(Φ_inv p) 1|) = 3 / 4 ∧ 3 / 4 < |(Φ_inv p) 2|) := by
    rcases lt_or_eq_of_le hu_nonneg with hu_pos | hu_zero
    · right
      refine ⟨?_, by linarith⟩
      have hu_max : u = max (s₀ * X_fn p - 3 / 4) (s₁ * Y_fn p - 3 / 4) := by
        rcases max_choice 0 (max (s₀ * X_fn p - 3 / 4) (s₁ * Y_fn p - 3 / 4)) with h0 | hm
        · exfalso; change u = 0 at h0; linarith
        · exact hm
      rcases max_choice (s₀ * X_fn p - 3 / 4) (s₁ * Y_fn p - 3 / 4) with hm0 | hm1
      · have heq0 : s₀ * X_fn p - 3 / 4 = u := (hu_max.trans hm0).symm
        have habs0_eq : |(Φ_inv p) 0| = 3 / 4 := by
          rw [hΦ0]
          exact hInvAbsEq (q₀ 0) p.1 u hu_pos heq0
        exact le_antisymm hMaxLe (by rw [← habs0_eq]; exact le_max_left _ _)
      · have heq1 : s₁ * Y_fn p - 3 / 4 = u := (hu_max.trans hm1).symm
        have habs1_eq : |(Φ_inv p) 1| = 3 / 4 := by
          rw [hΦ1]
          exact hInvAbsEq (q₀ 1) p.2 u hu_pos heq1
        exact le_antisymm hMaxLe (by rw [← habs1_eq]; exact le_max_right _ _)
    · left
      refine ⟨hMaxLe, ?_⟩
      have hz_eq : (Φ_inv p) 2 = q₀ 2 := by
        rw [hΦ2]
        change z₀ - ε_z * u = q₀ 2
        rw [← hu_zero]
        dsimp [z₀]; ring
      rw [hz_eq]
      exact hq₀_z
  have hRightInv : cut2ad1UnfoldAff q₀ (Φ_inv p) = p := by
    obtain ⟨hC1, hC2⟩ := hUnfold_comp (Φ_inv p)
    ext
    · rw [hC1, hΦ0, hΦ2]
      change ((q₀ 0 + p.1 - s₀ * u) - q₀ 0) - ε_z * s₀ * ((z₀ - ε_z * u) - z₀) = p.1
      rcases hε_cases with ⟨_, hε⟩ | ⟨_, hε⟩ <;> rw [hε] <;> ring
    · rw [hC2, hΦ1, hΦ2]
      change ((q₀ 1 + p.2 - s₁ * u) - q₀ 1) - ε_z * s₁ * ((z₀ - ε_z * u) - z₀) = p.2
      rcases hε_cases with ⟨_, hε⟩ | ⟨_, hε⟩ <;> rw [hε] <;> ring
  exact ⟨hCube, hStrat, hRightInv⟩


theorem cut2ad_cap_rim_simplex_pullback_to_omega : ∀ (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ)
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (v' : Fin K'.n),
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let tris' := fc1SurfTris K' (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref)
      Set.InjOn E_box₁ (closedCube3 1) →
      (∀ q ∈ closedCube3 1, E_box₁ q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4) →
      IsPolyCellPartition (closedCube3 1) cells_E₁ →
      (∀ q₁ ∈ closedCube3 1, ∀ q₂ ∈ closedCube3 1,
        dist (E_box₁ q₁) (E_box₁ q₂) < δ_surg → ∀ i : Fin 3, |q₁ i - q₂ i| < 1 / 16) →
      (∀ f' ∈ tris',
        (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
        (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos)) →
      (∀ t' ∈ K'.tets,
        (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
          (E_box₁ '' closedCube3 (15 / 16))).Nonempty →
        (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_surg) ∧
        ∃ H ∈ cells_E₁,
          let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
            B_H (ι_ref z) ∈ polyCellSet H ∧ E_box₁ (B_H (ι_ref z)) = ι_ref z) →
      ι_ref (Pi.single v' 1) ∈ D_neg ∪ D_pos →
      ∃ q₀ ∈ closedCube3 1,
        max (|q₀ 0|) (|q₀ 1|) ≤ 3 / 4 ∧
        (q₀ 2 = -(3 / 4 : ℝ) ∨ q₀ 2 = (3 / 4 : ℝ)) ∧
        E_box₁ q₀ = ι_ref (Pi.single v' 1) ∧
        ∀ f' ∈ tris', v' ∈ f' →
          ∃ H ∈ cells_E₁, ∀ z ∈ zhSimplexCarrier K'.n f',
            let q := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref z)
            q ∈ closedCube3 1 ∧
            E_box₁ q = ι_ref z ∧
            (∀ i : Fin 3, |q i - q₀ i| < 1 / 16) ∧
            ((max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = q₀ 2) ∨
             (max (|q 0|) (|q 1|) = 3 / 4 ∧ 3 / 4 ≤ |q 2|)) :=
by
  intro K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁ δ_surg K' ι_ref v'
    S_all A_open D_neg D_pos tris'
    hInj hSall hPart hUnif hTris hTetPull hv'_D
  let z₀ : Fin K₁.n → ℝ := ι_ref (Pi.single v' 1)
  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier K'.n s₁ ⊆ zhSimplexCarrier K'.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs1 => hi (hsub hs1))⟩
  have hSingle_mem : ∀ (s : Finset (Fin K'.n)) (x : Fin K'.n), x ∈ s →
      Pi.single x (1 : ℝ) ∈ zhSimplexCarrier K'.n s := by
    intro s x hxs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases hix : i = x
      · subst hix; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne hix]
    · rw [Finset.sum_eq_single x (fun b _ hb => Pi.single_eq_of_ne hb 1)
        (fun hx => False.elim (hx (Finset.mem_univ x))), Pi.single_eq_same]
    · have hne : i ≠ x := by rintro rfl; exact hi hxs
      exact Pi.single_eq_of_ne hne 1
  have hBary_expand : ∀ (s : Finset (Fin K'.n)) (z : Fin K'.n → ℝ),
      z ∈ zhSimplexCarrier K'.n s →
      (∑ u ∈ s, z u = 1) ∧ ι_ref z = ∑ u ∈ s, z u • ι_ref (Pi.single u 1) := by
    intro s z hz
    have hsum : ∑ u ∈ s, z u = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hz.2.2 u hu)]
      exact hz.2.1
    have hz_eq : z = ∑ u ∈ s, z u • Pi.single u (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single j
          (fun u _ huj => by
            have hju : j ≠ u := Ne.symm huj
            rw [Pi.single_eq_of_ne hju, mul_zero])
          (fun hjs => False.elim (hjs hj)),
          Pi.single_eq_same, mul_one]
      · rw [hz.2.2 j hj]
        symm
        refine Finset.sum_eq_zero (fun u hu => ?_)
        have hju : j ≠ u := fun h => hj (h ▸ hu)
        rw [Pi.single_eq_of_ne hju, mul_zero]
    refine ⟨hsum, ?_⟩
    calc ι_ref z = ι_ref (∑ u ∈ s, z u • Pi.single u (1 : ℝ)) := congrArg ι_ref hz_eq
      _ = ∑ u ∈ s, z u • ι_ref (Pi.single u (1 : ℝ)) := by simp only [map_sum, map_smul]
  have hex_q₀ : ∃ q₀ ∈ closedCube3 1,
      max (|q₀ 0|) (|q₀ 1|) ≤ 3 / 4 ∧
      (q₀ 2 = -(3 / 4 : ℝ) ∨ q₀ 2 = (3 / 4 : ℝ)) ∧
      E_box₁ q₀ = z₀ := by
    rcases hv'_D with ⟨q₀, ⟨hq₀_cube, hq₀_xy, hq₀_z⟩, hq₀_E⟩ | ⟨q₀, ⟨hq₀_cube, hq₀_xy, hq₀_z⟩, hq₀_E⟩
    · exact ⟨q₀, hq₀_cube, hq₀_xy, Or.inl hq₀_z, hq₀_E⟩
    · exact ⟨q₀, hq₀_cube, hq₀_xy, Or.inr hq₀_z, hq₀_E⟩
  obtain ⟨q₀, hq₀_cube, hq₀_xy, hq₀_z, hq₀_E⟩ := hex_q₀
  have hq₀_15 : q₀ ∈ closedCube3 (15 / 16) := by
    intro i
    fin_cases i
    · change |q₀ 0| ≤ 15 / 16
      linarith [le_max_left (|q₀ 0|) (|q₀ 1|), hq₀_xy]
    · change |q₀ 1| ≤ 15 / 16
      linarith [le_max_right (|q₀ 0|) (|q₀ 1|), hq₀_xy]
    · change |q₀ 2| ≤ 15 / 16
      rcases hq₀_z with hneg | hpos
      · rw [hneg]; norm_num
      · rw [hpos]; norm_num
  have hz₀_15 : z₀ ∈ E_box₁ '' closedCube3 (15 / 16) := ⟨q₀, hq₀_15, hq₀_E⟩
  refine ⟨q₀, hq₀_cube, hq₀_xy, hq₀_z, hq₀_E, ?_⟩
  intro f' hf' hv'_f
  obtain ⟨⟨t', ht', hf'_sub⟩, hf'_str⟩ := hTris f' hf'
  have hv'_simp : Pi.single v' (1 : ℝ) ∈ zhSimplexCarrier K'.n f' := hSingle_mem f' v' hv'_f
  have hv'_tet_simp : Pi.single v' (1 : ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
    hSimp_mono hf'_sub hv'_simp
  have hv'_tet : v' ∈ zhTetFinset t' := hf'_sub hv'_f
  have hNonempty : (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
      (E_box₁ '' closedCube3 (15 / 16))).Nonempty :=
    ⟨z₀, Set.mem_image_of_mem ι_ref hv'_tet_simp, hz₀_15⟩
  obtain ⟨hDiam, H, hH, hBH⟩ := hTetPull t' ht' hNonempty
  refine ⟨H, hH, fun z hz => ?_⟩
  dsimp only
  let q : R3 := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref z)
  obtain ⟨hq_cell, hq_E⟩ : q ∈ polyCellSet H ∧ E_box₁ q = ι_ref z :=
    hBH z (hSimp_mono hf'_sub hz)
  have hq_cube : q ∈ closedCube3 1 := by
    rw [hPart.2.2]
    exact ⟨H, hH, hq_cell⟩
  obtain ⟨hsum_z, hlin_z⟩ := hBary_expand f' z hz
  have hz_ball : ι_ref z ∈ Metric.ball z₀ δ_surg := by
    rw [hlin_z]
    refine (convex_ball z₀ δ_surg).sum_mem (fun u _ => hz.1 u) hsum_z (fun u hu => ?_)
    exact Metric.mem_ball.mpr (hDiam u (hf'_sub hu) v' hv'_tet)
  have hdist_q : dist (E_box₁ q) (E_box₁ q₀) < δ_surg := by
    rw [hq_E, hq₀_E]
    exact Metric.mem_ball.mp hz_ball
  have hq_close : ∀ i : Fin 3, |q i - q₀ i| < 1 / 16 :=
    hUnif q hq_cube q₀ hq₀_cube hdist_q
  have hz_img : ι_ref z ∈ ι_ref '' zhSimplexCarrier K'.n f' := Set.mem_image_of_mem ι_ref hz
  have hz₀_img : z₀ ∈ ι_ref '' zhSimplexCarrier K'.n f' := Set.mem_image_of_mem ι_ref hv'_simp
  refine ⟨hq_cube, hq_E, hq_close, ?_⟩
  rcases hf'_str with h_wall | h_dneg | h_dpos
  · rcases h_wall hz_img with ⟨hz_Sall, hz_notA⟩
    rw [← hq_E] at hz_Sall hz_notA
    have hm_eq : max (|q 0|) (|q 1|) = 3 / 4 := (hSall q hq_cube).mp hz_Sall
    have hz_ge : 3 / 4 ≤ |q 2| := by
      by_contra hnot_ge
      exact hz_notA ⟨q, ⟨hq_cube, hm_eq, lt_of_not_ge hnot_ge⟩, rfl⟩
    exact Or.inr ⟨hm_eq, hz_ge⟩
  · have hq₀_dneg : E_box₁ q₀ ∈ D_neg := by
      rw [hq₀_E]
      exact h_dneg hz₀_img
    rcases hq₀_dneg with ⟨q_v, ⟨hqv_cube, _, hqv_z⟩, hqv_E⟩
    have hqv_eq : q_v = q₀ := hInj hqv_cube hq₀_cube hqv_E
    have hq_dneg : E_box₁ q ∈ D_neg := by
      rw [hq_E]
      exact h_dneg hz_img
    rcases hq_dneg with ⟨q', ⟨hq'_cube, hq'_xy, hq'_z⟩, hq'_E⟩
    have hq'_eq : q' = q := hInj hq'_cube hq_cube hq'_E
    subst hqv_eq hq'_eq
    exact Or.inl ⟨hq'_xy, hq'_z.trans hqv_z.symm⟩
  · have hq₀_dpos : E_box₁ q₀ ∈ D_pos := by
      rw [hq₀_E]
      exact h_dpos hz₀_img
    rcases hq₀_dpos with ⟨q_v, ⟨hqv_cube, _, hqv_z⟩, hqv_E⟩
    have hqv_eq : q_v = q₀ := hInj hqv_cube hq₀_cube hqv_E
    have hq_dpos : E_box₁ q ∈ D_pos := by
      rw [hq_E]
      exact h_dpos hz_img
    rcases hq_dpos with ⟨q', ⟨hq'_cube, hq'_xy, hq'_z⟩, hq'_E⟩
    have hq'_eq : q' = q := hInj hq'_cube hq_cube hq'_E
    subst hqv_eq hq'_eq
    exact Or.inl ⟨hq'_xy, hq'_z.trans hqv_z.symm⟩


theorem cut2ad_star_avoidance_and_link_transfer_engine : (∀ (K' : ZHCombMan3) (N₁ : ℕ) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
       (tris : List (Finset (Fin K'.n))) (v' : Fin K'.n)
       (S_cone : Set (ℝ × ℝ)) (r₀ : ℝ) (γ : ℝ × ℝ → (Fin N₁ → ℝ)),
      Set.InjOn ι_ref K'.carrier →
      (∀ f' ∈ tris, ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      v' ∈ surf2Verts K'.n tris →
      0 < r₀ →
      ContinuousAt γ (0, 0) →
      γ (0, 0) = ι_ref (Pi.single v' 1) →
      (∀ p : ℝ × ℝ, p ∈ S_cone → |p.1| < r₀ → |p.2| < r₀ →
        γ p ∈ ι_ref '' surf2Carrier K'.n tris) →
      ∃ r_v : ℝ, 0 < r_v ∧ r_v ≤ r₀ ∧
        ∀ p : ℝ × ℝ, p ∈ S_cone → |p.1| < r_v → |p.2| < r_v →
          ∃ z ∈ {z : Fin K'.n → ℝ | ∃ f' ∈ tris, v' ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'},
            ι_ref z = γ p) ∧
    (∀ (K' : ZHCombMan3) (N₁ : ℕ) (B₁ : Set (Fin N₁ → ℝ))
       (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
      IsFC1CombMan3 K' →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.bdryCarrier = B₁ →
      (∀ v' : Fin K'.n,
        (∃ f'_b : Finset (Fin K'.n), K'.isBdryFace f'_b ∧ v' ∈ f'_b) ↔
          ι_ref (Pi.single v' 1) ∈ B₁) ∧
      (∀ v' u' : Fin K'.n, v' ≠ u' →
        (∃ t' ∈ K'.tets, ({v', u'} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
        ((∃ f'_b : Finset (Fin K'.n), K'.isBdryFace f'_b ∧ ({v', u'} : Finset (Fin K'.n)) ⊆ f'_b) ↔
          ι_ref ((1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u' 1) ∈ B₁))) ∧
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (v u : Fin N),
      v ≠ u →
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length =
        (lkEdges.filter (fun s => decide (u ∈ s))).length ∧
      (({v, u} : Finset (Fin N)) ∈ surf2Edges N tris ↔
        (v ∈ surf2Verts N tris ∧ u ∈ lkVerts)) ∧
      (({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris ↔
        (v ∈ surf2Verts N tris ∧ u ∈ lkVerts ∧
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1))) ∧
    (∀ (N : ℕ) (tris₁ tris₂ : List (Finset (Fin N))) (v : Fin N),
      tris₁.Nodup →
      tris₂.Nodup →
      (∀ f : Finset (Fin N), v ∈ f → (f ∈ tris₁ ↔ f ∈ tris₂)) →
      let lk₁ := (tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let V₁ := Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s)
      let lk₂ := (tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let V₂ := Finset.univ.filter (fun u => ∃ s ∈ lk₂, u ∈ s)
      (∀ e : Finset (Fin N), v ∈ e →
        (e ∈ surf2BdryEdges N tris₁ ↔ e ∈ surf2BdryEdges N tris₂)) ∧
      (IsSimpleGraphConn V₁ lk₁ ↔ IsSimpleGraphConn V₂ lk₂) ∧
      ((V₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).card =
       (V₂.filter (fun u => (lk₂.filter (fun s => decide (u ∈ s))).length = 1)).card) ∧
      (∀ u : Fin N,
        (u ∈ V₁ ↔ u ∈ V₂) ∧
        (lk₁.filter (fun s => decide (u ∈ s))).length =
          (lk₂.filter (fun s => decide (u ∈ s))).length)) :=
by
  have hSimpMono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hsub hs₁))⟩
  have hSingleMem : ∀ {n : ℕ} (x : Fin n) (s : Finset (Fin n)),
      (Pi.single x (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s ↔ x ∈ s := by
    intro n x s
    constructor
    · intro hx
      by_contra hxs
      have h0 : (Pi.single x (1 : ℝ) : Fin n → ℝ) x = 0 := hx.2.2 x hxs
      rw [Pi.single_eq_same] at h0
      norm_num at h0
    · intro hxs
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hix : i = x
        · subst hix; rw [Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hix]
      · rw [Finset.sum_eq_single x
          (fun b _ hbx => by rw [Pi.single_eq_of_ne hbx])
          (fun hx => False.elim (hx (Finset.mem_univ x)))]
        rw [Pi.single_eq_same]
      · intro i hi
        have hix : i ≠ x := by rintro rfl; exact hi hxs
        rw [Pi.single_eq_of_ne hix]
  have hConj1 : ∀ (K' : ZHCombMan3) (N₁ : ℕ) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
       (tris : List (Finset (Fin K'.n))) (v' : Fin K'.n)
       (S_cone : Set (ℝ × ℝ)) (r₀ : ℝ) (γ : ℝ × ℝ → (Fin N₁ → ℝ)),
      Set.InjOn ι_ref K'.carrier →
      (∀ f' ∈ tris, ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      v' ∈ surf2Verts K'.n tris →
      0 < r₀ →
      ContinuousAt γ (0, 0) →
      γ (0, 0) = ι_ref (Pi.single v' 1) →
      (∀ p : ℝ × ℝ, p ∈ S_cone → |p.1| < r₀ → |p.2| < r₀ →
        γ p ∈ ι_ref '' surf2Carrier K'.n tris) →
      ∃ r_v : ℝ, 0 < r_v ∧ r_v ≤ r₀ ∧
        ∀ p : ℝ × ℝ, p ∈ S_cone → |p.1| < r_v → |p.2| < r_v →
          ∃ z ∈ {z : Fin K'.n → ℝ | ∃ f' ∈ tris, v' ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'},
            ι_ref z = γ p := by
    intro K' N₁ ι_ref tris v' S_cone r₀ γ hInj hSubTet hv' hr₀ hContAt hγ0 hLand
    have hSimpComp : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
      intro s
      let K_box : Set (Fin K'.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hBoxComp : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosedSimp : IsClosed (zhSimplexCarrier K'.n s) := by
        have hEq : zhSimplexCarrier K'.n s =
            ((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
              {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1}) ∩
              (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq]
        refine ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
          (isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
            continuous_const)).inter (isClosed_iInter (fun i => ?_))
        by_cases hi : i ∈ s
        · have hUniv : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hUniv]
          exact isClosed_univ
        · have hZero : {w : Fin K'.n → ℝ | i ∉ s → w i = 0} = {w : Fin K'.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZero]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hBoxComp hClosedSimp ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin K'.n, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    let tris_opp : Finset (Finset (Fin K'.n)) :=
      (tris.filter (fun f' => decide (v' ∉ f'))).toFinset
    let K_opp : Set (Fin K'.n → ℝ) := ⋃ f' ∈ tris_opp, zhSimplexCarrier K'.n f'
    have hComp_opp : IsCompact K_opp :=
      tris_opp.isCompact_biUnion (fun f' _ => hSimpComp f')
    have hClosed_img : IsClosed (ι_ref '' K_opp) :=
      (hComp_opp.image ι_ref.continuous_of_finiteDimensional).isClosed
    obtain ⟨f'_0, hf'_0, hv'_f0⟩ := (Finset.mem_filter.mp hv').2
    obtain ⟨t'_0, ht'_0, hf0_sub⟩ := hSubTet f'_0 hf'_0
    have hv'_carr : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier :=
      ⟨t'_0, ht'_0, (hSingleMem v' (zhTetFinset t'_0)).mpr (hf0_sub hv'_f0)⟩
    have hKopp_carr : K_opp ⊆ K'.carrier := by
      intro z hz
      simp only [K_opp, Set.mem_iUnion] at hz
      rcases hz with ⟨f', hf'_opp, hz_f'⟩
      have hf'_filt : f' ∈ tris.filter (fun f'' => decide (v' ∉ f'')) :=
        List.mem_toFinset.mp hf'_opp
      have hf'_tris : f' ∈ tris := (List.mem_filter.mp hf'_filt).1
      obtain ⟨t', ht', hf'_sub⟩ := hSubTet f' hf'_tris
      exact ⟨t', ht', hSimpMono hf'_sub hz_f'⟩
    have hγ0_not_opp : γ (0, 0) ∈ (ι_ref '' K_opp)ᶜ := by
      rintro ⟨z, hz_opp, hιz⟩
      have hz_carr : z ∈ K'.carrier := hKopp_carr hz_opp
      have hι_eq : ι_ref z = ι_ref (Pi.single v' 1) := hιz.trans hγ0
      have hz_eq : z = Pi.single v' (1 : ℝ) := hInj hz_carr hv'_carr hι_eq
      simp only [K_opp, Set.mem_iUnion] at hz_opp
      rcases hz_opp with ⟨f', hf'_opp, hz_f'⟩
      have hf'_filt := List.mem_toFinset.mp hf'_opp
      have hv'_not : v' ∉ f' := of_decide_eq_true (List.mem_filter.mp hf'_filt).2
      have hzv0 : z v' = 0 := hz_f'.2.2 v' hv'_not
      rw [hz_eq, Pi.single_eq_same] at hzv0
      norm_num at hzv0
    have hOpen_compl : IsOpen (ι_ref '' K_opp)ᶜ := hClosed_img.isOpen_compl
    have hMem_nhds : γ ⁻¹' (ι_ref '' K_opp)ᶜ ∈ nhds ((0, 0) : ℝ × ℝ) :=
      hContAt.preimage_mem_nhds (hOpen_compl.mem_nhds hγ0_not_opp)
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hMem_nhds
    refine ⟨min r₀ δ, lt_min hr₀ hδ, min_le_left r₀ δ, ?_⟩
    intro p hp_cone hp1 hp2
    have hp1_r0 : |p.1| < r₀ := lt_of_lt_of_le hp1 (min_le_left r₀ δ)
    have hp2_r0 : |p.2| < r₀ := lt_of_lt_of_le hp2 (min_le_left r₀ δ)
    obtain ⟨z, ⟨f', hf'_tris, hz_f'⟩, hιz⟩ := hLand p hp_cone hp1_r0 hp2_r0
    have hp_ball : p ∈ Metric.ball ((0, 0) : ℝ × ℝ) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      exact max_lt (lt_of_lt_of_le hp1 (min_le_right r₀ δ))
        (lt_of_lt_of_le hp2 (min_le_right r₀ δ))
    have hγp_not_opp : γ p ∉ ι_ref '' K_opp := hBall hp_ball
    have hz_zh : z ∈ zhSimplexCarrier K'.n f' := hz_f'
    have hv'_in : v' ∈ f' := by
      by_contra hv'_not
      have hf'_opp : f' ∈ tris_opp :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf'_tris, decide_eq_true hv'_not⟩)
      have hz_opp : z ∈ K_opp := Set.mem_biUnion hf'_opp hz_zh
      exact hγp_not_opp ⟨z, hz_opp, hιz⟩
    exact ⟨z, ⟨f', hf'_tris, hv'_in, hz_zh⟩, hιz⟩
  have hConj2 : ∀ (K' : ZHCombMan3) (N₁ : ℕ) (B₁ : Set (Fin N₁ → ℝ))
       (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
      IsFC1CombMan3 K' →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.bdryCarrier = B₁ →
      (∀ v' : Fin K'.n,
        (∃ f'_b : Finset (Fin K'.n), K'.isBdryFace f'_b ∧ v' ∈ f'_b) ↔
          ι_ref (Pi.single v' 1) ∈ B₁) ∧
      (∀ v' u' : Fin K'.n, v' ≠ u' →
        (∃ t' ∈ K'.tets, ({v', u'} : Finset (Fin K'.n)) ⊆ zhTetFinset t') →
        ((∃ f'_b : Finset (Fin K'.n), K'.isBdryFace f'_b ∧ ({v', u'} : Finset (Fin K'.n)) ⊆ f'_b) ↔
          ι_ref ((1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u' 1) ∈ B₁)) := by
    intro K' N₁ B₁ ι_ref hFC1 hInj hB₁
    have hBdrySub : K'.bdryCarrier ⊆ K'.carrier := by
      rintro w ⟨f'_b, hfb, hw_fb⟩
      have hlen : (K'.tets.filter (fun t => decide (f'_b ⊆ zhTetFinset t))).length = 1 := hfb.2
      cases hL : K'.tets.filter (fun t => decide (f'_b ⊆ zhTetFinset t)) with
      | nil =>
        rw [hL] at hlen
        simp at hlen
      | cons t' tl =>
        have ht'_filt : t' ∈ K'.tets.filter (fun t => decide (f'_b ⊆ zhTetFinset t)) := by
          rw [hL]
          exact List.Mem.head tl
        rcases List.mem_filter.mp ht'_filt with ⟨ht'_tets, hsub_dec⟩
        exact ⟨t', ht'_tets, hSimpMono (of_decide_eq_true hsub_dec) hw_fb⟩
    have hBdryPull : ∀ z ∈ K'.carrier, z ∈ K'.bdryCarrier ↔ ι_ref z ∈ B₁ := by
      intro z hz
      constructor
      · intro hz_b
        rw [← hB₁]
        exact Set.mem_image_of_mem ι_ref hz_b
      · intro hιz
        rw [← hB₁] at hιz
        rcases hιz with ⟨w, hw_b, hEq⟩
        have hw_c : w ∈ K'.carrier := hBdrySub hw_b
        have hwz : w = z := hInj hw_c hz hEq
        rwa [← hwz]
    refine ⟨?_, ?_⟩
    · intro v'
      obtain ⟨t', ht', hv'_t'⟩ := hFC1.2.2.2.1 v'
      have hz_c : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier :=
        ⟨t', ht', (hSingleMem v' (zhTetFinset t')).mpr hv'_t'⟩
      rw [← hBdryPull _ hz_c]
      constructor
      · rintro ⟨f'_b, hfb, hv'_fb⟩
        exact ⟨f'_b, hfb, (hSingleMem v' f'_b).mpr hv'_fb⟩
      · rintro ⟨f'_b, hfb, hz_fb⟩
        exact ⟨f'_b, hfb, (hSingleMem v' f'_b).mp hz_fb⟩
    · intro v' u' hvu ⟨t', ht', hpair_t'⟩
      let m : Fin K'.n → ℝ :=
        (1 / 2 : ℝ) • Pi.single v' (1 : ℝ) + (1 / 2 : ℝ) • Pi.single u' (1 : ℝ)
      have hMidMem : ∀ s : Finset (Fin K'.n),
          m ∈ zhSimplexCarrier K'.n s ↔ ({v', u'} : Finset (Fin K'.n)) ⊆ s := by
        intro s
        constructor
        · intro hm
          have hv'_s : v' ∈ s := by
            by_contra hnot
            have hm0 : m v' = 0 := hm.2.2 v' hnot
            have hmv : m v' = 1 / 2 := by
              dsimp [m]
              rw [Pi.single_eq_same, Pi.single_eq_of_ne hvu]
              norm_num
            linarith
          have hu'_s : u' ∈ s := by
            by_contra hnot
            have hm0 : m u' = 0 := hm.2.2 u' hnot
            have hmu : m u' = 1 / 2 := by
              dsimp [m]
              rw [Pi.single_eq_of_ne hvu.symm, Pi.single_eq_same]
              norm_num
            linarith
          exact Finset.insert_subset_iff.mpr ⟨hv'_s, Finset.singleton_subset_iff.mpr hu'_s⟩
        · intro hsub
          have hv'_s : v' ∈ s := hsub (Finset.mem_insert_self v' {u'})
          have hu'_s : u' ∈ s :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u'))
          have h1 := (hSingleMem v' s).mpr hv'_s
          have h2 := (hSingleMem u' s).mpr hu'_s
          refine ⟨?_, ?_, ?_⟩
          · intro i
            have hi1 := h1.1 i
            have hi2 := h2.1 i
            dsimp [m]
            linarith
          · dsimp [m]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1.2.1, h2.2.1]
            norm_num
          · intro i hi
            dsimp [m]
            rw [h1.2.2 i hi, h2.2.2 i hi]
            norm_num
      have hm_c : m ∈ K'.carrier := ⟨t', ht', (hMidMem (zhTetFinset t')).mpr hpair_t'⟩
      change (∃ f'_b : Finset (Fin K'.n), K'.isBdryFace f'_b ∧ ({v', u'} : Finset (Fin K'.n)) ⊆ f'_b) ↔
        ι_ref m ∈ B₁
      rw [← hBdryPull m hm_c]
      constructor
      · rintro ⟨f'_b, hfb, hsub⟩
        exact ⟨f'_b, hfb, (hMidMem f'_b).mpr hsub⟩
      · rintro ⟨f'_b, hfb, hm_fb⟩
        exact ⟨f'_b, hfb, (hMidMem f'_b).mp hm_fb⟩
  have hConj3 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v u : Fin N),
      v ≠ u →
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length =
        (lkEdges.filter (fun s => decide (u ∈ s))).length ∧
      (({v, u} : Finset (Fin N)) ∈ surf2Edges N tris ↔
        (v ∈ surf2Verts N tris ∧ u ∈ lkVerts)) ∧
      (({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris ↔
        (v ∈ surf2Verts N tris ∧ u ∈ lkVerts ∧
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)) := by
    intro N tris v u hvu lkEdges lkVerts
    have hPairSub : ∀ f : Finset (Fin N),
        ({v, u} : Finset (Fin N)) ⊆ f ↔ (u ∈ f \ {v} ∧ v ∈ f) := by
      intro f
      constructor
      · intro hsub
        have hv_f : v ∈ f := hsub (Finset.mem_insert_self v {u})
        have hu_f : u ∈ f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hu_ne : u ∉ ({v} : Finset (Fin N)) := by
          intro hmem
          exact hvu (Finset.mem_singleton.mp hmem).symm
        exact ⟨Finset.mem_sdiff.mpr ⟨hu_f, hu_ne⟩, hv_f⟩
      · rintro ⟨hu_sd, hv_f⟩
        have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_sd).1
        exact Finset.insert_subset_iff.mpr ⟨hv_f, Finset.singleton_subset_iff.mpr hu_f⟩
    have hLen : (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length =
        (lkEdges.filter (fun s => decide (u ∈ s))).length := by
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr (fun f _ => ?_))
      rw [Function.comp_apply, Bool.eq_iff_iff, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact hPairSub f
    have hEdge : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris ↔
        (v ∈ surf2Verts N tris ∧ u ∈ lkVerts) := by
      simp only [surf2Edges, surf2Verts, lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, f, hf_tris, hsub⟩
        rcases (hPairSub f).mp hsub with ⟨hu_sd, hv_f⟩
        exact ⟨⟨f, hf_tris, hv_f⟩, ⟨f \ {v}, ⟨f, ⟨hf_tris, hv_f⟩, rfl⟩, hu_sd⟩⟩
      · rintro ⟨_, s, ⟨f, ⟨hf_tris, hv_f⟩, rfl⟩, hu_sd⟩
        exact ⟨Finset.card_pair hvu, f, hf_tris, (hPairSub f).mpr ⟨hu_sd, hv_f⟩⟩
    have hBdry : ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris ↔
        (v ∈ surf2Verts N tris ∧ u ∈ lkVerts ∧
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      rw [surf2BdryEdges, Finset.mem_filter, hEdge, hLen, and_assoc]
    exact ⟨hLen, hEdge, hBdry⟩
  have hConj4 : ∀ (N : ℕ) (tris₁ tris₂ : List (Finset (Fin N))) (v : Fin N),
      tris₁.Nodup →
      tris₂.Nodup →
      (∀ f : Finset (Fin N), v ∈ f → (f ∈ tris₁ ↔ f ∈ tris₂)) →
      let lk₁ := (tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let V₁ := Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s)
      let lk₂ := (tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let V₂ := Finset.univ.filter (fun u => ∃ s ∈ lk₂, u ∈ s)
      (∀ e : Finset (Fin N), v ∈ e →
        (e ∈ surf2BdryEdges N tris₁ ↔ e ∈ surf2BdryEdges N tris₂)) ∧
      (IsSimpleGraphConn V₁ lk₁ ↔ IsSimpleGraphConn V₂ lk₂) ∧
      ((V₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).card =
       (V₂.filter (fun u => (lk₂.filter (fun s => decide (u ∈ s))).length = 1)).card) ∧
      (∀ u : Fin N,
        (u ∈ V₁ ↔ u ∈ V₂) ∧
        (lk₁.filter (fun s => decide (u ∈ s))).length =
          (lk₂.filter (fun s => decide (u ∈ s))).length) := by
    intro N tris₁ tris₂ v hNod₁ hNod₂ hStarEq
    let lk₁ := (tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let V₁ := Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s)
    let lk₂ := (tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let V₂ := Finset.univ.filter (fun u => ∃ s ∈ lk₂, u ∈ s)
    have hPerm_inc : (tris₁.filter (fun f => decide (v ∈ f))).Perm
        (tris₂.filter (fun f => decide (v ∈ f))) := by
      rw [List.perm_ext_iff_of_nodup (hNod₁.filter _) (hNod₂.filter _)]
      intro f
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨hf, hvf⟩ => ⟨(hStarEq f hvf).mp hf, hvf⟩,
             fun ⟨hf, hvf⟩ => ⟨(hStarEq f hvf).mpr hf, hvf⟩⟩
    have hPerm_lk : lk₁.Perm lk₂ := hPerm_inc.map (fun f => f \ {v})
    have h4d : ∀ u : Fin N,
        (u ∈ V₁ ↔ u ∈ V₂) ∧
        (lk₁.filter (fun s => decide (u ∈ s))).length =
          (lk₂.filter (fun s => decide (u ∈ s))).length := by
      intro u
      refine ⟨?_, (hPerm_lk.filter (fun s => decide (u ∈ s))).length_eq⟩
      simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs, hus⟩ => ⟨s, hPerm_lk.mem_iff.mp hs, hus⟩,
             fun ⟨s, hs, hus⟩ => ⟨s, hPerm_lk.mem_iff.mpr hs, hus⟩⟩
    have hV_eq : V₁ = V₂ := Finset.ext (fun u => (h4d u).1)
    have h4c : (V₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).card =
        (V₂.filter (fun u => (lk₂.filter (fun s => decide (u ∈ s))).length = 1)).card := by
      refine congrArg Finset.card (Finset.ext (fun u => ?_))
      simp only [Finset.mem_filter]
      rw [(h4d u).1, (h4d u).2]
    have h4b : IsSimpleGraphConn V₁ lk₁ ↔ IsSimpleGraphConn V₂ lk₂ := by
      have hRel : (fun a b : Fin N => ∃ c ∈ lk₁, a ∈ c ∧ b ∈ c) =
          (fun a b : Fin N => ∃ c ∈ lk₂, a ∈ c ∧ b ∈ c) := by
        funext a b
        exact propext ⟨fun ⟨c, hc, hab⟩ => ⟨c, hPerm_lk.mem_iff.mp hc, hab⟩,
                       fun ⟨c, hc, hab⟩ => ⟨c, hPerm_lk.mem_iff.mpr hc, hab⟩⟩
      unfold IsSimpleGraphConn
      rw [hV_eq, hRel]
    have h4a : ∀ e : Finset (Fin N), v ∈ e →
        (e ∈ surf2BdryEdges N tris₁ ↔ e ∈ surf2BdryEdges N tris₂) := by
      intro e hve
      have hEdgeEq : e ∈ surf2Edges N tris₁ ↔ e ∈ surf2Edges N tris₂ := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc, f, hf, hsub⟩ => ⟨hc, f, (hStarEq f (hsub hve)).mp hf, hsub⟩,
               fun ⟨hc, f, hf, hsub⟩ => ⟨hc, f, (hStarEq f (hsub hve)).mpr hf, hsub⟩⟩
      have hPerm_e : (tris₁.filter (fun f => decide (e ⊆ f))).Perm
          (tris₂.filter (fun f => decide (e ⊆ f))) := by
        rw [List.perm_ext_iff_of_nodup (hNod₁.filter _) (hNod₂.filter _)]
        intro f
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨hf, hsub⟩ => ⟨(hStarEq f (hsub hve)).mp hf, hsub⟩,
               fun ⟨hf, hsub⟩ => ⟨(hStarEq f (hsub hve)).mpr hf, hsub⟩⟩
      simp only [surf2BdryEdges, Finset.mem_filter]
      rw [hEdgeEq, hPerm_e.length_eq]
    exact ⟨h4a, h4b, h4c, h4d⟩
  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem cut2ad_proper_surf_star_charts_and_rim_links : FC1SACFFlatLinkEngine →
    (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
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
    Cut2AD1FlatHalfLinkEngine →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (σ_attach α_mid δ_surg : ℝ)
      (E_box₁ : R3 → (Fin K₁.n → ℝ))
      (u_box : R3 → ℝ)
      (cells_E₁ : List PolyCell3)
      (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
      (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2AD1ScaleAndCellSpec W₁₁ t₀ r₃ c₁ K₁ ι_K₁ X₀₁ σ_attach α_mid
        E_box₁ u_box cells_E₁ t_of_cell₁ δ_surg →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      Cut2AD1ClosedFaceAndFullnessSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
        δ_surg K' ι_K' ι_ref →
      Cut2AD1LinksAndBdrySpec K₁ X₀₁ E_box₁ K' T_K'_m T_K'_p ι_ref :=
by
  intro hFlatInt hTwoRegCyc hFlatHalf
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    hSlice₁ hIso₁ hScale hArrSpec hCF

  let tris₁ := fc1SurfTris K₁ X₀₁
  let S_all := surf2Carrier K₁.n tris₁
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris_ref := fc1SurfTris K' X₀_ref
  let tris' := fc1SurfTris K' X₀'

  have hSurfTrisProps : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)),
      (fc1SurfTris M X).Nodup ∧
      ∀ f ∈ fc1SurfTris M X, f.card = 3 ∧ f ⊆ X ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
    intro M X
    refine ⟨(Finset.nodup_toList _).filter _, ?_⟩
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hf_pow, hf_tet⟩
    rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hf_sub, hf_card⟩
    exact ⟨hf_card, hf_sub, of_decide_eq_true hf_tet⟩

  obtain ⟨hNodup_1, hTrisProps_1⟩ := hSurfTrisProps K₁ X₀₁
  obtain ⟨hNodup_ref, hTrisProps_ref⟩ := hSurfTrisProps K' X₀_ref
  obtain ⟨hNodup_p, hTrisProps_p⟩ := hSurfTrisProps K' X₀'

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs1 => hi (hsub hs1))⟩

  have hSum_single : ∀ {n : ℕ} (x : Fin n),
      (∑ i : Fin n, (Pi.single x (1 : ℝ) : Fin n → ℝ) i) = 1 := by
    intro n x
    rw [Finset.sum_eq_single x (fun b _ hb => Pi.single_eq_of_ne hb 1)
      (fun hx => False.elim (hx (Finset.mem_univ x))), Pi.single_eq_same]

  have hSingle_mem_simp : ∀ {n : ℕ} (x : Fin n) (s : Finset (Fin n)),
      (Pi.single x (1 : ℝ) ∈ zhSimplexCarrier n s) ↔ x ∈ s := by
    intro n x s
    constructor
    · intro hx
      by_contra hnx
      have h0 : (Pi.single x (1 : ℝ) : Fin n → ℝ) x = 0 := hx.2.2 x hnx
      rw [Pi.single_eq_same] at h0
      norm_num at h0
    · intro hxs
      refine ⟨fun i => ?_, hSum_single x, fun i hi => ?_⟩
      · by_cases hix : i = x
        · subst hix; rw [Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hix]
      · have hne : i ≠ x := by rintro rfl; exact hi hxs
        exact Pi.single_eq_of_ne hne 1

  have hMid_mem_pair : ∀ {n : ℕ} (v u : Fin n),
      (1 / 2 : ℝ) • Pi.single v (1 : ℝ) + (1 / 2 : ℝ) • Pi.single u (1 : ℝ) ∈
        zhSimplexCarrier n {v, u} := by
    intro n v u
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hv : 0 ≤ (Pi.single v (1 : ℝ) : Fin n → ℝ) i := by
        by_cases h : i = v
        · subst h; rw [Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne h]
      have hu : 0 ≤ (Pi.single u (1 : ℝ) : Fin n → ℝ) i := by
        by_cases h : i = u
        · subst h; rw [Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne h]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hSum_single]
      norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2]

  obtain ⟨_, _, _, _, _, hFC1_K1, _, _, _,
      _, _, _, _, hDisj_ms1, hDisj_ps1, hBdry_K1,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hVerts_1, _, hNo4_1, hNoChord_1, hBdryVert_1, hBdryEdge_1, hBdrySub_1,
      ⟨_, _, _, hTwoSided_1⟩, hMult_1, hLinks_1⟩ := id hSlice₁

  have hNotBdry_1 : ∀ f ∈ tris₁, ¬ K₁.isBdryFace f := fun f hf => (hTwoSided_1 f hf).1

  obtain ⟨_, _, _, _, _, _, _, hCont_Ebox, hInj_Ebox, hEbox_int, _, _, _, hEbox_Sall, _⟩ :=
    id hIso₁.2.2.1
  have hPart_E1 : IsPolyCellPartition (closedCube3 1) cells_E₁ := hIso₁.2.2.2.1

  obtain ⟨_, _, _, _, _, _, _, _, _, _, hScale_unif⟩ := id hScale

  obtain ⟨hFC1_K', _, _, _, _, _, _, hInj_ref, _, hImg_bdry,
      _, _, _, _, _, _, hBdry_K', _, _, hImg_Smid, _, _, hTetSub, _⟩ := id hArrSpec

  obtain ⟨hVerts_ref, _, hNoChord_ref, hMem_ref, hCarr_ref, hMem_p, hEdge_p, hSplit_ref,
      hVerts_p, _, hNoChord_p, hCarr_p, _, hCellPull, _⟩ := id hCF

  obtain ⟨hAvoidEngine, hBdryLiftEngine, hLkDegEngine, hPermEngine⟩ :=
    cut2ad_star_avoidance_and_link_transfer_engine

  obtain ⟨hVertBdry_K', hEdgeBdry_K'⟩ :=
    hBdryLiftEngine K' K₁.n K₁.bdryCarrier ι_ref hFC1_K' hInj_ref hImg_bdry

  obtain ⟨⟨hSall_bdry, hMid_bdry⟩, hStrata_1⟩ :=
    cut2ad_ambient_proper_star_sections_and_bdry_iff K₁ X₀₁
      hFC1_K1.2.2.1 hVerts_1 hNo4_1 hNoChord_1 hBdryVert_1 hBdryEdge_1 hNotBdry_1 hMult_1

  have hBdryFace_sub_tet : ∀ {M : ZHCombMan3} {f_b : Finset (Fin M.n)},
      M.isBdryFace f_b → ∃ t ∈ M.tets, f_b ⊆ zhTetFinset t := by
    intro M f_b hfb
    have hpos : 0 < (M.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length := by
      rw [hfb.2]; decide
    obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos hpos
    rcases List.mem_filter.mp ht with ⟨ht_mem, hf_sub⟩
    exact ⟨t, ht_mem, of_decide_eq_true hf_sub⟩

  
  have hMemFilter : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α},
      a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := by
    intro α p inst s a
    letI : DecidablePred p := inst
    exact Finset.mem_filter

  have hPreLinks : ∀ v' ∈ X₀_ref,
      let lkEdges := (tris_ref.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges K'.n tris_ref, v' ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges K'.n tris_ref, v' ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ v' ∈ f_b) →
        ∃ e ∈ surf2BdryEdges K'.n tris_ref, v' ∈ e) ∧
      (∀ u ∈ lkVerts,
        ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ ({v', u} : Finset (Fin K'.n)) ⊆ f_b) ↔
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)) := by
    intro v' hv'_ref
    dsimp only
    have hv'_verts : v' ∈ surf2Verts K'.n tris_ref := by rwa [hVerts_ref]
    let z₀ : Fin K₁.n → ℝ := ι_ref (Pi.single v' 1)
    have hz₀_Sall : z₀ ∈ S_all := by
      have hv'_unfold : v' ∈ cut2adX0Ref K₁ X₀₁ K' ι_ref := hv'_ref
      unfold cut2adX0Ref at hv'_unfold
      exact (hMemFilter.mp hv'_unfold).2
    let coneSetOf : Bool → Set (ℝ × ℝ) := fun b_quad =>
      if b_quad then {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} else {p : ℝ × ℝ | 0 ≤ p.2}
    let coneBdryOf : Bool → Set (ℝ × ℝ) := fun b_quad =>
      if b_quad then {p : ℝ × ℝ | (p.1 = 0 ∧ 0 ≤ p.2) ∨ (p.2 = 0 ∧ 0 ≤ p.1)}
      else {p : ℝ × ℝ | p.2 = 0}
    have hUnifiedChart :
        ((¬ ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁, z₀ ∈ zhSimplexCarrier K₁.n e₁) ∧
          ∃ (U₀ : Set (Fin K₁.n → ℝ)) (A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ))
            (Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ)) (r₀ : ℝ),
            U₀ ⊆ S_all ∧
            (∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
              C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) → C ⊆ S_all → z₀ ∈ C → C ⊆ U₀) ∧
            0 < r₀ ∧ Continuous Φ₀ ∧ A₀ z₀ = (0, 0) ∧ Φ₀ (0, 0) = z₀ ∧
            (∀ w ∈ U₀, Φ₀ (A₀ w) = w) ∧
            (∀ p : ℝ × ℝ, |p.1| < r₀ → |p.2| < r₀ → Φ₀ p ∈ U₀ ∧ A₀ (Φ₀ p) = p)) ∨
        (∃ (b_quad : Bool) (U₀ : Set (Fin K₁.n → ℝ)) (A₀ : (Fin K₁.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ))
            (Φ₀ : ℝ × ℝ → (Fin K₁.n → ℝ)) (r₀ : ℝ),
            U₀ ⊆ S_all ∧
            (∀ t₁ ∈ K₁.tets, ∀ C : Set (Fin K₁.n → ℝ),
              C ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) → C ⊆ S_all → z₀ ∈ C → C ⊆ U₀) ∧
            0 < r₀ ∧ Continuous Φ₀ ∧ A₀ z₀ = (0, 0) ∧ Φ₀ (0, 0) = z₀ ∧
            (∀ w ∈ U₀, A₀ w ∈ coneSetOf b_quad ∧ Φ₀ (A₀ w) = w) ∧
            (∀ p : ℝ × ℝ, p ∈ coneSetOf b_quad → |p.1| < r₀ → |p.2| < r₀ →
              Φ₀ p ∈ U₀ ∧ A₀ (Φ₀ p) = p) ∧
            (∀ w ∈ U₀, A₀ w ∈ coneBdryOf b_quad ↔
              ∃ e₁ ∈ surf2BdryEdges K₁.n tris₁,
                z₀ ∈ zhSimplexCarrier K₁.n e₁ ∧ w ∈ zhSimplexCarrier K₁.n e₁)) := by
      rcases hStrata_1 z₀ hz₀_Sall with ⟨x₀, hx₀, hz₀_eq, hTrap_x₀⟩ | hInt | hHalf
      · have hx₀_verts : x₀ ∈ surf2Verts K₁.n tris₁ := by rwa [hVerts_1]
        obtain ⟨hConn_x₀, hBdry_x₀, hInt_x₀⟩ := hLinks_1 x₀ hx₀
        obtain ⟨hHatInt, hHatBdry⟩ :=
          cut2ad_proper_vertex_link_cycle_or_path_hat_section hTwoRegCyc K₁.n tris₁ x₀
            hNodup_1 (fun f hf => (hTrisProps_1 f hf).1) hx₀_verts hConn_x₀
        let U_x₀ : Set (Fin K₁.n → ℝ) :=
          {w : Fin K₁.n → ℝ | ∃ f ∈ tris₁, x₀ ∈ f ∧ w ∈ zhSimplexCarrier K₁.n f}
        have hUx₀_sub : U_x₀ ⊆ S_all := by
          rintro w ⟨f, hf, _, hw⟩
          exact ⟨f, hf, hw⟩
        by_cases hExB : ∃ e ∈ surf2BdryEdges K₁.n tris₁, x₀ ∈ e
        · obtain ⟨L, Φ, hCΦ, hL0, hΦ0, hLw, hΦp, hBdryIff⟩ := hHatBdry (hBdry_x₀ hExB)
          right
          refine ⟨true, U_x₀, L.toAffineMap, Φ, 1 / 4, hUx₀_sub, hTrap_x₀, by norm_num, hCΦ,
            ?_, ?_, ?_, ?_, ?_⟩
          · change L z₀ = (0, 0); rw [hz₀_eq]; exact hL0
          · rw [hz₀_eq]; exact hΦ0
          · intro w hw
            obtain ⟨h1, h2, h3⟩ := hLw w hw
            exact ⟨⟨h1, h2⟩, h3⟩
          · intro p hp hp1 hp2
            exact hΦp p hp.1 hp.2 hp1 hp2
          · intro w hw
            change ((L w).1 = 0 ∧ 0 ≤ (L w).2) ∨ ((L w).2 = 0 ∧ 0 ≤ (L w).1) ↔ _
            rw [hBdryIff w hw]
            refine exists_congr fun e₁ => and_congr_right fun _ => and_congr_left fun _ => ?_
            rw [hz₀_eq]
            exact (hSingle_mem_simp x₀ e₁).symm
        · obtain ⟨L, Φ, hCΦ, hL0, hΦ0, hLw, hΦp⟩ := hHatInt (hInt_x₀ hExB)
          left
          refine ⟨?_, U_x₀, L.toAffineMap, Φ, 1 / 4, hUx₀_sub, hTrap_x₀, by norm_num, hCΦ,
            ?_, ?_, hLw, hΦp⟩
          · rintro ⟨e₁, he₁, hz₀_e₁⟩
            rw [hz₀_eq, hSingle_mem_simp] at hz₀_e₁
            exact hExB ⟨e₁, he₁, hz₀_e₁⟩
          · change L z₀ = (0, 0); rw [hz₀_eq]; exact hL0
          · rw [hz₀_eq]; exact hΦ0
      · exact Or.inl hInt
      · rcases hHalf with ⟨U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap₀, hr₀, hCΦ₀, hA₀0, hΦ₀0,
          hAw₀, hΦp₀, hBdryIff₀⟩
        right
        refine ⟨false, U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap₀, hr₀, hCΦ₀, hA₀0, hΦ₀0,
          fun w hw => ⟨(hAw₀ w hw).1, (hAw₀ w hw).2⟩,
          fun p hp hp1 hp2 => hΦp₀ p hp hp1 hp2, hBdryIff₀⟩

    let Star_ref : Set (Fin K'.n → ℝ) :=
      {z : Fin K'.n → ℝ | ∃ f' ∈ tris_ref, v' ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'}
    have hStar_sub_carr : Star_ref ⊆ K'.carrier := by
      rintro z ⟨f', hf', _, hz⟩
      obtain ⟨_, _, t', ht', hf'_sub⟩ := hTrisProps_ref f' hf'
      exact ⟨t', ht', hSimp_mono hf'_sub hz⟩
    have hLkVert_props : ∀ u : Fin K'.n,
        (∃ s ∈ (tris_ref.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'}), u ∈ s) →
        v' ≠ u ∧
        (∃ f' ∈ tris_ref, ({v', u} : Finset (Fin K'.n)) ⊆ f') ∧
        (∃ t' ∈ K'.tets, ({v', u} : Finset (Fin K'.n)) ⊆ zhTetFinset t') := by
      intro u ⟨s, hs, hus⟩
      rcases List.mem_map.mp hs with ⟨f', hf'_filt, rfl⟩
      rcases List.mem_filter.mp hf'_filt with ⟨hf'_mem, hv'_dec⟩
      have hv'_f : v' ∈ f' := of_decide_eq_true hv'_dec
      rcases Finset.mem_sdiff.mp hus with ⟨hu_f, hu_ne⟩
      have hvu_ne : v' ≠ u := fun hEq => hu_ne (Finset.mem_singleton.mpr hEq.symm)
      have hpair_f : ({v', u} : Finset (Fin K'.n)) ⊆ f' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxu
        · exact hv'_f
        · exact (Finset.mem_singleton.mp hxu) ▸ hu_f
      obtain ⟨_, _, t', ht', hf'_sub⟩ := hTrisProps_ref f' hf'_mem
      exact ⟨hvu_ne, ⟨f', hf'_mem, hpair_f⟩, ⟨t', ht', Finset.Subset.trans hpair_f hf'_sub⟩⟩

    rcases hUnifiedChart with
      ⟨hNoBdry_z₀, U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap₀, hr₀, hCΦ₀, hA₀0, hΦ₀0, hLeft₀, hRight₀⟩ |
      ⟨b_quad, U₀, A₀, Φ₀, r₀, hU₀_sub, hTrap₀, hr₀, hCΦ₀, hA₀0, hΦ₀0, hLeft₀, hRight₀, hBdryIff₀⟩
    · 
      have hMaps_Star : ∀ z ∈ Star_ref, ι_ref z ∈ U₀ := by
        rintro z ⟨f', hf', hv'_f, hz⟩
        have hf'_Sall : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all := (hMem_ref f').mp hf' |>.2.2
        obtain ⟨_, _, t', ht', hf'_sub⟩ := hTrisProps_ref f' hf'
        obtain ⟨t₁, ht₁, ht'_sub⟩ := hTetSub t' ht'
        have hC_tet : ι_ref '' zhSimplexCarrier K'.n f' ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
          Set.Subset.trans (Set.image_mono (hSimp_mono hf'_sub)) ht'_sub
        have hz₀_in : z₀ ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
          Set.mem_image_of_mem ι_ref ((hSingle_mem_simp v' f').mpr hv'_f)
        exact hTrap₀ t₁ ht₁ _ hC_tet hf'_Sall hz₀_in (Set.mem_image_of_mem ι_ref hz)
      let Ψ : (Fin K'.n → ℝ) → ℝ × ℝ := fun z => A₀ (ι_ref z)
      have hInj_Ψ : Set.InjOn Ψ Star_ref := by
        intro z₁ hz₁ z₂ hz₂ hEq
        have hι : ι_ref z₁ = ι_ref z₂ := by
          calc ι_ref z₁ = Φ₀ (A₀ (ι_ref z₁)) := (hLeft₀ _ (hMaps_Star z₁ hz₁)).symm
            _ = Φ₀ (A₀ (ι_ref z₂)) := congrArg Φ₀ hEq
            _ = ι_ref z₂ := hLeft₀ _ (hMaps_Star z₂ hz₂)
        exact hInj_ref (hStar_sub_carr hz₁) (hStar_sub_carr hz₂) hι
      obtain ⟨r_v, hr_v, hr_v_le, hLand_v⟩ :=
        hAvoidEngine K' K₁.n ι_ref tris_ref v' Set.univ r₀ Φ₀
          hInj_ref (fun f' hf' => (hTrisProps_ref f' hf').2.2) hv'_verts hr₀
          hCΦ₀.continuousAt hΦ₀0
          (fun p _ hp1 hp2 => by rw [hCarr_ref]; exact hU₀_sub (hRight₀ p hp1 hp2).1)
      obtain ⟨hConn_ref, hDeg2_ref⟩ :=
        hFlatInt K'.n tris_ref v' Ψ r_v hNodup_ref (fun f' hf' => (hTrisProps_ref f' hf').1)
          hv'_verts hr_v hA₀0 hInj_Ψ
          (fun f' _ _ => ⟨A₀.comp ι_ref.toAffineMap, fun _ _ => rfl⟩)
          (fun p ⟨hp1, hp2⟩ => by
            obtain ⟨z, hz, hz_eq⟩ :=
              hLand_v p trivial hp1 hp2
            exact ⟨z, hz, by
              dsimp [Ψ]
              rw [hz_eq]
              exact (hRight₀ p (lt_of_lt_of_le hp1 hr_v_le) (lt_of_lt_of_le hp2 hr_v_le)).2⟩)
      have hNoBdry_v' : ¬ ∃ e ∈ surf2BdryEdges K'.n tris_ref, v' ∈ e := by
        rintro ⟨e, he, hv'_e⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card
        rcases Finset.mem_insert.mp hv'_e with hv'_eq | hv'_b
        · rw [← hv'_eq] at hab he
          obtain ⟨_, _, hBdry_iff⟩ := hLkDegEngine K'.n tris_ref v' b hab
          rcases hBdry_iff.mp he with ⟨_, hb_lk, hb_deg1⟩
          have hb_deg2 := hDeg2_ref b hb_lk
          omega
        · have hv'_eq : v' = b := Finset.mem_singleton.mp hv'_b
          rw [← hv'_eq] at hab he
          have he_swap : ({v', a} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n tris_ref := by
            rwa [Finset.pair_comm]
          obtain ⟨_, _, hBdry_iff⟩ := hLkDegEngine K'.n tris_ref v' a hab.symm
          rcases hBdry_iff.mp he_swap with ⟨_, ha_lk, ha_deg1⟩
          have ha_deg2 := hDeg2_ref a ha_lk
          omega
      refine ⟨hConn_ref, fun hEx => False.elim (hNoBdry_v' hEx), fun _ => hDeg2_ref, ?_, ?_⟩
      · rintro ⟨f_b, hfb, hv'_fb⟩
        exfalso
        have hz₀_bdry : z₀ ∈ K₁.bdryCarrier := (hVertBdry_K' v').mp ⟨f_b, hfb, hv'_fb⟩
        have hz₀_inter : z₀ ∈ S_all ∩ K₁.bdryCarrier := ⟨hz₀_Sall, hz₀_bdry⟩
        rw [hSall_bdry] at hz₀_inter
        rcases hz₀_inter with ⟨e₁, he₁, hz₀_e₁⟩
        exact hNoBdry_z₀ ⟨e₁, he₁, hz₀_e₁⟩
      · intro u hu
        obtain ⟨hvu, ⟨f', hf', hpair_f⟩, ht'_pair⟩ := hLkVert_props u (hMemFilter.mp hu).2
        have hu_deg2 : ((tris_ref.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'}) |>.filter
            (fun s => decide (u ∈ s))).length = 2 := hDeg2_ref u hu
        constructor
        · intro hfb_ex
          exfalso
          have hm_bdry : ι_ref ((1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u 1) ∈
              K₁.bdryCarrier := (hEdgeBdry_K' v' u hvu ht'_pair).mp hfb_ex
          have hu_Star : Pi.single u (1 : ℝ) ∈ Star_ref :=
            ⟨f', hf', hpair_f (Finset.mem_insert_self v' {u}),
              (hSingle_mem_simp u f').mpr (hpair_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))⟩
          have hu_Sall : ι_ref (Pi.single u 1) ∈ S_all := hU₀_sub (hMaps_Star _ hu_Star)
          have hm_f' : (1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u 1 ∈
              zhSimplexCarrier K'.n f' := hSimp_mono hpair_f (hMid_mem_pair v' u)
          have hm_Sall : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • ι_ref (Pi.single u 1) ∈ S_all := by
            have hlin : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • ι_ref (Pi.single u 1) =
                ι_ref ((1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u 1) := by
              simp [z₀, map_add, map_smul]
            rw [hlin]
            exact ((hMem_ref f').mp hf').2.2 (Set.mem_image_of_mem ι_ref hm_f')
          have hm_bdry' : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • ι_ref (Pi.single u 1) ∈ K₁.bdryCarrier := by
            simpa [z₀, map_add, map_smul] using hm_bdry
          rcases (hMid_bdry z₀ hz₀_Sall _ hu_Sall hm_Sall).mp hm_bdry' with ⟨e₁, he₁, hz₀_e₁, _⟩
          exact hNoBdry_z₀ ⟨e₁, he₁, hz₀_e₁⟩
        · intro h1; omega
    · 
      have hMaps_Star : ∀ z ∈ Star_ref, ι_ref z ∈ U₀ := by
        rintro z ⟨f', hf', hv'_f, hz⟩
        have hf'_Sall : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all := (hMem_ref f').mp hf' |>.2.2
        obtain ⟨_, _, t', ht', hf'_sub⟩ := hTrisProps_ref f' hf'
        obtain ⟨t₁, ht₁, ht'_sub⟩ := hTetSub t' ht'
        have hC_tet : ι_ref '' zhSimplexCarrier K'.n f' ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
          Set.Subset.trans (Set.image_mono (hSimp_mono hf'_sub)) ht'_sub
        have hz₀_in : z₀ ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
          Set.mem_image_of_mem ι_ref ((hSingle_mem_simp v' f').mpr hv'_f)
        exact hTrap₀ t₁ ht₁ _ hC_tet hf'_Sall hz₀_in (Set.mem_image_of_mem ι_ref hz)
      let Ψ : (Fin K'.n → ℝ) → ℝ × ℝ := fun z => A₀ (ι_ref z)
      have hInj_Ψ : Set.InjOn Ψ Star_ref := by
        intro z₁ hz₁ z₂ hz₂ hEq
        have hι : ι_ref z₁ = ι_ref z₂ := by
          calc ι_ref z₁ = Φ₀ (A₀ (ι_ref z₁)) := (hLeft₀ _ (hMaps_Star z₁ hz₁)).2.symm
            _ = Φ₀ (A₀ (ι_ref z₂)) := congrArg Φ₀ hEq
            _ = ι_ref z₂ := (hLeft₀ _ (hMaps_Star z₂ hz₂)).2
        exact hInj_ref (hStar_sub_carr hz₁) (hStar_sub_carr hz₂) hι
      have hMaps_Ψ : Set.MapsTo Ψ Star_ref (coneSetOf b_quad) :=
        fun z hz => (hLeft₀ _ (hMaps_Star z hz)).1
      obtain ⟨r_v, hr_v, hr_v_le, hLand_v⟩ :=
        hAvoidEngine K' K₁.n ι_ref tris_ref v' (coneSetOf b_quad) r₀ Φ₀
          hInj_ref (fun f' hf' => (hTrisProps_ref f' hf').2.2) hv'_verts hr₀
          hCΦ₀.continuousAt hΦ₀0
          (fun p hp hp1 hp2 => by rw [hCarr_ref]; exact hU₀_sub (hRight₀ p hp hp1 hp2).1)
      obtain ⟨hConn_ref, hCard2_ref, hDeg12_ref, hDeg1Iff_ref⟩ :=
        hFlatHalf K'.n tris_ref v' b_quad Ψ r_v hNodup_ref
          (fun f' hf' => (hTrisProps_ref f' hf').1) hv'_verts hr_v hA₀0 hInj_Ψ hMaps_Ψ
          (fun f' _ _ => ⟨A₀.comp ι_ref.toAffineMap, fun _ _ => rfl⟩)
          (fun p ⟨hp_cone, hp1, hp2⟩ => by
            obtain ⟨z, hz, hz_eq⟩ := hLand_v p hp_cone hp1 hp2
            exact ⟨z, hz, by
              dsimp [Ψ]
              rw [hz_eq]
              exact (hRight₀ p hp_cone (lt_of_lt_of_le hp1 hr_v_le)
                (lt_of_lt_of_le hp2 hr_v_le)).2⟩)
      have hHasBdry_v' : ∃ e ∈ surf2BdryEdges K'.n tris_ref, v' ∈ e := by
        obtain ⟨u, hu_filt⟩ :=
          Finset.card_pos.mp (Nat.lt_of_lt_of_eq (by decide : 0 < 2) hCard2_ref.symm)
        rcases hMemFilter.mp hu_filt with ⟨hu_lk, hu_deg1⟩
        obtain ⟨hvu, _, _⟩ := hLkVert_props u (hMemFilter.mp hu_lk).2
        obtain ⟨_, _, hBdry_iff⟩ := hLkDegEngine K'.n tris_ref v' u hvu
        exact ⟨{v', u}, hBdry_iff.mpr ⟨hv'_verts, hu_lk, hu_deg1⟩, Finset.mem_insert_self v' {u}⟩
      refine ⟨hConn_ref, fun _ => ⟨hCard2_ref, hDeg12_ref⟩,
        fun hNo => False.elim (hNo hHasBdry_v'), fun _ => hHasBdry_v', ?_⟩
      intro u hu
      obtain ⟨hvu, ⟨f', hf', hpair_f⟩, ht'_pair⟩ := hLkVert_props u (hMemFilter.mp hu).2
      have hu_Star : Pi.single u (1 : ℝ) ∈ Star_ref :=
        ⟨f', hf', hpair_f (Finset.mem_insert_self v' {u}),
          (hSingle_mem_simp u f').mpr (hpair_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))⟩
      have hu_U₀ : ι_ref (Pi.single u 1) ∈ U₀ := hMaps_Star _ hu_Star
      have hu_Sall : ι_ref (Pi.single u 1) ∈ S_all := hU₀_sub hu_U₀
      have hm_f' : (1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u 1 ∈
          zhSimplexCarrier K'.n f' := hSimp_mono hpair_f (hMid_mem_pair v' u)
      have hm_Sall : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • ι_ref (Pi.single u 1) ∈ S_all := by
        have hlin : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • ι_ref (Pi.single u 1) =
            ι_ref ((1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u 1) := by
          simp [z₀, map_add, map_smul]
        rw [hlin]
        exact ((hMem_ref f').mp hf').2.2 (Set.mem_image_of_mem ι_ref hm_f')
      rw [hDeg1Iff_ref u hu]
      change (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ ({v', u} : Finset (Fin K'.n)) ⊆ f_b) ↔
        A₀ (ι_ref (Pi.single u 1)) ∈ coneBdryOf b_quad
      rw [hBdryIff₀ _ hu_U₀, ← hMid_bdry z₀ hz₀_Sall _ hu_Sall hm_Sall]
      have hlin : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • ι_ref (Pi.single u 1) =
          ι_ref ((1 / 2 : ℝ) • Pi.single v' 1 + (1 / 2 : ℝ) • Pi.single u 1) := by
        simp [z₀, map_add, map_smul]
      rw [hlin]
      exact hEdgeBdry_K' v' u hvu ht'_pair

  have hLB1 : ∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀_ref →
      ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
        e ∈ surf2BdryEdges K'.n tris_ref) := by
    intro e he_card he_sub
    obtain ⟨v', u', hvu, rfl⟩ := Finset.card_eq_two.mp he_card
    have hv'_ref : v' ∈ X₀_ref := he_sub (Finset.mem_insert_self v' {u'})
    have hv'_verts : v' ∈ surf2Verts K'.n tris_ref := by rwa [hVerts_ref]
    obtain ⟨_, hEdge_iff, hBdry_iff⟩ := hLkDegEngine K'.n tris_ref v' u' hvu
    obtain ⟨_, _, _, _, hFaceDeg1⟩ := hPreLinks v' hv'_ref
    constructor
    · rintro ⟨f_b, hfb, he_fb⟩
      obtain ⟨t', ht', hfb_sub⟩ := hBdryFace_sub_tet hfb
      have he_edges : ({v', u'} : Finset (Fin K'.n)) ∈ surf2Edges K'.n tris_ref :=
        hNoChord_ref {v', u'} he_card he_sub ⟨t', ht', Finset.Subset.trans he_fb hfb_sub⟩
      have hu'_lk := (hEdge_iff.mp he_edges).2
      have hdeg1 := (hFaceDeg1 u' hu'_lk).mp ⟨f_b, hfb, he_fb⟩
      exact hBdry_iff.mpr ⟨hv'_verts, hu'_lk, hdeg1⟩
    · intro he_bdry
      rcases hBdry_iff.mp he_bdry with ⟨_, hu'_lk, hdeg1⟩
      exact (hFaceDeg1 u' hu'_lk).mpr hdeg1

  have hLB2 : ∀ e ∈ surf2Edges K'.n tris_ref,
      (tris_ref.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris_ref.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
    obtain ⟨v', u', hvu, rfl⟩ := Finset.card_eq_two.mp he_card
    obtain ⟨hLenEq, hEdge_iff, _⟩ := hLkDegEngine K'.n tris_ref v' u' hvu
    rcases hEdge_iff.mp he with ⟨hv'_verts, hu'_lk⟩
    have hv'_ref : v' ∈ X₀_ref := by
      change v' ∈ cut2adX0Ref K₁ X₀₁ K' ι_ref
      rwa [← hVerts_ref]
    obtain ⟨_, hIfBdry, hIfInt, _, _⟩ := hPreLinks v' hv'_ref
    rw [hLenEq]
    by_cases hEx : ∃ e' ∈ surf2BdryEdges K'.n tris_ref, v' ∈ e'
    · exact (hIfBdry hEx).2 u' hu'_lk
    · exact Or.inr (hIfInt hEx u' hu'_lk)

  
  let invE : (Fin K₁.n → ℝ) → R3 := fun w =>
    @dite R3 (∃ q ∈ closedCube3 1, E_box₁ q = w) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => 0)
  have hInvE : ∀ q ∈ closedCube3 1, invE (E_box₁ q) = q := by
    intro q hq
    have hex : ∃ q' ∈ closedCube3 1, E_box₁ q' = E_box₁ q := ⟨q, hq, rfl⟩
    dsimp [invE]
    rw [dif_pos hex]
    exact hInj_Ebox (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2

  have hCapRimLinks : ∀ v' ∈ X₀', ι_ref (Pi.single v' 1) ∈ D_neg ∪ D_pos →
      let lkEdges := (tris'.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ ∃ e ∈ surf2BdryEdges K'.n tris', v' ∈ e) := by
    intro v' hv' hz₀_D
    dsimp only
    have hv'_verts : v' ∈ surf2Verts K'.n tris' := by rwa [hVerts_p]
    obtain ⟨q₀, hq₀_cube, hq₀_xy, hq₀_z, hq₀_E, hPull⟩ :=
      cut2ad_cap_rim_simplex_pullback_to_omega K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁ δ_surg K' ι_ref v'
        hInj_Ebox hEbox_Sall hPart_E1
        (fun q₁ hq₁ q₂ hq₂ hd => (hScale_unif q₁ hq₁ q₂ hq₂ hd).1)
        (fun f' hf' => ⟨(hMem_p f').mp hf' |>.2.1, (hMem_p f').mp hf' |>.2.2⟩)
        (fun t' ht' hne => by
          obtain ⟨hdiam, H, hH, hBH, _⟩ := hCellPull t' ht' hne
          exact ⟨hdiam, H, hH, hBH⟩)
        hz₀_D
    obtain ⟨hUnfold0, hInj_unfold, Φ_inv, hCont_Φinv, hΦinv0, hΦinv_sq⟩ :=
      cut2ad_r3_rim_unfold_38_inj_and_right_inv q₀ hq₀_cube hq₀_xy hq₀_z
    let Star' : Set (Fin K'.n → ℝ) :=
      {z : Fin K'.n → ℝ | ∃ f' ∈ tris', v' ∈ f' ∧ z ∈ zhSimplexCarrier K'.n f'}
    have hStar'_carr : Star' ⊆ K'.carrier := by
      rintro z ⟨f', hf', _, hz⟩
      obtain ⟨_, _, t', ht', hf'_sub⟩ := hTrisProps_p f' hf'
      exact ⟨t', ht', hSimp_mono hf'_sub hz⟩
    let Ω : Set R3 :=
      {q : R3 | q ∈ closedCube3 1 ∧ (∀ i : Fin 3, |q i - q₀ i| < 1 / 16) ∧
        ((max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = q₀ 2) ∨
         (max (|q 0|) (|q 1|) = 3 / 4 ∧ 3 / 4 ≤ |q 2|))}
    have hStar'_omega : ∀ z ∈ Star', invE (ι_ref z) ∈ Ω ∧ E_box₁ (invE (ι_ref z)) = ι_ref z := by
      rintro z ⟨f', hf', hv'_f, hz⟩
      obtain ⟨H, _, hHz⟩ := hPull f' hf' hv'_f
      obtain ⟨hq_cube, hEq_z, hq_dist, hq_str⟩ := hHz z hz
      have hinv_eq : invE (ι_ref z) = cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref z) :=
        (congrArg invE hEq_z.symm).trans (hInvE _ hq_cube)
      rw [hinv_eq]
      exact ⟨⟨hq_cube, hq_dist, hq_str⟩, hEq_z⟩
    let Ψ : (Fin K'.n → ℝ) → ℝ × ℝ := fun z => cut2ad1UnfoldAff q₀ (invE (ι_ref z))
    have hΨ_v' : Ψ (Pi.single v' 1) = (0, 0) := by
      dsimp [Ψ]
      rw [← hq₀_E, hInvE q₀ hq₀_cube, hUnfold0]
    have hInj_Ψ : Set.InjOn Ψ Star' := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨hq₁_om, hE₁⟩ := hStar'_omega z₁ hz₁
      obtain ⟨hq₂_om, hE₂⟩ := hStar'_omega z₂ hz₂
      have hq_eq : invE (ι_ref z₁) = invE (ι_ref z₂) := hInj_unfold hq₁_om hq₂_om hEq
      have hι_eq : ι_ref z₁ = ι_ref z₂ := by rw [← hE₁, hq_eq, hE₂]
      exact hInj_ref (hStar'_carr hz₁) (hStar'_carr hz₂) hι_eq
    have hAff_Ψ : ∀ f' ∈ tris', v' ∈ f' →
        ∃ A : (Fin K'.n → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ A (zhSimplexCarrier K'.n f') := by
      intro f' hf' hv'_f
      obtain ⟨H, _, hHz⟩ := hPull f' hf' hv'_f
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      refine ⟨(cut2ad1UnfoldAff q₀).comp (B_H.comp ι_ref.toAffineMap), fun z hz => ?_⟩
      obtain ⟨hq_cube, hEq_z, _, _⟩ := hHz z hz
      have hinv_eq : invE (ι_ref z) = B_H (ι_ref z) :=
        (congrArg invE hEq_z.symm).trans (hInvE _ hq_cube)
      change cut2ad1UnfoldAff q₀ (invE (ι_ref z)) = cut2ad1UnfoldAff q₀ (B_H (ι_ref z))
      rw [hinv_eq]
    let γ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => E_box₁ (Φ_inv p)
    let Sq16 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < 1 / 16 ∧ |p.2| < 1 / 16}
    have hOpen_Sq16 : IsOpen Sq16 :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have h0_Sq16 : ((0 : ℝ), (0 : ℝ)) ∈ Sq16 := by simp [Sq16]
    have hContOn_γ : ContinuousOn γ Sq16 :=
      hCont_Ebox.comp hCont_Φinv.continuousOn (fun p hp => (hΦinv_sq p hp.1 hp.2).1)
    have hContAt_γ : ContinuousAt γ (0, 0) :=
      hContOn_γ.continuousAt (hOpen_Sq16.mem_nhds h0_Sq16)
    have hγ0 : γ (0, 0) = ι_ref (Pi.single v' 1) := by
      dsimp [γ]; rw [hΦinv0, hq₀_E]
    have hγ_land : ∀ p : ℝ × ℝ, p ∈ (Set.univ : Set (ℝ × ℝ)) →
        |p.1| < 1 / 16 → |p.2| < 1 / 16 → γ p ∈ ι_ref '' surf2Carrier K'.n tris' := by
      intro p _ hp1 hp2
      rw [hCarr_p]
      obtain ⟨hq_cube, hq_str, _⟩ := hΦinv_sq p hp1 hp2
      rcases hq_str with ⟨hq_xy, hq_zneg | hq_zpos⟩ | ⟨hq_rim, hq_zgt⟩
      · exact Or.inl (Or.inr ⟨Φ_inv p, ⟨hq_cube, hq_xy, hq_zneg⟩, rfl⟩)
      · exact Or.inr ⟨Φ_inv p, ⟨hq_cube, hq_xy, hq_zpos⟩, rfl⟩
      · refine Or.inl (Or.inl ⟨(hEbox_Sall (Φ_inv p) hq_cube).mpr hq_rim, ?_⟩)
        rintro ⟨q', ⟨hq'_cube, _, hq'_zlt⟩, hEq_E⟩
        have hq_eq : q' = Φ_inv p := hInj_Ebox hq'_cube hq_cube hEq_E
        rw [hq_eq] at hq'_zlt
        linarith
    obtain ⟨r_v, hr_v, hr_v_le, hLand_v⟩ :=
      hAvoidEngine K' K₁.n ι_ref tris' v' Set.univ (1 / 16) γ
        hInj_ref (fun f' hf' => (hTrisProps_p f' hf').2.2) hv'_verts (by norm_num)
        hContAt_γ hγ0 hγ_land
    obtain ⟨hConn', hDeg2'⟩ :=
      hFlatInt K'.n tris' v' Ψ r_v hNodup_p (fun f' hf' => (hTrisProps_p f' hf').1)
        hv'_verts hr_v hΨ_v' hInj_Ψ hAff_Ψ
        (fun p ⟨hp1, hp2⟩ => by
          obtain ⟨z, hz, hz_eq⟩ := hLand_v p trivial hp1 hp2
          have hp1_16 : |p.1| < 1 / 16 := lt_of_lt_of_le hp1 hr_v_le
          have hp2_16 : |p.2| < 1 / 16 := lt_of_lt_of_le hp2 hr_v_le
          obtain ⟨hq_cube, _, hUnf_p⟩ := hΦinv_sq p hp1_16 hp2_16
          exact ⟨z, hz, by
            dsimp [Ψ]
            rw [hz_eq]
            dsimp [γ]
            rw [hInvE _ hq_cube, hUnf_p]⟩)
    refine ⟨hConn', hDeg2', ?_⟩
    rintro ⟨e, he, hv'_e⟩
    have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card
    rcases Finset.mem_insert.mp hv'_e with hv'_eq | hv'_b
    · rw [← hv'_eq] at hab he
      obtain ⟨_, _, hBdry_iff⟩ := hLkDegEngine K'.n tris' v' b hab
      rcases hBdry_iff.mp he with ⟨_, hb_lk, hb_deg1⟩
      have hb_deg2 := hDeg2' b hb_lk
      omega
    · have hv'_eq : v' = b := Finset.mem_singleton.mp hv'_b
      rw [← hv'_eq] at hab he
      have he_swap : ({v', a} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n tris' := by
        rwa [Finset.pair_comm]
      obtain ⟨_, _, hBdry_iff⟩ := hLkDegEngine K'.n tris' v' a hab.symm
      rcases hBdry_iff.mp he_swap with ⟨_, ha_lk, ha_deg1⟩
      have ha_deg2 := hDeg2' a ha_lk
      omega

  
  have hD_disj_bdry : ∀ w ∈ D_neg ∪ D_pos, w ∉ K₁.bdryCarrier := by
    rintro w (⟨q, ⟨hq, _, _⟩, rfl⟩ | ⟨q, ⟨hq, _, _⟩, rfl⟩)
    · exact (hEbox_int (Set.mem_image_of_mem E_box₁ hq)).2
    · exact (hEbox_int (Set.mem_image_of_mem E_box₁ hq)).2

  have hOutStarId : ∀ v' ∈ X₀', ι_ref (Pi.single v' 1) ∉ D_neg ∪ D_pos →
      v' ∈ X₀_ref ∧ ∀ f' : Finset (Fin K'.n), v' ∈ f' → (f' ∈ tris' ↔ f' ∈ tris_ref) := by
    intro v' hv' hz_notD
    let z₀ := ι_ref (Pi.single v' 1)
    have hz₀_out : z₀ ∈ S_all ∧ z₀ ∉ A_open := by
      have hv'_unfold : v' ∈ cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref := hv'
      unfold cut2adX0Prime at hv'_unfold
      dsimp only at hv'_unfold
      rcases (hMemFilter.mp hv'_unfold).2 with h1 | ⟨q, ⟨hq_cube, hq_xy, hq_neg | hq_pos⟩, hEq⟩
      · exact h1
      · exact False.elim (hz_notD (Or.inl ⟨q, ⟨hq_cube, hq_xy, hq_neg⟩, hEq⟩))
      · exact False.elim (hz_notD (Or.inr ⟨q, ⟨hq_cube, hq_xy, hq_pos⟩, hEq⟩))
    have hv'_ref : v' ∈ X₀_ref := by
      change v' ∈ cut2adX0Ref K₁ X₀₁ K' ι_ref
      unfold cut2adX0Ref
      exact hMemFilter.mpr ⟨Finset.mem_univ v', hz₀_out.1⟩
    refine ⟨hv'_ref, fun f' hv'_f => ?_⟩
    have hz₀_f' : z₀ ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
      Set.mem_image_of_mem ι_ref ((hSingle_mem_simp v' f').mpr hv'_f)
    constructor
    · intro hf'_p
      obtain ⟨hf_card, hf_tet, hf_str⟩ := (hMem_p f').mp hf'_p
      rcases hf_str with hf_rem | hf_neg | hf_pos
      · exact (hMem_ref f').mpr ⟨hf_card, hf_tet, Set.Subset.trans hf_rem Set.diff_subset⟩
      · exact False.elim (hz_notD (Or.inl (hf_neg hz₀_f')))
      · exact False.elim (hz_notD (Or.inr (hf_pos hz₀_f')))
    · intro hf'_ref
      obtain ⟨hf_card, hf_tet, _⟩ := (hMem_ref f').mp hf'_ref
      rcases hSplit_ref f' hf'_ref with hf_rem | hf_left | hf_right
      · exact (hMem_p f').mpr ⟨hf_card, hf_tet, Or.inl hf_rem⟩
      · exfalso
        rcases hf_left hz₀_f' with ⟨q₀, ⟨hq₀_cube, hq₀_rim, hq₀_zle, _⟩, hEq⟩
        rcases lt_or_eq_of_le hq₀_zle with hlt | heq
        · exact hz₀_out.2 ⟨q₀, ⟨hq₀_cube, hq₀_rim, hlt⟩, hEq⟩
        · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4) |>.mp heq with hpos | hneg
          · exact hz_notD (Or.inr ⟨q₀, ⟨hq₀_cube, le_of_eq hq₀_rim, hpos⟩, hEq⟩)
          · exact hz_notD (Or.inl ⟨q₀, ⟨hq₀_cube, le_of_eq hq₀_rim, hneg⟩, hEq⟩)
      · exfalso
        rcases hf_right hz₀_f' with ⟨q₀, ⟨hq₀_cube, hq₀_rim, hq₀_zle, _⟩, hEq⟩
        rcases lt_or_eq_of_le hq₀_zle with hlt | heq
        · exact hz₀_out.2 ⟨q₀, ⟨hq₀_cube, hq₀_rim, hlt⟩, hEq⟩
        · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4) |>.mp heq with hpos | hneg
          · exact hz_notD (Or.inr ⟨q₀, ⟨hq₀_cube, le_of_eq hq₀_rim, hpos⟩, hEq⟩)
          · exact hz_notD (Or.inl ⟨q₀, ⟨hq₀_cube, le_of_eq hq₀_rim, hneg⟩, hEq⟩)

  have hLB6b : ∀ v ∈ X₀',
      let lkEdges := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv
    dsimp only
    by_cases hz : ι_ref (Pi.single v 1) ∈ D_neg ∪ D_pos
    · obtain ⟨hConn, hDeg2, hNoBdry⟩ := hCapRimLinks v hv hz
      exact ⟨hConn, fun hEx => False.elim (hNoBdry hEx), fun _ => hDeg2⟩
    · obtain ⟨hv_ref, hStarEq⟩ := hOutStarId v hv hz
      obtain ⟨hBdryEq, hConnEq, hCardEq, hVertDegEq⟩ :=
        hPermEngine K'.n tris' tris_ref v hNodup_p hNodup_ref hStarEq
      obtain ⟨hConn_ref, hIfBdry_ref, hIfInt_ref, _, _⟩ := hPreLinks v hv_ref
      have hEx_iff : (∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e) ↔
          (∃ e ∈ surf2BdryEdges K'.n tris_ref, v ∈ e) := by
        constructor
        · rintro ⟨e, he, hv_e⟩; exact ⟨e, (hBdryEq e hv_e).mp he, hv_e⟩
        · rintro ⟨e, he, hv_e⟩; exact ⟨e, (hBdryEq e hv_e).mpr he, hv_e⟩
      refine ⟨hConnEq.mpr hConn_ref, ?_, ?_⟩
      · intro hEx
        obtain ⟨hCard2, hDeg12⟩ := hIfBdry_ref (hEx_iff.mp hEx)
        refine ⟨hCardEq.trans hCard2, fun u hu => ?_⟩
        rw [(hVertDegEq u).2]
        exact hDeg12 u ((hVertDegEq u).1.mp hu)
      · intro hNoEx u hu
        rw [(hVertDegEq u).2]
        exact hIfInt_ref (fun hEx => hNoEx (hEx_iff.mpr hEx)) u ((hVertDegEq u).1.mp hu)

  have hLB6a : ∀ e ∈ surf2Edges K'.n tris',
      (tris'.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris'.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
    obtain ⟨v', u', hvu, rfl⟩ := Finset.card_eq_two.mp he_card
    obtain ⟨hLenEq, hEdge_iff, _⟩ := hLkDegEngine K'.n tris' v' u' hvu
    rcases hEdge_iff.mp he with ⟨hv'_verts, hu'_lk⟩
    have hv' : v' ∈ X₀' := by
      change v' ∈ cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      rwa [← hVerts_p]
    obtain ⟨_, hIfBdry, hIfInt⟩ := hLB6b v' hv'
    rw [hLenEq]
    by_cases hEx : ∃ e' ∈ surf2BdryEdges K'.n tris', v' ∈ e'
    · exact (hIfBdry hEx).2 u' hu'_lk
    · exact Or.inr (hIfInt hEx u' hu'_lk)

  have hLB4 : ∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
      ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
        e ∈ surf2BdryEdges K'.n tris') := by
    intro e he_card he_sub
    obtain ⟨v', u', hvu, rfl⟩ := Finset.card_eq_two.mp he_card
    have hv' : v' ∈ X₀' := he_sub (Finset.mem_insert_self v' {u'})
    have hu' : u' ∈ X₀' := he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u'))
    by_cases hCap : ι_ref (Pi.single v' 1) ∈ D_neg ∪ D_pos ∨ ι_ref (Pi.single u' 1) ∈ D_neg ∪ D_pos
    · have hex_cap : ∃ w' ∈ ({v', u'} : Finset (Fin K'.n)),
          w' ∈ X₀' ∧ ι_ref (Pi.single w' 1) ∈ D_neg ∪ D_pos := by
        rcases hCap with hv_c | hu_c
        · exact ⟨v', Finset.mem_insert_self v' {u'}, hv', hv_c⟩
        · exact ⟨u', Finset.mem_insert_of_mem (Finset.mem_singleton_self u'), hu', hu_c⟩
      obtain ⟨w', hw'_e, hw'_X, hw'_D⟩ := hex_cap
      constructor
      · rintro ⟨f_b, hfb, he_fb⟩
        exfalso
        have hw'_bdry := (hVertBdry_K' w').mp ⟨f_b, hfb, he_fb hw'_e⟩
        exact hD_disj_bdry _ hw'_D hw'_bdry
      · intro he_bdry
        exfalso
        exact (hCapRimLinks w' hw'_X hw'_D).2.2 ⟨{v', u'}, he_bdry, hw'_e⟩
    · push_neg at hCap
      obtain ⟨hv'_ref, hStarEq_v'⟩ := hOutStarId v' hv' hCap.1
      obtain ⟨hu'_ref, _⟩ := hOutStarId u' hu' hCap.2
      have he_sub_ref : ({v', u'} : Finset (Fin K'.n)) ⊆ X₀_ref := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxu
        · exact hv'_ref
        · exact (Finset.mem_singleton.mp hxu) ▸ hu'_ref
      obtain ⟨hBdryEq, _, _, _⟩ := hPermEngine K'.n tris' tris_ref v' hNodup_p hNodup_ref hStarEq_v'
      rw [hLB1 {v', u'} he_card he_sub_ref]
      exact (hBdryEq {v', u'} (Finset.mem_insert_self v' {u'})).symm

  have hLB3 : ∀ v ∈ X₀',
      (∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ v ∈ f_b) ↔
        ∃ e ∈ surf2BdryEdges K'.n tris', v ∈ e := by
    intro v hv
    constructor
    · intro hfb_ex
      have hz_bdry : ι_ref (Pi.single v 1) ∈ K₁.bdryCarrier := (hVertBdry_K' v).mp hfb_ex
      have hz_notD : ι_ref (Pi.single v 1) ∉ D_neg ∪ D_pos :=
        fun hD => hD_disj_bdry _ hD hz_bdry
      obtain ⟨hv_ref, hStarEq⟩ := hOutStarId v hv hz_notD
      obtain ⟨_, _, _, hVertToEdge_ref, _⟩ := hPreLinks v hv_ref
      obtain ⟨e, he_ref, hv_e⟩ := hVertToEdge_ref hfb_ex
      obtain ⟨hBdryEq, _, _, _⟩ := hPermEngine K'.n tris' tris_ref v hNodup_p hNodup_ref hStarEq
      exact ⟨e, (hBdryEq e hv_e).mpr he_ref, hv_e⟩
    · rintro ⟨e, he_bdry, hv_e⟩
      have he_edges : e ∈ surf2Edges K'.n tris' := (Finset.mem_filter.mp he_bdry).1
      rcases (Finset.mem_filter.mp he_edges).2 with ⟨he_card, f', hf', he_sub_f⟩
      have hf'_sub : f' ⊆ X₀' := (hTrisProps_p f' hf').2.1
      obtain ⟨f_b, hfb, he_fb⟩ := (hLB4 e he_card (Finset.Subset.trans he_sub_f hf'_sub)).mpr he_bdry
      exact ⟨f_b, hfb, he_fb hv_e⟩

  have hLB5 : ∀ w ∈ surf2BdryCarrier K'.n tris', w ∈ T_K'_m ∪ T_K'_p := by
    rintro w ⟨e, he_bdry, hw_e⟩
    have he_edges : e ∈ surf2Edges K'.n tris' := (Finset.mem_filter.mp he_bdry).1
    rcases (Finset.mem_filter.mp he_edges).2 with ⟨he_card, f', hf', he_sub_f⟩
    have hf'_sub : f' ⊆ X₀' := (hTrisProps_p f' hf').2.1
    obtain ⟨f_b, hfb, he_fb⟩ := (hLB4 e he_card (Finset.Subset.trans he_sub_f hf'_sub)).mpr he_bdry
    have hw_e_zh : w ∈ zhSimplexCarrier K'.n e := hw_e
    have hw_bdry_K' : w ∈ K'.bdryCarrier := ⟨f_b, hfb, hSimp_mono he_fb hw_e_zh⟩
    have hιw_bdry_K1 : ι_ref w ∈ K₁.bdryCarrier := by
      rw [← hImg_bdry]
      exact Set.mem_image_of_mem ι_ref hw_bdry_K'
    have hιw_e : ι_ref w ∈ ι_ref '' zhSimplexCarrier K'.n e :=
      Set.mem_image_of_mem ι_ref hw_e_zh
    have hιw_Sall : ι_ref w ∈ S_all := by
      rcases hEdge_p e he_edges with hrem | hneg | hpos
      · exact (hrem hιw_e).1
      · exact False.elim (hD_disj_bdry _ (Or.inl (hneg hιw_e)) hιw_bdry_K1)
      · exact False.elim (hD_disj_bdry _ (Or.inr (hpos hιw_e)) hιw_bdry_K1)
    have hιw_inter : ι_ref w ∈ S_all ∩ K₁.bdryCarrier := ⟨hιw_Sall, hιw_bdry_K1⟩
    rw [hSall_bdry] at hιw_inter
    have hιw_Tmp : ι_ref w ∈ T_K₁_m ∪ T_K₁_p := hBdrySub_1 (ι_ref w) hιw_inter
    rw [hBdry_K'] at hw_bdry_K'
    rcases hw_bdry_K' with hw_Tmp | hw_Smid
    · exact hw_Tmp
    · exfalso
      have hιw_Smid : ι_ref w ∈ S_mid_K₁ := by
        rw [← hImg_Smid]
        exact Set.mem_image_of_mem ι_ref hw_Smid
      rcases hιw_Tmp with hιw_m | hιw_p
      · exact Set.disjoint_left.mp hDisj_ms1 hιw_m hιw_Smid
      · exact Set.disjoint_left.mp hDisj_ps1 hιw_p hιw_Smid

  exact ⟨hLB1, hLB2, hLB3, hLB4, hLB5, hLB6a, hLB6b⟩

