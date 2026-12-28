import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part059
import Submission.ConwayDiagram.ZeroHandle.Part060

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_five_level_band_prism_slice_and_bicollar : SSBCStarAffineUpgradeProp →
    (∀ (M : ZHCombMan3) (Sigma_set P_set : Set (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      IsSSBCLocalTwoSidedSlice M Sigma_set P_set →
      ∃ (k : ℕ)
        (S_comp : Fin k → PBTCCombSurf2)
        (ι_comp : (i : Fin k) → Fin (S_comp i).n → Fin M.n),
        IsSSBCExtractedSurfFam M Sigma_set k S_comp ι_comp) →
    ∀ (M : ZHCombMan3)
      (B_in B_out : Set (Fin M.n → ℝ))
      (u : Fin M.n → ℝ)
      (c_star ε_star : ℝ),
      0 < ε_star →
      IsPECSStarAffineMan3 M →
      IsClosed B_in →
      IsClosed B_out →
      Disjoint B_in B_out →
      B_in ∪ B_out = M.bdryCarrier →
      (∀ w ∈ B_in, pecsLinEval u w < c_star - 2 * ε_star) →
      (∀ w ∈ B_out, c_star + 2 * ε_star < pecsLinEval u w) →
      (∀ v : Fin M.n, u v ∉ Set.Icc (c_star - 2 * ε_star) (c_star + 2 * ε_star)) →
      ∃ (N_sl : ZHCombMan3)
        (π_sl : (Fin N_sl.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
        (m₀ : ℕ)
        (S_fam_c : Fin m₀ → PBTCCombSurf2)
        (ι_fam_c : (j : Fin m₀) → Fin (S_fam_c j).n → Fin N_sl.n)
        (bic_fam_c : (j : Fin m₀) → (Fin (S_fam_c j).n → ℝ) × ℝ → (Fin N_sl.n → ℝ))
        (U_in_c U_out_c : Set (Fin N_sl.n → ℝ)),
        IsPECSStarAffineMan3 N_sl ∧
        Set.InjOn π_sl N_sl.carrier ∧
        π_sl '' N_sl.carrier = M.carrier ∧
        π_sl '' N_sl.bdryCarrier = M.bdryCarrier ∧
        (∀ t' ∈ N_sl.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_sl t' t) ∧
        IsPECSSepBicollaredSurf N_sl (π_sl ⁻¹' B_in ∩ N_sl.carrier)
          (π_sl ⁻¹' B_out ∩ N_sl.carrier) m₀ S_fam_c ι_fam_c bic_fam_c U_in_c U_out_c ∧
        (∀ j : Fin m₀, ∀ u_s ∈ (S_fam_c j).carrier, ∀ s ∈ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) = c_star + s * ε_star) ∧
        (∀ j : Fin m₀, ∀ s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ),
          ∀ t_sl ∈ N_sl.tets, ∀ σ ⊆ zhTetFinset t_sl, σ.Nonempty →
            ({z ∈ zhSimplexCarrier N_sl.n σ | ∀ v ∈ σ, 0 < z v} ∩
              bic_fam_c j '' ((S_fam_c j).carrier ×ˢ {s₀})).Nonempty →
            zhSimplexCarrier N_sl.n σ ⊆ bic_fam_c j '' ((S_fam_c j).carrier ×ˢ {s₀})) :=
by
  intro hUpgrade hExtract M B_in B_out u c_star ε_star
    hε hPECS_M hClosed_Bin hClosed_Bout hDisj_B hUnion_B hEval_Bin hEval_Bout hVert_avoid
  let N_sl := pecsBandMan M u c_star ε_star
  let π_sl := pecsBandProj M u c_star ε_star
  let R := (pecsBandCrossEdges M u c_star ε_star).length
  let C := pecsBandCutFin M u c_star ε_star
  let O := pecsBandOrigFin M u c_star ε_star

  obtain ⟨hN_ne, hN_nodup, hN_card4, hN_no_orphan, hRef, hInj, hImg,
          hSignDef, hUnsplitFace, hOrigIso, hLink2, hTri2Prism, hCollarCover⟩ :=
    pecs_band_carrier_bij_and_pos_refinement M u c_star ε_star hε
      hPECS_M.1.1 hPECS_M.1.2.1 hPECS_M.1.2.2.1 hPECS_M.1.2.2.2.1 hVert_avoid

  obtain ⟨hComb_sl, hBdry, hOrthoSlice⟩ :=
    pecs_band_man3_stars_and_ortho_slice M B_in B_out u c_star ε_star hε hPECS_M
      hClosed_Bin hClosed_Bout hDisj_B hUnion_B hEval_Bin hEval_Bout hVert_avoid
      hN_ne hN_nodup hN_card4 hN_no_orphan hRef hInj hImg hUnsplitFace

  have hAff_sl : IsPECSStarAffineMan3 N_sl := hUpgrade N_sl hComb_sl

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

  have hCarr_compact : IsCompact N_sl.carrier := by
    have hEq : N_sl.carrier = ⋃ t ∈ N_sl.tets.toFinset, zhSimplexCarrier N_sl.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact N_sl.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t _ => hSimp_compact N_sl.n (zhTetFinset t))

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

  have hDecomp_vec : ∀ {m₁ : ℕ} (w : Fin m₁ → ℝ),
      w = ∑ i : Fin m₁, w i • Pi.single i (1 : ℝ) := by
    intro m₁ w
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hLinEval_comp : ∀ (w : Fin N_sl.n → ℝ),
      pecsLinEval (fun j => pecsLinEval u (π_sl (Pi.single j 1))) w = pecsLinEval u (π_sl w) := by
    intro w
    have hπw : π_sl w = ∑ j : Fin N_sl.n, w j • π_sl (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hDecomp_vec w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_smul π_sl (w j) _)
    dsimp only [pecsLinEval]
    rw [hπw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin N_sl.n, (∑ i : Fin M.n, u i * (π_sl (Pi.single j 1)) i) * w j
        = ∑ j : Fin N_sl.n, ∑ i : Fin M.n, u i * (w j * (π_sl (Pi.single j 1)) i) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ i : Fin M.n, ∑ j : Fin N_sl.n, u i * (w j * (π_sl (Pi.single j 1)) i) := Finset.sum_comm
      _ = ∑ i : Fin M.n, u i * ∑ j : Fin N_sl.n, w j * (π_sl (Pi.single j 1)) i :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

  have hLinEval_single : ∀ x : Fin M.n, pecsLinEval u (Pi.single x (1 : ℝ)) = u x := by
    intro x
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [Pi.single_eq_of_ne hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx

  have hLinEval_linear : ∀ (α β : ℝ) (x y : Fin M.n → ℝ),
      pecsLinEval u (α • x + β • y) = α * pecsLinEval u x + β * pecsLinEval u y := by
    intro α β x y
    dsimp only [pecsLinEval]
    calc ∑ i : Fin M.n, u i * (α • x + β • y) i
        = ∑ i : Fin M.n, (α * (u i * x i) + β * (u i * y i)) :=
          Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      _ = α * (∑ i : Fin M.n, u i * x i) + β * (∑ i : Fin M.n, u i * y i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

  have hVertSigma : ∀ v : Fin N_sl.n,
      pecsLinEval u (π_sl (Pi.single v (1 : ℝ))) = c_star → ∃ r : Fin R, v = C r 2 := by
    intro v hval
    have hπv : π_sl (Pi.single v (1 : ℝ)) = pecsBandVertImg M u c_star ε_star v := by
      let v' : Fin (pecsBandNumVerts M u c_star ε_star) := v
      change (Fintype.linearCombination ℝ (pecsBandVertImg M u c_star ε_star))
          (Pi.single v' (1 : ℝ)) = pecsBandVertImg M u c_star ε_star v'
      rw [Fintype.linearCombination_apply, Finset.sum_eq_single v']
      · simp
      · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
      · intro hv'; exact absurd (Finset.mem_univ v') hv'
    rw [hπv] at hval
    dsimp [pecsBandVertImg] at hval
    by_cases hv : v.val < 5 * (pecsBandCrossEdges M u c_star ε_star).length
    · rw [dif_pos hv] at hval
      have hr : v.val / 5 < (pecsBandCrossEdges M u c_star ε_star).length := by omega
      let ab := (pecsBandCrossEdges M u c_star ε_star)[v.val / 5]'hr
      have hab_mem : ab ∈ pecsBandCrossEdges M u c_star ε_star := List.getElem_mem hr
      dsimp [pecsBandCrossEdges] at hab_mem
      have hab_prop := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hab_mem).2
      have hne : u ab.2 - u ab.1 ≠ 0 := by linarith [hab_prop.1, hab_prop.2.1]
      rw [hLinEval_linear, hLinEval_single, hLinEval_single] at hval
      let c_m : ℝ := c_star + (((v.val % 5 : ℕ) : ℝ) - 2) * ε_star
      have hcm_eq : ((u ab.2 - c_m) / (u ab.2 - u ab.1)) * u ab.1 +
          ((c_m - u ab.1) / (u ab.2 - u ab.1)) * u ab.2 = c_m := by
        field_simp [hne]
        ring
      change ((u ab.2 - c_m) / (u ab.2 - u ab.1)) * u ab.1 +
          ((c_m - u ab.1) / (u ab.2 - u ab.1)) * u ab.2 = c_star at hval
      rw [hcm_eq] at hval
      dsimp [c_m] at hval
      have hmul0 : (((v.val % 5 : ℕ) : ℝ) - 2) * ε_star = 0 := by linarith
      have hsub0 : ((v.val % 5 : ℕ) : ℝ) - 2 = 0 :=
        (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hε)
      have hrem_real : ((v.val % 5 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num; linarith
      have hrem : v.val % 5 = 2 := Nat.cast_injective hrem_real
      refine ⟨⟨v.val / 5, hr⟩, ?_⟩
      ext
      dsimp [C, pecsBandCutFin]
      omega
    · rw [dif_neg hv] at hval
      rw [hLinEval_single] at hval
      exfalso
      exact hVert_avoid ⟨v.val - 5 * (pecsBandCrossEdges M u c_star ε_star).length, by
        have hlt := v.isLt; dsimp [N_sl, pecsBandMan, pecsBandNumVerts] at hlt; omega⟩
        ⟨by linarith, by linarith⟩

  have hSimp_eval_diff : ∀ (s : Finset (Fin N_sl.n)) (w : Fin N_sl.n → ℝ),
      w ∈ zhSimplexCarrier N_sl.n s →
      pecsLinEval u (π_sl w) - c_star =
        ∑ j ∈ s, (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w j := by
    intro s w hw
    rw [← hLinEval_comp w]
    change (∑ j : Fin N_sl.n, pecsLinEval u (π_sl (Pi.single j 1)) * w j) - c_star = _
    have hsum1 : ∑ j : Fin N_sl.n, pecsLinEval u (π_sl (Pi.single j 1)) * w j =
        ∑ j ∈ s, pecsLinEval u (π_sl (Pi.single j 1)) * w j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => ?_)
      rw [hw.2.2 j hj, mul_zero]
    have hsum2 : ∑ j ∈ s, w j = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hw.2.2 j hj)
    rw [hsum1]
    calc (∑ j ∈ s, pecsLinEval u (π_sl (Pi.single j 1)) * w j) - c_star
        = (∑ j ∈ s, pecsLinEval u (π_sl (Pi.single j 1)) * w j) - c_star * (∑ j ∈ s, w j) := by
            rw [hsum2, mul_one]
      _ = ∑ j ∈ s, (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)

  let Sigma_set : Set (Fin N_sl.n → ℝ) := {z ∈ N_sl.carrier | pecsLinEval u (π_sl z) = c_star}
  let P_set : Set (Fin N_sl.n → ℝ) := {z ∈ N_sl.carrier | c_star ≤ pecsLinEval u (π_sl z)}

  have hSlice0 : IsSSBCLocalTwoSidedSlice N_sl Sigma_set P_set := by
    have hCont_eval : Continuous (fun z : Fin N_sl.n → ℝ => pecsLinEval u (π_sl z)) := by
      dsimp [pecsLinEval]
      exact continuous_finset_sum _ (fun i _ =>
        continuous_const.mul ((continuous_apply i).comp π_sl.continuous_of_finiteDimensional))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hCarr_compact.isClosed.inter (isClosed_eq hCont_eval continuous_const)
    · intro z hz
      refine ⟨hz.1, fun hz_bdry => ?_⟩
      have hπ_bdry : π_sl z ∈ M.bdryCarrier := by
        rw [← hBdry]
        exact ⟨z, hz_bdry, rfl⟩
      rw [← hUnion_B] at hπ_bdry
      rcases hπ_bdry with hBin | hBout
      · linarith [hEval_Bin (π_sl z) hBin, hz.2]
      · linarith [hEval_Bout (π_sl z) hBout, hz.2]
    · intro t' ht'
      rw [Set.disjoint_left]
      intro w ⟨hw_simp, hw_pos⟩ hw_sig
      have hSign2 := hSignDef t' ht' 2
      have hc2 : c_star + (((2 : Fin 5).val : ℝ) - 2) * ε_star = c_star := by norm_num
      dsimp only at hSign2
      rw [hc2] at hSign2
      have hdiff0 : ∑ j ∈ zhTetFinset t',
          (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w j = 0 := by
        have h := hSimp_eval_diff (zhTetFinset t') w hw_simp
        linarith [hw_sig.2]
      apply hSign2.2
      intro v' hv'
      have hw_v' : 0 < w v' := hw_pos v' hv'
      rcases hSign2.1 with hLe | hGe
      · have hsum_neg : ∑ j ∈ zhTetFinset t',
            (c_star - pecsLinEval u (π_sl (Pi.single j 1))) * w j = 0 := by
          calc ∑ j ∈ zhTetFinset t', (c_star - pecsLinEval u (π_sl (Pi.single j 1))) * w j
              = - ∑ j ∈ zhTetFinset t',
                  (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w j := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl (fun j _ => by ring)
            _ = 0 := by rw [hdiff0, neg_zero]
        have hterm_le : (c_star - pecsLinEval u (π_sl (Pi.single v' 1))) * w v' ≤ 0 := by
          rw [← hsum_neg]
          exact Finset.single_le_sum
            (f := fun j => (c_star - pecsLinEval u (π_sl (Pi.single j 1))) * w j)
            (fun j hj => mul_nonneg (by linarith [hLe j hj]) (hw_simp.1 j)) hv'
        nlinarith [hLe v' hv']
      · have hterm_le : (pecsLinEval u (π_sl (Pi.single v' 1)) - c_star) * w v' ≤ 0 := by
          rw [← hdiff0]
          exact Finset.single_le_sum
            (f := fun j => (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w j)
            (fun j hj => mul_nonneg (by linarith [hGe j hj]) (hw_simp.1 j)) hv'
        nlinarith [hGe v' hv']
    · intro t' ht' s hs_sub _ ⟨w₀, ⟨hw₀_simp, hw₀_pos⟩, hw₀_sig⟩
      have hSign2 := hSignDef t' ht' 2
      have hc2 : c_star + (((2 : Fin 5).val : ℝ) - 2) * ε_star = c_star := by norm_num
      dsimp only at hSign2
      rw [hc2] at hSign2
      have hdiff0 : ∑ j ∈ s,
          (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w₀ j = 0 := by
        have h := hSimp_eval_diff s w₀ hw₀_simp
        linarith [hw₀_sig.2]
      have hs_eq : ∀ v' ∈ s, pecsLinEval u (π_sl (Pi.single v' 1)) = c_star := by
        intro v' hv'
        have hv'_tet : v' ∈ zhTetFinset t' := hs_sub hv'
        have hw₀_v' : 0 < w₀ v' := hw₀_pos v' hv'
        rcases hSign2.1 with hLe | hGe
        · have hsum_neg : ∑ j ∈ s,
              (c_star - pecsLinEval u (π_sl (Pi.single j 1))) * w₀ j = 0 := by
            calc ∑ j ∈ s, (c_star - pecsLinEval u (π_sl (Pi.single j 1))) * w₀ j
                = - ∑ j ∈ s, (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w₀ j := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl (fun j _ => by ring)
              _ = 0 := by rw [hdiff0, neg_zero]
          have hterm_le : (c_star - pecsLinEval u (π_sl (Pi.single v' 1))) * w₀ v' ≤ 0 := by
            rw [← hsum_neg]
            exact Finset.single_le_sum
              (f := fun j => (c_star - pecsLinEval u (π_sl (Pi.single j 1))) * w₀ j)
              (fun j hj => mul_nonneg (by linarith [hLe j (hs_sub hj)]) (hw₀_simp.1 j)) hv'
          nlinarith [hLe v' hv'_tet]
        · have hterm_le : (pecsLinEval u (π_sl (Pi.single v' 1)) - c_star) * w₀ v' ≤ 0 := by
            rw [← hdiff0]
            exact Finset.single_le_sum
              (f := fun j => (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w₀ j)
              (fun j hj => mul_nonneg (by linarith [hGe j (hs_sub hj)]) (hw₀_simp.1 j)) hv'
          nlinarith [hGe v' hv'_tet]
      intro w hw
      have hw_tet : w ∈ zhSimplexCarrier N_sl.n (zhTetFinset t') :=
        ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hs_sub his))⟩
      refine ⟨⟨t', ht', hw_tet⟩, ?_⟩
      have hdiff_w := hSimp_eval_diff s w hw
      have hsum_zero : ∑ j ∈ s, (pecsLinEval u (π_sl (Pi.single j 1)) - c_star) * w j = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [hs_eq j hj, sub_self, zero_mul])
      linarith
    · intro v hv_sig
      obtain ⟨r, rfl⟩ := hVertSigma v hv_sig.2
      obtain ⟨slicePos, hsp0, hsp_inj, hsp_z, hsp_ball⟩ :=
        hOrthoSlice r 2 (by simp)
      refine ⟨slicePos, hsp0, hsp_inj, ?_, ?_, hsp_ball⟩
      · intro w hw
        have hw_carr : w ∈ N_sl.carrier := by
          rcases hw with ⟨t', ht', _, hw_simp⟩
          exact ⟨t', ht', hw_simp⟩
        have hz_eq := hsp_z w hw
        have h2 : (((2 : Fin 5).val : ℝ) - 2) = 0 := by norm_num
        rw [h2, sub_zero] at hz_eq
        constructor
        · intro h0
          rw [h0] at hz_eq
          have hmul : ((pecsLinEval u (π_sl w) - c_star) / ε_star) * ε_star = 0 * ε_star :=
            congrArg (· * ε_star) hz_eq.symm
          rw [div_mul_cancel₀ _ (ne_of_gt hε), zero_mul] at hmul
          exact ⟨hw_carr, by linarith⟩
        · intro hw_sig
          rw [hz_eq, hw_sig.2, sub_self, zero_div]
      · intro w hw
        have hw_carr : w ∈ N_sl.carrier := by
          rcases hw with ⟨t', ht', _, hw_simp⟩
          exact ⟨t', ht', hw_simp⟩
        have hz_eq := hsp_z w hw
        have h2 : (((2 : Fin 5).val : ℝ) - 2) = 0 := by norm_num
        rw [h2, sub_zero] at hz_eq
        constructor
        · intro h0
          rw [hz_eq] at h0
          have hmul := mul_nonneg h0 (le_of_lt hε)
          rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
          exact ⟨hw_carr, by linarith⟩
        · intro hw_P
          rw [hz_eq]
          exact div_nonneg (by linarith [hw_P.2]) (le_of_lt hε)

  obtain ⟨m₀, S_fam_c, ι_fam_c, hExt⟩ := hExtract N_sl Sigma_set P_set hAff_sl.1 hSlice0
  let bic_fam_c : (j : Fin m₀) → (Fin (S_fam_c j).n → ℝ) × ℝ → (Fin N_sl.n → ℝ) :=
    fun j => pecsBandGlobalBic M u c_star ε_star (ι_fam_c j)

  have hSurfVertSigma : ∀ (j : Fin m₀) (w : Fin (S_fam_c j).n),
      pecsLinEval u (π_sl (Pi.single (ι_fam_c j w) (1 : ℝ))) = c_star := by
    intro j w
    obtain ⟨f, hf_mem, hw_mem⟩ := (hExt.1 j).1.2.2.2.1 w
    have hw_carr : (Pi.single w (1 : ℝ) : Fin (S_fam_c j).n → ℝ) ∈ (S_fam_c j).carrier :=
      ⟨f, hf_mem, hSimp_single hw_mem⟩
    have hPush_single : pbtcPushLinear (ι_fam_c j) (Pi.single w (1 : ℝ)) =
        Pi.single (ι_fam_c j w) (1 : ℝ) := by
      dsimp [pbtcPushLinear]
      rw [Finset.sum_eq_single w]
      · simp
      · intro i _ hiw; simp [Pi.single_eq_of_ne hiw]
      · intro hw'; exact absurd (Finset.mem_univ w) hw'
    have hMem_sig : Pi.single (ι_fam_c j w) (1 : ℝ) ∈ Sigma_set := by
      rw [← hExt.2.2.1, ← hPush_single]
      exact Set.mem_iUnion.mpr ⟨j, ⟨Pi.single w 1, hw_carr, rfl⟩⟩
    exact hMem_sig.2

  have hBicFam : ∀ j : Fin m₀,
      Continuous (bic_fam_c j) ∧
      (∀ u_s ∈ (S_fam_c j).carrier,
        bic_fam_c j (u_s, 0) = pbtcPushLinear (ι_fam_c j) u_s ∧
        ∀ s ∈ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) = c_star + s * ε_star ∧
          (∀ r : Fin R,
            ∑ m : Fin 5, (bic_fam_c j (u_s, s)) (C r m) = (pbtcPushLinear (ι_fam_c j) u_s) (C r 2)) ∧
          ∑ r : Fin R, ∑ m : Fin 5, ((m.val : ℝ) - 2) * (bic_fam_c j (u_s, s)) (C r m) = s) ∧
      (∀ f ∈ (S_fam_c j).tris,
        IsZHChartPAOn (pecsStdTriPrism3 (-2) 2)
          (fun x => bic_fam_c j (pecsStdTriEmbed (S_fam_c j).n f x, x 2))) ∧
      (∀ f ∈ (S_fam_c j).tris, ∀ r₀ r₁ r₂ : Fin R, ∀ m : Fin 4, ∀ posPar : Bool,
        r₀ < r₁ → r₁ < r₂ →
        (pbtcTriFinset f).image (ι_fam_c j) = {C r₀ 2, C r₁ 2, C r₂ 2} →
        bic_fam_c j '' (zhSimplexCarrier (S_fam_c j).n (pbtcTriFinset f) ×ˢ
            Set.Icc ((m.val : ℝ) - 2) ((m.val : ℝ) - 1)) =
          ⋃ tp ∈ kstPrism3
            (C r₀ ⟨m.val, by omega⟩, C r₁ ⟨m.val, by omega⟩, C r₂ ⟨m.val, by omega⟩)
            (C r₀ ⟨m.val + 1, by omega⟩, C r₁ ⟨m.val + 1, by omega⟩, C r₂ ⟨m.val + 1, by omega⟩)
            posPar, zhSimplexCarrier N_sl.n (zhTetFinset tp)) := by
    intro j
    have hVert_j : ∀ w : Fin (S_fam_c j).n, ∃ r : Fin R, ι_fam_c j w = C r 2 :=
      fun w => hVertSigma (ι_fam_c j w) (hSurfVertSigma j w)
    obtain ⟨hBic_cont, hBic_eval, hBic_prism⟩ :=
      pecs_band_global_bic_pa_and_prism_bij M u c_star ε_star (S_fam_c j).n (ι_fam_c j)
        hε (hExt.1 j).2.2.1 hVert_j
    refine ⟨hBic_cont, ?_, ?_, ?_⟩
    · intro u_s ⟨f, _, hu_simp⟩
      exact hBic_eval u_s hu_simp.1 hu_simp.2.1
    · intro f hf
      have hf_card3 : (pbtcTriFinset f).card = 3 := (hExt.1 j).1.2.2.1 f hf
      have hImg_card3 : ((pbtcTriFinset f).image (ι_fam_c j)).card = 3 := by
        rw [Finset.card_image_of_injective _ (hExt.1 j).2.2.1]
        exact hf_card3
      have hImg_val : ∀ x ∈ (pbtcTriFinset f).image (ι_fam_c j),
          pecsLinEval u (π_sl (Pi.single x 1)) = c_star := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
        exact hSurfVertSigma j w
      obtain ⟨r₀, r₁, r₂, hr01, hr12, hImg_eq, _⟩ :=
        hTri2Prism ((pbtcTriFinset f).image (ι_fam_c j)) hImg_card3 ((hExt.1 j).2.2.2 f hf) hImg_val
      exact (hBic_prism f r₀ r₁ r₂ hf_card3 hr01 hr12 hImg_eq).1
    · intro f hf r₀ r₁ r₂ m posPar hr01 hr12 hImg_eq
      exact (hBic_prism f r₀ r₁ r₂ ((hExt.1 j).1.2.2.1 f hf) hr01 hr12 hImg_eq).2 m posPar

  have hCalib_c : ∀ j : Fin m₀, ∀ u_s ∈ (S_fam_c j).carrier, ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      pecsLinEval u (π_sl (bic_fam_c j (u_s, s))) = c_star + s * ε_star := by
    intro j u_s hu_s s hs
    exact (((hBicFam j).2.1 u_s hu_s).2 s hs).1

  obtain ⟨U_in_c, U_out_c, hSep_c, hSubcomp_c⟩ :=
    pecs_band_monochromatic_bicollar_and_subcomplex M B_in B_out u c_star ε_star
      m₀ S_fam_c ι_fam_c hε hClosed_Bin hClosed_Bout hDisj_B hUnion_B
      hEval_Bin hEval_Bout hVert_avoid hInj hBdry
      hSignDef hOrigIso hLink2 hTri2Prism hCollarCover hOrthoSlice hExt hBicFam

  exact ⟨N_sl, π_sl, m₀, S_fam_c, ι_fam_c, bic_fam_c, U_in_c, U_out_c,
    hAff_sl, hInj, hImg, hBdry, hRef, hSep_c, hCalib_c, hSubcomp_c⟩


theorem pecs_barycentric_subdiv_man3_and_surf2_euler : SSBCStarAffineUpgradeProp →
    ∀ (N : ZHCombMan3)
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (δ_mesh : ℝ),
      0 < δ_mesh →
      IsPECSStarAffineMan3 N →
      (∀ j : Fin m,
        IsPBTCClosedOrientSurf2 (S_fam j) ∧
        IsPreconnected (S_fam j).carrier ∧
        Function.Injective (ι_fam j) ∧
        (∀ f ∈ (S_fam j).tris, ∃ t ∈ N.tets, (pbtcTriFinset f).image (ι_fam j) ⊆ zhTetFinset t)) →
      ∃ (N' : ZHCombMan3)
        (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
        (S_fam' : Fin m → PBTCCombSurf2)
        (ι_fam' : (j : Fin m) → Fin (S_fam' j).n → Fin N'.n)
        (π_S : (j : Fin m) → (Fin (S_fam' j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
        IsPECSStarAffineMan3 N' ∧
        Set.InjOn π' N'.carrier ∧
        π' '' N'.carrier = N.carrier ∧
        π' '' N'.bdryCarrier = N.bdryCarrier ∧
        (∀ t' ∈ N'.tets, ∃ t ∈ N.tets, pecsTetRefinesPos π' t' t) ∧
        (∀ t' ∈ N'.tets,
          ∀ w₁ ∈ zhSimplexCarrier N'.n (zhTetFinset t'),
          ∀ w₂ ∈ zhSimplexCarrier N'.n (zhTetFinset t'),
            ‖π' w₁ - π' w₂‖ < δ_mesh) ∧
        (∀ j : Fin m,
          IsPBTCClosedOrientSurf2 (S_fam' j) ∧
          IsPreconnected (S_fam' j).carrier ∧
          pecsSurfEuler (S_fam' j) = pecsSurfEuler (S_fam j) ∧
          Function.Injective (ι_fam' j) ∧
          (∀ f' ∈ (S_fam' j).tris,
            ∃ t' ∈ N'.tets, (pbtcTriFinset f').image (ι_fam' j) ⊆ zhTetFinset t') ∧
          Set.InjOn (π_S j) (S_fam' j).carrier ∧
          π_S j '' (S_fam' j).carrier = (S_fam j).carrier ∧
          (∀ f' ∈ (S_fam' j).tris, ∃ f ∈ (S_fam j).tris,
            π_S j '' zhSimplexCarrier (S_fam' j).n (pbtcTriFinset f') ⊆
              zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) ∧
          (∀ u' : Fin (S_fam' j).n → ℝ,
            π' (pbtcPushLinear (ι_fam' j) u') = pbtcPushLinear (ι_fam j) (π_S j u'))) :=
by
  intro hUpgrade N m S_fam ι_fam δ_mesh hδ_mesh hAff_N hSurf_fam
  have hFin4Opp : ∀ ia ib ic id_ : Fin 4,
      ia ≠ ib → ic ≠ ia → ic ≠ ib → id_ ≠ ia → id_ ≠ ib → id_ ≠ ic →
      ¬ (zhTetHasOrientedFace ((0, 1, 2, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4) ib ic id_ = true ∧
         zhTetHasOrientedFace ((0, 1, 2, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4) ia ic id_ = true) := by
    intro ia ib
    fin_cases ia <;> fin_cases ib <;> dsimp <;> decide
  have hFin3Opp : ∀ ia ib ic : Fin 3,
      ia ≠ ib → ic ≠ ia → ic ≠ ib →
      ¬ (pbtcTriHasDirEdge ((0, 1, 2) : Fin 3 × Fin 3 × Fin 3) ib ic = true ∧
         pbtcTriHasDirEdge ((0, 1, 2) : Fin 3 × Fin 3 × Fin 3) ia ic = true) ∧
      ¬ (pbtcTriHasDirEdge ((0, 1, 2) : Fin 3 × Fin 3 × Fin 3) ic ib = true ∧
         pbtcTriHasDirEdge ((0, 1, 2) : Fin 3 × Fin 3 × Fin 3) ic ia = true) := by
    decide
  classical
  
  
  
  have hRep_inj : ∀ {n : ℕ} (target : Fin n), Function.Injective (fc1iRepVert target) := by
    intro n target u₁ u₂ h
    dsimp only [fc1iRepVert] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd h (Fin.castSucc_ne_last u₂).symm
    · exact absurd h (Fin.castSucc_ne_last u₁)
    · exact Fin.castSucc_injective n h

  have hLast_mem_rep : ∀ {n : ℕ} (target : Fin n) (s : Finset (Fin n)),
      Fin.last n ∈ s.image (fc1iRepVert target) ↔ target ∈ s := by
    intro n target s
    simp only [Finset.mem_image, fc1iRepVert]
    constructor
    · rintro ⟨u, hu, heq⟩
      split_ifs at heq with hut
      · rwa [← hut]
      · exact absurd heq (Fin.castSucc_ne_last u)
    · intro ht
      exact ⟨target, ht, by simp⟩

  have hCast_mem_rep : ∀ {n : ℕ} (target u : Fin n) (s : Finset (Fin n)),
      u.castSucc ∈ s.image (fc1iRepVert target) ↔ (u ∈ s ∧ u ≠ target) := by
    intro n target u s
    simp only [Finset.mem_image, fc1iRepVert]
    constructor
    · rintro ⟨v, hv, heq⟩
      split_ifs at heq with hvt
      · exact absurd heq.symm (Fin.castSucc_ne_last u)
      · have huv : v = u := Fin.castSucc_injective n heq
        subst huv
        exact ⟨hv, hvt⟩
    · rintro ⟨hu, hne⟩
      exact ⟨u, hu, by simp [hne]⟩

  have hLast_not_mem_cast : ∀ {n : ℕ} (s : Finset (Fin n)),
      Fin.last n ∉ s.image Fin.castSucc := by
    intro n s h
    rcases Finset.mem_image.mp h with ⟨u, _, heq⟩
    exact Fin.castSucc_ne_last u heq

  have hCast_mem_cast : ∀ {n : ℕ} (u : Fin n) (s : Finset (Fin n)),
      u.castSucc ∈ s.image Fin.castSucc ↔ u ∈ s := by
    intro n u s
    simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]

  have hRep_eq_cast_of_not_mem : ∀ {n : ℕ} {target : Fin n} {s : Finset (Fin n)},
      target ∉ s → s.image (fc1iRepVert target) = s.image Fin.castSucc := by
    intro n target s hnot
    ext w
    refine Fin.lastCases ?_ (fun u => ?_) w
    · simp [hLast_mem_rep, hnot, hLast_not_mem_cast]
    · simp [hCast_mem_rep, hCast_mem_cast]
      intro hu heq
      subst heq
      exact absurd hu hnot

  have hFlatMap_filter_len : ∀ {α β : Type} (L : List α) (emit : α → List β)
      (p : β → Bool) (q : α → Bool) (c : ℕ),
      (∀ τ ∈ L, ((emit τ).filter p).length = c * (if q τ then 1 else 0)) →
      ((L.flatMap emit).filter p).length = c * (L.filter q).length := by
    intro α β L emit p q c h
    induction L with
    | nil => simp
    | cons τ rest ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append,
        h τ List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem τ hx)),
        List.filter_cons]
      split_ifs <;> simp [Nat.mul_add] <;> omega

  have hNodup_map_inj : ∀ {α β : Type} {L : List α} {F : α → β},
      (L.map F).Nodup → ∀ x ∈ L, ∀ y ∈ L, F x = F y → x = y := by
    intro α β L F hnd
    induction L with
    | nil => intro x hx; cases hx
    | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnot, hnd_rest⟩
      intro x hx y hy hEq
      rcases List.mem_cons.mp hx with rfl | hx_r <;>
        rcases List.mem_cons.mp hy with rfl | hy_r
      · rfl
      · exfalso; exact hnot (hEq ▸ List.mem_map_of_mem hy_r)
      · exfalso; exact hnot (hEq.symm ▸ List.mem_map_of_mem hx_r)
      · exact ih hnd_rest x hx_r y hy_r hEq

  have hFilter_card_eq_le_one : ∀ {α : Type} [DecidableEq α] {n : ℕ}
      (L : List α) (F : α → Finset (Fin n)) (S₀ : Finset (Fin n)),
      (L.map F).Nodup →
      ((L.filter (fun τ => decide (F τ = S₀))).length = 1 ↔ ∃ τ ∈ L, F τ = S₀) ∧
      ((¬ ∃ τ ∈ L, F τ = S₀) → (L.filter (fun τ => decide (F τ = S₀))).length = 0) := by
    intro α _ n L F S₀ hnd
    have hZero : (¬ ∃ τ ∈ L, F τ = S₀) → (L.filter (fun τ => decide (F τ = S₀))).length = 0 := by
      intro hno
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro τ hτ
      simp only [decide_eq_true_eq]
      exact fun heq => hno ⟨τ, hτ, heq⟩
    refine ⟨⟨fun h1 => ?_, ?_⟩, hZero⟩
    · by_contra hno
      have h0 := hZero hno
      omega
    · rintro ⟨τ₀, hτ₀, hF₀⟩
      have hSub : ∀ τ ∈ L.filter (fun τ => decide (F τ = S₀)), τ = τ₀ := by
        intro τ hmem
        rw [List.mem_filter, decide_eq_true_eq] at hmem
        exact hNodup_map_inj hnd τ hmem.1 τ₀ hτ₀ (hmem.2.trans hF₀.symm)
      have hMem0 : τ₀ ∈ L.filter (fun τ => decide (F τ = S₀)) :=
        List.mem_filter.mpr ⟨hτ₀, decide_eq_true hF₀⟩
      have hndF : (L.filter (fun τ => decide (F τ = S₀))).Nodup :=
        (List.Nodup.of_map F hnd).filter _
      rcases hflt : L.filter (fun τ => decide (F τ = S₀)) with _ | ⟨x, _ | ⟨y, rs⟩⟩
      · rw [hflt] at hMem0; cases hMem0
      · rfl
      · rw [hflt] at hndF
        have hx : x = τ₀ := hSub x (by rw [hflt]; simp)
        have hy : y = τ₀ := hSub y (by rw [hflt]; simp)
        rw [hx, hy] at hndF
        simp at hndF

  let emitGen {α β : Type} {n : ℕ} (F : α → Finset (Fin n))
      (mapV : (Fin n → Fin (n + 1)) → α → β) (a b : Fin n) (τ : α) : List β :=
    if a ∈ F τ ∧ b ∈ F τ then
      [mapV (fc1iRepVert b) τ, mapV (fc1iRepVert a) τ]
    else
      [mapV Fin.castSucc τ]

  have hBisect_basic : ∀ {α β : Type} {n k : ℕ}
      (L : List α) (F : α → Finset (Fin n))
      (mapV : (Fin n → Fin (n + 1)) → α → β) (F' : β → Finset (Fin (n + 1)))
      (a b : Fin n),
      a ≠ b →
      (∀ (g : Fin n → Fin (n + 1)) (τ : α), F' (mapV g τ) = (F τ).image g) →
      (L.map F).Nodup →
      (∀ τ ∈ L, (F τ).card = k) →
      let L' := L.flatMap (emitGen F mapV a b)
      (L ≠ [] → L' ≠ []) ∧
      (∀ τ' ∈ L', (F' τ').card = k) ∧
      (∀ τ' ∈ L', ¬ (a.castSucc ∈ F' τ' ∧ b.castSucc ∈ F' τ')) ∧
      (L'.map F').Nodup ∧
      ((∀ v : Fin n, ∃ τ ∈ L, v ∈ F τ) → (∃ τ₀ ∈ L, a ∈ F τ₀ ∧ b ∈ F τ₀) →
        ∀ v' : Fin (n + 1), ∃ τ' ∈ L', v' ∈ F' τ') := by
    intro α β n k L F mapV F' a b hab hMapF hNodup hCard
    dsimp only
    have hEmit_props : ∀ τ ∈ L, ∀ τ' ∈ emitGen F mapV a b τ,
        (F' τ').card = k ∧ ¬ (a.castSucc ∈ F' τ' ∧ b.castSucc ∈ F' τ') := by
      intro τ hτ τ' hτ'
      dsimp only [emitGen] at hτ'
      split_ifs at hτ' with hab_in
      · rcases List.mem_cons.mp hτ' with rfl | hrest
        · rw [hMapF]
          refine ⟨(Finset.card_image_of_injective _ (hRep_inj b)).trans (hCard τ hτ), ?_⟩
          rintro ⟨_, hb_in⟩
          exact ((hCast_mem_rep b b (F τ)).mp hb_in).2 rfl
        · rcases List.mem_singleton.mp hrest with rfl
          rw [hMapF]
          refine ⟨(Finset.card_image_of_injective _ (hRep_inj a)).trans (hCard τ hτ), ?_⟩
          rintro ⟨ha_in, _⟩
          exact ((hCast_mem_rep a a (F τ)).mp ha_in).2 rfl
      · rcases List.mem_singleton.mp hτ' with rfl
        rw [hMapF]
        refine ⟨(Finset.card_image_of_injective _ (Fin.castSucc_injective n)).trans (hCard τ hτ), ?_⟩
        rw [hCast_mem_cast, hCast_mem_cast]
        exact hab_in
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hne hEmpty
      rcases List.exists_mem_of_ne_nil L hne with ⟨τ₀, hτ₀⟩
      have hex : ∃ τ', τ' ∈ emitGen F mapV a b τ₀ := by
        dsimp only [emitGen]; split_ifs <;> exact ⟨_, List.mem_cons_self⟩
      rcases hex with ⟨τ', hτ'⟩
      have hmem : τ' ∈ L.flatMap (emitGen F mapV a b) := List.mem_flatMap.mpr ⟨τ₀, hτ₀, hτ'⟩
      rw [hEmpty] at hmem; cases hmem
    · intro τ' hτ'
      rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hmem⟩
      exact (hEmit_props τ hτ τ' hmem).1
    · intro τ' hτ'
      rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ, hmem⟩
      exact (hEmit_props τ hτ τ' hmem).2
    · have hOwner : ∀ τ₁ τ₂ : α, ∀ S' : Finset (Fin (n + 1)),
          S' ∈ (emitGen F mapV a b τ₁).map F' →
          S' ∈ (emitGen F mapV a b τ₂).map F' →
          F τ₁ = F τ₂ := by
        intro τ₁ τ₂ S' h1 h2
        by_cases hm : Fin.last n ∈ S'
        · have hBranch : ∀ τ : α, S' ∈ (emitGen F mapV a b τ).map F' →
              a ∈ F τ ∧ b ∈ F τ ∧
              (if a.castSucc ∈ S' then S' = (F τ).image (fc1iRepVert b)
               else S' = (F τ).image (fc1iRepVert a)) := by
            intro τ hS
            dsimp only [emitGen] at hS
            split_ifs at hS with hab_τ
            · refine ⟨hab_τ.1, hab_τ.2, ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
                hMapF] at hS
              rcases hS with rfl | rfl
              · have ha_mem : a.castSucc ∈ (F τ).image (fc1iRepVert b) :=
                  (hCast_mem_rep b a (F τ)).mpr ⟨hab_τ.1, hab⟩
                simp [ha_mem]
              · have ha_nmem : a.castSucc ∉ (F τ).image (fc1iRepVert a) := by
                  rw [hCast_mem_rep]; exact fun h => h.2 rfl
                simp [ha_nmem]
            · simp only [List.map_cons, List.map_nil, List.mem_singleton, hMapF] at hS
              subst hS
              exact absurd hm (hLast_not_mem_cast (F τ))
          obtain ⟨_, _, hEq1⟩ := hBranch τ₁ h1
          obtain ⟨_, _, hEq2⟩ := hBranch τ₂ h2
          by_cases haS : a.castSucc ∈ S'
          · simp only [haS, ↓reduceIte] at hEq1 hEq2
            exact Finset.image_injective (hRep_inj b) (hEq1.symm.trans hEq2)
          · simp only [haS, ↓reduceIte] at hEq1 hEq2
            exact Finset.image_injective (hRep_inj a) (hEq1.symm.trans hEq2)
        · have hBranch0 : ∀ τ : α, S' ∈ (emitGen F mapV a b τ).map F' →
              S' = (F τ).image Fin.castSucc := by
            intro τ hS
            dsimp only [emitGen] at hS
            split_ifs at hS with hab_τ
            · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
                hMapF] at hS
              rcases hS with rfl | rfl
              · exact absurd ((hLast_mem_rep b (F τ)).mpr hab_τ.2) hm
              · exact absurd ((hLast_mem_rep a (F τ)).mpr hab_τ.1) hm
            · simpa [hMapF] using hS
          have hEq1 := hBranch0 τ₁ h1
          have hEq2 := hBranch0 τ₂ h2
          exact Finset.image_injective (Fin.castSucc_injective n) (hEq1.symm.trans hEq2)
      have hEmit_nd : ∀ τ : α, ((emitGen F mapV a b τ).map F').Nodup := by
        intro τ
        dsimp only [emitGen]
        split_ifs with hab_τ
        · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, hMapF]
          intro hEq
          have ha_mem : a.castSucc ∈ (F τ).image (fc1iRepVert b) :=
            (hCast_mem_rep b a (F τ)).mpr ⟨hab_τ.1, hab⟩
          rw [hEq, hCast_mem_rep] at ha_mem
          exact ha_mem.2 rfl
        · simp
      have hInd : ∀ M : List α, (M.map F).Nodup →
          ((M.flatMap (emitGen F mapV a b)).map F').Nodup := by
        intro M hndM
        induction M with
        | nil => simp
        | cons τ rest ih =>
          rw [List.map_cons, List.nodup_cons] at hndM
          rcases hndM with ⟨hnotM, hnd_rest⟩
          rw [List.flatMap_cons, List.map_append, List.nodup_append]
          refine ⟨hEmit_nd τ, ih hnd_rest, ?_⟩
          intro S₁ hS1 S₂ hS2 hEq
          subst hEq
          rcases List.mem_map.mp hS2 with ⟨τ', hτ'_mem, hF'eq⟩
          rcases List.mem_flatMap.mp hτ'_mem with ⟨τ₂, hτ₂, hτ'₂⟩
          have hS2' : S₁ ∈ (emitGen F mapV a b τ₂).map F' := hF'eq ▸ List.mem_map_of_mem hτ'₂
          have hFeq : F τ = F τ₂ := hOwner τ τ₂ S₁ hS1 hS2'
          exact hnotM (hFeq ▸ List.mem_map_of_mem hτ₂)
      exact hInd L hNodup
    · intro hCov ⟨τ₀, hτ₀, hab₀⟩ v'
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · refine ⟨mapV (fc1iRepVert b) τ₀, List.mem_flatMap.mpr ⟨τ₀, hτ₀, ?_⟩, ?_⟩
        · dsimp only [emitGen]; simp [hab₀]
        · rw [hMapF]; exact (hLast_mem_rep b (F τ₀)).mpr hab₀.2
      · obtain ⟨τ, hτ, hv⟩ := hCov v
        by_cases hab_τ : a ∈ F τ ∧ b ∈ F τ
        · by_cases hvb : v = b
          · subst hvb
            refine ⟨mapV (fc1iRepVert a) τ, List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
            · dsimp only [emitGen]; simp [hab_τ]
            · rw [hMapF]; exact (hCast_mem_rep a v (F τ)).mpr ⟨hv, hab.symm⟩
          · refine ⟨mapV (fc1iRepVert b) τ, List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
            · dsimp only [emitGen]; simp [hab_τ]
            · rw [hMapF]; exact (hCast_mem_rep b v (F τ)).mpr ⟨hv, hvb⟩
        · refine ⟨mapV Fin.castSucc τ, List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩, ?_⟩
          · dsimp only [emitGen]; simp [hab_τ]
          · rw [hMapF]; exact (hCast_mem_cast v (F τ)).mpr hv

  have hBisect_codim1 : ∀ {α β : Type} {n k : ℕ}
      (L : List α) (F : α → Finset (Fin n))
      (mapV : (Fin n → Fin (n + 1)) → α → β) (F' : β → Finset (Fin (n + 1)))
      (a b : Fin n),
      a ≠ b →
      (∀ (g : Fin n → Fin (n + 1)) (τ : α), F' (mapV g τ) = (F τ).image g) →
      (∀ τ ∈ L, (F τ).card = k) →
      ∀ σ' : Finset (Fin (n + 1)), σ'.card + 1 = k →
        let L' := L.flatMap (emitGen F mapV a b)
        ((Fin.last n ∉ σ' → ¬ (a.castSucc ∈ σ' ∧ b.castSucc ∈ σ') →
          let σ := Finset.univ.filter (fun u : Fin n => u.castSucc ∈ σ')
          σ' = σ.image Fin.castSucc ∧ σ.card = σ'.card ∧ ¬ (a ∈ σ ∧ b ∈ σ) ∧
          (L'.filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
            (L.filter (fun τ => decide (σ ⊆ F τ))).length) ∧
        (Fin.last n ∈ σ' → a.castSucc ∈ σ' → b.castSucc ∉ σ' →
          let σ := insert b (Finset.univ.filter (fun u : Fin n => u.castSucc ∈ σ'))
          σ' = σ.image (fc1iRepVert b) ∧ σ.card = σ'.card ∧ a ∈ σ ∧ b ∈ σ ∧
          (L'.filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
            (L.filter (fun τ => decide (σ ⊆ F τ))).length) ∧
        (Fin.last n ∈ σ' → b.castSucc ∈ σ' → a.castSucc ∉ σ' →
          let σ := insert a (Finset.univ.filter (fun u : Fin n => u.castSucc ∈ σ'))
          σ' = σ.image (fc1iRepVert a) ∧ σ.card = σ'.card ∧ a ∈ σ ∧ b ∈ σ ∧
          (L'.filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
            (L.filter (fun τ => decide (σ ⊆ F τ))).length) ∧
        (Fin.last n ∈ σ' → a.castSucc ∉ σ' → b.castSucc ∉ σ' →
          let R := Finset.univ.filter (fun u : Fin n => u.castSucc ∈ σ')
          let σ_full := insert a (insert b R)
          σ' = insert (Fin.last n) (R.image Fin.castSucc) ∧
          a ∉ R ∧ b ∉ R ∧ σ_full.card = k ∧
          (L'.filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
            2 * (L.filter (fun τ => decide (F τ = σ_full))).length)) := by
    intro α β n k L F mapV F' a b hab hMapF hCard σ' hσ'k
    let R₀ : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u.castSucc ∈ σ')
    have hR₀_mem : ∀ u : Fin n, u ∈ R₀ ↔ u.castSucc ∈ σ' := by
      intro u; simp [R₀]
    have hσ'_decomp : σ' = if Fin.last n ∈ σ' then insert (Fin.last n) (R₀.image Fin.castSucc)
        else R₀.image Fin.castSucc := by
      ext w
      split_ifs with hm
      · refine Fin.lastCases ?_ (fun u => ?_) w
        · simp [hm]
        · simp [Fin.castSucc_ne_last, hCast_mem_cast, hR₀_mem]
      · refine Fin.lastCases ?_ (fun u => ?_) w
        · simp [hm, hLast_not_mem_cast]
        · simp [hCast_mem_cast, hR₀_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      intro hm hnab
      have hImg : σ' = R₀.image Fin.castSucc := by simpa [hm] using hσ'_decomp
      have hCardR : R₀.card = σ'.card := by
        rw [hImg, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      have hnabR : ¬ (a ∈ R₀ ∧ b ∈ R₀) := by rwa [hR₀_mem, hR₀_mem]
      refine ⟨hImg, hCardR, hnabR, ?_⟩
      have h1 : ((L.flatMap (emitGen F mapV a b)).filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
          1 * (L.filter (fun τ => decide (R₀ ⊆ F τ))).length := by
        refine hFlatMap_filter_len L (emitGen F mapV a b) _ _ 1 (fun τ hτ => ?_)
        dsimp only [emitGen]
        by_cases hab_τ : a ∈ F τ ∧ b ∈ F τ
        · rw [if_pos hab_τ]
          have hSub_rep : ∀ target : Fin n,
              σ' ⊆ (F τ).image (fc1iRepVert target) ↔ (R₀ ⊆ F τ ∧ target ∉ R₀) := by
            intro target
            rw [hImg]
            constructor
            · intro hsub
              refine ⟨fun u hu => ?_, fun ht => ?_⟩
              · exact ((hCast_mem_rep target u (F τ)).mp (hsub (Finset.mem_image_of_mem _ hu))).1
              · exact ((hCast_mem_rep target target (F τ)).mp (hsub (Finset.mem_image_of_mem _ ht))).2 rfl
            · rintro ⟨hsub, hnot⟩ w hw
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              exact (hCast_mem_rep target u (F τ)).mpr ⟨hsub hu, fun heq => hnot (heq ▸ hu)⟩
          by_cases hRsub : R₀ ⊆ F τ
          · have hor : b ∉ R₀ ∨ a ∉ R₀ := by tauto
            have hnotboth : ¬ (b ∉ R₀ ∧ a ∉ R₀) := by
              rintro ⟨hnb, hna⟩
              have hsub2 : insert a (insert b R₀) ⊆ F τ :=
                Finset.insert_subset_iff.mpr ⟨hab_τ.1, Finset.insert_subset_iff.mpr ⟨hab_τ.2, hRsub⟩⟩
              have hab_nmem : a ∉ insert b R₀ := by simp [hab, hna]
              have hc1 : (insert a (insert b R₀)).card ≤ (F τ).card := Finset.card_le_card hsub2
              rw [Finset.card_insert_of_notMem hab_nmem, Finset.card_insert_of_notMem hnb,
                hCardR, hCard τ hτ] at hc1
              omega
            rcases hor with hnb | hna
            · have ha_in : a ∈ R₀ := by by_contra hna; exact hnotboth ⟨hnb, hna⟩
              have htb : σ' ⊆ (F τ).image (fc1iRepVert b) := (hSub_rep b).mpr ⟨hRsub, hnb⟩
              have hfa : ¬ (σ' ⊆ (F τ).image (fc1iRepVert a)) := fun h => ((hSub_rep a).mp h).2 ha_in
              simp [hMapF, htb, hfa, hRsub]
            · have hb_in : b ∈ R₀ := by by_contra hnb; exact hnotboth ⟨hnb, hna⟩
              have hfb : ¬ (σ' ⊆ (F τ).image (fc1iRepVert b)) := fun h => ((hSub_rep b).mp h).2 hb_in
              have hta : σ' ⊆ (F τ).image (fc1iRepVert a) := (hSub_rep a).mpr ⟨hRsub, hna⟩
              simp [hMapF, hfb, hta, hRsub]
          · have hfb : ¬ (σ' ⊆ (F τ).image (fc1iRepVert b)) := fun h => hRsub ((hSub_rep b).mp h).1
            have hfa : ¬ (σ' ⊆ (F τ).image (fc1iRepVert a)) := fun h => hRsub ((hSub_rep a).mp h).1
            simp [hMapF, hfb, hfa, hRsub]
        · rw [if_neg hab_τ]
          have hSub0 : σ' ⊆ (F τ).image Fin.castSucc ↔ R₀ ⊆ F τ := by
            rw [hImg]
            exact ⟨fun h u hu => (hCast_mem_cast u (F τ)).mp (h (Finset.mem_image_of_mem _ hu)),
              fun h => Finset.image_subset_image h⟩
          by_cases hRsub : R₀ ⊆ F τ
          · have ht0 : σ' ⊆ (F τ).image Fin.castSucc := hSub0.mpr hRsub
            simp [hMapF, ht0, hRsub]
          · have hf0 : ¬ (σ' ⊆ (F τ).image Fin.castSucc) := fun h => hRsub (hSub0.mp h)
            simp [hMapF, hf0, hRsub]
      simpa using h1
    · 
      intro hm haS hbS
      have haR : a ∈ R₀ := (hR₀_mem a).mpr haS
      have hbR : b ∉ R₀ := fun h => hbS ((hR₀_mem b).mp h)
      let σ := insert b R₀
      have hImg_m : σ' = insert (Fin.last n) (R₀.image Fin.castSucc) := by simpa [hm] using hσ'_decomp
      have hImg : σ' = σ.image (fc1iRepVert b) := by
        rw [hImg_m]
        dsimp only [σ]
        rw [Finset.image_insert]
        have hfb : fc1iRepVert b b = Fin.last n := by simp [fc1iRepVert]
        rw [hfb, hRep_eq_cast_of_not_mem hbR]
      have hCardσ : σ.card = σ'.card := by
        rw [hImg, Finset.card_image_of_injective _ (hRep_inj b)]
      have haσ : a ∈ σ := Finset.mem_insert_of_mem haR
      have hbσ : b ∈ σ := Finset.mem_insert_self b R₀
      refine ⟨hImg, hCardσ, haσ, hbσ, ?_⟩
      have h1 : ((L.flatMap (emitGen F mapV a b)).filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
          1 * (L.filter (fun τ => decide (σ ⊆ F τ))).length := by
        refine hFlatMap_filter_len L (emitGen F mapV a b) _ _ 1 (fun τ _ => ?_)
        dsimp only [emitGen]
        by_cases hab_τ : a ∈ F τ ∧ b ∈ F τ
        · rw [if_pos hab_τ]
          have hSub_b : σ' ⊆ (F τ).image (fc1iRepVert b) ↔ σ ⊆ F τ := by
            rw [hImg]
            exact ⟨fun h u hu => by
                rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hu)) with ⟨v, hv, heq⟩
                rwa [← hRep_inj b heq],
              fun h => Finset.image_subset_image h⟩
          have hNot_a : ¬ (σ' ⊆ (F τ).image (fc1iRepVert a)) := by
            intro h
            exact ((hCast_mem_rep a a (F τ)).mp (h haS)).2 rfl
          by_cases hσsub : σ ⊆ F τ
          · have htb : σ' ⊆ (F τ).image (fc1iRepVert b) := hSub_b.mpr hσsub
            simp [hMapF, htb, hNot_a, hσsub]
          · have hfb : ¬ (σ' ⊆ (F τ).image (fc1iRepVert b)) := fun h => hσsub (hSub_b.mp h)
            simp [hMapF, hfb, hNot_a, hσsub]
        · rw [if_neg hab_τ]
          have hNot0 : ¬ (σ' ⊆ (F τ).image Fin.castSucc) := fun h => hLast_not_mem_cast (F τ) (h hm)
          have hNotσ : ¬ (σ ⊆ F τ) := fun h => hab_τ ⟨h haσ, h hbσ⟩
          simp [hMapF, hNot0, hNotσ]
      simpa using h1
    · 
      intro hm hbS haS
      have hbR : b ∈ R₀ := (hR₀_mem b).mpr hbS
      have haR : a ∉ R₀ := fun h => haS ((hR₀_mem a).mp h)
      let σ := insert a R₀
      have hImg_m : σ' = insert (Fin.last n) (R₀.image Fin.castSucc) := by simpa [hm] using hσ'_decomp
      have hImg : σ' = σ.image (fc1iRepVert a) := by
        rw [hImg_m]
        dsimp only [σ]
        rw [Finset.image_insert]
        have hfa : fc1iRepVert a a = Fin.last n := by simp [fc1iRepVert]
        rw [hfa, hRep_eq_cast_of_not_mem haR]
      have hCardσ : σ.card = σ'.card := by
        rw [hImg, Finset.card_image_of_injective _ (hRep_inj a)]
      have haσ : a ∈ σ := Finset.mem_insert_self a R₀
      have hbσ : b ∈ σ := Finset.mem_insert_of_mem hbR
      refine ⟨hImg, hCardσ, haσ, hbσ, ?_⟩
      have h1 : ((L.flatMap (emitGen F mapV a b)).filter (fun τ' => decide (σ' ⊆ F' τ'))).length =
          1 * (L.filter (fun τ => decide (σ ⊆ F τ))).length := by
        refine hFlatMap_filter_len L (emitGen F mapV a b) _ _ 1 (fun τ _ => ?_)
        dsimp only [emitGen]
        by_cases hab_τ : a ∈ F τ ∧ b ∈ F τ
        · rw [if_pos hab_τ]
          have hSub_a : σ' ⊆ (F τ).image (fc1iRepVert a) ↔ σ ⊆ F τ := by
            rw [hImg]
            exact ⟨fun h u hu => by
                rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hu)) with ⟨v, hv, heq⟩
                rwa [← hRep_inj a heq],
              fun h => Finset.image_subset_image h⟩
          have hNot_b : ¬ (σ' ⊆ (F τ).image (fc1iRepVert b)) := by
            intro h
            exact ((hCast_mem_rep b b (F τ)).mp (h hbS)).2 rfl
          by_cases hσsub : σ ⊆ F τ
          · have hta : σ' ⊆ (F τ).image (fc1iRepVert a) := hSub_a.mpr hσsub
            simp [hMapF, hNot_b, hta, hσsub]
          · have hfa : ¬ (σ' ⊆ (F τ).image (fc1iRepVert a)) := fun h => hσsub (hSub_a.mp h)
            simp [hMapF, hNot_b, hfa, hσsub]
        · rw [if_neg hab_τ]
          have hNot0 : ¬ (σ' ⊆ (F τ).image Fin.castSucc) := fun h => hLast_not_mem_cast (F τ) (h hm)
          have hNotσ : ¬ (σ ⊆ F τ) := fun h => hab_τ ⟨h haσ, h hbσ⟩
          simp [hMapF, hNot0, hNotσ]
      simpa using h1
    · 
      intro hm haS hbS
      have haR : a ∉ R₀ := fun h => haS ((hR₀_mem a).mp h)
      have hbR : b ∉ R₀ := fun h => hbS ((hR₀_mem b).mp h)
      let σ_full := insert a (insert b R₀)
      have hImg_m : σ' = insert (Fin.last n) (R₀.image Fin.castSucc) := by simpa [hm] using hσ'_decomp
      have hCardR : R₀.card + 1 = σ'.card := by
        have hnot_last : Fin.last n ∉ R₀.image Fin.castSucc := hLast_not_mem_cast R₀
        have hc := congrArg Finset.card hImg_m
        rw [Finset.card_insert_of_notMem hnot_last,
          Finset.card_image_of_injective _ (Fin.castSucc_injective n)] at hc
        omega
      have hab_not : a ∉ insert b R₀ := by simp [hab, haR]
      have hCardFull : σ_full.card = k := by
        dsimp only [σ_full]
        rw [Finset.card_insert_of_notMem hab_not, Finset.card_insert_of_notMem hbR]
        omega
      refine ⟨hImg_m, haR, hbR, hCardFull, ?_⟩
      refine hFlatMap_filter_len L (emitGen F mapV a b) _ _ 2 (fun τ hτ => ?_)
      dsimp only [emitGen]
      by_cases hab_τ : a ∈ F τ ∧ b ∈ F τ
      · rw [if_pos hab_τ]
        have hSub_rep : ∀ target : Fin n, target ∈ ({a, b} : Finset (Fin n)) →
            (σ' ⊆ (F τ).image (fc1iRepVert target) ↔ F τ = σ_full) := by
          intro target htar
          have htar_notR : target ∉ R₀ := by
            rcases Finset.mem_insert.mp htar with rfl | hb_eq
            · exact haR
            · rw [Finset.mem_singleton.mp hb_eq]; exact hbR
          rw [hImg_m]
          constructor
          · intro hsub
            have hRsub : R₀ ⊆ F τ := by
              intro u hu
              have hum : u.castSucc ∈ (F τ).image (fc1iRepVert target) :=
                hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
              exact ((hCast_mem_rep target u (F τ)).mp hum).1
            have hFull_sub : σ_full ⊆ F τ :=
              Finset.insert_subset_iff.mpr ⟨hab_τ.1, Finset.insert_subset_iff.mpr ⟨hab_τ.2, hRsub⟩⟩
            exact (Finset.eq_of_subset_of_card_le hFull_sub (by rw [hCard τ hτ, hCardFull])).symm
          · intro hFeq
            rw [hFeq]
            refine Finset.insert_subset_iff.mpr ⟨(hLast_mem_rep target σ_full).mpr ?_, ?_⟩
            · dsimp only [σ_full]
              rcases Finset.mem_insert.mp htar with hta | hb_eq
              · rw [hta]; exact Finset.mem_insert_self a _
              · rw [Finset.mem_singleton.mp hb_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self b R₀)
            · intro w hw
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              refine (hCast_mem_rep target u σ_full).mpr ⟨?_, fun heq => htar_notR (heq ▸ hu)⟩
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
        have hiff_b := hSub_rep b (by simp)
        have hiff_a := hSub_rep a (by simp)
        by_cases hFeq : F τ = σ_full
        · have htb : σ' ⊆ (F τ).image (fc1iRepVert b) := hiff_b.mpr hFeq
          have hta : σ' ⊆ (F τ).image (fc1iRepVert a) := hiff_a.mpr hFeq
          simp only [List.filter_cons, List.filter_nil, hMapF, htb, hta, decide_true, ↓reduceIte]
          dsimp only [σ_full, R₀] at hFeq
          simp [hFeq]
        · have hfb : ¬ (σ' ⊆ (F τ).image (fc1iRepVert b)) := fun h => hFeq (hiff_b.mp h)
          have hfa : ¬ (σ' ⊆ (F τ).image (fc1iRepVert a)) := fun h => hFeq (hiff_a.mp h)
          simp only [List.filter_cons, List.filter_nil, hMapF, hfb, hfa, decide_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [σ_full, R₀] at hFeq
          simp [hFeq]
      · rw [if_neg hab_τ]
        have hNot0 : ¬ (σ' ⊆ (F τ).image Fin.castSucc) := fun h => hLast_not_mem_cast (F τ) (h hm)
        have hNotEq : F τ ≠ σ_full := by
          intro hEq
          apply hab_τ
          rw [hEq]
          exact ⟨Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b R₀)⟩
        dsimp only [σ_full, R₀] at hNotEq
        simp [hMapF, hNot0, hNotEq]

  
  
  
  have hDecomp_vec : ∀ {n : ℕ} (w : Fin n → ℝ),
      w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
    intro n w
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hSimp_single : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hi hv) 1⟩
    · by_cases hiv : i = v
      · subst hiv; simp
      · simp [Pi.single_eq_of_ne hiv]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hiv; exact Pi.single_eq_of_ne hiv 1
      · intro hv_u; exact absurd (Finset.mem_univ v) hv_u

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hi1 => hi (hsub hi1))⟩

  have hSimp_convex : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s w₁ hw₁ w₂ hw₂ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨fun i => add_nonneg (mul_nonneg hc₁ (hw₁.1 i)) (mul_nonneg hc₂ (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw₁.2.1, hw₂.2.1, mul_one, mul_one, hsum]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi,
        mul_zero, add_zero]

  have hSimp_compact : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
          (⋂ i : Fin n, ⋂ (_ : i ∉ s), {w : Fin n → ℝ | w i = 0}) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_).inter ?_
      · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hBox hCl (fun w hw i _ => ⟨hw.1 i, ?_⟩)
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hPush_single : ∀ {m₀ n₀ : ℕ} (g : Fin m₀ → Fin n₀) (u : Fin m₀),
      pbtcPushLinear g (Pi.single u 1) = Pi.single (g u) 1 := by
    intro m₀ n₀ g u
    change ∑ i : Fin m₀, (Pi.single u (1 : ℝ) : Fin m₀ → ℝ) i • Pi.single (g i) (1 : ℝ) =
      Pi.single (g u) 1
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hiu; simp [Pi.single_eq_of_ne hiu]
    · intro hu; exact absurd (Finset.mem_univ u) hu

  have hPush_apply_inj : ∀ {m₀ n₀ : ℕ} {g : Fin m₀ → Fin n₀} (hg : Function.Injective g)
      (u : Fin m₀ → ℝ) (k : Fin m₀),
      pbtcPushLinear g u (g k) = u k := by
    intro m₀ n₀ g hg u k
    change (∑ i : Fin m₀, u i • (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ)) (g k) = u k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      have hgne : g k ≠ g i := fun h => hik (hg h).symm
      simp [Pi.single_eq_of_ne hgne]
    · intro hk; exact absurd (Finset.mem_univ k) hk

  have hPush_simplex : ∀ {m₀ n₀ : ℕ} {g : Fin m₀ → Fin n₀} (hg : Function.Injective g)
      (s : Finset (Fin m₀)),
      pbtcPushLinear g '' zhSimplexCarrier m₀ s = zhSimplexCarrier n₀ (s.image g) := by
    intro m₀ n₀ g hg s
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · change 0 ≤ (∑ i : Fin m₀, u i • (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ)) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg (fun i _ => mul_nonneg (hu.1 i) ?_)
        by_cases hji : j = g i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      · change ∑ x : Fin n₀, (∑ i : Fin m₀, u i • (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ)) x = 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        calc ∑ i : Fin m₀, ∑ x : Fin n₀, u i * (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ) x
            = ∑ i : Fin m₀, u i * ∑ x : Fin n₀, (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ) x :=
              Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ i : Fin m₀, u i * 1 := by
              refine Finset.sum_congr rfl (fun i _ => congrArg (u i * ·) ?_)
              rw [Finset.sum_eq_single (g i)]
              · simp
              · intro x _ hx; exact Pi.single_eq_of_ne hx 1
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
          _ = 1 := by simp [hu.2.1]
      · change (∑ i : Fin m₀, u i • (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ)) j = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases his : i ∈ s
        · have hjgi : j ≠ g i := fun heq => hj (heq ▸ Finset.mem_image_of_mem g his)
          simp [Pi.single_eq_of_ne hjgi]
        · rw [hu.2.2 i his, zero_mul]
    · intro w hw
      let u : Fin m₀ → ℝ := fun i => w (g i)
      have hu_mem : u ∈ zhSimplexCarrier m₀ s := by
        refine ⟨fun i => hw.1 (g i), ?_, fun i hi => ?_⟩
        · have hsub_s : ∑ i : Fin m₀, w (g i) = ∑ i ∈ s, w (g i) := by
            refine (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => ?_)).symm
            refine hw.2.2 (g i) (fun hmem => ?_)
            rcases Finset.mem_image.mp hmem with ⟨k, hk, hgk⟩
            exact hi (hg hgk ▸ hk)
          rw [hsub_s, ← Finset.sum_image (fun x _ y _ h => hg h)]
          calc ∑ j ∈ s.image g, w j = ∑ j : Fin n₀, w j :=
                Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw.2.2 j hj)
            _ = 1 := hw.2.1
        · refine hw.2.2 (g i) (fun hmem => ?_)
          rcases Finset.mem_image.mp hmem with ⟨k, hk, hgk⟩
          exact hi (hg hgk ▸ hk)
      refine ⟨u, hu_mem, ?_⟩
      ext j
      by_cases hj : ∃ i : Fin m₀, g i = j
      · rcases hj with ⟨i, rfl⟩
        exact hPush_apply_inj hg u i
      · have hj' : ∀ i : Fin m₀, g i ≠ j := fun i h => hj ⟨i, h⟩
        have hj_not : j ∉ s.image g := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hgi⟩
          exact hj' i hgi
        rw [hw.2.2 j hj_not]
        change (∑ i : Fin m₀, u i • (Pi.single (g i) (1 : ℝ) : Fin n₀ → ℝ)) j = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero (fun i _ => by simp [Pi.single_eq_of_ne (hj' i).symm])

  let psiMid {n : ℕ} (x y : Fin n) (z : Fin n → ℝ) : Fin (n + 1) → ℝ :=
    fun u =>
      if h : u.val < n then
        let i : Fin n := ⟨u.val, h⟩
        z i - (if i = x ∨ i = y then min (z x) (z y) else 0)
      else
        2 * min (z x) (z y)

  have hPsi_cast : ∀ {n : ℕ} (x y i : Fin n) (z : Fin n → ℝ),
      psiMid x y z i.castSucc = z i - (if i = x ∨ i = y then min (z x) (z y) else 0) := by
    intro n x y i z
    dsimp only [psiMid]
    simp [i.isLt]

  have hPsi_last : ∀ {n : ℕ} (x y : Fin n) (z : Fin n → ℝ),
      psiMid x y z (Fin.last n) = 2 * min (z x) (z y) := by
    intro n x y z
    dsimp only [psiMid]
    simp

  have hPsi_cont : ∀ {n : ℕ} (x y : Fin n), Continuous (psiMid x y) := by
    intro n x y
    refine continuous_pi (fun u => ?_)
    dsimp only [psiMid]
    split_ifs with hu hxy
    · exact (continuous_apply (⟨u.val, hu⟩ : Fin n)).sub
        ((continuous_apply x).min (continuous_apply y))
    · exact (continuous_apply (⟨u.val, hu⟩ : Fin n)).sub continuous_const
    · exact continuous_const.mul ((continuous_apply x).min (continuous_apply y))

  have hMidIncl_id_apply : ∀ {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
      (w : Fin (n + 1) → ℝ) (i : Fin n),
      fc1iMidIncl (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x y w i =
        w i.castSucc + (if i = x ∨ i = y then (1 / 2 : ℝ) * w (Fin.last n) else 0) := by
    intro n x y hxy w i
    change (((∑ j : Fin n, w j.castSucc • (Pi.single j (1 : ℝ) : Fin n → ℝ)) +
      w (Fin.last n) • ((1 / 2 : ℝ) • Pi.single x 1 + (1 / 2 : ℝ) • Pi.single y 1) :
        Fin n → ℝ) i) = _
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hSum : ∑ j : Fin n, w j.castSucc * (Pi.single j (1 : ℝ) : Fin n → ℝ) i = w i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hSum]
    by_cases hix : i = x
    · subst hix; simp [Pi.single_eq_of_ne hxy]; ring
    · by_cases hiy : i = y
      · subst hiy; simp [Pi.single_eq_of_ne hxy.symm]; ring
      · simp [hix, hiy]

  have hMidIncl_single_cast : ∀ {n N_W : ℕ} (ι : (Fin n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (x y i : Fin n),
      fc1iMidIncl ι x y (Pi.single i.castSucc 1) = ι (Pi.single i 1) := by
    intro n N_W ι x y i
    change (∑ j : Fin n, (Pi.single i.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) j.castSucc • ι (Pi.single j 1)) +
      (Pi.single i.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.last n) •
        ((1 / 2 : ℝ) • ι (Pi.single x 1) + (1 / 2 : ℝ) • ι (Pi.single y 1)) =
      ι (Pi.single i 1)
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_smul, add_zero,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne (Fin.castSucc_inj.not.mpr hji), zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hMidIncl_single_last : ∀ {n N_W : ℕ} (ι : (Fin n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (x y : Fin n),
      fc1iMidIncl ι x y (Pi.single (Fin.last n) 1) =
        (1 / 2 : ℝ) • ι (Pi.single x 1) + (1 / 2 : ℝ) • ι (Pi.single y 1) := by
    intro n N_W ι x y
    change (∑ j : Fin n, (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) j.castSucc • ι (Pi.single j 1)) +
      (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.last n) •
        ((1 / 2 : ℝ) • ι (Pi.single x 1) + (1 / 2 : ℝ) • ι (Pi.single y 1)) = _
    have hZero : ∑ j : Fin n,
        (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) j.castSucc • ι (Pi.single j 1) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j), zero_smul])
    rw [hZero, zero_add, Pi.single_eq_same, one_smul]

  have hPsi_right_inv : ∀ {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (z : Fin n → ℝ),
      fc1iMidIncl (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x y (psiMid x y z) = z := by
    intro n x y hxy z
    ext i
    rw [hMidIncl_id_apply hxy, hPsi_cast, hPsi_last]
    split_ifs <;> ring

  have hPsi_left_inv : ∀ {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (w : Fin (n + 1) → ℝ),
      (∀ u : Fin (n + 1), 0 ≤ w u) →
      (w x.castSucc = 0 ∨ w y.castSucc = 0) →
      psiMid x y (fc1iMidIncl (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x y w) = w := by
    intro n x y hxy w hw_nn hzero
    set z := fc1iMidIncl (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x y w
    have hzx : z x = w x.castSucc + (1 / 2 : ℝ) * w (Fin.last n) := by
      simpa [z] using hMidIncl_id_apply hxy w x
    have hzy : z y = w y.castSucc + (1 / 2 : ℝ) * w (Fin.last n) := by
      simpa [z] using hMidIncl_id_apply hxy w y
    have hmin_eq : min (z x) (z y) = (1 / 2 : ℝ) * w (Fin.last n) := by
      rw [hzx, hzy]
      rcases hzero with hx0 | hy0
      · rw [hx0, zero_add]
        exact min_eq_left (by linarith [hw_nn y.castSucc])
      · rw [hy0, zero_add]
        exact min_eq_right (by linarith [hw_nn x.castSucc])
    ext u
    refine Fin.lastCases ?_ (fun i => ?_) u
    · rw [hPsi_last, hmin_eq]; ring
    · rw [hPsi_cast]
      have hzi : z i = w i.castSucc + (if i = x ∨ i = y then (1 / 2 : ℝ) * w (Fin.last n) else 0) :=
        hMidIncl_id_apply hxy w i
      rw [hzi, hmin_eq]
      split_ifs <;> ring

  have hSimp_bisect_bij : ∀ {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (s : Finset (Fin n)),
      let π_id := fc1iMidIncl (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x y
      (¬ (x ∈ s ∧ y ∈ s) →
        π_id '' zhSimplexCarrier (n + 1) (s.image Fin.castSucc) = zhSimplexCarrier n s ∧
        psiMid x y '' zhSimplexCarrier n s = zhSimplexCarrier (n + 1) (s.image Fin.castSucc)) ∧
      (x ∈ s ∧ y ∈ s →
        (∀ z ∈ zhSimplexCarrier n s, z y ≤ z x →
          psiMid x y z ∈ zhSimplexCarrier (n + 1) (s.image (fc1iRepVert y))) ∧
        (∀ z ∈ zhSimplexCarrier n s, z x ≤ z y →
          psiMid x y z ∈ zhSimplexCarrier (n + 1) (s.image (fc1iRepVert x))) ∧
        π_id '' zhSimplexCarrier (n + 1) (s.image (fc1iRepVert y)) ⊆ zhSimplexCarrier n s ∧
        π_id '' zhSimplexCarrier (n + 1) (s.image (fc1iRepVert x)) ⊆ zhSimplexCarrier n s ∧
        π_id '' zhSimplexCarrier (n + 1) (s.image (fc1iRepVert y)) ∪
          π_id '' zhSimplexCarrier (n + 1) (s.image (fc1iRepVert x)) = zhSimplexCarrier n s ∧
        psiMid x y '' zhSimplexCarrier n s =
          zhSimplexCarrier (n + 1) (s.image (fc1iRepVert y)) ∪
            zhSimplexCarrier (n + 1) (s.image (fc1iRepVert x))) := by
    intro n x y hxy s
    let π_id := fc1iMidIncl (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) x y
    have hPairAdd : ∀ (c : ℝ) (i : Fin n),
        (if i = x ∨ i = y then c else 0) =
          (if i = x then c else 0) + (if i = y then c else 0) := by
      intro c i
      by_cases hix : i = x
      · subst hix; simp [hxy]
      · by_cases hiy : i = y
        · subst hiy; simp [hxy.symm]
        · simp [hix, hiy]
    have hPsi_nonneg_and_sum : ∀ z : Fin n → ℝ,
        (∀ i : Fin n, 0 ≤ z i) → (∑ i : Fin n, z i = 1) →
        (∀ u : Fin (n + 1), 0 ≤ psiMid x y z u) ∧ (∑ u : Fin (n + 1), psiMid x y z u = 1) := by
      intro z hnn hsum
      have hmin_nn : 0 ≤ min (z x) (z y) := le_min (hnn x) (hnn y)
      refine ⟨fun u => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) u
        · rw [hPsi_last]; linarith
        · rw [hPsi_cast]
          split_ifs with h_or
          · rcases h_or with rfl | rfl
            · linarith [min_le_left (z i) (z y)]
            · linarith [min_le_right (z x) (z i)]
          · simpa using hnn i
      · rw [Fin.sum_univ_castSucc, hPsi_last]
        have hSubSum : ∑ i : Fin n, psiMid x y z i.castSucc =
            (∑ i : Fin n, z i) - ∑ i : Fin n, (if i = x ∨ i = y then min (z x) (z y) else 0) := by
          simp only [hPsi_cast, Finset.sum_sub_distrib]
        have hPairSum : ∑ i : Fin n, (if i = x ∨ i = y then min (z x) (z y) else 0) =
            2 * min (z x) (z y) := by
          rw [Finset.sum_congr rfl (fun i _ => hPairAdd (min (z x) (z y)) i),
            Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [hSubSum, hPairSum, hsum]
        ring
    have hFwd_cast : π_id '' zhSimplexCarrier (n + 1) (s.image Fin.castSucc) ⊆ zhSimplexCarrier n s := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_last : w (Fin.last n) = 0 := hw.2.2 _ (hLast_not_mem_cast s)
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hMidIncl_id_apply hxy, hw_last]; simp [hw.1 i.castSucc]
      · calc ∑ i : Fin n, π_id w i = ∑ i : Fin n, w i.castSucc :=
              Finset.sum_congr rfl (fun i _ => by rw [hMidIncl_id_apply hxy, hw_last]; simp)
          _ = (∑ i : Fin n, w i.castSucc) + w (Fin.last n) := by rw [hw_last, add_zero]
          _ = ∑ u : Fin (n + 1), w u := (Fin.sum_univ_castSucc w).symm
          _ = 1 := hw.2.1
      · rw [hMidIncl_id_apply hxy, hw_last, mul_zero, ite_self, add_zero]
        exact hw.2.2 i.castSucc (fun hm => hi ((hCast_mem_cast i s).mp hm))
    have hFwd_rep : ∀ target : Fin n, x ∈ s → y ∈ s →
        π_id '' zhSimplexCarrier (n + 1) (s.image (fc1iRepVert target)) ⊆ zhSimplexCarrier n s := by
      rintro target hxs hys _ ⟨w, hw, rfl⟩
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hMidIncl_id_apply hxy]
        split_ifs
        · linarith [hw.1 i.castSucc, hw.1 (Fin.last n)]
        · simpa using hw.1 i.castSucc
      · have hPair : ∑ i : Fin n, (if i = x ∨ i = y then (1 / 2 : ℝ) * w (Fin.last n) else 0) =
            w (Fin.last n) := by
          rw [Finset.sum_congr rfl (fun i _ => hPairAdd ((1 / 2 : ℝ) * w (Fin.last n)) i),
            Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        calc ∑ i : Fin n, π_id w i
            = (∑ i : Fin n, w i.castSucc) +
                ∑ i : Fin n, (if i = x ∨ i = y then (1 / 2 : ℝ) * w (Fin.last n) else 0) := by
              rw [Finset.sum_congr rfl (fun i _ => hMidIncl_id_apply hxy w i),
                Finset.sum_add_distrib]
          _ = (∑ i : Fin n, w i.castSucc) + w (Fin.last n) := by rw [hPair]
          _ = ∑ u : Fin (n + 1), w u := (Fin.sum_univ_castSucc w).symm
          _ = 1 := hw.2.1
      · have hne_xy : ¬ (i = x ∨ i = y) := by
          rintro (rfl | rfl)
          · exact hi hxs
          · exact hi hys
        rw [hMidIncl_id_apply hxy, if_neg hne_xy, add_zero]
        exact hw.2.2 i.castSucc (fun hm => hi ((hCast_mem_rep target i s).mp hm).1)
    refine ⟨?_, ?_⟩
    · intro hnxy
      have hPsi_to_cast : ∀ z ∈ zhSimplexCarrier n s,
          psiMid x y z ∈ zhSimplexCarrier (n + 1) (s.image Fin.castSucc) := by
        intro z hz
        have hmin0 : min (z x) (z y) = 0 := by
          by_cases hxs : x ∈ s
          · have hys : y ∉ s := fun hys => hnxy ⟨hxs, hys⟩
            rw [hz.2.2 y hys]; exact min_eq_right (hz.1 x)
          · rw [hz.2.2 x hxs]; exact min_eq_left (hz.1 y)
        obtain ⟨hnn, hsum⟩ := hPsi_nonneg_and_sum z hz.1 hz.2.1
        refine ⟨hnn, hsum, fun u hu => ?_⟩
        refine Fin.lastCases ?_ (fun i hi => ?_) u hu
        · intro _; rw [hPsi_last, hmin0, mul_zero]
        · rw [hPsi_cast, hmin0, ite_self, sub_zero]
          exact hz.2.2 i (fun his => hi ((hCast_mem_cast i s).mpr his))
      refine ⟨Set.Subset.antisymm hFwd_cast ?_, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        exact ⟨psiMid x y z, hPsi_to_cast z hz, hPsi_right_inv hxy z⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact hPsi_to_cast z hz
      · intro w hw
        have hzero : w x.castSucc = 0 ∨ w y.castSucc = 0 := by
          by_cases hxs : x ∈ s
          · have hys : y ∉ s := fun hys => hnxy ⟨hxs, hys⟩
            exact Or.inr (hw.2.2 y.castSucc (fun hm => hys ((hCast_mem_cast y s).mp hm)))
          · exact Or.inl (hw.2.2 x.castSucc (fun hm => hxs ((hCast_mem_cast x s).mp hm)))
        exact ⟨π_id w, hFwd_cast ⟨w, hw, rfl⟩, hPsi_left_inv hxy w hw.1 hzero⟩
    · rintro ⟨hxs, hys⟩
      have hHalf_y : ∀ z ∈ zhSimplexCarrier n s, z y ≤ z x →
          psiMid x y z ∈ zhSimplexCarrier (n + 1) (s.image (fc1iRepVert y)) := by
        intro z hz hle
        obtain ⟨hnn, hsum⟩ := hPsi_nonneg_and_sum z hz.1 hz.2.1
        refine ⟨hnn, hsum, fun u hu => ?_⟩
        refine Fin.lastCases ?_ (fun i hi => ?_) u hu
        · intro hnot; exact absurd ((hLast_mem_rep y s).mpr hys) hnot
        · rw [hPsi_cast]
          by_cases hiy : i = y
          · subst hiy
            simp [min_eq_right hle]
          · have his : i ∉ s := fun his => hi ((hCast_mem_rep y i s).mpr ⟨his, hiy⟩)
            have hi_ne_x : i ≠ x := fun heq => his (heq ▸ hxs)
            simp [hi_ne_x, hiy, hz.2.2 i his]
      have hHalf_x : ∀ z ∈ zhSimplexCarrier n s, z x ≤ z y →
          psiMid x y z ∈ zhSimplexCarrier (n + 1) (s.image (fc1iRepVert x)) := by
        intro z hz hle
        obtain ⟨hnn, hsum⟩ := hPsi_nonneg_and_sum z hz.1 hz.2.1
        refine ⟨hnn, hsum, fun u hu => ?_⟩
        refine Fin.lastCases ?_ (fun i hi => ?_) u hu
        · intro hnot; exact absurd ((hLast_mem_rep x s).mpr hxs) hnot
        · rw [hPsi_cast]
          by_cases hix : i = x
          · subst hix
            simp [min_eq_left hle]
          · have his : i ∉ s := fun his => hi ((hCast_mem_rep x i s).mpr ⟨his, hix⟩)
            have hi_ne_y : i ≠ y := fun heq => his (heq ▸ hys)
            simp [hix, hi_ne_y, hz.2.2 i his]
      have hSub_y := hFwd_rep y hxs hys
      have hSub_x := hFwd_rep x hxs hys
      refine ⟨hHalf_y, hHalf_x, hSub_y, hSub_x, Set.Subset.antisymm (Set.union_subset hSub_y hSub_x) ?_,
        Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        rcases le_total (z y) (z x) with hle | hge
        · exact Or.inl ⟨psiMid x y z, hHalf_y z hz hle, hPsi_right_inv hxy z⟩
        · exact Or.inr ⟨psiMid x y z, hHalf_x z hz hge, hPsi_right_inv hxy z⟩
      · rintro _ ⟨z, hz, rfl⟩
        rcases le_total (z y) (z x) with hle | hge
        · exact Or.inl (hHalf_y z hz hle)
        · exact Or.inr (hHalf_x z hz hge)
      · rintro w (hw | hw)
        · have hy0 : w y.castSucc = 0 :=
            hw.2.2 y.castSucc (fun hm => ((hCast_mem_rep y y s).mp hm).2 rfl)
          exact ⟨π_id w, hSub_y ⟨w, hw, rfl⟩, hPsi_left_inv hxy w hw.1 (Or.inr hy0)⟩
        · have hx0 : w x.castSucc = 0 :=
            hw.2.2 x.castSucc (fun hm => ((hCast_mem_rep x x s).mp hm).2 rfl)
          exact ⟨π_id w, hSub_x ⟨w, hw, rfl⟩, hPsi_left_inv hxy w hw.1 (Or.inl hx0)⟩

  
  
  
  have hCard4_distinct : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro n₀ ⟨v0, v1, v2, v3⟩ h4
    dsimp only [zhTetFinset] at h4 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({v0, v2, v3} : Finset (Fin n₀)) = {v0, v0, v2, v3} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({v0, v2, v3} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({v0, v1, v3} : Finset (Fin n₀)) = {v0, v1, v0, v3} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({v0, v1, v3} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({v0, v1, v2} : Finset (Fin n₀)) = {v0, v1, v2, v0} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({v0, v1, v2} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({v0, v1, v3} : Finset (Fin n₀)) = {v0, v1, v1, v3} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({v0, v1, v3} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({v0, v1, v2} : Finset (Fin n₀)) = {v0, v1, v2, v1} := by ext x; simp; tauto
      rw [← hsub] at h4
      have hle : ({v0, v1, v2} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega
    · have hsub : ({v0, v1, v2} : Finset (Fin n₀)) = {v0, v1, v2, v2} := by ext x; simp
      rw [← hsub] at h4
      have hle : ({v0, v1, v2} : Finset (Fin n₀)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
      omega

  have hMapTet_finset : ∀ {n₁ n₂ : ℕ} (g : Fin n₁ → Fin n₂)
      (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
      zhTetFinset (fc1iMapTet4 g t) = (zhTetFinset t).image g := by
    intro n₁ n₂ g t
    ext x
    simp [zhTetFinset, fc1iMapTet4]

  have hMapTet_ori : ∀ {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂} (hg : Function.Injective g)
      (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁) (p q r : Fin n₁),
      zhTetHasOrientedFace (fc1iMapTet4 g t) (g p) (g q) (g r) =
        zhTetHasOrientedFace t p q r := by
    intro n₁ n₂ g hg t p q r
    dsimp only [zhTetHasOrientedFace, zhEvenCycle3, fc1iMapTet4]
    simp only [hg.eq_iff]

  have hOri_cyc : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (p q r : Fin n₀),
      zhTetHasOrientedFace t p q r = zhTetHasOrientedFace t q r p := by
    have hCyc1 : ∀ {n₀ : ℕ} (x y z p q r : Fin n₀),
        zhEvenCycle3 x y z p q r = zhEvenCycle3 x y z q r p := by
      intro n₀ x y z p q r
      dsimp only [zhEvenCycle3]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    intro n₀ t p q r
    simp only [zhTetHasOrientedFace, hCyc1 _ _ _ p q r]

  have hOri_card3_sub : ∀ {n₀ : ℕ} (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (p q r : Fin n₀),
      (zhTetFinset t).card = 4 →
      zhTetHasOrientedFace t p q r = true →
      ({p, q, r} : Finset (Fin n₀)).card = 3 ∧ ({p, q, r} : Finset (Fin n₀)) ⊆ zhTetFinset t := by
    intro n₀ t p q r h4 hori
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4_distinct t h4
    dsimp only [zhTetHasOrientedFace, zhEvenCycle3] at hori
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hori
    have h3 : ∀ x y z : Fin n₀, x ≠ y → x ≠ z → y ≠ z →
        x ∈ zhTetFinset t → y ∈ zhTetFinset t → z ∈ zhTetFinset t →
        ({x, y, z} : Finset (Fin n₀)).card = 3 ∧ ({x, y, z} : Finset (Fin n₀)) ⊆ zhTetFinset t := by
      intro x y z hxy hxz hyz hx hy hz
      refine ⟨?_, Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr ⟨hy, Finset.singleton_subset_iff.mpr hz⟩⟩⟩
      have hx_not : x ∉ ({y, z} : Finset (Fin n₀)) := by simp [hxy, hxz]
      have hy_not : y ∉ ({z} : Finset (Fin n₀)) := by simp [hyz]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not, Finset.card_singleton]
    rcases hori with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact h3 _ _ _ hne12 hne13 hne23 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne23 hne12.symm hne13.symm (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne13.symm hne23.symm hne12 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne03 hne02 hne23.symm (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne23.symm hne03.symm hne02.symm (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne02.symm hne23 hne03 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne01 hne03 hne13 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne13 hne01.symm hne03.symm (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne03.symm hne13.symm hne01 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne02 hne01 hne12.symm (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne12.symm hne02.symm hne01.symm (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
    · exact h3 _ _ _ hne01.symm hne12 hne02 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])

  let stdP4 (r : Fin 4) : R3 :=
    if r.val = 0 then BraidClosure.mkR3 0 0 0
    else if r.val = 1 then BraidClosure.mkR3 1 0 0
    else if r.val = 2 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1
  have hStdP4_det_half : ∀ j k : Fin 4, j ≠ k →
      let q : Fin 4 → R3 := fun r => if r = k then (1 / 2 : ℝ) • stdP4 j + (1 / 2 : ℝ) • stdP4 k else stdP4 r
      0 < det3Vec (q 1 - q 0) (q 2 - q 0) (q 3 - q 0) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      (try exact absurd rfl hjk) <;>
      (dsimp only [stdP4]
       simp [Fin.isValue, det3Vec, BraidClosure.mkR3]
       try norm_num)

  have hStep3D : ∀ (K : ZHCombMan3) (a b : Fin K.n),
      IsPECSStarAffineMan3 K →
      a ≠ b →
      (∃ t₀ ∈ K.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) →
      let K' := fc1iMidBisect K a b
      let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
      IsPECSStarAffineMan3 K' ∧
      Set.InjOn π_mid K'.carrier ∧
      π_mid '' K'.carrier = K.carrier ∧
      π_mid '' K'.bdryCarrier = K.bdryCarrier ∧
      (∀ t' ∈ K'.tets, ∃ t ∈ K.tets, pecsTetRefinesPos π_mid t' t) := by
    intro K a b hAff hab hab_tet
    have hComb : IsSSBCCombStarAffineMan3 K :=
      ⟨hAff.1.1, hAff.1.2.1, hAff.1.2.2.1, hAff.1.2.2.2.1,
       hAff.1.2.2.2.2.1, hAff.1.2.2.2.2.2.1, hAff.2⟩
    let K' : ZHCombMan3 := ⟨K.n + 1, K.tets.flatMap (emitGen zhTetFinset fc1iMapTet4 a b)⟩
    have hK'_eq : fc1iMidBisect K a b = K' := rfl
    let π_mid := fc1iMidIncl (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
    obtain ⟨hNe_imp, hCard4', hNoAB', hNodup', hCov_imp⟩ :=
      hBisect_basic K.tets zhTetFinset fc1iMapTet4 zhTetFinset a b
        hab hMapTet_finset hComb.2.1 hComb.2.2.1
    have hTets_ne' : K'.tets ≠ [] := hNe_imp hComb.1
    have hVertCov' : ∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' :=
      hCov_imp hComb.2.2.2.1 hab_tet

    
    have hFace5_and_bdry :
        (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
          (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
          (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
        (∀ f' : Finset (Fin K'.n), K'.isBdryFace f' ↔
          (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ ¬ (a ∈ f ∧ b ∈ f) ∧ f' = f.image Fin.castSucc) ∨
          (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f ∧
            (f' = f.image (fc1iRepVert b) ∨ f' = f.image (fc1iRepVert a)))) := by
      have hSub_ex : ∀ {σ : Finset (Fin K.n)},
          0 < (K.tets.filter (fun t => decide (σ ⊆ zhTetFinset t))).length →
          ∃ t ∈ K.tets, σ ⊆ zhTetFinset t := by
        intro σ hpos
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨t, ht⟩
        rw [List.mem_filter, decide_eq_true_eq] at ht
        exact ⟨t, ht.1, ht.2⟩
      refine ⟨?_, ?_⟩
      · intro f' hf'3 ⟨t', ht', hf'sub⟩
        have hpos' : 0 < (K'.tets.filter (fun τ' => decide (f' ⊆ zhTetFinset τ'))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨ht', decide_eq_true hf'sub⟩)
        have hnab' : ¬ (a.castSucc ∈ f' ∧ b.castSucc ∈ f') :=
          fun h => hNoAB' t' ht' ⟨hf'sub h.1, hf'sub h.2⟩
        obtain ⟨hT1, hT2a, hT2b, hT3⟩ :=
          hBisect_codim1 K.tets zhTetFinset fc1iMapTet4 zhTetFinset a b hab
            hMapTet_finset hComb.2.2.1 f' (by omega)
        by_cases hm : Fin.last K.n ∈ f'
        · by_cases haS : a.castSucc ∈ f'
          · have hbS : b.castSucc ∉ f' := fun hbS => hnab' ⟨haS, hbS⟩
            obtain ⟨_, hcard, _, _, hlen⟩ := hT2a hm haS hbS
            change (K'.tets.filter _).length = _ at hlen
            rw [hlen]
            rw [hlen] at hpos'
            exact hComb.2.2.2.2.1 _ (hcard.trans hf'3) (hSub_ex hpos')
          · by_cases hbS : b.castSucc ∈ f'
            · obtain ⟨_, hcard, _, _, hlen⟩ := hT2b hm hbS haS
              change (K'.tets.filter _).length = _ at hlen
              rw [hlen]
              rw [hlen] at hpos'
              exact hComb.2.2.2.2.1 _ (hcard.trans hf'3) (hSub_ex hpos')
            · obtain ⟨_, _, _, _, hlen⟩ := hT3 hm haS hbS
              change (K'.tets.filter _).length = _ at hlen
              rw [hlen]
              rw [hlen] at hpos'
              obtain ⟨h1_iff, h0_imp⟩ :=
                hFilter_card_eq_le_one K.tets zhTetFinset
                  (insert a (insert b (Finset.univ.filter (fun u : Fin K.n => u.castSucc ∈ f')))) hComb.2.1
              have hex_full : ∃ τ ∈ K.tets, zhTetFinset τ =
                  insert a (insert b (Finset.univ.filter (fun u : Fin K.n => u.castSucc ∈ f'))) := by
                by_contra hno
                rw [h0_imp hno] at hpos'
                omega
              rw [h1_iff.mpr hex_full]
              exact Or.inr rfl
        · obtain ⟨_, hcard, _, hlen⟩ := hT1 hm hnab'
          change (K'.tets.filter _).length = _ at hlen
          rw [hlen]
          rw [hlen] at hpos'
          exact hComb.2.2.2.2.1 _ (hcard.trans hf'3) (hSub_ex hpos')
      · intro f'
        constructor
        · rintro ⟨hf'3, hlen1⟩
          have hpos' : 0 < (K'.tets.filter (fun τ' => decide (f' ⊆ zhTetFinset τ'))).length := by omega
          rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos') with ⟨t', ht'f⟩
          rw [List.mem_filter, decide_eq_true_eq] at ht'f
          have hnab' : ¬ (a.castSucc ∈ f' ∧ b.castSucc ∈ f') :=
            fun h => hNoAB' t' ht'f.1 ⟨ht'f.2 h.1, ht'f.2 h.2⟩
          obtain ⟨hT1, hT2a, hT2b, hT3⟩ :=
            hBisect_codim1 K.tets zhTetFinset fc1iMapTet4 zhTetFinset a b hab
              hMapTet_finset hComb.2.2.1 f' (by omega)
          by_cases hm : Fin.last K.n ∈ f'
          · by_cases haS : a.castSucc ∈ f'
            · have hbS : b.castSucc ∉ f' := fun hbS => hnab' ⟨haS, hbS⟩
              obtain ⟨himg, hcard, haσ, hbσ, hlen⟩ := hT2a hm haS hbS
              change (K'.tets.filter _).length = _ at hlen
              exact Or.inr ⟨_, ⟨hcard.trans hf'3, hlen.symm.trans hlen1⟩, haσ, hbσ, Or.inl himg⟩
            · by_cases hbS : b.castSucc ∈ f'
              · obtain ⟨himg, hcard, haσ, hbσ, hlen⟩ := hT2b hm hbS haS
                change (K'.tets.filter _).length = _ at hlen
                exact Or.inr ⟨_, ⟨hcard.trans hf'3, hlen.symm.trans hlen1⟩, haσ, hbσ, Or.inr himg⟩
              · obtain ⟨_, _, _, _, hlen⟩ := hT3 hm haS hbS
                change (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = _ at hlen
                rw [hlen1] at hlen
                omega
          · obtain ⟨himg, hcard, hnabσ, hlen⟩ := hT1 hm hnab'
            change (K'.tets.filter _).length = _ at hlen
            exact Or.inl ⟨_, ⟨hcard.trans hf'3, hlen.symm.trans hlen1⟩, hnabσ, himg⟩
        · rintro (⟨f, ⟨hf3, hflen1⟩, hnab_f, rfl⟩ | ⟨f, ⟨hf3, hflen1⟩, haf, hbf, hEq⟩)
          · have hf'3 : (f.image Fin.castSucc).card = 3 :=
              (Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)).trans hf3
            obtain ⟨hT1, _, _, _⟩ :=
              hBisect_codim1 K.tets zhTetFinset fc1iMapTet4 zhTetFinset a b hab
                hMapTet_finset hComb.2.2.1 (f.image Fin.castSucc) (by omega)
            have hnab' : ¬ (a.castSucc ∈ f.image Fin.castSucc ∧ b.castSucc ∈ f.image Fin.castSucc) := by
              rwa [hCast_mem_cast, hCast_mem_cast]
            obtain ⟨himg, _, _, hlen⟩ := hT1 (hLast_not_mem_cast f) hnab'
            have hσ_eq : Finset.univ.filter (fun u : Fin K.n => u.castSucc ∈ f.image Fin.castSucc) = f :=
              Finset.image_injective (Fin.castSucc_injective K.n) himg.symm
            change (K'.tets.filter _).length = _ at hlen
            rw [hσ_eq] at hlen
            exact ⟨hf'3, hlen.trans hflen1⟩
          · rcases hEq with rfl | rfl
            · have hf'3 : (f.image (fc1iRepVert b)).card = 3 :=
                (Finset.card_image_of_injective _ (hRep_inj b)).trans hf3
              obtain ⟨_, hT2a, _, _⟩ :=
                hBisect_codim1 K.tets zhTetFinset fc1iMapTet4 zhTetFinset a b hab
                  hMapTet_finset hComb.2.2.1 (f.image (fc1iRepVert b)) (by omega)
              have hm : Fin.last K.n ∈ f.image (fc1iRepVert b) := (hLast_mem_rep b f).mpr hbf
              have haS : a.castSucc ∈ f.image (fc1iRepVert b) := (hCast_mem_rep b a f).mpr ⟨haf, hab⟩
              have hbS : b.castSucc ∉ f.image (fc1iRepVert b) := fun h => ((hCast_mem_rep b b f).mp h).2 rfl
              obtain ⟨himg, _, _, _, hlen⟩ := hT2a hm haS hbS
              have hσ_eq : insert b (Finset.univ.filter (fun u : Fin K.n => u.castSucc ∈ f.image (fc1iRepVert b))) = f :=
                Finset.image_injective (hRep_inj b) himg.symm
              change (K'.tets.filter _).length = _ at hlen
              rw [hσ_eq] at hlen
              exact ⟨hf'3, hlen.trans hflen1⟩
            · have hf'3 : (f.image (fc1iRepVert a)).card = 3 :=
                (Finset.card_image_of_injective _ (hRep_inj a)).trans hf3
              obtain ⟨_, _, hT2b, _⟩ :=
                hBisect_codim1 K.tets zhTetFinset fc1iMapTet4 zhTetFinset a b hab
                  hMapTet_finset hComb.2.2.1 (f.image (fc1iRepVert a)) (by omega)
              have hm : Fin.last K.n ∈ f.image (fc1iRepVert a) := (hLast_mem_rep a f).mpr haf
              have hbS : b.castSucc ∈ f.image (fc1iRepVert a) := (hCast_mem_rep a b f).mpr ⟨hbf, hab.symm⟩
              have haS : a.castSucc ∉ f.image (fc1iRepVert a) := fun h => ((hCast_mem_rep a a f).mp h).2 rfl
              obtain ⟨himg, _, _, _, hlen⟩ := hT2b hm hbS haS
              have hσ_eq : insert a (Finset.univ.filter (fun u : Fin K.n => u.castSucc ∈ f.image (fc1iRepVert a))) = f :=
                Finset.image_injective (hRep_inj a) himg.symm
              change (K'.tets.filter _).length = _ at hlen
              rw [hσ_eq] at hlen
              exact ⟨hf'3, hlen.trans hflen1⟩

    
    have hNoClash3D : ∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' →
        ∀ p' q' r' : Fin K'.n,
          ¬ (zhTetHasOrientedFace t₁' p' q' r' = true ∧ zhTetHasOrientedFace t₂' p' q' r' = true) := by
      intro t₁' ht₁' t₂' ht₂' hne' p' q' r' ⟨ho1, ho2⟩
      obtain ⟨hf'3, hf'sub1⟩ := hOri_card3_sub t₁' p' q' r' (hCard4' t₁' ht₁') ho1
      obtain ⟨_, hf'sub2⟩ := hOri_card3_sub t₂' p' q' r' (hCard4' t₂' ht₂') ho2
      let f' : Finset (Fin K'.n) := {p', q', r'}
      change f'.card = 3 at hf'3
      have hLift_tet : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
          (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
            (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t)) ∨
          (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t) := by
        intro t' ht'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, hmem⟩
        dsimp only [emitGen] at hmem
        split_ifs at hmem with hab_in
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact ⟨t, ht, Or.inl ⟨hab_in.1, hab_in.2, hmem⟩⟩
        · simp only [List.mem_singleton] at hmem
          exact ⟨t, ht, Or.inr ⟨hab_in, hmem⟩⟩
      by_cases hType3 : Fin.last K.n ∈ f' ∧ a.castSucc ∉ f' ∧ b.castSucc ∉ f'
      · 
        have hRot : ∃ u' v' : Fin K'.n,
            zhTetHasOrientedFace t₁' (Fin.last K.n) u' v' = true ∧
            zhTetHasOrientedFace t₂' (Fin.last K.n) u' v' = true ∧
            ({Fin.last K.n, u', v'} : Finset (Fin K'.n)) = f' := by
          have hm_mem : Fin.last K.n ∈ ({p', q', r'} : Finset (Fin K'.n)) := hType3.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
          rcases hm_mem with rfl | rfl | rfl
          · exact ⟨q', r', ho1, ho2, rfl⟩
          · rw [hOri_cyc t₁' p' _ r'] at ho1
            rw [hOri_cyc t₂' p' _ r'] at ho2
            refine ⟨r', p', ho1, ho2, ?_⟩
            ext x; simp [f']; tauto
          · rw [hOri_cyc t₁' p' q' _, hOri_cyc t₁' q' _ p'] at ho1
            rw [hOri_cyc t₂' p' q' _, hOri_cyc t₂' q' _ p'] at ho2
            refine ⟨p', q', ho1, ho2, ?_⟩
            ext x; simp [f']; tauto
        obtain ⟨u', v', ho1', ho2', hf'_rot⟩ := hRot
        have hu'_ne_m : u' ≠ Fin.last K.n := by
          intro heq; subst heq
          rw [← hf'_rot] at hf'3
          have : ({Fin.last K.n, Fin.last K.n, v'} : Finset (Fin K'.n)).card ≤ 2 := by
            have heq2 : ({Fin.last K.n, Fin.last K.n, v'} : Finset (Fin K'.n)) = {Fin.last K.n, v'} := by
              ext x; simp
            rw [heq2]; exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
          omega
        have hv'_ne_m : v' ≠ Fin.last K.n := by
          intro heq; subst heq
          rw [← hf'_rot] at hf'3
          have : ({Fin.last K.n, u', Fin.last K.n} : Finset (Fin K'.n)).card ≤ 2 := by
            have heq2 : ({Fin.last K.n, u', Fin.last K.n} : Finset (Fin K'.n)) = {Fin.last K.n, u'} := by
              ext x; simp; tauto
            rw [heq2]; exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
          omega
        have hex_cast : ∀ w' : Fin (K.n + 1), w' ≠ Fin.last K.n → ∃ w : Fin K.n, w.castSucc = w' := by
          intro w' hw'
          refine Fin.lastCases (fun h => absurd rfl h) (fun w _ => ⟨w, rfl⟩) w' hw'
        obtain ⟨c, rfl⟩ := hex_cast u' hu'_ne_m
        obtain ⟨d, rfl⟩ := hex_cast v' hv'_ne_m
        have hcd_ne : c ≠ d := by
          intro heq; subst heq
          rw [← hf'_rot] at hf'3
          have heq2 : ({Fin.last K.n, c.castSucc, c.castSucc} : Finset (Fin (K.n + 1))) =
              {Fin.last K.n, c.castSucc} := by ext x; simp
          rw [heq2] at hf'3
          have h1 := Finset.card_insert_le (Fin.last K.n) ({c.castSucc} : Finset (Fin (K.n + 1)))
          rw [Finset.card_singleton] at h1
          omega
        have hc_not : c ≠ a ∧ c ≠ b := by
          refine ⟨fun heq => hType3.2.1 ?_, fun heq => hType3.2.2 ?_⟩ <;>
            { subst heq; rw [← hf'_rot]; simp }
        have hd_not : d ≠ a ∧ d ≠ b := by
          refine ⟨fun heq => hType3.2.1 ?_, fun heq => hType3.2.2 ?_⟩ <;>
            { subst heq; rw [← hf'_rot]; simp }
        have hParentEq : ∀ t' ∈ K'.tets, f' ⊆ zhTetFinset t' →
            ∃ t ∈ K.tets, zhTetFinset t = {a, b, c, d} ∧
              (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t) := by
          intro t' ht' hf'sub
          obtain ⟨t, ht, hbr⟩ := hLift_tet t' ht'
          rcases hbr with ⟨ha_t, hb_t, htwo⟩ | ⟨_, rfl⟩
          · have hc_t : c ∈ zhTetFinset t := by
              have hcm : c.castSucc ∈ zhTetFinset t' := hf'sub (by rw [← hf'_rot]; simp)
              rcases htwo with rfl | rfl <;>
                { rw [hMapTet_finset, hCast_mem_rep] at hcm; exact hcm.1 }
            have hd_t : d ∈ zhTetFinset t := by
              have hdm : d.castSucc ∈ zhTetFinset t' := hf'sub (by rw [← hf'_rot]; simp)
              rcases htwo with rfl | rfl <;>
                { rw [hMapTet_finset, hCast_mem_rep] at hdm; exact hdm.1 }
            have hsub4 : ({a, b, c, d} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption
            have hcard_abcd : ({a, b, c, d} : Finset (Fin K.n)).card = 4 := by
              have h1 : a ∉ ({b, c, d} : Finset (Fin K.n)) := by simp [hab, hc_not.1.symm, hd_not.1.symm]
              have h2 : b ∉ ({c, d} : Finset (Fin K.n)) := by simp [hc_not.2.symm, hd_not.2.symm]
              have h3 : c ∉ ({d} : Finset (Fin K.n)) := by simp [hcd_ne]
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                Finset.card_insert_of_notMem h3, Finset.card_singleton]
            have hFeq : zhTetFinset t = {a, b, c, d} :=
              (Finset.eq_of_subset_of_card_le hsub4 (by rw [hComb.2.2.1 t ht, hcard_abcd])).symm
            exact ⟨t, ht, hFeq, htwo⟩
          · rw [hMapTet_finset] at hf'sub
            exact absurd (hf'sub hType3.1) (hLast_not_mem_cast _)
        obtain ⟨t₁, ht₁, hF1, htwo1⟩ := hParentEq t₁' ht₁' hf'sub1
        obtain ⟨t₂, ht₂, hF2, htwo2⟩ := hParentEq t₂' ht₂' hf'sub2
        have ht_eq : t₁ = t₂ := hNodup_map_inj hComb.2.1 t₁ ht₁ t₂ ht₂ (hF1.trans hF2.symm)
        subst ht_eq
        have hEval_b : zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert b) t₁) (Fin.last K.n) c.castSucc d.castSucc =
            zhTetHasOrientedFace t₁ b c d := by
          have hb_eq : Fin.last K.n = fc1iRepVert b b := by simp [fc1iRepVert]
          have hc_eq : c.castSucc = fc1iRepVert b c := by simp [fc1iRepVert, hc_not.2]
          have hd_eq : d.castSucc = fc1iRepVert b d := by simp [fc1iRepVert, hd_not.2]
          rw [hb_eq, hc_eq, hd_eq]
          exact hMapTet_ori (hRep_inj b) t₁ b c d
        have hEval_a : zhTetHasOrientedFace (fc1iMapTet4 (fc1iRepVert a) t₁) (Fin.last K.n) c.castSucc d.castSucc =
            zhTetHasOrientedFace t₁ a c d := by
          have ha_eq : Fin.last K.n = fc1iRepVert a a := by simp [fc1iRepVert]
          have hc_eq : c.castSucc = fc1iRepVert a c := by simp [fc1iRepVert, hc_not.1]
          have hd_eq : d.castSucc = fc1iRepVert a d := by simp [fc1iRepVert, hd_not.1]
          rw [ha_eq, hc_eq, hd_eq]
          exact hMapTet_ori (hRep_inj a) t₁ a c d
        have hBoth_ab : zhTetHasOrientedFace t₁ b c d = true ∧ zhTetHasOrientedFace t₁ a c d = true := by
          rcases htwo1 with rfl | rfl <;> rcases htwo2 with rfl | rfl
          · exact absurd rfl hne'
          · rw [hEval_b] at ho1'; rw [hEval_a] at ho2'; exact ⟨ho1', ho2'⟩
          · rw [hEval_a] at ho1'; rw [hEval_b] at ho2'; exact ⟨ho2', ho1'⟩
          · exact absurd rfl hne'
        
        let idx4 : Fin 4 → Fin K.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
        have hIdx4_inj : Function.Injective idx4 := by
          obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t₁ (hComb.2.2.1 t₁ ht₁)
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [idx4] at hij <;>
            (first
              | rfl
              | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
              | exact absurd hij.symm h01 | exact absurd hij h12 | exact absurd hij h13
              | exact absurd hij.symm h02 | exact absurd hij.symm h12 | exact absurd hij h23
              | exact absurd hij.symm h03 | exact absurd hij.symm h13 | exact absurd hij.symm h23)
        have hMem_idx4 : ∀ v ∈ zhTetFinset t₁, ∃ i : Fin 4, idx4 i = v := by
          intro v hv
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨ia, rfl⟩ := hMem_idx4 a (by rw [hF1]; simp)
        obtain ⟨ib, rfl⟩ := hMem_idx4 b (by rw [hF1]; simp)
        obtain ⟨ic, rfl⟩ := hMem_idx4 c (by rw [hF1]; simp)
        obtain ⟨id_, rfl⟩ := hMem_idx4 d (by rw [hF1]; simp)
        have ht1_map : t₁ = fc1iMapTet4 idx4 (0, 1, 2, 3) := rfl
        rw [ht1_map, hMapTet_ori hIdx4_inj, hMapTet_ori hIdx4_inj] at hBoth_ab
        exact hFin4Opp ia ib ic id_
          (fun h => hab (congrArg idx4 h))
          (fun h => hc_not.1 (congrArg idx4 h))
          (fun h => hc_not.2 (congrArg idx4 h))
          (fun h => hd_not.1 (congrArg idx4 h))
          (fun h => hd_not.2 (congrArg idx4 h))
          (fun h => hcd_ne (congrArg idx4 h.symm))
          hBoth_ab
      · 
        obtain ⟨t₁, ht₁, hbr1⟩ := hLift_tet t₁' ht₁'
        obtain ⟨t₂, ht₂, hbr2⟩ := hLift_tet t₂' ht₂'
        have ht_ne : t₁ ≠ t₂ := by
          intro heq; subst heq
          rcases hbr1 with ⟨ha1, hb1, htwo1⟩ | ⟨hnab1, rfl⟩ <;>
            rcases hbr2 with ⟨ha2, hb2, htwo2⟩ | ⟨hnab2, rfl⟩
          · have hSub_inter : f' ⊆ (zhTetFinset t₁).image (fc1iRepVert b) ∩
                (zhTetFinset t₁).image (fc1iRepVert a) := by
              rcases htwo1 with rfl | rfl <;> rcases htwo2 with rfl | rfl
              · exact absurd rfl hne'
              · rw [hMapTet_finset] at hf'sub1 hf'sub2; exact Finset.subset_inter hf'sub1 hf'sub2
              · rw [hMapTet_finset] at hf'sub1 hf'sub2; exact Finset.subset_inter hf'sub2 hf'sub1
              · exact absurd rfl hne'
            have ha_not : a.castSucc ∉ f' := fun ha =>
              ((hCast_mem_rep a a (zhTetFinset t₁)).mp (Finset.mem_inter.mp (hSub_inter ha)).2).2 rfl
            have hb_not : b.castSucc ∉ f' := fun hb =>
              ((hCast_mem_rep b b (zhTetFinset t₁)).mp (Finset.mem_inter.mp (hSub_inter hb)).1).2 rfl
            have hm_not : Fin.last K.n ∉ f' := fun hm => hType3 ⟨hm, ha_not, hb_not⟩
            have hf'_sub_img : f' ⊆ ((zhTetFinset t₁ \ {a, b}).image Fin.castSucc) := by
              intro w' hw'
              refine Fin.lastCases (fun h => absurd h hm_not) (fun u hu => ?_) w' hw'
              have hi := Finset.mem_inter.mp (hSub_inter hu)
              obtain ⟨hu_in, hub⟩ := (hCast_mem_rep b u (zhTetFinset t₁)).mp hi.1
              obtain ⟨_, hua⟩ := (hCast_mem_rep a u (zhTetFinset t₁)).mp hi.2
              exact Finset.mem_image_of_mem _ (by simp [hu_in, hua, hub])
            have hle1 : f'.card ≤ ((zhTetFinset t₁ \ {a, b}).image Fin.castSucc).card :=
              Finset.card_le_card hf'_sub_img
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at hle1
            have hab_sub : ({a, b} : Finset (Fin K.n)) ⊆ zhTetFinset t₁ :=
              Finset.insert_subset_iff.mpr ⟨ha1, Finset.singleton_subset_iff.mpr hb1⟩
            have hcard_ab : ({a, b} : Finset (Fin K.n)).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
            have hsdiff := Finset.card_sdiff_add_card_eq_card hab_sub
            rw [hComb.2.2.1 t₁ ht₁, hcard_ab] at hsdiff
            omega
          · exact hnab2 ⟨ha1, hb1⟩
          · exact hnab1 ⟨ha2, hb2⟩
          · exact hne' rfl
        have hnab' : ¬ (a.castSucc ∈ f' ∧ b.castSucc ∈ f') :=
          fun h => hNoAB' t₁' ht₁' ⟨hf'sub1 h.1, hf'sub1 h.2⟩
        let unrep (target : Fin K.n) (w' : Fin (K.n + 1)) : Fin K.n :=
          Fin.lastCases target id w'
        have hunrep_eq : ∀ (target : Fin K.n) (w' : Fin (K.n + 1)),
            w' ≠ target.castSucc → fc1iRepVert target (unrep target w') = w' := by
          intro target w' hw'
          refine Fin.lastCases ?_ (fun u hu => ?_) w' hw'
          · simp [unrep, fc1iRepVert]
          · have hut : u ≠ target := fun h => hu (h ▸ rfl)
            simp [unrep, fc1iRepVert, hut]
        by_cases hm : Fin.last K.n ∈ f'
        · have hab_or : a.castSucc ∈ f' ∨ b.castSucc ∈ f' := by
            by_contra hno
            exact hType3 ⟨hm, fun ha => hno (Or.inl ha), fun hb => hno (Or.inr hb)⟩
          rcases hab_or with haS | hbS
          · have hbS : b.castSucc ∉ f' := fun hbS => hnab' ⟨haS, hbS⟩
            have hForce_b : ∀ {t' t},
                f' ⊆ zhTetFinset t' →
                ((a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
                  (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t)) ∨
                 (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t)) →
                t' = fc1iMapTet4 (fc1iRepVert b) t := by
              intro t' t hsub hbr
              rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
              · rfl
              · rw [hMapTet_finset] at hsub
                exact absurd (((hCast_mem_rep a a _).mp (hsub haS)).2 rfl) False.elim
              · rw [hMapTet_finset] at hsub
                exact absurd (hsub hm) (hLast_not_mem_cast _)
            have heq1 := hForce_b hf'sub1 hbr1
            have heq2 := hForce_b hf'sub2 hbr2
            have hp_eq := hunrep_eq b p' (fun h => hbS (h ▸ by simp [f']))
            have hq_eq := hunrep_eq b q' (fun h => hbS (h ▸ by simp [f']))
            have hr_eq := hunrep_eq b r' (fun h => hbS (h ▸ by simp [f']))
            rw [heq1, ← hp_eq, ← hq_eq, ← hr_eq, hMapTet_ori (hRep_inj b)] at ho1
            rw [heq2, ← hp_eq, ← hq_eq, ← hr_eq, hMapTet_ori (hRep_inj b)] at ho2
            exact hComb.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_ne _ _ _ ⟨ho1, ho2⟩
          · have haS : a.castSucc ∉ f' := fun haS => hnab' ⟨haS, hbS⟩
            have hForce_a : ∀ {t' t},
                f' ⊆ zhTetFinset t' →
                ((a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
                  (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t)) ∨
                 (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t)) →
                t' = fc1iMapTet4 (fc1iRepVert a) t := by
              intro t' t hsub hbr
              rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
              · rw [hMapTet_finset] at hsub
                exact absurd (((hCast_mem_rep b b _).mp (hsub hbS)).2 rfl) False.elim
              · rfl
              · rw [hMapTet_finset] at hsub
                exact absurd (hsub hm) (hLast_not_mem_cast _)
            have heq1 := hForce_a hf'sub1 hbr1
            have heq2 := hForce_a hf'sub2 hbr2
            have hp_eq := hunrep_eq a p' (fun h => haS (h ▸ by simp [f']))
            have hq_eq := hunrep_eq a q' (fun h => haS (h ▸ by simp [f']))
            have hr_eq := hunrep_eq a r' (fun h => haS (h ▸ by simp [f']))
            rw [heq1, ← hp_eq, ← hq_eq, ← hr_eq, hMapTet_ori (hRep_inj a)] at ho1
            rw [heq2, ← hp_eq, ← hq_eq, ← hr_eq, hMapTet_ori (hRep_inj a)] at ho2
            exact hComb.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_ne _ _ _ ⟨ho1, ho2⟩
        · have hex_c : ∀ w' ∈ f', ∃ w : Fin K.n, w.castSucc = w' := by
            intro w' hw'
            refine Fin.lastCases (fun h => absurd h hm) (fun w _ => ⟨w, rfl⟩) w' hw'
          obtain ⟨p, rfl⟩ := hex_c p' (by simp [f'])
          obtain ⟨q, rfl⟩ := hex_c q' (by simp [f'])
          obtain ⟨r, rfl⟩ := hex_c r' (by simp [f'])
          have hPull_cast : ∀ {t' t},
              f' ⊆ zhTetFinset t' →
              ((a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
                (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t)) ∨
               (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t)) →
              zhTetHasOrientedFace t' p.castSucc q.castSucc r.castSucc =
                zhTetHasOrientedFace t p q r := by
            intro t' t hsub hbr
            rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
            · rw [hMapTet_finset] at hsub
              have hp_ne : p ≠ b := ((hCast_mem_rep b p _).mp (hsub (by simp [f']))).2
              have hq_ne : q ≠ b := ((hCast_mem_rep b q _).mp (hsub (by simp [f']))).2
              have hr_ne : r ≠ b := ((hCast_mem_rep b r _).mp (hsub (by simp [f']))).2
              have hp_r : p.castSucc = fc1iRepVert b p := by simp [fc1iRepVert, hp_ne]
              have hq_r : q.castSucc = fc1iRepVert b q := by simp [fc1iRepVert, hq_ne]
              have hr_r : r.castSucc = fc1iRepVert b r := by simp [fc1iRepVert, hr_ne]
              rw [hp_r, hq_r, hr_r, hMapTet_ori (hRep_inj b)]
            · rw [hMapTet_finset] at hsub
              have hp_ne : p ≠ a := ((hCast_mem_rep a p _).mp (hsub (by simp [f']))).2
              have hq_ne : q ≠ a := ((hCast_mem_rep a q _).mp (hsub (by simp [f']))).2
              have hr_ne : r ≠ a := ((hCast_mem_rep a r _).mp (hsub (by simp [f']))).2
              have hp_r : p.castSucc = fc1iRepVert a p := by simp [fc1iRepVert, hp_ne]
              have hq_r : q.castSucc = fc1iRepVert a q := by simp [fc1iRepVert, hq_ne]
              have hr_r : r.castSucc = fc1iRepVert a r := by simp [fc1iRepVert, hr_ne]
              rw [hp_r, hq_r, hr_r, hMapTet_ori (hRep_inj a)]
            · exact hMapTet_ori (Fin.castSucc_injective K.n) t p q r
          rw [hPull_cast hf'sub1 hbr1] at ho1
          rw [hPull_cast hf'sub2 hbr2] at ho2
          exact hComb.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_ne p q r ⟨ho1, ho2⟩

    
    have hLift_tet' : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
          (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t)) ∨
        (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t) := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, hmem⟩
      dsimp only [emitGen] at hmem
      split_ifs at hmem with hab_in
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact ⟨t, ht, Or.inl ⟨hab_in.1, hab_in.2, hmem⟩⟩
      · simp only [List.mem_singleton] at hmem
        exact ⟨t, ht, Or.inr ⟨hab_in, hmem⟩⟩

    
    have hPsi_left_carrier : ∀ w ∈ K'.carrier, psiMid a b (π_mid w) = w := by
      rintro w ⟨t', ht', hw⟩
      have hno := hNoAB' t' ht'
      have hzero : w a.castSucc = 0 ∨ w b.castSucc = 0 := by
        by_cases ha_in : a.castSucc ∈ zhTetFinset t'
        · exact Or.inr (hw.2.2 b.castSucc (fun hb_in => hno ⟨ha_in, hb_in⟩))
        · exact Or.inl (hw.2.2 a.castSucc ha_in)
      exact hPsi_left_inv hab w hw.1 hzero

    have hInjOn_carrier : Set.InjOn π_mid K'.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [← hPsi_left_carrier w₁ hw₁, ← hPsi_left_carrier w₂ hw₂, hEq]

    have hCarrier_bij : π_mid '' K'.carrier = K.carrier := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, ⟨t', ht', hw⟩, rfl⟩
        obtain ⟨t, ht, hbr⟩ := hLift_tet' t' ht'
        obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
        rcases hbr with ⟨ha_t, hb_t, rfl | rfl⟩ | ⟨hnab_t, rfl⟩
        · rw [hMapTet_finset] at hw
          exact ⟨t, ht, (hYes ⟨ha_t, hb_t⟩).2.2.1 ⟨w, hw, rfl⟩⟩
        · rw [hMapTet_finset] at hw
          exact ⟨t, ht, (hYes ⟨ha_t, hb_t⟩).2.2.2.1 ⟨w, hw, rfl⟩⟩
        · rw [hMapTet_finset] at hw
          have hsub := (hNot hnab_t).1
          exact ⟨t, ht, hsub ▸ ⟨w, hw, rfl⟩⟩
      · rintro z ⟨t, ht, hz⟩
        obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
        by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
        · have hu := (hYes hab_t).2.2.2.2.1
          have hz_u : z ∈ _ := hu.symm ▸ hz
          rcases hz_u with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · refine ⟨w, ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_⟩, rfl⟩
            · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
            · rwa [hMapTet_finset]
          · refine ⟨w, ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_⟩, rfl⟩
            · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
            · rwa [hMapTet_finset]
        · have h1 := (hNot hab_t).1
          have hz_1 : z ∈ _ := h1.symm ▸ hz
          rcases hz_1 with ⟨w, hw, rfl⟩
          refine ⟨w, ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩, rfl⟩
          · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
          · rwa [hMapTet_finset]

    have hBdry_bij : π_mid '' K'.bdryCarrier = K.bdryCarrier := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, ⟨f', hf'B, hw⟩, rfl⟩
        rcases (hFace5_and_bdry.2 f').mp hf'B with
          ⟨f, hfB, hnab_f, rfl⟩ | ⟨f, hfB, haf, hbf, rfl | rfl⟩
        · obtain ⟨hNot, _⟩ := hSimp_bisect_bij hab f
          have h1 := (hNot hnab_f).1
          exact ⟨f, hfB, h1 ▸ ⟨w, hw, rfl⟩⟩
        · obtain ⟨_, hYes⟩ := hSimp_bisect_bij hab f
          exact ⟨f, hfB, (hYes ⟨haf, hbf⟩).2.2.1 ⟨w, hw, rfl⟩⟩
        · obtain ⟨_, hYes⟩ := hSimp_bisect_bij hab f
          exact ⟨f, hfB, (hYes ⟨haf, hbf⟩).2.2.2.1 ⟨w, hw, rfl⟩⟩
      · rintro z ⟨f, hfB, hz⟩
        obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij hab f
        by_cases hab_f : a ∈ f ∧ b ∈ f
        · have hu := (hYes hab_f).2.2.2.2.1
          have hz_u : z ∈ _ := hu.symm ▸ hz
          rcases hz_u with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · exact ⟨w, ⟨f.image (fc1iRepVert b),
              (hFace5_and_bdry.2 _).mpr (Or.inr ⟨f, hfB, hab_f.1, hab_f.2, Or.inl rfl⟩), hw⟩, rfl⟩
          · exact ⟨w, ⟨f.image (fc1iRepVert a),
              (hFace5_and_bdry.2 _).mpr (Or.inr ⟨f, hfB, hab_f.1, hab_f.2, Or.inr rfl⟩), hw⟩, rfl⟩
        · have h1 := (hNot hab_f).1
          have hz_1 : z ∈ _ := h1.symm ▸ hz
          rcases hz_1 with ⟨w, hw, rfl⟩
          exact ⟨w, ⟨f.image Fin.castSucc,
            (hFace5_and_bdry.2 _).mpr (Or.inl ⟨f, hfB, hab_f, rfl⟩), hw⟩, rfl⟩

    have hRefines_step : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets, pecsTetRefinesPos π_mid t' t := by
      intro t' ht'
      obtain ⟨t, ht, hbr⟩ := hLift_tet' t' ht'
      refine ⟨t, ht, ?_⟩
      obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
      let idx4 : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t (hComb.2.2.1 t ht)
      have hIdx4_inj : Function.Injective idx4 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [idx4] at hij <;>
          (first
            | rfl
            | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
            | exact absurd hij.symm h01 | exact absurd hij h12 | exact absurd hij h13
            | exact absurd hij.symm h02 | exact absurd hij.symm h12 | exact absurd hij h23
            | exact absurd hij.symm h03 | exact absurd hij.symm h13 | exact absurd hij.symm h23)
      let p_t : (Fin K.n → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t.2.1) (u t.2.2.1) (u t.2.2.2)
      have hpt_idx4 : ∀ r : Fin 4, p_t (Pi.single (idx4 r) 1) = stdP4 r := by
        intro r
        ext i
        fin_cases r <;> fin_cases i <;>
          { dsimp [p_t, idx4, stdP4]
            simp [BraidClosure.mkR3,
              Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h03.symm,
              Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm,
              Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h13.symm,
              Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h23.symm] }
      have hpt_mid : ∀ u v : Fin K.n → ℝ,
          p_t ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • p_t u + (1 / 2 : ℝ) • p_t v := by
        intro u v; ext i; fin_cases i <;> simp [p_t, BraidClosure.mkR3]
      have hMem_idx4 : ∀ v ∈ zhTetFinset t, ∃ r : Fin 4, idx4 r = v := by
        intro v hv
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      have hRep_det : ∀ (keep target : Fin K.n),
          keep ∈ zhTetFinset t → target ∈ zhTetFinset t → keep ≠ target →
          ((keep = a ∧ target = b) ∨ (keep = b ∧ target = a)) →
          0 < det3Vec
            (p_t (π_mid (Pi.single (fc1iRepVert target t.2.1) 1)) -
              p_t (π_mid (Pi.single (fc1iRepVert target t.1) 1)))
            (p_t (π_mid (Pi.single (fc1iRepVert target t.2.2.1) 1)) -
              p_t (π_mid (Pi.single (fc1iRepVert target t.1) 1)))
            (p_t (π_mid (Pi.single (fc1iRepVert target t.2.2.2) 1)) -
              p_t (π_mid (Pi.single (fc1iRepVert target t.1) 1))) := by
        intro keep target hkeep htar hkt hpair
        obtain ⟨j, rfl⟩ := hMem_idx4 keep hkeep
        obtain ⟨k, rfl⟩ := hMem_idx4 target htar
        have hjk : j ≠ k := fun h => hkt (congrArg idx4 h)
        let q : Fin 4 → R3 := fun r =>
          if r = k then (1 / 2 : ℝ) • stdP4 j + (1 / 2 : ℝ) • stdP4 k else stdP4 r
        have hq_eq : ∀ r : Fin 4, p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 r)) 1)) = q r := by
          intro r
          by_cases hrk : r = k
          · subst hrk
            have hrep_k : fc1iRepVert (idx4 r) (idx4 r) = Fin.last K.n := by simp [fc1iRepVert]
            rw [hrep_k]
            have hlast : π_mid (Pi.single (Fin.last K.n) 1) =
                (1 / 2 : ℝ) • Pi.single (idx4 j) 1 + (1 / 2 : ℝ) • Pi.single (idx4 r) 1 := by
              have hl := hMidIncl_single_last (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
              dsimp only [π_mid]
              rw [hl]
              rcases hpair with ⟨hja, hrb⟩ | ⟨hjb, hra⟩
              · rw [← hja, ← hrb]; rfl
              · rw [← hjb, ← hra]; exact add_comm _ _
            rw [hlast, hpt_mid, hpt_idx4 j, hpt_idx4 r]
            simp [q]
          · have hne_idx : idx4 r ≠ idx4 k := fun h => hrk (hIdx4_inj h)
            have hrep_r : fc1iRepVert (idx4 k) (idx4 r) = (idx4 r).castSucc := by
              simp [fc1iRepVert, hne_idx]
            rw [hrep_r]
            have hc := hMidIncl_single_cast (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b (idx4 r)
            dsimp only [π_mid]
            rw [hc]
            change p_t (Pi.single (idx4 r) 1) = q r
            rw [hpt_idx4 r]
            simp [q, hrk]
        change 0 < det3Vec
          (p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 1)) 1)) -
            p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 0)) 1)))
          (p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 2)) 1)) -
            p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 0)) 1)))
          (p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 3)) 1)) -
            p_t (π_mid (Pi.single (fc1iRepVert (idx4 k) (idx4 0)) 1)))
        rw [hq_eq 0, hq_eq 1, hq_eq 2, hq_eq 3]
        exact hStdP4_det_half j k hjk
      rcases hbr with ⟨ha_t, hb_t, rfl | rfl⟩ | ⟨hnab_t, rfl⟩
      · refine ⟨?_, hRep_det a b ha_t hb_t hab (Or.inl ⟨rfl, rfl⟩)⟩
        rw [hMapTet_finset]
        exact (hYes ⟨ha_t, hb_t⟩).2.2.1
      · refine ⟨?_, hRep_det b a hb_t ha_t hab.symm (Or.inr ⟨rfl, rfl⟩)⟩
        rw [hMapTet_finset]
        exact (hYes ⟨ha_t, hb_t⟩).2.2.2.1
      · refine ⟨?_, ?_⟩
        · rw [hMapTet_finset, (hNot hnab_t).1]
        · have hc : ∀ r : Fin 4, p_t (π_mid (Pi.single (idx4 r).castSucc 1)) = stdP4 r := by
            intro r
            have h1 := hMidIncl_single_cast (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b (idx4 r)
            dsimp only [π_mid]
            rw [h1]
            exact hpt_idx4 r
          change 0 < det3Vec
            (p_t (π_mid (Pi.single (idx4 1).castSucc 1)) - p_t (π_mid (Pi.single (idx4 0).castSucc 1)))
            (p_t (π_mid (Pi.single (idx4 2).castSucc 1)) - p_t (π_mid (Pi.single (idx4 0).castSucc 1)))
            (p_t (π_mid (Pi.single (idx4 3).castSucc 1)) - p_t (π_mid (Pi.single (idx4 0).castSucc 1)))
          rw [hc 0, hc 1, hc 2, hc 3]
          dsimp [stdP4]
          simp [det3Vec, BraidClosure.mkR3]

    
    
    
    have hBdry_mem_iff : ∀ w ∈ K'.carrier,
        w ∈ K'.bdryCarrier ↔ π_mid w ∈ K.bdryCarrier := by
      intro w hw
      constructor
      · intro hwB
        rw [← hBdry_bij]
        exact ⟨w, hwB, rfl⟩
      · intro hπB
        rw [← hBdry_bij] at hπB
        rcases hπB with ⟨w₂, hw₂B, hEq⟩
        have hw₂C : w₂ ∈ K'.carrier := by
          rcases hw₂B with ⟨f', ⟨_, hlen1⟩, hwf'⟩
          have hpos : 0 < (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length := by omega
          rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨t', ht'⟩
          rw [List.mem_filter, decide_eq_true_eq] at ht'
          exact ⟨t', ht'.1, hSimp_mono ht'.2 hwf'⟩
        have hEqW : w₂ = w := hInjOn_carrier hw₂C hw hEq
        rwa [← hEqW]

    have hStar_compact : ∀ v₀ : Fin K.n, IsCompact (K.closedStar v₀) := by
      intro v₀
      let T_v := K.tets.toFinset.filter (fun t => v₀ ∈ zhTetFinset t)
      have hEq : K.closedStar v₀ = ⋃ t ∈ T_v, zhSimplexCarrier K.n (zhTetFinset t) := by
        ext z
        simp [ZHCombMan3.closedStar, T_v, and_assoc]
      rw [hEq]
      exact (Finset.finite_toSet T_v).isCompact_biUnion (fun t _ => hSimp_compact K.n (zhTetFinset t))

    have hAvoid_compact : ∀ {F : Set R3} {p : R3},
        IsCompact F → p ∉ F → ∃ δ > 0, ∀ x ∈ Metric.ball p δ, x ∉ F := by
      intro F p hF hp
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hF.isClosed.isOpen_compl p hp
      exact ⟨δ, hδ, fun x hx => hsub hx⟩

    have hOld_bdry_iff : ∀ v₀ : Fin K.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v₀.castSucc ∈ f') ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v₀ ∈ f) := by
      intro v₀
      constructor
      · rintro ⟨f', hf'B, hv'⟩
        rcases (hFace5_and_bdry.2 f').mp hf'B with
          ⟨f, hfB, _, rfl⟩ | ⟨f, hfB, _, _, rfl | rfl⟩
        · exact ⟨f, hfB, (hCast_mem_cast v₀ f).mp hv'⟩
        · exact ⟨f, hfB, ((hCast_mem_rep b v₀ f).mp hv').1⟩
        · exact ⟨f, hfB, ((hCast_mem_rep a v₀ f).mp hv').1⟩
      · rintro ⟨f, hfB, hv₀⟩
        by_cases hab_f : a ∈ f ∧ b ∈ f
        · by_cases hvb : v₀ = b
          · subst hvb
            exact ⟨f.image (fc1iRepVert a),
              (hFace5_and_bdry.2 _).mpr (Or.inr ⟨f, hfB, hab_f.1, hab_f.2, Or.inr rfl⟩),
              (hCast_mem_rep a v₀ f).mpr ⟨hv₀, hab.symm⟩⟩
          · exact ⟨f.image (fc1iRepVert b),
              (hFace5_and_bdry.2 _).mpr (Or.inr ⟨f, hfB, hab_f.1, hab_f.2, Or.inl rfl⟩),
              (hCast_mem_rep b v₀ f).mpr ⟨hv₀, hvb⟩⟩
        · exact ⟨f.image Fin.castSucc,
            (hFace5_and_bdry.2 _).mpr (Or.inl ⟨f, hfB, hab_f, rfl⟩),
            (hCast_mem_cast v₀ f).mpr hv₀⟩

    have hMid_bdry_iff :
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') ↔
        (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f ∧ b ∈ f) := by
      constructor
      · rintro ⟨f', hf'B, hm'⟩
        rcases (hFace5_and_bdry.2 f').mp hf'B with
          ⟨f, _, _, rfl⟩ | ⟨f, hfB, haf, hbf, _⟩
        · exact absurd hm' (hLast_not_mem_cast f)
        · exact ⟨f, hfB, haf, hbf⟩
      · rintro ⟨f, hfB, haf, hbf⟩
        exact ⟨f.image (fc1iRepVert b),
          (hFace5_and_bdry.2 _).mpr (Or.inr ⟨f, hfB, haf, hbf, Or.inl rfl⟩),
          (hLast_mem_rep b f).mpr hbf⟩

    have hStar_old_fwd : ∀ v₀ : Fin K.n,
        π_mid '' K'.closedStar v₀.castSucc ⊆ K.closedStar v₀ := by
      rintro v₀ _ ⟨w, ⟨t', ht', hv', hw⟩, rfl⟩
      obtain ⟨t, ht, hbr⟩ := hLift_tet' t' ht'
      obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
      rcases hbr with ⟨ha_t, hb_t, rfl | rfl⟩ | ⟨hnab_t, rfl⟩
      · rw [hMapTet_finset] at hv' hw
        exact ⟨t, ht, ((hCast_mem_rep b v₀ _).mp hv').1, (hYes ⟨ha_t, hb_t⟩).2.2.1 ⟨w, hw, rfl⟩⟩
      · rw [hMapTet_finset] at hv' hw
        exact ⟨t, ht, ((hCast_mem_rep a v₀ _).mp hv').1, (hYes ⟨ha_t, hb_t⟩).2.2.2.1 ⟨w, hw, rfl⟩⟩
      · rw [hMapTet_finset] at hv' hw
        exact ⟨t, ht, (hCast_mem_cast v₀ _).mp hv', (hNot hnab_t).1 ▸ ⟨w, hw, rfl⟩⟩

    have hStar_old_half : ∀ (v₀ : Fin K.n) (z : Fin K.n → ℝ),
        z ∈ K.closedStar v₀ → (1 / 2 : ℝ) ≤ z v₀ → z ∈ π_mid '' K'.closedStar v₀.castSucc := by
      rintro v₀ z ⟨t, ht, hv₀, hz⟩ hhalf
      obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
      by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · have hsum_ab : z a + z b ≤ 1 := by
          have hab_sub : ({a, b} : Finset (Fin K.n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hab_sub (fun i _ _ => hz.1 i)
          rw [Finset.sum_pair hab, hz.2.1] at hle
          exact hle
        by_cases hva : v₀ = a
        · subst hva
          have hba : z b ≤ z v₀ := by linarith
          refine ⟨psiMid v₀ b z, ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_, ?_⟩, hPsi_right_inv hab z⟩
          · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
          · rw [hMapTet_finset]; exact (hCast_mem_rep b v₀ _).mpr ⟨hv₀, hab⟩
          · rw [hMapTet_finset]; exact (hYes hab_t).1 z hz hba
        · by_cases hvb : v₀ = b
          · subst hvb
            have hab_le : z a ≤ z v₀ := by linarith
            refine ⟨psiMid a v₀ z, ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_, ?_⟩, hPsi_right_inv hab z⟩
            · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
            · rw [hMapTet_finset]; exact (hCast_mem_rep a v₀ _).mpr ⟨hv₀, hab.symm⟩
            · rw [hMapTet_finset]; exact (hYes hab_t).2.1 z hz hab_le
          · rcases le_total (z b) (z a) with hle | hge
            · refine ⟨psiMid a b z, ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_, ?_⟩, hPsi_right_inv hab z⟩
              · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
              · rw [hMapTet_finset]; exact (hCast_mem_rep b v₀ _).mpr ⟨hv₀, hvb⟩
              · rw [hMapTet_finset]; exact (hYes hab_t).1 z hz hle
            · refine ⟨psiMid a b z, ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_, ?_⟩, hPsi_right_inv hab z⟩
              · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
              · rw [hMapTet_finset]; exact (hCast_mem_rep a v₀ _).mpr ⟨hv₀, hva⟩
              · rw [hMapTet_finset]; exact (hYes hab_t).2.1 z hz hge
      · have h1 := (hNot hab_t).1
        have hz_1 : z ∈ _ := h1.symm ▸ hz
        rcases hz_1 with ⟨w, hw, rfl⟩
        refine ⟨w, ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_, ?_⟩, rfl⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
        · rw [hMapTet_finset]; exact (hCast_mem_cast v₀ _).mpr hv₀
        · rwa [hMapTet_finset]

    have hStar_mid_fwd :
        π_mid '' K'.closedStar (Fin.last K.n) ⊆ K.closedStar a ∩ K.closedStar b := by
      rintro _ ⟨w, ⟨t', ht', hm', hw⟩, rfl⟩
      obtain ⟨t, ht, hbr⟩ := hLift_tet' t' ht'
      obtain ⟨_, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
      rcases hbr with ⟨ha_t, hb_t, rfl | rfl⟩ | ⟨_, rfl⟩
      · rw [hMapTet_finset] at hw
        have hz := (hYes ⟨ha_t, hb_t⟩).2.2.1 ⟨w, hw, rfl⟩
        exact ⟨⟨t, ht, ha_t, hz⟩, ⟨t, ht, hb_t, hz⟩⟩
      · rw [hMapTet_finset] at hw
        have hz := (hYes ⟨ha_t, hb_t⟩).2.2.2.1 ⟨w, hw, rfl⟩
        exact ⟨⟨t, ht, ha_t, hz⟩, ⟨t, ht, hb_t, hz⟩⟩
      · rw [hMapTet_finset] at hm'
        exact absurd hm' (hLast_not_mem_cast _)

    have hStar_mid_bwd : ∀ z : Fin K.n → ℝ,
        (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
          z ∈ zhSimplexCarrier K.n (zhTetFinset t)) →
        z ∈ π_mid '' K'.closedStar (Fin.last K.n) := by
      rintro z ⟨t, ht, ha_t, hb_t, hz⟩
      obtain ⟨_, hYes⟩ := hSimp_bisect_bij hab (zhTetFinset t)
      rcases le_total (z b) (z a) with hle | hge
      · refine ⟨psiMid a b z, ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_, ?_⟩, hPsi_right_inv hab z⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, ha_t, hb_t]⟩
        · rw [hMapTet_finset]; exact (hLast_mem_rep b _).mpr hb_t
        · rw [hMapTet_finset]; exact (hYes ⟨ha_t, hb_t⟩).1 z hz hle
      · refine ⟨psiMid a b z, ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_, ?_⟩, hPsi_right_inv hab z⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, ha_t, hb_t]⟩
        · rw [hMapTet_finset]; exact (hLast_mem_rep a _).mpr ha_t
        · rw [hMapTet_finset]; exact (hYes ⟨ha_t, hb_t⟩).2.1 z hz hge

    
    have hStar7' : ∀ v' : Fin K'.n, ∃ starPos' : Fin K'.n → R3,
        let starMap' : (Fin K'.n → ℝ) → R3 := fun w => ∑ i : Fin K'.n, w i • starPos' i
        starPos' v' = 0 ∧
        Set.InjOn starMap' (K'.closedStar v') ∧
        ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f') →
          ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap' '' K'.closedStar v') ∧
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') →
          (∀ w ∈ K'.closedStar v', 0 ≤ (starMap' w) 2) ∧
          (∀ w ∈ K'.closedStar v', (starMap' w) 2 = 0 ↔ w ∈ K'.bdryCarrier) ∧
          ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆ starMap' '' K'.closedStar v') := by
      let linFromPos (pos : Fin K.n → R3) : (Fin K.n → ℝ) →ₗ[ℝ] R3 :=
        { toFun := fun z => ∑ i : Fin K.n, z i • pos i
          map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r x => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, Finset.smul_sum] }
      have hLin_single : ∀ (pos : Fin K.n → R3) (i : Fin K.n),
          linFromPos pos (Pi.single i 1) = pos i := by
        intro pos i
        change ∑ j : Fin K.n, (Pi.single i (1 : ℝ) : Fin K.n → ℝ) j • pos j = pos i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      intro v'
      refine Fin.lastCases ?_ (fun v₀ => ?_) v'
      · 
        have hMid_from_base : ∀ (v₀ v₁ : Fin K.n),
            ((v₀ = a ∧ v₁ = b) ∨ (v₀ = b ∧ v₁ = a)) →
            ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → Fin.last K.n ∉ f') →
              ∀ f : Finset (Fin K.n), K.isBdryFace f → v₀ ∉ f) →
            ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') →
              ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v₀ ∈ f ∧ v₁ ∈ f) →
            ∃ starPos' : Fin K'.n → R3,
              let starMap' : (Fin K'.n → ℝ) → R3 := fun w => ∑ i : Fin K'.n, w i • starPos' i
              starPos' (Fin.last K.n) = 0 ∧
              Set.InjOn starMap' (K'.closedStar (Fin.last K.n)) ∧
              ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → Fin.last K.n ∉ f') →
                ∃ ε > 0, Metric.ball (0 : R3) ε ⊆ starMap' '' K'.closedStar (Fin.last K.n)) ∧
              ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') →
                (∀ w ∈ K'.closedStar (Fin.last K.n), 0 ≤ (starMap' w) 2) ∧
                (∀ w ∈ K'.closedStar (Fin.last K.n),
                  (starMap' w) 2 = 0 ↔ w ∈ K'.bdryCarrier) ∧
                ∃ ε > 0, {x : R3 | ‖x‖ < ε ∧ 0 ≤ x 2} ⊆
                  starMap' '' K'.closedStar (Fin.last K.n)) := by
          intro v₀ v₁ hpair hInt_imp hBdry_imp
          have hv01_ne : v₀ ≠ v₁ := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
          obtain ⟨t₀, ht₀, ha_t₀, hb_t₀⟩ := hab_tet
          have hv0_t₀ : v₀ ∈ zhTetFinset t₀ := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
          have hv1_t₀ : v₁ ∈ zhTetFinset t₀ := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
          obtain ⟨pos₀, hpos0_v0, hInj0, hInt0, hBdry0⟩ := hComb.2.2.2.2.2.2 v₀
          let L₀ : (Fin K.n → ℝ) →ₗ[ℝ] R3 := linFromPos pos₀
          have hL0_single : ∀ i : Fin K.n, L₀ (Pi.single i 1) = pos₀ i := hLin_single pos₀
          let P₁ : R3 := pos₀ v₁
          let starPos' : Fin K'.n → R3 := fun u => L₀ (π_mid (Pi.single u 1)) - (1 / 2 : ℝ) • P₁
          have hStarMap'_eq : ∀ w ∈ K'.closedStar (Fin.last K.n),
              (∑ u : Fin K'.n, w u • starPos' u) = L₀ (π_mid w) - (1 / 2 : ℝ) • P₁ := by
            rintro w ⟨t', _, _, hw⟩
            have h1 : ∑ u : Fin K'.n, w u • starPos' u =
                (∑ u : Fin K'.n, w u • L₀ (π_mid (Pi.single u 1))) -
                  (∑ u : Fin K'.n, w u) • ((1 / 2 : ℝ) • P₁) := by
              simp only [starPos', smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
            rw [h1, hw.2.1, one_smul]
            have h2 : ∑ u : Fin K'.n, w u • L₀ (π_mid (Pi.single u 1)) =
                L₀ (π_mid (∑ u : Fin K'.n, w u • Pi.single u 1)) := by
              simp only [map_sum, map_smul]
            rw [h2, ← hDecomp_vec w]
          have hMid_in_star0 : ∀ w ∈ K'.closedStar (Fin.last K.n), π_mid w ∈ K.closedStar v₀ := by
            intro w hw
            have hboth := hStar_mid_fwd ⟨w, hw, rfl⟩
            rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hboth.1
            · exact hboth.2
          have hMid_zero : starPos' (Fin.last K.n) = 0 := by
            dsimp only [starPos']
            have hl := hMidIncl_single_last (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b
            dsimp only [π_mid]
            rw [hl]
            change L₀ ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) - (1 / 2 : ℝ) • P₁ = 0
            rw [map_add, map_smul, map_smul, hL0_single, hL0_single]
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [hpos0_v0, P₁]
            · simp [hpos0_v0, P₁]
          have hInj_m : Set.InjOn (fun w => ∑ u : Fin K'.n, w u • starPos' u)
              (K'.closedStar (Fin.last K.n)) := by
            intro w₁ hw₁ w₂ hw₂ hEq
            dsimp only at hEq
            rw [hStarMap'_eq w₁ hw₁, hStarMap'_eq w₂ hw₂] at hEq
            have hL_eq : L₀ (π_mid w₁) = L₀ (π_mid w₂) := sub_left_injective hEq
            have hπ_eq : π_mid w₁ = π_mid w₂ :=
              hInj0 (hMid_in_star0 w₁ hw₁) (hMid_in_star0 w₂ hw₂) hL_eq
            have hw1C : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
            have hw2C : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
            exact hInjOn_carrier hw1C hw2C hπ_eq
          have hLift_ball_m : ∀ (ε₀ : ℝ), 0 < ε₀ →
              ∃ (lam0 δ : ℝ), 0 < lam0 ∧ lam0 ≤ 1 / 4 ∧ 0 < δ ∧
                (∀ y : R3, ‖y‖ < δ → ‖lam0 • P₁ + y‖ < ε₀) ∧
                (∀ y : R3, ‖y‖ < δ → ∀ z ∈ K.closedStar v₀, L₀ z = lam0 • P₁ + y →
                  ∃ w' ∈ K'.closedStar (Fin.last K.n),
                    (∑ u : Fin K'.n, w' u • starPos' u) = y) := by
            intro ε₀ hε₀
            have hden_pos : 0 < 2 * (‖P₁‖ + 1) := by positivity
            let lam0 : ℝ := min (1 / 4 : ℝ) (ε₀ / (2 * (‖P₁‖ + 1)))
            have hlam_pos : 0 < lam0 := lt_min (by norm_num) (div_pos hε₀ hden_pos)
            have hlam_le : lam0 ≤ 1 / 4 := min_le_left _ _
            have hlam_norm : ‖lam0 • P₁‖ < ε₀ / 2 := by
              rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
              have hle2 : lam0 ≤ ε₀ / (2 * (‖P₁‖ + 1)) := min_le_right _ _
              have h1 : lam0 * ‖P₁‖ < lam0 * (‖P₁‖ + 1) :=
                mul_lt_mul_of_pos_left (lt_add_one _) hlam_pos
              have h2 : lam0 * (‖P₁‖ + 1) ≤ (ε₀ / (2 * (‖P₁‖ + 1))) * (‖P₁‖ + 1) :=
                mul_le_mul_of_nonneg_right hle2 (by positivity)
              have h3 : (ε₀ / (2 * (‖P₁‖ + 1))) * (‖P₁‖ + 1) = ε₀ / 2 := by
                field_simp
              linarith
            let F_bad : Set (Fin K.n → ℝ) :=
              {z ∈ K.closedStar v₀ | z v₀ ≤ 1 / 2 ∨ z v₁ ≤ lam0 / 2}
            have hF_bad_comp : IsCompact F_bad := by
              have hCl : IsClosed {z : Fin K.n → ℝ | z v₀ ≤ 1 / 2 ∨ z v₁ ≤ lam0 / 2} :=
                (isClosed_le (continuous_apply v₀) continuous_const).union
                  (isClosed_le (continuous_apply v₁) continuous_const)
              exact (hStar_compact v₀).inter_right hCl
            have hIm_comp : IsCompact (L₀ '' F_bad) :=
              hF_bad_comp.image L₀.continuous_of_finiteDimensional
            let z_base : Fin K.n → ℝ := (1 - lam0) • Pi.single v₀ 1 + lam0 • Pi.single v₁ 1
            have hz_base_star : z_base ∈ K.closedStar v₀ := by
              refine ⟨t₀, ht₀, hv0_t₀, ?_⟩
              exact hSimp_convex K.n (zhTetFinset t₀)
                (hSimp_single hv0_t₀) (hSimp_single hv1_t₀) (by linarith) hlam_pos.le (by ring)
            have hL_base : L₀ z_base = lam0 • P₁ := by
              simp [z_base, map_add, map_smul, hL0_single, hpos0_v0, P₁]
            have hp_not : lam0 • P₁ ∉ L₀ '' F_bad := by
              rintro ⟨z, ⟨hz_st, hbad⟩, hLz⟩
              have hz_eq : z = z_base := hInj0 hz_st hz_base_star (hLz.trans hL_base.symm)
              subst hz_eq
              have hzv0 : z_base v₀ = 1 - lam0 := by
                simp [z_base, Pi.single_eq_of_ne hv01_ne]
              have hzv1 : z_base v₁ = lam0 := by
                simp [z_base, Pi.single_eq_of_ne hv01_ne.symm]
              rcases hbad with h1 | h2 <;> linarith
            obtain ⟨δ₁, hδ₁_pos, hAvoid⟩ := hAvoid_compact hIm_comp hp_not
            let δ : ℝ := min (ε₀ / 2) δ₁
            have hδ_pos : 0 < δ := lt_min (by linarith) hδ₁_pos
            refine ⟨lam0, δ, hlam_pos, hlam_le, hδ_pos, ?_, ?_⟩
            · intro y hy
              have hy1 : ‖y‖ < ε₀ / 2 := lt_of_lt_of_le hy (min_le_left _ _)
              calc ‖lam0 • P₁ + y‖ ≤ ‖lam0 • P₁‖ + ‖y‖ := norm_add_le _ _
                _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hlam_norm hy1
                _ = ε₀ := by ring
            · intro y hy z hz_st hLz
              have hy_ball : lam0 • P₁ + y ∈ Metric.ball (lam0 • P₁) δ₁ := by
                rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
                exact lt_of_lt_of_le hy (min_le_right _ _)
              have hz_not_bad : z ∉ F_bad := fun h => hAvoid _ hy_ball ⟨z, h, hLz⟩
              have hzv0_gt : 1 / 2 < z v₀ := by
                by_contra hle; exact hz_not_bad ⟨hz_st, Or.inl (not_lt.mp hle)⟩
              have hzv1_gt : lam0 / 2 < z v₁ := by
                by_contra hle; exact hz_not_bad ⟨hz_st, Or.inr (not_lt.mp hle)⟩
              rcases hz_st with ⟨t, ht, hv0_t, hz_simp⟩
              have hv1_t : v₁ ∈ zhTetFinset t := by
                by_contra hnot
                have := hz_simp.2.2 v₁ hnot
                linarith
              have ha_t : a ∈ zhTetFinset t := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              have hb_t : b ∈ zhTetFinset t := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
              let z' : Fin K.n → ℝ :=
                z + (1 / 2 - lam0) • (Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ))
              have hz'_simp : z' ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
                refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
                · dsimp only [z', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
                  by_cases hi0 : i = v₀
                  · subst hi0
                    simp only [Pi.single_eq_of_ne hv01_ne, Pi.single_eq_same]
                    linarith
                  · by_cases hi1 : i = v₁
                    · subst hi1
                      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hv01_ne.symm]
                      linarith [hz_simp.1 i]
                    · simp only [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi0]
                      linarith [hz_simp.1 i]
                · have hsum_diff : ∑ i : Fin K.n,
                      ((Pi.single v₁ (1 : ℝ) : Fin K.n → ℝ) i -
                        (Pi.single v₀ (1 : ℝ) : Fin K.n → ℝ) i) = 0 := by
                    rw [Finset.sum_sub_distrib,
                      (hSimp_single hv1_t).2.1, (hSimp_single hv0_t).2.1, sub_self]
                  calc ∑ i : Fin K.n, z' i
                      = (∑ i : Fin K.n, z i) +
                          (1 / 2 - lam0) * ∑ i : Fin K.n,
                            ((Pi.single v₁ (1 : ℝ) : Fin K.n → ℝ) i -
                              (Pi.single v₀ (1 : ℝ) : Fin K.n → ℝ) i) := by
                        simp only [z', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
                          Finset.sum_add_distrib, ← Finset.mul_sum]
                    _ = 1 := by rw [hz_simp.2.1, hsum_diff, mul_zero, add_zero]
                · have hi0 : i ≠ v₀ := fun h => hi (h ▸ hv0_t)
                  have hi1 : i ≠ v₁ := fun h => hi (h ▸ hv1_t)
                  simp [z', hz_simp.2.2 i hi, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1]
              obtain ⟨w', hw'_st, hπw'⟩ := hStar_mid_bwd z' ⟨t, ht, ha_t, hb_t, hz'_simp⟩
              refine ⟨w', hw'_st, ?_⟩
              rw [hStarMap'_eq w' hw'_st, hπw']
              have hLz' : L₀ z' = (1 / 2 : ℝ) • P₁ + y := by
                dsimp only [z']
                rw [map_add, map_smul, map_sub, hLz, hL0_single, hL0_single, hpos0_v0, sub_zero]
                dsimp only [P₁]
                ext k; simp; ring
              rw [hLz', add_sub_cancel_left]
          refine ⟨starPos', hMid_zero, hInj_m, ?_, ?_⟩
          · intro hm_int
            obtain ⟨ε₀, hε₀, hBall0⟩ := hInt0 (hInt_imp hm_int)
            obtain ⟨lam0, δ, _, _, hδ_pos, hNorm_lt, hLift⟩ := hLift_ball_m ε₀ hε₀
            refine ⟨δ, hδ_pos, fun y hy => ?_⟩
            rw [Metric.mem_ball, dist_zero_right] at hy
            have hb : lam0 • P₁ + y ∈ Metric.ball (0 : R3) ε₀ := by
              rw [Metric.mem_ball, dist_zero_right]
              exact hNorm_lt y hy
            rcases hBall0 hb with ⟨z, hz_st, hLz⟩
            obtain ⟨w', hw'_st, hw'_eq⟩ := hLift y hy z hz_st hLz
            exact ⟨w', hw'_st, hw'_eq⟩
          · intro hm_bdry
            obtain ⟨f₀, hf₀B, hv0_f₀, hv1_f₀⟩ := hBdry_imp hm_bdry
            obtain ⟨hNonneg0, hZero_iff0, ε₀, hε₀, hHalf0⟩ := hBdry0 ⟨f₀, hf₀B, hv0_f₀⟩
            have hv1_in_star0 : Pi.single v₁ (1 : ℝ) ∈ K.closedStar v₀ :=
              ⟨t₀, ht₀, hv0_t₀, hSimp_single hv1_t₀⟩
            have hv1_in_bdry : Pi.single v₁ (1 : ℝ) ∈ K.bdryCarrier :=
              ⟨f₀, hf₀B, hSimp_single hv1_f₀⟩
            have hP1_2 : P₁ 2 = 0 := by
              have h : (L₀ (Pi.single v₁ 1)) 2 = 0 :=
                (hZero_iff0 (Pi.single v₁ 1) hv1_in_star0).mpr hv1_in_bdry
              rwa [hL0_single] at h
            refine ⟨?_, ?_, ?_⟩
            · intro w hw
              dsimp only
              rw [hStarMap'_eq w hw]
              have hsub2 : (L₀ (π_mid w) - (1 / 2 : ℝ) • P₁) 2 = (L₀ (π_mid w)) 2 := by
                simp [hP1_2]
              rw [hsub2]
              exact hNonneg0 (π_mid w) (hMid_in_star0 w hw)
            · intro w hw
              have hwC : w ∈ K'.carrier := by rcases hw with ⟨t', ht', _, hws⟩; exact ⟨t', ht', hws⟩
              dsimp only
              rw [hStarMap'_eq w hw]
              have hsub2 : (L₀ (π_mid w) - (1 / 2 : ℝ) • P₁) 2 = (L₀ (π_mid w)) 2 := by
                simp [hP1_2]
              rw [hsub2, hBdry_mem_iff w hwC]
              exact hZero_iff0 (π_mid w) (hMid_in_star0 w hw)
            · obtain ⟨lam0, δ, _, _, hδ_pos, hNorm_lt, hLift⟩ := hLift_ball_m ε₀ hε₀
              refine ⟨δ, hδ_pos, fun y ⟨hy_norm, hy_2⟩ => ?_⟩
              have hh : lam0 • P₁ + y ∈ {x : R3 | ‖x‖ < ε₀ ∧ 0 ≤ x 2} := by
                refine ⟨hNorm_lt y hy_norm, ?_⟩
                simp [hP1_2, hy_2]
              rcases hHalf0 hh with ⟨z, hz_st, hLz⟩
              obtain ⟨w', hw'_st, hw'_eq⟩ := hLift y hy_norm z hz_st hLz
              exact ⟨w', hw'_st, hw'_eq⟩
        by_cases hm_bdry : ∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f'
        · exact hMid_from_base a b (Or.inl ⟨rfl, rfl⟩)
            (fun hm_int => absurd hm_bdry (fun ⟨f', hf', hm⟩ => hm_int f' hf' hm))
            (fun hm_b => hMid_bdry_iff.mp hm_b)
        · have hm_int : ∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → Fin.last K.n ∉ f' :=
            fun f' hf' hm => hm_bdry ⟨f', hf', hm⟩
          have hOne_int : (∀ f : Finset (Fin K.n), K.isBdryFace f → a ∉ f) ∨
              (∀ f : Finset (Fin K.n), K.isBdryFace f → b ∉ f) := by
            by_contra hboth_not
            have hex_a : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ a ∈ f := by
              by_contra hna
              exact hboth_not (Or.inl (fun f hf ha => hna ⟨f, hf, ha⟩))
            have hex_b : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ b ∈ f := by
              by_contra hnb
              exact hboth_not (Or.inr (fun f hf hb => hnb ⟨f, hf, hb⟩))
            rcases hex_b with ⟨f_b, hf_b, hb_fb⟩
            obtain ⟨t₀, ht₀, ha_t₀, hb_t₀⟩ := hab_tet
            obtain ⟨pos_a, hpos_aa, _, _, hBdry_a⟩ := hComb.2.2.2.2.2.2 a
            let L_a : (Fin K.n → ℝ) →ₗ[ℝ] R3 := linFromPos pos_a
            have hLa_single : ∀ i : Fin K.n, L_a (Pi.single i 1) = pos_a i := hLin_single pos_a
            obtain ⟨_, hZero_a, _⟩ := hBdry_a hex_a
            have hb_star_a : Pi.single b (1 : ℝ) ∈ K.closedStar a :=
              ⟨t₀, ht₀, ha_t₀, hSimp_single hb_t₀⟩
            have hb_bdry : Pi.single b (1 : ℝ) ∈ K.bdryCarrier :=
              ⟨f_b, hf_b, hSimp_single hb_fb⟩
            have hpos_ab2 : (pos_a b) 2 = 0 := by
              have h : (L_a (Pi.single b 1)) 2 = 0 :=
                (hZero_a (Pi.single b 1) hb_star_a).mpr hb_bdry
              rwa [hLa_single] at h
            let z_mid : Fin K.n → ℝ := (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1
            have hz_mid_star : z_mid ∈ K.closedStar a :=
              ⟨t₀, ht₀, ha_t₀, hSimp_convex K.n (zhTetFinset t₀)
                (hSimp_single ha_t₀) (hSimp_single hb_t₀) (by norm_num) (by norm_num) (by norm_num)⟩
            have hLa_mid2 : (L_a z_mid) 2 = 0 := by
              dsimp only [z_mid]
              rw [map_add, map_smul, map_smul, hLa_single, hLa_single, hpos_aa, smul_zero, zero_add]
              simp [hpos_ab2]
            have hz_mid_bdry : z_mid ∈ K.bdryCarrier :=
              (hZero_a z_mid hz_mid_star).mp hLa_mid2
            rcases hz_mid_bdry with ⟨f, hfB, hzf⟩
            have haf : a ∈ f := by
              by_contra hna
              have h0 := hzf.2.2 a hna
              simp [z_mid, Pi.single_eq_of_ne hab] at h0
            have hbf : b ∈ f := by
              by_contra hnb
              have h0 := hzf.2.2 b hnb
              simp [z_mid, Pi.single_eq_of_ne hab.symm] at h0
            exact hm_bdry (hMid_bdry_iff.mpr ⟨f, hfB, haf, hbf⟩)
          rcases hOne_int with ha_int | hb_int
          · exact hMid_from_base a b (Or.inl ⟨rfl, rfl⟩)
              (fun _ => ha_int) (fun h => absurd h hm_bdry)
          · exact hMid_from_base b a (Or.inr ⟨rfl, rfl⟩)
              (fun _ => hb_int) (fun h => absurd h hm_bdry)
      · 
        obtain ⟨pos₀, hpos0_v0, hInj0, hInt0, hBdry0⟩ := hComb.2.2.2.2.2.2 v₀
        let L₀ : (Fin K.n → ℝ) →ₗ[ℝ] R3 := linFromPos pos₀
        have hL0_single : ∀ i : Fin K.n, L₀ (Pi.single i 1) = pos₀ i := hLin_single pos₀
        let starPos' : Fin K'.n → R3 := fun u => L₀ (π_mid (Pi.single u 1))
        have hStarMap'_eq : ∀ w : Fin K'.n → ℝ,
            (∑ u : Fin K'.n, w u • starPos' u) = L₀ (π_mid w) := by
          intro w
          have h1 : ∑ u : Fin K'.n, w u • starPos' u =
              L₀ (π_mid (∑ u : Fin K'.n, w u • Pi.single u 1)) := by
            simp only [starPos', map_sum, map_smul]
          rw [h1, ← hDecomp_vec w]
        have hZero_v0 : starPos' v₀.castSucc = 0 := by
          dsimp only [starPos']
          have hc := hMidIncl_single_cast (LinearMap.id : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)) a b v₀
          dsimp only [π_mid]
          rw [hc]
          exact (hL0_single v₀).trans hpos0_v0
        have hInj_v0 : Set.InjOn (fun w => ∑ u : Fin K'.n, w u • starPos' u)
            (K'.closedStar v₀.castSucc) := by
          intro w₁ hw₁ w₂ hw₂ hEq
          dsimp only at hEq
          rw [hStarMap'_eq w₁, hStarMap'_eq w₂] at hEq
          have hπ_eq : π_mid w₁ = π_mid w₂ :=
            hInj0 (hStar_old_fwd v₀ ⟨w₁, hw₁, rfl⟩) (hStar_old_fwd v₀ ⟨w₂, hw₂, rfl⟩) hEq
          have hw1C : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
          have hw2C : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
          exact hInjOn_carrier hw1C hw2C hπ_eq
        let F_far : Set (Fin K.n → ℝ) := {z ∈ K.closedStar v₀ | z v₀ ≤ 1 / 2}
        have hF_far_comp : IsCompact F_far :=
          (hStar_compact v₀).inter_right (isClosed_le (continuous_apply v₀) continuous_const)
        have hIm_far_comp : IsCompact (L₀ '' F_far) :=
          hF_far_comp.image L₀.continuous_of_finiteDimensional
        have hv0_star0 : Pi.single v₀ (1 : ℝ) ∈ K.closedStar v₀ := by
          obtain ⟨t, ht, hv₀⟩ := hComb.2.2.2.1 v₀
          exact ⟨t, ht, hv₀, hSimp_single hv₀⟩
        have h0_not_far : (0 : R3) ∉ L₀ '' F_far := by
          rintro ⟨z, ⟨hz_st, hle⟩, hLz⟩
          have hLv0 : L₀ (Pi.single v₀ 1) = 0 := (hL0_single v₀).trans hpos0_v0
          have hz_eq : z = Pi.single v₀ 1 := hInj0 hz_st hv0_star0 (hLz.trans hLv0.symm)
          subst hz_eq
          simp at hle
          linarith
        obtain ⟨δ_far, hδ_far, hAvoid_far⟩ := hAvoid_compact hIm_far_comp h0_not_far
        refine ⟨starPos', hZero_v0, hInj_v0, ?_, ?_⟩
        · intro hv'_int
          have hv0_int : ∀ f : Finset (Fin K.n), K.isBdryFace f → v₀ ∉ f := by
            intro f hf hv₀
            rcases (hOld_bdry_iff v₀).mpr ⟨f, hf, hv₀⟩ with ⟨f', hf'B, hv'⟩
            exact hv'_int f' hf'B hv'
          obtain ⟨ε₀, hε₀, hBall0⟩ := hInt0 hv0_int
          refine ⟨min ε₀ δ_far, lt_min hε₀ hδ_far, fun y hy => ?_⟩
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hy0 : y ∈ Metric.ball (0 : R3) ε₀ := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hy (min_le_left _ _)
          have hy_far : y ∈ Metric.ball (0 : R3) δ_far := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hy (min_le_right _ _)
          rcases hBall0 hy0 with ⟨z, hz_st, hLz⟩
          have hgt : 1 / 2 < z v₀ := by
            by_contra hle
            exact hAvoid_far y hy_far ⟨z, ⟨hz_st, not_lt.mp hle⟩, hLz⟩
          obtain ⟨w', hw'_st, hπw'⟩ := hStar_old_half v₀ z hz_st hgt.le
          refine ⟨w', hw'_st, ?_⟩
          dsimp only
          rw [hStarMap'_eq w', hπw']
          exact hLz
        · intro hv'_bdry
          obtain ⟨hNonneg0, hZero_iff0, ε₀, hε₀, hHalf0⟩ :=
            hBdry0 ((hOld_bdry_iff v₀).mp hv'_bdry)
          refine ⟨?_, ?_, ?_⟩
          · intro w hw
            dsimp only
            rw [hStarMap'_eq w]
            exact hNonneg0 (π_mid w) (hStar_old_fwd v₀ ⟨w, hw, rfl⟩)
          · intro w hw
            have hwC : w ∈ K'.carrier := by rcases hw with ⟨t', ht', _, hws⟩; exact ⟨t', ht', hws⟩
            dsimp only
            rw [hStarMap'_eq w, hBdry_mem_iff w hwC]
            exact hZero_iff0 (π_mid w) (hStar_old_fwd v₀ ⟨w, hw, rfl⟩)
          · refine ⟨min ε₀ δ_far, lt_min hε₀ hδ_far, fun y ⟨hy_norm, hy_2⟩ => ?_⟩
            have hy_far : y ∈ Metric.ball (0 : R3) δ_far := by
              rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hy_norm (min_le_right _ _)
            rcases hHalf0 ⟨lt_of_lt_of_le hy_norm (min_le_left _ _), hy_2⟩ with ⟨z, hz_st, hLz⟩
            have hgt : 1 / 2 < z v₀ := by
              by_contra hle
              exact hAvoid_far y hy_far ⟨z, ⟨hz_st, not_lt.mp hle⟩, hLz⟩
            obtain ⟨w', hw'_st, hπw'⟩ := hStar_old_half v₀ z hz_st hgt.le
            refine ⟨w', hw'_st, ?_⟩
            dsimp only
            rw [hStarMap'_eq w', hπw']
            exact hLz

    have hComb' : IsSSBCCombStarAffineMan3 K' :=
      ⟨hTets_ne', hNodup', hCard4', hVertCov', hFace5_and_bdry.1, hNoClash3D, hStar7'⟩
    exact ⟨hUpgrade K' hComb', hInjOn_carrier, hCarrier_bij, hBdry_bij, hRefines_step⟩

  
  
  
  let mapTri3 {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂) (f : Fin m₁ × Fin m₁ × Fin m₁) :
      Fin m₂ × Fin m₂ × Fin m₂ :=
    (g f.1, g f.2.1, g f.2.2)

  let bisectSurf2 (S : PBTCCombSurf2) (u_a u_b : Fin S.n) : PBTCCombSurf2 :=
    ⟨S.n + 1, S.tris.flatMap (emitGen pbtcTriFinset mapTri3 u_a u_b)⟩

  have hCard3_distinct : ∀ {n₀ : ℕ} (f : Fin n₀ × Fin n₀ × Fin n₀),
      (pbtcTriFinset f).card = 3 →
      f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2 := by
    rintro n₀ ⟨v0, v1, v2⟩ h3
    dsimp only [pbtcTriFinset] at h3 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have hsub : ({v0, v2} : Finset (Fin n₀)) = {v0, v0, v2} := by ext x; simp
      rw [← hsub] at h3
      have h1 := Finset.card_insert_le v0 ({v2} : Finset (Fin n₀))
      rw [Finset.card_singleton] at h1; omega
    · have hsub : ({v0, v1} : Finset (Fin n₀)) = {v0, v1, v0} := by ext x; simp; tauto
      rw [← hsub] at h3
      have h1 := Finset.card_insert_le v0 ({v1} : Finset (Fin n₀))
      rw [Finset.card_singleton] at h1; omega
    · have hsub : ({v0, v1} : Finset (Fin n₀)) = {v0, v1, v1} := by ext x; simp
      rw [← hsub] at h3
      have h1 := Finset.card_insert_le v0 ({v1} : Finset (Fin n₀))
      rw [Finset.card_singleton] at h1; omega

  have hMapTri_finset : ∀ {n₁ n₂ : ℕ} (g : Fin n₁ → Fin n₂)
      (f : Fin n₁ × Fin n₁ × Fin n₁),
      pbtcTriFinset (mapTri3 g f) = (pbtcTriFinset f).image g := by
    intro n₁ n₂ g f
    ext x
    dsimp [mapTri3, pbtcTriFinset]
    simp

  have hMapTri_dir : ∀ {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂} (hg : Function.Injective g)
      (f : Fin n₁ × Fin n₁ × Fin n₁) (p q : Fin n₁),
      pbtcTriHasDirEdge (mapTri3 g f) (g p) (g q) = pbtcTriHasDirEdge f p q := by
    intro n₁ n₂ g hg f p q
    dsimp only [pbtcTriHasDirEdge, mapTri3]
    simp only [hg.eq_iff]

  have hDir_card2_sub : ∀ {n₀ : ℕ} (f : Fin n₀ × Fin n₀ × Fin n₀) (p q : Fin n₀),
      (pbtcTriFinset f).card = 3 →
      pbtcTriHasDirEdge f p q = true →
      ({p, q} : Finset (Fin n₀)).card = 2 ∧ ({p, q} : Finset (Fin n₀)) ⊆ pbtcTriFinset f := by
    intro n₀ f p q h3 hdir
    obtain ⟨h01, h02, h12⟩ := hCard3_distinct f h3
    dsimp only [pbtcTriHasDirEdge] at hdir
    simp only [decide_eq_true_eq] at hdir
    have h2 : ∀ x y : Fin n₀, x ≠ y → x ∈ pbtcTriFinset f → y ∈ pbtcTriFinset f →
        ({x, y} : Finset (Fin n₀)).card = 2 ∧ ({x, y} : Finset (Fin n₀)) ⊆ pbtcTriFinset f := by
      intro x y hxy hx hy
      refine ⟨?_, Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩⟩
      rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 _ _ h01 (by simp [pbtcTriFinset]) (by simp [pbtcTriFinset])
    · exact h2 _ _ h12 (by simp [pbtcTriFinset]) (by simp [pbtcTriFinset])
    · exact h2 _ _ h02.symm (by simp [pbtcTriFinset]) (by simp [pbtcTriFinset])

  have hFlatMap_len21 : ∀ {α β : Type} (L : List α) (emit : α → List β) (p : α → Bool),
      (∀ x ∈ L, (emit x).length = if p x then 2 else 1) →
      (L.flatMap emit).length = L.length + (L.filter p).length := by
    intro α β L emit p h
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.filter_cons]
      split_ifs <;> simp <;> omega

  have hStep2D : ∀ (S : PBTCCombSurf2) (u_a u_b : Fin S.n),
      IsPBTCClosedOrientSurf2 S →
      IsPreconnected S.carrier →
      ({u_a, u_b} : Finset (Fin S.n)) ∈ S.edgeSet →
      let S' := bisectSurf2 S u_a u_b
      let π_S_step := fc1iMidIncl (LinearMap.id : (Fin S.n → ℝ) →ₗ[ℝ] (Fin S.n → ℝ)) u_a u_b
      IsPBTCClosedOrientSurf2 S' ∧
      IsPreconnected S'.carrier ∧
      pecsSurfEuler S' = pecsSurfEuler S ∧
      Set.InjOn π_S_step S'.carrier ∧
      π_S_step '' S'.carrier = S.carrier ∧
      (∀ f' ∈ S'.tris, ∃ f ∈ S.tris,
        π_S_step '' zhSimplexCarrier S'.n (pbtcTriFinset f') ⊆
          zhSimplexCarrier S.n (pbtcTriFinset f)) := by
    intro S u_a u_b hSurf hConn h_ab_edge
    let S' : PBTCCombSurf2 := bisectSurf2 S u_a u_b
    let π_S_step := fc1iMidIncl (LinearMap.id : (Fin S.n → ℝ) →ₗ[ℝ] (Fin S.n → ℝ)) u_a u_b
    let m_S : Fin (S.n + 1) := Fin.last S.n

    
    have hcard_uab : ({u_a, u_b} : Finset (Fin S.n)).card = 2 := by
      have hm := h_ab_edge
      rw [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard_univ] at hm
      exact hm.1
    have huab : u_a ≠ u_b := by
      intro heq; subst heq; simp at hcard_uab
    have hLen2_ab :
        (S.tris.filter (fun f => decide (({u_a, u_b} : Finset (Fin S.n)) ⊆ pbtcTriFinset f))).length = 2 :=
      hSurf.2.2.2.2.1 _ h_ab_edge
    have hPair_sub_iff : ∀ s : Finset (Fin S.n),
        ({u_a, u_b} : Finset (Fin S.n)) ⊆ s ↔ (u_a ∈ s ∧ u_b ∈ s) := by
      intro s
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hTris_len : S'.tris.length = S.tris.length + 2 := by
      have hlen_emit : ∀ f ∈ S.tris,
          (emitGen pbtcTriFinset mapTri3 u_a u_b f).length =
            if decide (({u_a, u_b} : Finset (Fin S.n)) ⊆ pbtcTriFinset f) then 2 else 1 := by
        intro f _
        dsimp only [emitGen]
        by_cases hsub : ({u_a, u_b} : Finset (Fin S.n)) ⊆ pbtcTriFinset f
        · have hab_in := (hPair_sub_iff _).mp hsub
          simp [hab_in, hsub]
        · have hnab_in : ¬ (u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f) :=
            fun h => hsub ((hPair_sub_iff _).mpr h)
          simp [hnab_in, hsub]
      have hfl := hFlatMap_len21 S.tris (emitGen pbtcTriFinset mapTri3 u_a u_b) _ hlen_emit
      change S'.tris.length = _ at hfl
      rw [hfl, hLen2_ab]

    let L_ab := S.tris.filter (fun f => decide (({u_a, u_b} : Finset (Fin S.n)) ⊆ pbtcTriFinset f))
    have hL_ab_nd : L_ab.Nodup := (List.Nodup.of_map pbtcTriFinset hSurf.2.1).filter _
    have hex_f12 : ∃ f₁ f₂ : Fin S.n × Fin S.n × Fin S.n,
        L_ab = [f₁, f₂] ∧ f₁ ≠ f₂ ∧
        (∀ f : Fin S.n × Fin S.n × Fin S.n,
          (f ∈ S.tris ∧ u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f) ↔ (f = f₁ ∨ f = f₂)) := by
      change L_ab.length = 2 at hLen2_ab
      rcases hL_eq : L_ab with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, rest⟩⟩⟩
      · rw [hL_eq] at hLen2_ab; simp at hLen2_ab
      · rw [hL_eq] at hLen2_ab; simp at hLen2_ab
      · rw [hL_eq] at hL_ab_nd
        have hne12 : f₁ ≠ f₂ := by simpa using hL_ab_nd
        refine ⟨f₁, f₂, rfl, hne12, fun f => ?_⟩
        have hmem_iff : f ∈ L_ab ↔ (f = f₁ ∨ f = f₂) := by rw [hL_eq]; simp
        rw [← hmem_iff]
        dsimp only [L_ab]
        rw [List.mem_filter, decide_eq_true_eq, hPair_sub_iff]
      · rw [hL_eq] at hLen2_ab; simp at hLen2_ab
    obtain ⟨f₁, f₂, _, hf12_ne, hf_iff_12⟩ := hex_f12
    have hf₁_info := hf_iff_12 f₁ |>.mpr (Or.inl rfl)
    have hf₂_info := hf_iff_12 f₂ |>.mpr (Or.inr rfl)

    have hex_third : ∀ f ∈ S.tris, u_a ∈ pbtcTriFinset f → u_b ∈ pbtcTriFinset f →
        ∃ c : Fin S.n, c ≠ u_a ∧ c ≠ u_b ∧ pbtcTriFinset f = {u_a, u_b, c} := by
      intro f hf ha_f hb_f
      have hsub : ({u_a, u_b} : Finset (Fin S.n)) ⊆ pbtcTriFinset f :=
        (hPair_sub_iff _).mpr ⟨ha_f, hb_f⟩
      have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
      rw [hSurf.2.2.1 f hf, hcard_uab] at hsdiff
      have h1 : (pbtcTriFinset f \ {u_a, u_b}).card = 1 := by omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1
      have hc_mem : c ∈ pbtcTriFinset f \ {u_a, u_b} := by rw [hc_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc_mem
      refine ⟨c, fun h => hc_mem.2 (Or.inl h), fun h => hc_mem.2 (Or.inr h), ?_⟩
      ext x
      constructor
      · intro hx
        by_cases hxu : x ∈ ({u_a, u_b} : Finset (Fin S.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxu ⊢
          rcases hxu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hxs : x ∈ pbtcTriFinset f \ {u_a, u_b} := Finset.mem_sdiff.mpr ⟨hx, hxu⟩
          rw [hc_eq, Finset.mem_singleton] at hxs
          simp [hxs]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha_f
        · exact hb_f
        · exact hc_mem.1

    obtain ⟨c₁, hc₁_a, hc₁_b, hf₁_set⟩ := hex_third f₁ hf₁_info.1 hf₁_info.2.1 hf₁_info.2.2
    obtain ⟨c₂, hc₂_a, hc₂_b, hf₂_set⟩ := hex_third f₂ hf₂_info.1 hf₂_info.2.1 hf₂_info.2.2
    have hc12_ne : c₁ ≠ c₂ := by
      intro heq
      apply hf12_ne
      apply hNodup_map_inj hSurf.2.1 f₁ hf₁_info.1 f₂ hf₂_info.1
      rw [hf₁_set, hf₂_set, heq]

    
    obtain ⟨hNe_S_imp, hCard3', hNoAB_S', hNodup_S', hCov_S_imp⟩ :=
      hBisect_basic S.tris pbtcTriFinset mapTri3 pbtcTriFinset u_a u_b
        huab hMapTri_finset hSurf.2.1 hSurf.2.2.1
    have hTris_ne' : S'.tris ≠ [] := hNe_S_imp hSurf.1
    have hVertCov_S' : ∀ v' : Fin S'.n, ∃ f' ∈ S'.tris, v' ∈ pbtcTriFinset f' :=
      hCov_S_imp hSurf.2.2.2.1 ⟨f₁, hf₁_info.1, hf₁_info.2.1, hf₁_info.2.2⟩

    
    let E_old : Finset (Finset (Fin (S.n + 1))) :=
      (S.edgeSet.erase {u_a, u_b}).image (fun e => e.image Fin.castSucc)
    let E_new : Finset (Finset (Fin (S.n + 1))) :=
      ({u_a, u_b, c₁, c₂} : Finset (Fin S.n)).image
        (fun w => ({w.castSucc, m_S} : Finset (Fin (S.n + 1))))

    have hCast_ne_mS : ∀ w : Fin S.n, w.castSucc ≠ m_S := fun w => Fin.castSucc_ne_last w

    have hNewPair_inj : Function.Injective
        (fun w : Fin S.n => ({w.castSucc, m_S} : Finset (Fin (S.n + 1)))) := by
      intro w₁ w₂ hEq
      dsimp only at hEq
      have hm1 : w₁.castSucc ∈ ({w₂.castSucc, m_S} : Finset (Fin (S.n + 1))) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
      rcases hm1 with hcast | hlast
      · exact Fin.castSucc_injective S.n hcast
      · exact absurd hlast (hCast_ne_mS w₁)

    have hDisj_edges : Disjoint E_old E_new := by
      refine Finset.disjoint_left.mpr (fun e' he1 he2 => ?_)
      rcases Finset.mem_image.mp he1 with ⟨e, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨w, _, hEq⟩
      have hm_in : m_S ∈ e.image Fin.castSucc := by rw [← hEq]; simp
      exact hLast_not_mem_cast e hm_in

    have hE_old_card : E_old.card + 1 = S.edgeSet.card := by
      dsimp only [E_old]
      rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective S.n))]
      exact Finset.card_erase_add_one h_ab_edge

    have hE_new_card : E_new.card = 4 := by
      dsimp only [E_new]
      rw [Finset.card_image_of_injective _ hNewPair_inj]
      have h1 : u_a ∉ ({u_b, c₁, c₂} : Finset (Fin S.n)) := by
        simp [huab, hc₁_a.symm, hc₂_a.symm]
      have h2 : u_b ∉ ({c₁, c₂} : Finset (Fin S.n)) := by
        simp [hc₁_b.symm, hc₂_b.symm]
      have h3 : c₁ ∉ ({c₂} : Finset (Fin S.n)) := by simp [hc12_ne]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]

    have hUnion_card2 : ∀ e' ∈ E_old ∪ E_new, e'.card = 2 := by
      intro e' he'
      rcases Finset.mem_union.mp he' with he1 | he2
      · rcases Finset.mem_image.mp he1 with ⟨e, he_er, rfl⟩
        have he_in : e ∈ S.edgeSet := Finset.mem_of_mem_erase he_er
        rw [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard_univ] at he_in
        exact (Finset.card_image_of_injective _ (Fin.castSucc_injective S.n)).trans he_in.1
      · rcases Finset.mem_image.mp he2 with ⟨w, _, rfl⟩
        rw [Finset.card_insert_of_notMem (by simp [hCast_ne_mS w]), Finset.card_singleton]

    have hEdge_dichot : ∀ e' : Finset (Fin (S.n + 1)), e'.card = 2 →
        (S'.tris.filter (fun f' => decide (e' ⊆ pbtcTriFinset f'))).length =
          if e' ∈ E_old ∪ E_new then 2 else 0 := by
      intro e' he'2
      by_cases hab_e' : u_a.castSucc ∈ e' ∧ u_b.castSucc ∈ e'
      · have hZero : (S'.tris.filter (fun f' => decide (e' ⊆ pbtcTriFinset f'))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro f' hf'
          simp only [decide_eq_true_eq]
          exact fun hsub => hNoAB_S' f' hf' ⟨hsub hab_e'.1, hsub hab_e'.2⟩
        have he'_eq : e' = {u_a.castSucc, u_b.castSucc} := by
          have hsub : ({u_a.castSucc, u_b.castSucc} : Finset (Fin (S.n + 1))) ⊆ e' :=
            Finset.insert_subset_iff.mpr ⟨hab_e'.1, Finset.singleton_subset_iff.mpr hab_e'.2⟩
          have hc2 : ({u_a.castSucc, u_b.castSucc} : Finset (Fin (S.n + 1))).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [(Fin.castSucc_inj).not.mpr huab]),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hnot_old : e' ∉ E_old := by
          rintro he1
          rcases Finset.mem_image.mp he1 with ⟨e, he_er, hEq⟩
          have himg : ({u_a, u_b} : Finset (Fin S.n)).image Fin.castSucc = e' := by
            rw [he'_eq]; ext x; simp
          have he_eq : e = {u_a, u_b} :=
            Finset.image_injective (Fin.castSucc_injective S.n) (hEq.trans himg.symm)
          exact (Finset.mem_erase.mp he_er).1 he_eq
        have hnot_new : e' ∉ E_new := by
          rintro he2
          rcases Finset.mem_image.mp he2 with ⟨w, _, hEq⟩
          have hm_in : m_S ∈ e' := by rw [← hEq]; simp
          rw [he'_eq] at hm_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
          rcases hm_in with h1 | h2
          · exact hCast_ne_mS u_a h1.symm
          · exact hCast_ne_mS u_b h2.symm
        have hnot_u : e' ∉ E_old ∪ E_new := by simp [hnot_old, hnot_new]
        rw [hZero, if_neg hnot_u]
      · obtain ⟨hT1, hT2a, hT2b, hT3⟩ :=
          hBisect_codim1 S.tris pbtcTriFinset mapTri3 pbtcTriFinset u_a u_b
            huab hMapTri_finset hSurf.2.2.1 e' (by omega)
        by_cases hm : m_S ∈ e'
        · by_cases haS : u_a.castSucc ∈ e'
          · have hbS : u_b.castSucc ∉ e' := fun hbS => hab_e' ⟨haS, hbS⟩
            obtain ⟨_, hcard, haσ, hbσ, hlen⟩ := hT2a hm haS hbS
            change (S'.tris.filter _).length = _ at hlen
            generalize hσ_def : insert u_b (Finset.univ.filter (fun u : Fin S.n => u.castSucc ∈ e')) = σ
              at hcard haσ hbσ hlen
            have hσ_eq : σ = {u_a, u_b} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_uab, hcard, he'2])).symm
              exact Finset.insert_subset_iff.mpr ⟨haσ, Finset.singleton_subset_iff.mpr hbσ⟩
            rw [hσ_eq] at hlen
            have he'_eq : e' = {u_a.castSucc, m_S} := by
              refine (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset_iff.mpr ⟨haS, Finset.singleton_subset_iff.mpr hm⟩) ?_).symm
              rw [he'2, Finset.card_insert_of_notMem (by simp [hCast_ne_mS u_a]),
                Finset.card_singleton]
            have hin_new : e' ∈ E_new := by
              rw [he'_eq]; exact Finset.mem_image_of_mem _ (by simp)
            have hin_u : e' ∈ E_old ∪ E_new := Finset.mem_union_right _ hin_new
            rw [hlen, hLen2_ab, if_pos hin_u]
          · by_cases hbS : u_b.castSucc ∈ e'
            · obtain ⟨_, hcard, haσ, hbσ, hlen⟩ := hT2b hm hbS haS
              change (S'.tris.filter _).length = _ at hlen
              generalize hσ_def : insert u_a (Finset.univ.filter (fun u : Fin S.n => u.castSucc ∈ e')) = σ
                at hcard haσ hbσ hlen
              have hσ_eq : σ = {u_a, u_b} := by
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hcard_uab, hcard, he'2])).symm
                exact Finset.insert_subset_iff.mpr ⟨haσ, Finset.singleton_subset_iff.mpr hbσ⟩
              rw [hσ_eq] at hlen
              have he'_eq : e' = {u_b.castSucc, m_S} := by
                refine (Finset.eq_of_subset_of_card_le
                  (Finset.insert_subset_iff.mpr ⟨hbS, Finset.singleton_subset_iff.mpr hm⟩) ?_).symm
                rw [he'2, Finset.card_insert_of_notMem (by simp [hCast_ne_mS u_b]),
                  Finset.card_singleton]
              have hin_new : e' ∈ E_new := by
                rw [he'_eq]; exact Finset.mem_image_of_mem _ (by simp)
              have hin_u : e' ∈ E_old ∪ E_new := Finset.mem_union_right _ hin_new
              rw [hlen, hLen2_ab, if_pos hin_u]
            · 
              obtain ⟨hImg_m, haR, hbR, _, hlen⟩ := hT3 hm haS hbS
              change (S'.tris.filter _).length = _ at hlen
              generalize hR_def : Finset.univ.filter (fun u : Fin S.n => u.castSucc ∈ e') = R
                at hImg_m haR hbR hlen
              have hR_card1 : R.card = 1 := by
                have hc := congrArg Finset.card hImg_m
                rw [he'2, Finset.card_insert_of_notMem (hLast_not_mem_cast R),
                  Finset.card_image_of_injective _ (Fin.castSucc_injective S.n)] at hc
                omega
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hR_card1
              subst hw_eq
              have hw_ne_a : w ≠ u_a := fun h => haR (by simp [h])
              have hw_ne_b : w ≠ u_b := fun h => hbR (by simp [h])
              have he'_eq : e' = {w.castSucc, m_S} := by
                rw [hImg_m]; ext x; simp [m_S]; exact Or.comm
              have hnot_old : e' ∉ E_old := by
                rintro he1
                rcases Finset.mem_image.mp he1 with ⟨e, _, hEq⟩
                exact hLast_not_mem_cast e (hEq ▸ hm)
              obtain ⟨h1_iff, h0_imp⟩ :=
                hFilter_card_eq_le_one S.tris pbtcTriFinset ({u_a, u_b, w} : Finset (Fin S.n)) hSurf.2.1
              by_cases hwc : w = c₁ ∨ w = c₂
              · have hex_f : ∃ f ∈ S.tris, pbtcTriFinset f = {u_a, u_b, w} := by
                  rcases hwc with rfl | rfl
                  · exact ⟨f₁, hf₁_info.1, hf₁_set⟩
                  · exact ⟨f₂, hf₂_info.1, hf₂_set⟩
                have hin_new : e' ∈ E_new := by
                  rw [he'_eq]
                  refine Finset.mem_image_of_mem _ ?_
                  rcases hwc with rfl | rfl <;> simp
                rw [hlen, h1_iff.mpr hex_f, if_pos (Finset.mem_union_right _ hin_new)]
              · have hno_f : ¬ ∃ f ∈ S.tris, pbtcTriFinset f = {u_a, u_b, w} := by
                  rintro ⟨f, hf, hFeq⟩
                  have ha_f : u_a ∈ pbtcTriFinset f := by rw [hFeq]; simp
                  have hb_f : u_b ∈ pbtcTriFinset f := by rw [hFeq]; simp
                  rcases (hf_iff_12 f).mp ⟨hf, ha_f, hb_f⟩ with rfl | rfl
                  · have hw_in : w ∈ ({u_a, u_b, c₁} : Finset (Fin S.n)) := by
                      rw [← hf₁_set, hFeq]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
                    rcases hw_in with rfl | rfl | rfl
                    · exact hw_ne_a rfl
                    · exact hw_ne_b rfl
                    · exact hwc (Or.inl rfl)
                  · have hw_in : w ∈ ({u_a, u_b, c₂} : Finset (Fin S.n)) := by
                      rw [← hf₂_set, hFeq]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
                    rcases hw_in with rfl | rfl | rfl
                    · exact hw_ne_a rfl
                    · exact hw_ne_b rfl
                    · exact hwc (Or.inr rfl)
                have hnot_new : e' ∉ E_new := by
                  rintro he2
                  rcases Finset.mem_image.mp he2 with ⟨z, hz, hEq⟩
                  have hzw : z = w := hNewPair_inj
                    (show (fun w => ({w.castSucc, m_S} : Finset (Fin (S.n + 1)))) z =
                        (fun w => ({w.castSucc, m_S} : Finset (Fin (S.n + 1)))) w from
                      hEq.trans he'_eq)
                  subst hzw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl
                  · exact hw_ne_a rfl
                  · exact hw_ne_b rfl
                  · exact hwc (Or.inl rfl)
                  · exact hwc (Or.inr rfl)
                have hnot_u : e' ∉ E_old ∪ E_new := by simp [hnot_old, hnot_new]
                rw [hlen, h0_imp hno_f, mul_zero, if_neg hnot_u]
        · 
          obtain ⟨hImg, hcard, hnabσ, hlen⟩ := hT1 hm hab_e'
          change (S'.tris.filter _).length = _ at hlen
          generalize hσ_def : Finset.univ.filter (fun u : Fin S.n => u.castSucc ∈ e') = σ
            at hImg hcard hnabσ hlen
          have hσ2 : σ.card = 2 := hcard.trans he'2
          have hσ_ne_ab : σ ≠ {u_a, u_b} := by
            intro hEq; apply hnabσ; rw [hEq]; simp
          have hnot_new : e' ∉ E_new := by
            rintro he2
            rcases Finset.mem_image.mp he2 with ⟨w, _, hEq⟩
            exact hm (by rw [← hEq]; simp)
          by_cases hσ_edge : σ ∈ S.edgeSet
          · have hin_old : e' ∈ E_old := by
              rw [hImg]
              exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hσ_ne_ab, hσ_edge⟩)
            rw [hlen, hSurf.2.2.2.2.1 σ hσ_edge, if_pos (Finset.mem_union_left _ hin_old)]
          · have hlen0 : (S.tris.filter (fun f => decide (σ ⊆ pbtcTriFinset f))).length = 0 := by
              by_contra hne0
              apply hσ_edge
              rw [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard_univ]
              exact ⟨hσ2, Nat.pos_of_ne_zero hne0⟩
            have hnot_old : e' ∉ E_old := by
              rintro he1
              rcases Finset.mem_image.mp he1 with ⟨e, he_er, hEq⟩
              have he_σ : e = σ :=
                Finset.image_injective (Fin.castSucc_injective S.n) (hEq.trans hImg)
              exact hσ_edge (he_σ ▸ Finset.mem_of_mem_erase he_er)
            have hnot_u : e' ∉ E_old ∪ E_new := by simp [hnot_old, hnot_new]
            rw [hlen, hlen0, if_neg hnot_u]

    have hEdgeSet_eq : S'.edgeSet = E_old ∪ E_new := by
      ext e'
      rw [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard_univ]
      constructor
      · rintro ⟨he'2, hpos⟩
        change 0 < (S'.tris.filter _).length at hpos
        rw [hEdge_dichot e' he'2] at hpos
        by_contra hnot
        rw [if_neg hnot] at hpos
        omega
      · intro hmem
        have he'2 : e'.card = 2 := hUnion_card2 e' hmem
        refine ⟨he'2, ?_⟩
        change 0 < (S'.tris.filter _).length
        rw [hEdge_dichot e' he'2, if_pos hmem]
        omega

    have hEdge5' : ∀ e' ∈ S'.edgeSet,
        (S'.tris.filter (fun f' => decide (e' ⊆ pbtcTriFinset f'))).length = 2 := by
      intro e' he'
      have hmem : e' ∈ E_old ∪ E_new := hEdgeSet_eq ▸ he'
      rw [hEdge_dichot e' (hUnion_card2 e' hmem), if_pos hmem]

    have hEuler_eq : pecsSurfEuler S' = pecsSurfEuler S := by
      have hcard_S' : S'.edgeSet.card = E_old.card + E_new.card := by
        rw [hEdgeSet_eq, Finset.card_union_of_disjoint hDisj_edges]
      dsimp only [pecsSurfEuler, S', bisectSurf2]
      change ((S.n + 1 : ℕ) : ℤ) - (S'.edgeSet.card : ℤ) + (S'.tris.length : ℤ) =
        (S.n : ℤ) - (S.edgeSet.card : ℤ) + (S.tris.length : ℤ)
      rw [hcard_S', hTris_len, hE_new_card]
      omega

    
    have hLift_tri : ∀ f' ∈ S'.tris, ∃ f ∈ S.tris,
        (u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f ∧
          (f' = mapTri3 (fc1iRepVert u_b) f ∨ f' = mapTri3 (fc1iRepVert u_a) f)) ∨
        (¬ (u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f) ∧ f' = mapTri3 Fin.castSucc f) := by
      intro f' hf'
      rcases List.mem_flatMap.mp hf' with ⟨f, hf, hmem⟩
      dsimp only [emitGen] at hmem
      split_ifs at hmem with hab_in
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact ⟨f, hf, Or.inl ⟨hab_in.1, hab_in.2, hmem⟩⟩
      · simp only [List.mem_singleton] at hmem
        exact ⟨f, hf, Or.inr ⟨hab_in, hmem⟩⟩

    have hNoClash2D : ∀ f₁' ∈ S'.tris, ∀ f₂' ∈ S'.tris, f₁' ≠ f₂' →
        ∀ p' q' : Fin S'.n,
          ¬ (pbtcTriHasDirEdge f₁' p' q' = true ∧ pbtcTriHasDirEdge f₂' p' q' = true) := by
      intro f₁' hf₁' f₂' hf₂' hne' p' q' ⟨hd1, hd2⟩
      obtain ⟨he'2, he'sub1⟩ := hDir_card2_sub f₁' p' q' (hCard3' f₁' hf₁') hd1
      obtain ⟨_, he'sub2⟩ := hDir_card2_sub f₂' p' q' (hCard3' f₂' hf₂') hd2
      let e' : Finset (Fin S'.n) := {p', q'}
      change e'.card = 2 at he'2
      have hpq_ne : p' ≠ q' := by
        intro heq; subst heq; simp [e'] at he'2
      by_cases hType3 : m_S ∈ e' ∧ u_a.castSucc ∉ e' ∧ u_b.castSucc ∉ e'
      · have hm_or : p' = m_S ∨ q' = m_S := by
          have hm_in : m_S ∈ ({p', q'} : Finset (Fin S'.n)) := hType3.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
          exact Or.imp Eq.symm Eq.symm hm_in
        have hex_cast : ∀ w' : Fin (S.n + 1), w' ≠ m_S → ∃ w : Fin S.n, w.castSucc = w' := by
          intro w' hw'
          refine Fin.lastCases (fun h => absurd rfl h) (fun w _ => ⟨w, rfl⟩) w' hw'
        
        have hex_c : ∃ c : Fin S.n, c ≠ u_a ∧ c ≠ u_b ∧
            ((p' = m_S ∧ q' = c.castSucc) ∨ (p' = c.castSucc ∧ q' = m_S)) ∧
            e' = {m_S, c.castSucc} := by
          rcases hm_or with rfl | rfl
          · obtain ⟨c, rfl⟩ := hex_cast q' hpq_ne.symm
            refine ⟨c, ?_, ?_, Or.inl ⟨rfl, rfl⟩, rfl⟩
            · intro heq; exact hType3.2.1 (by rw [← heq]; simp [e'])
            · intro heq; exact hType3.2.2 (by rw [← heq]; simp [e'])
          · obtain ⟨c, rfl⟩ := hex_cast p' hpq_ne
            refine ⟨c, ?_, ?_, Or.inr ⟨rfl, rfl⟩, by ext x; simp [e']; exact Or.comm⟩
            · intro heq; exact hType3.2.1 (by rw [← heq]; simp [e'])
            · intro heq; exact hType3.2.2 (by rw [← heq]; simp [e'])
        obtain ⟨c, hc_a, hc_b, hpq_cases, he'_mc⟩ := hex_c
        have hParentEq : ∀ f' ∈ S'.tris, e' ⊆ pbtcTriFinset f' →
            ∃ f ∈ S.tris, pbtcTriFinset f = {u_a, u_b, c} ∧
              (f' = mapTri3 (fc1iRepVert u_b) f ∨ f' = mapTri3 (fc1iRepVert u_a) f) := by
          intro f' hf' he'sub
          obtain ⟨f, hf, hbr⟩ := hLift_tri f' hf'
          rcases hbr with ⟨ha_f, hb_f, htwo⟩ | ⟨_, rfl⟩
          · have hc_f : c ∈ pbtcTriFinset f := by
              have hcm : c.castSucc ∈ pbtcTriFinset f' := he'sub (by rw [he'_mc]; simp)
              rcases htwo with rfl | rfl <;>
                { rw [hMapTri_finset, hCast_mem_rep] at hcm; exact hcm.1 }
            have hsub3 : ({u_a, u_b, c} : Finset (Fin S.n)) ⊆ pbtcTriFinset f := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hc3 : ({u_a, u_b, c} : Finset (Fin S.n)).card = 3 := by
              have h1 : u_a ∉ ({u_b, c} : Finset (Fin S.n)) := by simp [huab, hc_a.symm]
              have h2 : u_b ∉ ({c} : Finset (Fin S.n)) := by simp [hc_b.symm]
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                Finset.card_singleton]
            exact ⟨f, hf,
              (Finset.eq_of_subset_of_card_le hsub3 (by rw [hSurf.2.2.1 f hf, hc3])).symm, htwo⟩
          · rw [hMapTri_finset] at he'sub
            exact absurd (he'sub hType3.1) (hLast_not_mem_cast _)
        obtain ⟨g₁, hg₁, hF1, htwo1⟩ := hParentEq f₁' hf₁' he'sub1
        obtain ⟨g₂, hg₂, hF2, htwo2⟩ := hParentEq f₂' hf₂' he'sub2
        have hg_eq : g₁ = g₂ := hNodup_map_inj hSurf.2.1 g₁ hg₁ g₂ hg₂ (hF1.trans hF2.symm)
        subst hg_eq
        let idx3 : Fin 3 → Fin S.n := ![g₁.1, g₁.2.1, g₁.2.2]
        obtain ⟨h01, h02, h12⟩ := hCard3_distinct g₁ (hSurf.2.2.1 g₁ hg₁)
        have hIdx3_inj : Function.Injective idx3 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [idx3] at hij <;>
            (first
              | rfl
              | exact absurd hij h01 | exact absurd hij h02
              | exact absurd hij.symm h01 | exact absurd hij h12
              | exact absurd hij.symm h02 | exact absurd hij.symm h12)
        have hMem_idx3 : ∀ v ∈ pbtcTriFinset g₁, ∃ i : Fin 3, idx3 i = v := by
          intro v hv
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨ia, rfl⟩ := hMem_idx3 u_a (by rw [hF1]; simp)
        obtain ⟨ib, rfl⟩ := hMem_idx3 u_b (by rw [hF1]; simp)
        obtain ⟨ic, rfl⟩ := hMem_idx3 c (by rw [hF1]; simp)
        have hg1_map : g₁ = mapTri3 idx3 (0, 1, 2) := rfl
        have hOpp := hFin3Opp ia ib ic
          (fun h => huab (congrArg idx3 h))
          (fun h => hc_a (congrArg idx3 h))
          (fun h => hc_b (congrArg idx3 h))
        have hb_m : m_S = fc1iRepVert (idx3 ib) (idx3 ib) := by simp [fc1iRepVert, m_S]
        have ha_m : m_S = fc1iRepVert (idx3 ia) (idx3 ia) := by simp [fc1iRepVert, m_S]
        have hc_rb : (idx3 ic).castSucc = fc1iRepVert (idx3 ib) (idx3 ic) := by
          simp [fc1iRepVert, hc_b]
        have hc_ra : (idx3 ic).castSucc = fc1iRepVert (idx3 ia) (idx3 ic) := by
          simp [fc1iRepVert, hc_a]
        rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hBoth : pbtcTriHasDirEdge g₁ (idx3 ib) (idx3 ic) = true ∧
              pbtcTriHasDirEdge g₁ (idx3 ia) (idx3 ic) = true := by
            rcases htwo1 with rfl | rfl <;> rcases htwo2 with rfl | rfl
            · exact absurd rfl hne'
            · rw [hb_m, hc_rb, hMapTri_dir (hRep_inj _)] at hd1
              rw [ha_m, hc_ra, hMapTri_dir (hRep_inj _)] at hd2
              exact ⟨hd1, hd2⟩
            · rw [ha_m, hc_ra, hMapTri_dir (hRep_inj _)] at hd1
              rw [hb_m, hc_rb, hMapTri_dir (hRep_inj _)] at hd2
              exact ⟨hd2, hd1⟩
            · exact absurd rfl hne'
          rw [hg1_map, hMapTri_dir hIdx3_inj, hMapTri_dir hIdx3_inj] at hBoth
          exact hOpp.1 hBoth
        · have hBoth : pbtcTriHasDirEdge g₁ (idx3 ic) (idx3 ib) = true ∧
              pbtcTriHasDirEdge g₁ (idx3 ic) (idx3 ia) = true := by
            rcases htwo1 with rfl | rfl <;> rcases htwo2 with rfl | rfl
            · exact absurd rfl hne'
            · rw [hb_m, hc_rb, hMapTri_dir (hRep_inj _)] at hd1
              rw [ha_m, hc_ra, hMapTri_dir (hRep_inj _)] at hd2
              exact ⟨hd1, hd2⟩
            · rw [ha_m, hc_ra, hMapTri_dir (hRep_inj _)] at hd1
              rw [hb_m, hc_rb, hMapTri_dir (hRep_inj _)] at hd2
              exact ⟨hd2, hd1⟩
            · exact absurd rfl hne'
          rw [hg1_map, hMapTri_dir hIdx3_inj, hMapTri_dir hIdx3_inj] at hBoth
          exact hOpp.2 hBoth
      · 
        obtain ⟨g₁, hg₁, hbr1⟩ := hLift_tri f₁' hf₁'
        obtain ⟨g₂, hg₂, hbr2⟩ := hLift_tri f₂' hf₂'
        have hg_ne : g₁ ≠ g₂ := by
          intro heq; subst heq
          rcases hbr1 with ⟨ha1, hb1, htwo1⟩ | ⟨hnab1, rfl⟩ <;>
            rcases hbr2 with ⟨ha2, hb2, htwo2⟩ | ⟨hnab2, rfl⟩
          · have hSub_inter : e' ⊆ (pbtcTriFinset g₁).image (fc1iRepVert u_b) ∩
                (pbtcTriFinset g₁).image (fc1iRepVert u_a) := by
              rcases htwo1 with rfl | rfl <;> rcases htwo2 with rfl | rfl
              · exact absurd rfl hne'
              · rw [hMapTri_finset] at he'sub1 he'sub2; exact Finset.subset_inter he'sub1 he'sub2
              · rw [hMapTri_finset] at he'sub1 he'sub2; exact Finset.subset_inter he'sub2 he'sub1
              · exact absurd rfl hne'
            have ha_not : u_a.castSucc ∉ e' := fun ha =>
              ((hCast_mem_rep u_a u_a _).mp (Finset.mem_inter.mp (hSub_inter ha)).2).2 rfl
            have hb_not : u_b.castSucc ∉ e' := fun hb =>
              ((hCast_mem_rep u_b u_b _).mp (Finset.mem_inter.mp (hSub_inter hb)).1).2 rfl
            have hm_not : m_S ∉ e' := fun hm => hType3 ⟨hm, ha_not, hb_not⟩
            have he'_sub_img : e' ⊆ ((pbtcTriFinset g₁ \ {u_a, u_b}).image Fin.castSucc) := by
              intro w' hw'
              refine Fin.lastCases (fun h => absurd h hm_not) (fun u hu => ?_) w' hw'
              have hi := Finset.mem_inter.mp (hSub_inter hu)
              obtain ⟨hu_in, hub⟩ := (hCast_mem_rep u_b u _).mp hi.1
              obtain ⟨_, hua⟩ := (hCast_mem_rep u_a u _).mp hi.2
              exact Finset.mem_image_of_mem _ (by simp [hu_in, hua, hub])
            have hle1 : e'.card ≤ ((pbtcTriFinset g₁ \ {u_a, u_b}).image Fin.castSucc).card :=
              Finset.card_le_card he'_sub_img
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective S.n)] at hle1
            have hab_sub : ({u_a, u_b} : Finset (Fin S.n)) ⊆ pbtcTriFinset g₁ :=
              Finset.insert_subset_iff.mpr ⟨ha1, Finset.singleton_subset_iff.mpr hb1⟩
            have hsdiff := Finset.card_sdiff_add_card_eq_card hab_sub
            rw [hSurf.2.2.1 g₁ hg₁, hcard_uab] at hsdiff
            omega
          · exact hnab2 ⟨ha1, hb1⟩
          · exact hnab1 ⟨ha2, hb2⟩
          · exact hne' rfl
        have hnab' : ¬ (u_a.castSucc ∈ e' ∧ u_b.castSucc ∈ e') :=
          fun h => hNoAB_S' f₁' hf₁' ⟨he'sub1 h.1, he'sub1 h.2⟩
        let unrep (target : Fin S.n) (w' : Fin (S.n + 1)) : Fin S.n :=
          Fin.lastCases target id w'
        have hunrep_eq : ∀ (target : Fin S.n) (w' : Fin (S.n + 1)),
            w' ≠ target.castSucc → fc1iRepVert target (unrep target w') = w' := by
          intro target w' hw'
          refine Fin.lastCases ?_ (fun u hu => ?_) w' hw'
          · simp [unrep, fc1iRepVert]
          · have hut : u ≠ target := fun h => hu (h ▸ rfl)
            simp [unrep, fc1iRepVert, hut]
        by_cases hm : m_S ∈ e'
        · have hab_or : u_a.castSucc ∈ e' ∨ u_b.castSucc ∈ e' := by
            by_contra hno
            exact hType3 ⟨hm, fun ha => hno (Or.inl ha), fun hb => hno (Or.inr hb)⟩
          rcases hab_or with haS | hbS
          · have hbS : u_b.castSucc ∉ e' := fun hbS => hnab' ⟨haS, hbS⟩
            have hForce_b : ∀ {f' g},
                e' ⊆ pbtcTriFinset f' →
                ((u_a ∈ pbtcTriFinset g ∧ u_b ∈ pbtcTriFinset g ∧
                  (f' = mapTri3 (fc1iRepVert u_b) g ∨ f' = mapTri3 (fc1iRepVert u_a) g)) ∨
                 (¬ (u_a ∈ pbtcTriFinset g ∧ u_b ∈ pbtcTriFinset g) ∧ f' = mapTri3 Fin.castSucc g)) →
                f' = mapTri3 (fc1iRepVert u_b) g := by
              intro f' g hsub hbr
              rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
              · rfl
              · rw [hMapTri_finset] at hsub
                exact absurd (((hCast_mem_rep u_a u_a _).mp (hsub haS)).2 rfl) False.elim
              · rw [hMapTri_finset] at hsub
                exact absurd (hsub hm) (hLast_not_mem_cast _)
            have heq1 := hForce_b he'sub1 hbr1
            have heq2 := hForce_b he'sub2 hbr2
            have hp_eq := hunrep_eq u_b p' (fun h => hbS (h ▸ by simp [e']))
            have hq_eq := hunrep_eq u_b q' (fun h => hbS (h ▸ by simp [e']))
            rw [heq1, ← hp_eq, ← hq_eq, hMapTri_dir (hRep_inj u_b)] at hd1
            rw [heq2, ← hp_eq, ← hq_eq, hMapTri_dir (hRep_inj u_b)] at hd2
            exact hSurf.2.2.2.2.2.1 g₁ hg₁ g₂ hg₂ hg_ne _ _ ⟨hd1, hd2⟩
          · have haS : u_a.castSucc ∉ e' := fun haS => hnab' ⟨haS, hbS⟩
            have hForce_a : ∀ {f' g},
                e' ⊆ pbtcTriFinset f' →
                ((u_a ∈ pbtcTriFinset g ∧ u_b ∈ pbtcTriFinset g ∧
                  (f' = mapTri3 (fc1iRepVert u_b) g ∨ f' = mapTri3 (fc1iRepVert u_a) g)) ∨
                 (¬ (u_a ∈ pbtcTriFinset g ∧ u_b ∈ pbtcTriFinset g) ∧ f' = mapTri3 Fin.castSucc g)) →
                f' = mapTri3 (fc1iRepVert u_a) g := by
              intro f' g hsub hbr
              rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
              · rw [hMapTri_finset] at hsub
                exact absurd (((hCast_mem_rep u_b u_b _).mp (hsub hbS)).2 rfl) False.elim
              · rfl
              · rw [hMapTri_finset] at hsub
                exact absurd (hsub hm) (hLast_not_mem_cast _)
            have heq1 := hForce_a he'sub1 hbr1
            have heq2 := hForce_a he'sub2 hbr2
            have hp_eq := hunrep_eq u_a p' (fun h => haS (h ▸ by simp [e']))
            have hq_eq := hunrep_eq u_a q' (fun h => haS (h ▸ by simp [e']))
            rw [heq1, ← hp_eq, ← hq_eq, hMapTri_dir (hRep_inj u_a)] at hd1
            rw [heq2, ← hp_eq, ← hq_eq, hMapTri_dir (hRep_inj u_a)] at hd2
            exact hSurf.2.2.2.2.2.1 g₁ hg₁ g₂ hg₂ hg_ne _ _ ⟨hd1, hd2⟩
        · have hex_c : ∀ w' ∈ e', ∃ w : Fin S.n, w.castSucc = w' := by
            intro w' hw'
            refine Fin.lastCases (fun h => absurd h hm) (fun w _ => ⟨w, rfl⟩) w' hw'
          obtain ⟨p, rfl⟩ := hex_c p' (by simp [e'])
          obtain ⟨q, rfl⟩ := hex_c q' (by simp [e'])
          have hPull_cast : ∀ {f' g},
              e' ⊆ pbtcTriFinset f' →
              ((u_a ∈ pbtcTriFinset g ∧ u_b ∈ pbtcTriFinset g ∧
                (f' = mapTri3 (fc1iRepVert u_b) g ∨ f' = mapTri3 (fc1iRepVert u_a) g)) ∨
               (¬ (u_a ∈ pbtcTriFinset g ∧ u_b ∈ pbtcTriFinset g) ∧ f' = mapTri3 Fin.castSucc g)) →
              pbtcTriHasDirEdge f' p.castSucc q.castSucc = pbtcTriHasDirEdge g p q := by
            intro f' g hsub hbr
            rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
            · rw [hMapTri_finset] at hsub
              have hp_ne : p ≠ u_b := ((hCast_mem_rep u_b p _).mp (hsub (by simp [e']))).2
              have hq_ne : q ≠ u_b := ((hCast_mem_rep u_b q _).mp (hsub (by simp [e']))).2
              have hp_r : p.castSucc = fc1iRepVert u_b p := by simp [fc1iRepVert, hp_ne]
              have hq_r : q.castSucc = fc1iRepVert u_b q := by simp [fc1iRepVert, hq_ne]
              rw [hp_r, hq_r, hMapTri_dir (hRep_inj u_b)]
            · rw [hMapTri_finset] at hsub
              have hp_ne : p ≠ u_a := ((hCast_mem_rep u_a p _).mp (hsub (by simp [e']))).2
              have hq_ne : q ≠ u_a := ((hCast_mem_rep u_a q _).mp (hsub (by simp [e']))).2
              have hp_r : p.castSucc = fc1iRepVert u_a p := by simp [fc1iRepVert, hp_ne]
              have hq_r : q.castSucc = fc1iRepVert u_a q := by simp [fc1iRepVert, hq_ne]
              rw [hp_r, hq_r, hMapTri_dir (hRep_inj u_a)]
            · exact hMapTri_dir (Fin.castSucc_injective S.n) g p q
          rw [hPull_cast he'sub1 hbr1] at hd1
          rw [hPull_cast he'sub2 hbr2] at hd2
          exact hSurf.2.2.2.2.2.1 g₁ hg₁ g₂ hg₂ hg_ne p q ⟨hd1, hd2⟩

    
    have hPsi_left_S : ∀ w ∈ S'.carrier, psiMid u_a u_b (π_S_step w) = w := by
      rintro w ⟨f', hf', hw⟩
      have hno := hNoAB_S' f' hf'
      have hzero : w u_a.castSucc = 0 ∨ w u_b.castSucc = 0 := by
        by_cases ha_in : u_a.castSucc ∈ pbtcTriFinset f'
        · exact Or.inr (hw.2.2 u_b.castSucc (fun hb_in => hno ⟨ha_in, hb_in⟩))
        · exact Or.inl (hw.2.2 u_a.castSucc ha_in)
      exact hPsi_left_inv huab w hw.1 hzero

    have hInjOn_S : Set.InjOn π_S_step S'.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [← hPsi_left_S w₁ hw₁, ← hPsi_left_S w₂ hw₂, hEq]

    have hRefines_2D : ∀ f' ∈ S'.tris, ∃ f ∈ S.tris,
        π_S_step '' zhSimplexCarrier S'.n (pbtcTriFinset f') ⊆
          zhSimplexCarrier S.n (pbtcTriFinset f) := by
      intro f' hf'
      obtain ⟨f, hf, hbr⟩ := hLift_tri f' hf'
      obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij huab (pbtcTriFinset f)
      refine ⟨f, hf, ?_⟩
      rcases hbr with ⟨ha_f, hb_f, rfl | rfl⟩ | ⟨hnab_f, rfl⟩
      · rw [hMapTri_finset]; exact (hYes ⟨ha_f, hb_f⟩).2.2.1
      · rw [hMapTri_finset]; exact (hYes ⟨ha_f, hb_f⟩).2.2.2.1
      · rw [hMapTri_finset, (hNot hnab_f).1]

    have hCarrier_S_bij : π_S_step '' S'.carrier = S.carrier ∧
        psiMid u_a u_b '' S.carrier = S'.carrier := by
      refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨w, ⟨f', hf', hw⟩, rfl⟩
        obtain ⟨f, hf, hsub⟩ := hRefines_2D f' hf'
        exact ⟨f, hf, hsub ⟨w, hw, rfl⟩⟩
      · rintro z ⟨f, hf, hz⟩
        obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij huab (pbtcTriFinset f)
        by_cases hab_f : u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f
        · have hu := (hYes hab_f).2.2.2.2.1
          have hz_u : z ∈ _ := hu.symm ▸ hz
          rcases hz_u with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · refine ⟨w, ⟨mapTri3 (fc1iRepVert u_b) f, ?_, ?_⟩, rfl⟩
            · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
            · rwa [hMapTri_finset]
          · refine ⟨w, ⟨mapTri3 (fc1iRepVert u_a) f, ?_, ?_⟩, rfl⟩
            · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
            · rwa [hMapTri_finset]
        · have h1 := (hNot hab_f).1
          have hz_1 : z ∈ _ := h1.symm ▸ hz
          rcases hz_1 with ⟨w, hw, rfl⟩
          refine ⟨w, ⟨mapTri3 Fin.castSucc f, ?_, ?_⟩, rfl⟩
          · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
          · rwa [hMapTri_finset]
      · rintro _ ⟨z, ⟨f, hf, hz⟩, rfl⟩
        obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij huab (pbtcTriFinset f)
        by_cases hab_f : u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f
        · rcases le_total (z u_b) (z u_a) with hle | hge
          · refine ⟨mapTri3 (fc1iRepVert u_b) f, ?_, ?_⟩
            · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
            · rw [hMapTri_finset]; exact (hYes hab_f).1 z hz hle
          · refine ⟨mapTri3 (fc1iRepVert u_a) f, ?_, ?_⟩
            · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
            · rw [hMapTri_finset]; exact (hYes hab_f).2.1 z hz hge
        · refine ⟨mapTri3 Fin.castSucc f, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
          · rw [hMapTri_finset, ← (hNot hab_f).2]
            exact ⟨z, hz, rfl⟩
      · intro w hw
        have hz : π_S_step w ∈ S.carrier := by
          rcases hw with ⟨f', hf', hws⟩
          obtain ⟨f, hf, hsub⟩ := hRefines_2D f' hf'
          exact ⟨f, hf, hsub ⟨w, hws, rfl⟩⟩
        exact ⟨π_S_step w, hz, hPsi_left_S w hw⟩

    have hConn' : IsPreconnected S'.carrier := by
      rw [← hCarrier_S_bij.2]
      exact hConn.image _ (hPsi_cont u_a u_b).continuousOn

    
    have hImage_sdiff_singleton : ∀ {n₁ n₂ : ℕ} {g : Fin n₁ → Fin n₂}
        (hg : Function.Injective g) (s : Finset (Fin n₁)) (x : Fin n₁),
        s.image g \ {g x} = (s \ {x}).image g := by
      intro n₁ n₂ g hg s x
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hne⟩
        exact ⟨u, ⟨hu, fun h => hne (h ▸ rfl)⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hux⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, fun h => hux (hg h)⟩

    have hLinks7' : ∀ v' : Fin S'.n,
        IsPreconnected {w : Fin S'.n → ℝ |
          ∃ f' ∈ S'.tris, v' ∈ pbtcTriFinset f' ∧
            w ∈ zhSimplexCarrier S'.n (pbtcTriFinset f' \ {v'})} := by
      intro v'
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · 
        let seg (x y : Fin S'.n) : Set (Fin S'.n → ℝ) := zhSimplexCarrier S'.n {x, y}
        have hSeg_b : ∀ (f : Fin S.n × Fin S.n × Fin S.n) (c : Fin S.n),
            c ≠ u_b → pbtcTriFinset f = {u_a, u_b, c} →
            pbtcTriFinset (mapTri3 (fc1iRepVert u_b) f) \ {m_S} = {u_a.castSucc, c.castSucc} := by
          intro f c hcb hFeq
          have hbm : m_S = fc1iRepVert u_b u_b := by simp [fc1iRepVert, m_S]
          rw [hMapTri_finset, hbm, hImage_sdiff_singleton (hRep_inj u_b), hFeq]
          have hdiff : ({u_a, u_b, c} : Finset (Fin S.n)) \ {u_b} = {u_a, c} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnb⟩
              · exact Or.inl rfl
              · exact absurd rfl hnb
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, huab⟩
              · exact ⟨Or.inr (Or.inr rfl), hcb⟩
          rw [hdiff]
          ext y
          simp [fc1iRepVert, huab, hcb]
        have hSeg_a : ∀ (f : Fin S.n × Fin S.n × Fin S.n) (c : Fin S.n),
            c ≠ u_a → pbtcTriFinset f = {u_a, u_b, c} →
            pbtcTriFinset (mapTri3 (fc1iRepVert u_a) f) \ {m_S} = {u_b.castSucc, c.castSucc} := by
          intro f c hca hFeq
          have ham : m_S = fc1iRepVert u_a u_a := by simp [fc1iRepVert, m_S]
          rw [hMapTri_finset, ham, hImage_sdiff_singleton (hRep_inj u_a), hFeq]
          have hdiff : ({u_a, u_b, c} : Finset (Fin S.n)) \ {u_a} = {u_b, c} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hna⟩
              · exact absurd rfl hna
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), huab.symm⟩
              · exact ⟨Or.inr (Or.inr rfl), hca⟩
          rw [hdiff]
          ext y
          simp [fc1iRepVert, huab.symm, hca]
        have hLink_m_eq :
            {w : Fin S'.n → ℝ |
              ∃ f' ∈ S'.tris, m_S ∈ pbtcTriFinset f' ∧
                w ∈ zhSimplexCarrier S'.n (pbtcTriFinset f' \ {m_S})} =
            ((seg u_a.castSucc c₁.castSucc ∪ seg u_b.castSucc c₁.castSucc) ∪
              seg u_b.castSucc c₂.castSucc) ∪ seg u_a.castSucc c₂.castSucc := by
          apply Set.Subset.antisymm
          · rintro w ⟨f', hf', hm_f', hw⟩
            obtain ⟨f, hf, hbr⟩ := hLift_tri f' hf'
            rcases hbr with ⟨ha_f, hb_f, htwo⟩ | ⟨_, rfl⟩
            · rcases (hf_iff_12 f).mp ⟨hf, ha_f, hb_f⟩ with hf1 | hf2
              · subst hf1
                rcases htwo with rfl | rfl
                · rw [hSeg_b f c₁ hc₁_b hf₁_set] at hw
                  exact Or.inl (Or.inl (Or.inl hw))
                · rw [hSeg_a f c₁ hc₁_a hf₁_set] at hw
                  exact Or.inl (Or.inl (Or.inr hw))
              · subst hf2
                rcases htwo with rfl | rfl
                · rw [hSeg_b f c₂ hc₂_b hf₂_set] at hw
                  exact Or.inr hw
                · rw [hSeg_a f c₂ hc₂_a hf₂_set] at hw
                  exact Or.inl (Or.inr hw)
            · rw [hMapTri_finset] at hm_f'
              exact absurd hm_f' (hLast_not_mem_cast _)
          · rintro w (((hw | hw) | hw) | hw)
            · refine ⟨mapTri3 (fc1iRepVert u_b) f₁, ?_, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨f₁, hf₁_info.1, by simp [emitGen, hf₁_info.2.1, hf₁_info.2.2]⟩
              · rw [hMapTri_finset]; exact (hLast_mem_rep u_b _).mpr hf₁_info.2.2
              · rwa [hSeg_b f₁ c₁ hc₁_b hf₁_set]
            · refine ⟨mapTri3 (fc1iRepVert u_a) f₁, ?_, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨f₁, hf₁_info.1, by simp [emitGen, hf₁_info.2.1, hf₁_info.2.2]⟩
              · rw [hMapTri_finset]; exact (hLast_mem_rep u_a _).mpr hf₁_info.2.1
              · rwa [hSeg_a f₁ c₁ hc₁_a hf₁_set]
            · refine ⟨mapTri3 (fc1iRepVert u_a) f₂, ?_, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨f₂, hf₂_info.1, by simp [emitGen, hf₂_info.2.1, hf₂_info.2.2]⟩
              · rw [hMapTri_finset]; exact (hLast_mem_rep u_a _).mpr hf₂_info.2.1
              · rwa [hSeg_a f₂ c₂ hc₂_a hf₂_set]
            · refine ⟨mapTri3 (fc1iRepVert u_b) f₂, ?_, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨f₂, hf₂_info.1, by simp [emitGen, hf₂_info.2.1, hf₂_info.2.2]⟩
              · rw [hMapTri_finset]; exact (hLast_mem_rep u_b _).mpr hf₂_info.2.2
              · rwa [hSeg_b f₂ c₂ hc₂_b hf₂_set]
        change IsPreconnected {w : Fin S'.n → ℝ |
          ∃ f' ∈ S'.tris, m_S ∈ pbtcTriFinset f' ∧
            w ∈ zhSimplexCarrier S'.n (pbtcTriFinset f' \ {m_S})}
        rw [hLink_m_eq]
        have hP1 : IsPreconnected (seg u_a.castSucc c₁.castSucc) := (hSimp_convex _ _).isPreconnected
        have hP2 : IsPreconnected (seg u_b.castSucc c₁.castSucc) := (hSimp_convex _ _).isPreconnected
        have hP3 : IsPreconnected (seg u_b.castSucc c₂.castSucc) := (hSimp_convex _ _).isPreconnected
        have hP4 : IsPreconnected (seg u_a.castSucc c₂.castSucc) := (hSimp_convex _ _).isPreconnected
        have hP12 : IsPreconnected (seg u_a.castSucc c₁.castSucc ∪ seg u_b.castSucc c₁.castSucc) :=
          hP1.union (Pi.single c₁.castSucc 1)
            (hSimp_single (by simp)) (hSimp_single (by simp)) hP2
        have hP123 : IsPreconnected
            ((seg u_a.castSucc c₁.castSucc ∪ seg u_b.castSucc c₁.castSucc) ∪
              seg u_b.castSucc c₂.castSucc) :=
          hP12.union (Pi.single u_b.castSucc 1)
            (Or.inr (hSimp_single (by simp))) (hSimp_single (by simp)) hP3
        exact hP123.union (Pi.single c₂.castSucc 1)
          (Or.inr (hSimp_single (by simp))) (hSimp_single (by simp)) hP4
      · 
        have hEndpoint_link : ∀ (u_keep u_rep : Fin S.n),
            ((u_keep = u_a ∧ u_rep = u_b) ∨ (u_keep = u_b ∧ u_rep = u_a)) →
            {w : Fin S'.n → ℝ |
              ∃ f' ∈ S'.tris, u_keep.castSucc ∈ pbtcTriFinset f' ∧
                w ∈ zhSimplexCarrier S'.n (pbtcTriFinset f' \ {u_keep.castSucc})} =
            pbtcPushLinear (fc1iRepVert u_rep) ''
              {z : Fin S.n → ℝ |
                ∃ f ∈ S.tris, u_keep ∈ pbtcTriFinset f ∧
                  z ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {u_keep})} := by
          intro u_keep u_rep hpair
          have hkr_ne : u_keep ≠ u_rep := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huab
            · exact huab.symm
          have hkeep_eq : u_keep.castSucc = fc1iRepVert u_rep u_keep := by
            simp [fc1iRepVert, hkr_ne]
          apply Set.Subset.antisymm
          · rintro w ⟨f', hf', hk_in, hw⟩
            obtain ⟨f, hf, hbr⟩ := hLift_tri f' hf'
            have hSub_case : u_keep ∈ pbtcTriFinset f ∧
                pbtcTriFinset f' \ {u_keep.castSucc} =
                  (pbtcTriFinset f \ {u_keep}).image (fc1iRepVert u_rep) := by
              rcases hbr with ⟨ha_f, hb_f, htwo⟩ | ⟨hnab_f, rfl⟩
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases htwo with rfl | rfl
                  · refine ⟨ha_f, ?_⟩
                    rw [hMapTri_finset, hkeep_eq, hImage_sdiff_singleton (hRep_inj u_rep)]
                  · rw [hMapTri_finset] at hk_in
                    exact absurd (((hCast_mem_rep u_keep u_keep _).mp hk_in).2 rfl) False.elim
                · rcases htwo with rfl | rfl
                  · rw [hMapTri_finset] at hk_in
                    exact absurd (((hCast_mem_rep u_keep u_keep _).mp hk_in).2 rfl) False.elim
                  · refine ⟨hb_f, ?_⟩
                    rw [hMapTri_finset, hkeep_eq, hImage_sdiff_singleton (hRep_inj u_rep)]
              · rw [hMapTri_finset] at hk_in
                have hk_f : u_keep ∈ pbtcTriFinset f := (hCast_mem_cast u_keep _).mp hk_in
                have hr_not : u_rep ∉ pbtcTriFinset f \ {u_keep} := by
                  intro hmem
                  have hr_f : u_rep ∈ pbtcTriFinset f := (Finset.mem_sdiff.mp hmem).1
                  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hnab_f ⟨hk_f, hr_f⟩
                  · exact hnab_f ⟨hr_f, hk_f⟩
                refine ⟨hk_f, ?_⟩
                rw [hMapTri_finset, hImage_sdiff_singleton (Fin.castSucc_injective S.n),
                  ← hRep_eq_cast_of_not_mem hr_not]
            rw [hSub_case.2, ← hPush_simplex (hRep_inj u_rep)] at hw
            rcases hw with ⟨z, hz, rfl⟩
            exact ⟨z, ⟨f, hf, hSub_case.1, hz⟩, rfl⟩
          · rintro _ ⟨z, ⟨f, hf, hk_f, hz⟩, rfl⟩
            have hw_img : pbtcPushLinear (fc1iRepVert u_rep) z ∈
                zhSimplexCarrier S'.n ((pbtcTriFinset f \ {u_keep}).image (fc1iRepVert u_rep)) := by
              rw [← hPush_simplex (hRep_inj u_rep)]
              exact ⟨z, hz, rfl⟩
            by_cases hab_f : u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f
            · refine ⟨mapTri3 (fc1iRepVert u_rep) f, ?_, ?_, ?_⟩
              · refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [emitGen, hab_f]
              · rw [hMapTri_finset]; exact (hCast_mem_rep u_rep u_keep _).mpr ⟨hk_f, hkr_ne⟩
              · rwa [hMapTri_finset, hkeep_eq, hImage_sdiff_singleton (hRep_inj u_rep)]
            · have hr_not : u_rep ∉ pbtcTriFinset f \ {u_keep} := by
                intro hmem
                have hr_f : u_rep ∈ pbtcTriFinset f := (Finset.mem_sdiff.mp hmem).1
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hab_f ⟨hk_f, hr_f⟩
                · exact hab_f ⟨hr_f, hk_f⟩
              refine ⟨mapTri3 Fin.castSucc f, ?_, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
              · rw [hMapTri_finset]; exact (hCast_mem_cast u_keep _).mpr hk_f
              · rwa [hMapTri_finset, hImage_sdiff_singleton (Fin.castSucc_injective S.n),
                  ← hRep_eq_cast_of_not_mem hr_not]
        by_cases hva : v = u_a
        · subst hva
          rw [hEndpoint_link v u_b (Or.inl ⟨rfl, rfl⟩)]
          exact (hSurf.2.2.2.2.2.2 v).image _
            (pbtcPushLinear (fc1iRepVert u_b)).continuous_of_finiteDimensional.continuousOn
        · by_cases hvb : v = u_b
          · subst hvb
            rw [hEndpoint_link v u_a (Or.inr ⟨rfl, rfl⟩)]
            exact (hSurf.2.2.2.2.2.2 v).image _
              (pbtcPushLinear (fc1iRepVert u_a)).continuous_of_finiteDimensional.continuousOn
          · 
            have hv_rb : v.castSucc = fc1iRepVert u_b v := by simp [fc1iRepVert, hvb]
            have hv_ra : v.castSucc = fc1iRepVert u_a v := by simp [fc1iRepVert, hva]
            have hGen_link :
                {w : Fin S'.n → ℝ |
                  ∃ f' ∈ S'.tris, v.castSucc ∈ pbtcTriFinset f' ∧
                    w ∈ zhSimplexCarrier S'.n (pbtcTriFinset f' \ {v.castSucc})} =
                psiMid u_a u_b ''
                  {z : Fin S.n → ℝ |
                    ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧
                      z ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})} := by
              apply Set.Subset.antisymm
              · rintro w ⟨f', hf', hv_in, hw⟩
                obtain ⟨f, hf, hbr⟩ := hLift_tri f' hf'
                let s₀ := pbtcTriFinset f \ {v}
                obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij huab s₀
                have hab_iff : (u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f) ↔
                    (u_a ∈ s₀ ∧ u_b ∈ s₀) := by
                  simp [s₀, Finset.mem_sdiff, Ne.symm hva, Ne.symm hvb]
                rcases hbr with ⟨ha_f, hb_f, rfl | rfl⟩ | ⟨hnab_f, rfl⟩
                · rw [hMapTri_finset] at hv_in
                  have hv_f : v ∈ pbtcTriFinset f := ((hCast_mem_rep u_b v _).mp hv_in).1
                  rw [hMapTri_finset, hv_rb, hImage_sdiff_singleton (hRep_inj u_b)] at hw
                  have hu := (hYes (hab_iff.mp ⟨ha_f, hb_f⟩)).2.2.2.2.2
                  have hw_img : w ∈ psiMid u_a u_b '' zhSimplexCarrier S.n s₀ := by
                    rw [hu]; exact Or.inl hw
                  rcases hw_img with ⟨z, hz, rfl⟩
                  exact ⟨z, ⟨f, hf, hv_f, hz⟩, rfl⟩
                · rw [hMapTri_finset] at hv_in
                  have hv_f : v ∈ pbtcTriFinset f := ((hCast_mem_rep u_a v _).mp hv_in).1
                  rw [hMapTri_finset, hv_ra, hImage_sdiff_singleton (hRep_inj u_a)] at hw
                  have hu := (hYes (hab_iff.mp ⟨ha_f, hb_f⟩)).2.2.2.2.2
                  have hw_img : w ∈ psiMid u_a u_b '' zhSimplexCarrier S.n s₀ := by
                    rw [hu]; exact Or.inr hw
                  rcases hw_img with ⟨z, hz, rfl⟩
                  exact ⟨z, ⟨f, hf, hv_f, hz⟩, rfl⟩
                · rw [hMapTri_finset] at hv_in
                  have hv_f : v ∈ pbtcTriFinset f := (hCast_mem_cast v _).mp hv_in
                  rw [hMapTri_finset, hImage_sdiff_singleton (Fin.castSucc_injective S.n),
                    ← (hNot (fun h => hnab_f (hab_iff.mpr h))).2] at hw
                  rcases hw with ⟨z, hz, rfl⟩
                  exact ⟨z, ⟨f, hf, hv_f, hz⟩, rfl⟩
              · rintro _ ⟨z, ⟨f, hf, hv_f, hz⟩, rfl⟩
                let s₀ := pbtcTriFinset f \ {v}
                obtain ⟨hNot, hYes⟩ := hSimp_bisect_bij huab s₀
                have hab_iff : (u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f) ↔
                    (u_a ∈ s₀ ∧ u_b ∈ s₀) := by
                  simp [s₀, Finset.mem_sdiff, Ne.symm hva, Ne.symm hvb]
                by_cases hab_f : u_a ∈ pbtcTriFinset f ∧ u_b ∈ pbtcTriFinset f
                · rcases le_total (z u_b) (z u_a) with hle | hge
                  · refine ⟨mapTri3 (fc1iRepVert u_b) f, ?_, ?_, ?_⟩
                    · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
                    · rw [hMapTri_finset]; exact (hCast_mem_rep u_b v _).mpr ⟨hv_f, hvb⟩
                    · rw [hMapTri_finset, hv_rb, hImage_sdiff_singleton (hRep_inj u_b)]
                      exact (hYes (hab_iff.mp hab_f)).1 z hz hle
                  · refine ⟨mapTri3 (fc1iRepVert u_a) f, ?_, ?_, ?_⟩
                    · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
                    · rw [hMapTri_finset]; exact (hCast_mem_rep u_a v _).mpr ⟨hv_f, hva⟩
                    · rw [hMapTri_finset, hv_ra, hImage_sdiff_singleton (hRep_inj u_a)]
                      exact (hYes (hab_iff.mp hab_f)).2.1 z hz hge
                · refine ⟨mapTri3 Fin.castSucc f, ?_, ?_, ?_⟩
                  · exact List.mem_flatMap.mpr ⟨f, hf, by simp [emitGen, hab_f]⟩
                  · rw [hMapTri_finset]; exact (hCast_mem_cast v _).mpr hv_f
                  · rw [hMapTri_finset, hImage_sdiff_singleton (Fin.castSucc_injective S.n),
                      ← (hNot (fun h => hab_f (hab_iff.mpr h))).2]
                    exact ⟨z, hz, rfl⟩
            rw [hGen_link]
            exact (hSurf.2.2.2.2.2.2 v).image _ (hPsi_cont u_a u_b).continuousOn

    have hSurf' : IsPBTCClosedOrientSurf2 S' :=
      ⟨hTris_ne', hNodup_S', hCard3', hVertCov_S', hEdge5', hNoClash2D, hLinks7'⟩
    exact ⟨hSurf', hConn', hEuler_eq, hInjOn_S, hCarrier_S_bij.1, hRefines_2D⟩

  
  
  
  have hRefinesPos_refl : ∀ {a₀ : ℕ} (t : Fin a₀ × Fin a₀ × Fin a₀ × Fin a₀),
      (zhTetFinset t).card = 4 →
      pecsTetRefinesPos (LinearMap.id : (Fin a₀ → ℝ) →ₗ[ℝ] (Fin a₀ → ℝ)) t t := by
    intro a₀ t h4
    refine ⟨by simp, ?_⟩
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t h4
    let p_t : (Fin a₀ → ℝ) → R3 := fun u => BraidClosure.mkR3 (u t.2.1) (u t.2.2.1) (u t.2.2.2)
    have hp0 : p_t (Pi.single t.1 1) = BraidClosure.mkR3 0 0 0 := by
      ext i; fin_cases i <;> simp [p_t, BraidClosure.mkR3,
        Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h03.symm]
    have hp1 : p_t (Pi.single t.2.1 1) = BraidClosure.mkR3 1 0 0 := by
      ext i; fin_cases i <;> simp [p_t, BraidClosure.mkR3,
        Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h13.symm]
    have hp2 : p_t (Pi.single t.2.2.1 1) = BraidClosure.mkR3 0 1 0 := by
      ext i; fin_cases i <;> simp [p_t, BraidClosure.mkR3,
        Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h23.symm]
    have hp3 : p_t (Pi.single t.2.2.2 1) = BraidClosure.mkR3 0 0 1 := by
      ext i; fin_cases i <;> simp [p_t, BraidClosure.mkR3,
        Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h23]
    change 0 < det3Vec (p_t (Pi.single t.2.1 1) - p_t (Pi.single t.1 1))
      (p_t (Pi.single t.2.2.1 1) - p_t (Pi.single t.1 1))
      (p_t (Pi.single t.2.2.2 1) - p_t (Pi.single t.1 1))
    rw [hp0, hp1, hp2, hp3]
    simp [det3Vec, BraidClosure.mkR3]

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
        dsimp only [d₁, d₂, d₃, p_t']
        simp [det3Vec, BraidClosure.mkR3]
        ring
      rw [hPoly]
      exact mul_pos hDet_U hDet_d

  
  let ValidBundle (M : ZHCombMan3)
      (π : (Fin M.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (S_c : Fin m → PBTCCombSurf2)
      (ι_c : (j : Fin m) → Fin (S_c j).n → Fin M.n)
      (π_S : (j : Fin m) → (Fin (S_c j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)) : Prop :=
    IsPECSStarAffineMan3 M ∧
    Set.InjOn π M.carrier ∧
    π '' M.carrier = N.carrier ∧
    π '' M.bdryCarrier = N.bdryCarrier ∧
    (∀ t' ∈ M.tets, ∃ t ∈ N.tets, pecsTetRefinesPos π t' t) ∧
    (∀ j : Fin m,
      IsPBTCClosedOrientSurf2 (S_c j) ∧
      IsPreconnected (S_c j).carrier ∧
      pecsSurfEuler (S_c j) = pecsSurfEuler (S_fam j) ∧
      Function.Injective (ι_c j) ∧
      (∀ f' ∈ (S_c j).tris,
        ∃ t' ∈ M.tets, (pbtcTriFinset f').image (ι_c j) ⊆ zhTetFinset t') ∧
      Set.InjOn (π_S j) (S_c j).carrier ∧
      π_S j '' (S_c j).carrier = (S_fam j).carrier ∧
      (∀ f' ∈ (S_c j).tris, ∃ f ∈ (S_fam j).tris,
        π_S j '' zhSimplexCarrier (S_c j).n (pbtcTriFinset f') ⊆
          zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) ∧
      (∀ u' : Fin (S_c j).n → ℝ,
        π (pbtcPushLinear (ι_c j) u') = pbtcPushLinear (ι_fam j) (π_S j u')))

  have hValid_init : ValidBundle N LinearMap.id S_fam ι_fam (fun _ => LinearMap.id) := by
    refine ⟨hAff_N, Set.injOn_id _, by simp, by simp, ?_, ?_⟩
    · intro t ht
      exact ⟨t, ht, hRefinesPos_refl t (hAff_N.1.2.2.1 t ht)⟩
    · intro j
      obtain ⟨h1, h2, h3, h4⟩ := hSurf_fam j
      refine ⟨h1, h2, rfl, h3, h4, Set.injOn_id _, by simp, ?_, fun _ => rfl⟩
      intro f hf
      exact ⟨f, hf, by simp⟩

  
  have hValid_sync_step : ∀ (M : ZHCombMan3)
      (π : (Fin M.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (S_c : Fin m → PBTCCombSurf2)
      (ι_c : (j : Fin m) → Fin (S_c j).n → Fin M.n)
      (π_S : (j : Fin m) → (Fin (S_c j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ))
      (a b : Fin M.n),
      ValidBundle M π S_c ι_c π_S →
      a ≠ b →
      (∃ t₀ ∈ M.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) →
      let M' := fc1iMidBisect M a b
      let π_mid := fc1iMidIncl (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) a b
      ∃ (S_c' : Fin m → PBTCCombSurf2)
        (ι_c' : (j : Fin m) → Fin (S_c' j).n → Fin M'.n)
        (π_S' : (j : Fin m) → (Fin (S_c' j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
        ValidBundle M' (π.comp π_mid) S_c' ι_c' π_S' := by
    intro M π S_c ι_c π_S a b hVB hab hab_tet
    rcases hVB with ⟨hAff_M, hInj_M, hCar_M, hBdry_M, hRef_M, hSurf_M⟩
    let M' : ZHCombMan3 := ⟨M.n + 1, M.tets.flatMap (emitGen zhTetFinset fc1iMapTet4 a b)⟩
    let π_mid := fc1iMidIncl (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) a b
    change ∃ (S_c' : Fin m → PBTCCombSurf2)
      (ι_c' : (j : Fin m) → Fin (S_c' j).n → Fin M'.n)
      (π_S' : (j : Fin m) → (Fin (S_c' j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
      ValidBundle M' (π.comp π_mid) S_c' ι_c' π_S'
    have hStep3D_M := hStep3D M a b hAff_M hab hab_tet
    change IsPECSStarAffineMan3 M' ∧
      Set.InjOn π_mid M'.carrier ∧
      π_mid '' M'.carrier = M.carrier ∧
      π_mid '' M'.bdryCarrier = M.bdryCarrier ∧
      (∀ t' ∈ M'.tets, ∃ t ∈ M.tets, pecsTetRefinesPos π_mid t' t) at hStep3D_M
    obtain ⟨hAff_M', hInj_mid, hCar_mid, hBdry_mid, hRef_mid⟩ := hStep3D_M

    
    have hEmbed_non_ab : ∀ (I_f : Finset (Fin M.n)) (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        t ∈ M.tets → I_f ⊆ zhTetFinset t → ¬ (a ∈ I_f ∧ b ∈ I_f) →
        ∃ t' ∈ M'.tets, I_f.image Fin.castSucc ⊆ zhTetFinset t' := by
      intro I_f t ht hI_sub hnab_I
      by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
      · by_cases hb_I : b ∈ I_f
        · have ha_not : a ∉ I_f := fun ha_I => hnab_I ⟨ha_I, hb_I⟩
          refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
          · rw [hMapTet_finset, ← hRep_eq_cast_of_not_mem ha_not]
            exact Finset.image_subset_image hI_sub
        · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
          · rw [hMapTet_finset, ← hRep_eq_cast_of_not_mem hb_I]
            exact Finset.image_subset_image hI_sub
      · refine ⟨fc1iMapTet4 Fin.castSucc t, ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, hab_t]⟩
        · rw [hMapTet_finset]
          exact Finset.image_subset_image hI_sub

    
    have hPerSurf : ∀ j : Fin m,
        ∃ (S_j' : PBTCCombSurf2)
          (ι_j' : Fin S_j'.n → Fin M'.n)
          (π_Sj' : (Fin S_j'.n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
          IsPBTCClosedOrientSurf2 S_j' ∧
          IsPreconnected S_j'.carrier ∧
          pecsSurfEuler S_j' = pecsSurfEuler (S_fam j) ∧
          Function.Injective ι_j' ∧
          (∀ f' ∈ S_j'.tris, ∃ t' ∈ M'.tets, (pbtcTriFinset f').image ι_j' ⊆ zhTetFinset t') ∧
          Set.InjOn π_Sj' S_j'.carrier ∧
          π_Sj' '' S_j'.carrier = (S_fam j).carrier ∧
          (∀ f' ∈ S_j'.tris, ∃ f ∈ (S_fam j).tris,
            π_Sj' '' zhSimplexCarrier S_j'.n (pbtcTriFinset f') ⊆
              zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) ∧
          (∀ u' : Fin S_j'.n → ℝ,
            (π.comp π_mid) (pbtcPushLinear ι_j' u') = pbtcPushLinear (ι_fam j) (π_Sj' u')) := by
      intro j
      obtain ⟨hSj_surf, hSj_conn, hSj_eul, hSj_inj, hSj_sub, hSj_injS, hSj_carS, hSj_refS, hSj_comm⟩ :=
        hSurf_M j
      by_cases hPj : ∃ u_a u_b : Fin (S_c j).n,
          ({u_a, u_b} : Finset (Fin (S_c j).n)) ∈ (S_c j).edgeSet ∧
          ι_c j u_a = a ∧ ι_c j u_b = b
      · 
        rcases hPj with ⟨u_a, u_b, h_edge, hιa, hιb⟩
        let S_j' : PBTCCombSurf2 := bisectSurf2 (S_c j) u_a u_b
        let π_step := fc1iMidIncl (LinearMap.id : (Fin (S_c j).n → ℝ) →ₗ[ℝ] (Fin (S_c j).n → ℝ)) u_a u_b
        obtain ⟨hSj'_surf, hSj'_conn, hSj'_eul, hInj_step, hCar_step, hRef_step⟩ :=
          hStep2D (S_c j) u_a u_b hSj_surf hSj_conn h_edge
        let ι_j' : Fin ((S_c j).n + 1) → Fin (M.n + 1) :=
          Fin.lastCases (Fin.last M.n) (fun u => (ι_c j u).castSucc)
        have hι'_last : ι_j' (Fin.last (S_c j).n) = Fin.last M.n := by
          simp [ι_j']
        have hι'_cast : ∀ u : Fin (S_c j).n, ι_j' u.castSucc = (ι_c j u).castSucc := by
          intro u; simp [ι_j']
        have hι'_inj : Function.Injective ι_j' := by
          intro x₁ x₂ hEq
          refine Fin.lastCases ?_ (fun u₁ => ?_) x₁ hEq
          · refine Fin.lastCases (fun _ => rfl) (fun u₂ h => ?_) x₂
            rw [hι'_last, hι'_cast] at h
            exact absurd h.symm (Fin.castSucc_ne_last _)
          · refine Fin.lastCases (fun h => ?_) (fun u₂ h => ?_) x₂
            · rw [hι'_cast, hι'_last] at h
              exact absurd h (Fin.castSucc_ne_last _)
            · rw [hι'_cast, hι'_cast] at h
              exact congrArg Fin.castSucc (hSj_inj (Fin.castSucc_injective M.n h))
        have hEquiv_b : ∀ u : Fin (S_c j).n,
            ι_j' (fc1iRepVert u_b u) = fc1iRepVert b (ι_c j u) := by
          intro u
          dsimp only [fc1iRepVert]
          by_cases hub : u = u_b
          · subst hub; simp [hιb, hι'_last]
          · have hne_b : ι_c j u ≠ b := fun h => hub (hSj_inj (h.trans hιb.symm))
            simp [hub, hne_b, hι'_cast]
        have hEquiv_a : ∀ u : Fin (S_c j).n,
            ι_j' (fc1iRepVert u_a u) = fc1iRepVert a (ι_c j u) := by
          intro u
          dsimp only [fc1iRepVert]
          by_cases hua : u = u_a
          · subst hua; simp [hιa, hι'_last]
          · have hne_a : ι_c j u ≠ a := fun h => hua (hSj_inj (h.trans hιa.symm))
            simp [hua, hne_a, hι'_cast]
        refine ⟨S_j', ι_j', π_S j ∘ₗ π_step, hSj'_surf, hSj'_conn,
          hSj'_eul.trans hSj_eul, hι'_inj, ?_, ?_, ?_, ?_, ?_⟩
        · intro f' hf'
          rcases List.mem_flatMap.mp hf' with ⟨f, hf, hmem⟩
          obtain ⟨t, ht, hI_sub⟩ := hSj_sub f hf
          let I_f := (pbtcTriFinset f).image (ι_c j)
          dsimp only [emitGen] at hmem
          split_ifs at hmem with hab_f
          · have ha_t : a ∈ zhTetFinset t := hI_sub (hιa ▸ Finset.mem_image_of_mem _ hab_f.1)
            have hb_t : b ∈ zhTetFinset t := hI_sub (hιb ▸ Finset.mem_image_of_mem _ hab_f.2)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, ha_t, hb_t]⟩
              · change ((pbtcTriFinset (mapTri3 (fc1iRepVert u_b) f)).image ι_j') ⊆ _
                rw [hMapTri_finset, hMapTet_finset]
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨w', hw', rfl⟩
                rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
                rw [hEquiv_b u]
                exact Finset.mem_image_of_mem _ (hI_sub (Finset.mem_image_of_mem _ hu))
            · refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, ?_⟩
              · exact List.mem_flatMap.mpr ⟨t, ht, by simp [emitGen, ha_t, hb_t]⟩
              · change ((pbtcTriFinset (mapTri3 (fc1iRepVert u_a) f)).image ι_j') ⊆ _
                rw [hMapTri_finset, hMapTet_finset]
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨w', hw', rfl⟩
                rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
                rw [hEquiv_a u]
                exact Finset.mem_image_of_mem _ (hI_sub (Finset.mem_image_of_mem _ hu))
          · simp only [List.mem_singleton] at hmem
            subst hmem
            have hnab_I : ¬ (a ∈ I_f ∧ b ∈ I_f) := by
              rintro ⟨ha_I, hb_I⟩
              rcases Finset.mem_image.mp ha_I with ⟨xa, hxa, hxa_eq⟩
              rcases Finset.mem_image.mp hb_I with ⟨xb, hxb, hxb_eq⟩
              have hxa' : xa = u_a := hSj_inj (hxa_eq.trans hιa.symm)
              have hxb' : xb = u_b := hSj_inj (hxb_eq.trans hιb.symm)
              exact hab_f ⟨hxa' ▸ hxa, hxb' ▸ hxb⟩
            obtain ⟨t', ht', hsub'⟩ := hEmbed_non_ab I_f t ht hI_sub hnab_I
            refine ⟨t', ht', ?_⟩
            rw [hMapTri_finset]
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨w', hw', rfl⟩
            rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
            rw [hι'_cast u]
            exact hsub' (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu))
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hc1 : π_step w₁ ∈ (S_c j).carrier := hCar_step ▸ ⟨w₁, hw₁, rfl⟩
          have hc2 : π_step w₂ ∈ (S_c j).carrier := hCar_step ▸ ⟨w₂, hw₂, rfl⟩
          exact hInj_step hw₁ hw₂ (hSj_injS hc1 hc2 hEq)
        · rw [LinearMap.coe_comp, Set.image_comp, hCar_step, hSj_carS]
        · intro f' hf'
          obtain ⟨f_mid, hf_mid, hsub1⟩ := hRef_step f' hf'
          obtain ⟨f₀, hf₀, hsub2⟩ := hSj_refS f_mid hf_mid
          refine ⟨f₀, hf₀, ?_⟩
          rw [LinearMap.coe_comp, Set.image_comp]
          exact Set.Subset.trans (Set.image_mono hsub1) hsub2
        · intro u'
          have hBasis : ∀ w : Fin ((S_c j).n + 1),
              π_mid (pbtcPushLinear ι_j' (Pi.single w 1)) =
                pbtcPushLinear (ι_c j) (π_step (Pi.single w 1)) := by
            intro w
            refine Fin.lastCases ?_ (fun u => ?_) w
            · rw [hPush_single, hι'_last]
              have hl1 := hMidIncl_single_last (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) a b
              have hl2 := hMidIncl_single_last
                (LinearMap.id : (Fin (S_c j).n → ℝ) →ₗ[ℝ] (Fin (S_c j).n → ℝ)) u_a u_b
              dsimp only [π_mid, π_step]
              rw [hl1, hl2]
              change (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 =
                pbtcPushLinear (ι_c j)
                  ((1 / 2 : ℝ) • Pi.single u_a 1 + (1 / 2 : ℝ) • Pi.single u_b 1)
              rw [map_add, map_smul, map_smul, hPush_single, hPush_single, hιa, hιb]
            · rw [hPush_single, hι'_cast]
              have hc1 := hMidIncl_single_cast (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
                a b (ι_c j u)
              have hc2 := hMidIncl_single_cast
                (LinearMap.id : (Fin (S_c j).n → ℝ) →ₗ[ℝ] (Fin (S_c j).n → ℝ)) u_a u_b u
              dsimp only [π_mid, π_step]
              rw [hc1, hc2]
              exact (hPush_single (ι_c j) u).symm
          have hStepComm : π_mid (pbtcPushLinear ι_j' u') =
              pbtcPushLinear (ι_c j) (π_step u') := by
            conv_lhs => rw [hDecomp_vec u']
            conv_rhs => rw [hDecomp_vec u']
            simp only [map_sum, map_smul, hBasis]
          change π (π_mid (pbtcPushLinear ι_j' u')) =
            pbtcPushLinear (ι_fam j) (π_S j (π_step u'))
          rw [hStepComm, hSj_comm (π_step u')]
      · 
        let ι_j' : Fin (S_c j).n → Fin (M.n + 1) := fun u => (ι_c j u).castSucc
        have hι'_inj : Function.Injective ι_j' :=
          (Fin.castSucc_injective M.n).comp hSj_inj
        refine ⟨S_c j, ι_j', π_S j, hSj_surf, hSj_conn, hSj_eul, hι'_inj,
          ?_, hSj_injS, hSj_carS, hSj_refS, ?_⟩
        · intro f hf
          obtain ⟨t, ht, hI_sub⟩ := hSj_sub f hf
          let I_f := (pbtcTriFinset f).image (ι_c j)
          have hnab_I : ¬ (a ∈ I_f ∧ b ∈ I_f) := by
            rintro ⟨ha_I, hb_I⟩
            rcases Finset.mem_image.mp ha_I with ⟨u_a, hua_f, hιa⟩
            rcases Finset.mem_image.mp hb_I with ⟨u_b, hub_f, hιb⟩
            have huab : u_a ≠ u_b := fun heq => hab (hιa.symm.trans (heq ▸ hιb))
            have h_edge : ({u_a, u_b} : Finset (Fin (S_c j).n)) ∈ (S_c j).edgeSet := by
              rw [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard_univ]
              refine ⟨?_, List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true ?_⟩)⟩
              · rw [Finset.card_insert_of_notMem (by simp [huab]), Finset.card_singleton]
              · exact Finset.insert_subset_iff.mpr ⟨hua_f, Finset.singleton_subset_iff.mpr hub_f⟩
            exact hPj ⟨u_a, u_b, h_edge, hιa, hιb⟩
          obtain ⟨t', ht', hsub'⟩ := hEmbed_non_ab I_f t ht hI_sub hnab_I
          refine ⟨t', ht', ?_⟩
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact hsub' (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu))
        · intro u'
          have hStepComm : π_mid (pbtcPushLinear ι_j' u') = pbtcPushLinear (ι_c j) u' := by
            conv_lhs => rw [hDecomp_vec u']
            conv_rhs => rw [hDecomp_vec u']
            simp only [map_sum, map_smul]
            refine Finset.sum_congr rfl (fun u _ => congrArg (u' u • ·) ?_)
            rw [hPush_single, hPush_single]
            have hc1 := hMidIncl_single_cast (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ))
              a b (ι_c j u)
            dsimp only [π_mid, ι_j']
            rw [hc1]
            rfl
          change π (π_mid (pbtcPushLinear ι_j' u')) = pbtcPushLinear (ι_fam j) (π_S j u')
          rw [hStepComm, hSj_comm u']

    choose S_c' ι_c' π_S' hProps using hPerSurf
    refine ⟨S_c', ι_c', π_S', hAff_M', ?_, ?_, ?_, ?_, hProps⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hm1 : π_mid w₁ ∈ M.carrier := hCar_mid ▸ ⟨w₁, hw₁, rfl⟩
      have hm2 : π_mid w₂ ∈ M.carrier := hCar_mid ▸ ⟨w₂, hw₂, rfl⟩
      exact hInj_mid hw₁ hw₂ (hInj_M hm1 hm2 hEq)
    · rw [LinearMap.coe_comp, Set.image_comp, hCar_mid, hCar_M]
    · rw [LinearMap.coe_comp, Set.image_comp, hBdry_mid, hBdry_M]
    · intro t'' ht''
      obtain ⟨t', ht', hRef1⟩ := hRef_mid t'' ht''
      obtain ⟨t, ht, hRef2⟩ := hRef_M t' ht'
      exact ⟨t, ht, hRefinesPos_trans (hAff_M.1.2.2.1 t' ht') hRef1 hRef2⟩

  
  
  
  have hSqDist_self : ∀ (P : Fin N.n → ℝ), fc1iSqDist P P = 0 := by
    intro P; simp [fc1iSqDist]

  have hSqDist_comm : ∀ (P Q : Fin N.n → ℝ), fc1iSqDist P Q = fc1iSqDist Q P := by
    intro P Q
    dsimp only [fc1iSqDist]
    exact Finset.sum_congr rfl (fun i _ => by ring)

  have hApollonius : ∀ (P Q U : Fin N.n → ℝ),
      fc1iSqDist U ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) =
        (1 / 2 : ℝ) * fc1iSqDist U P + (1 / 2 : ℝ) * fc1iSqDist U Q -
          (1 / 4 : ℝ) * fc1iSqDist P Q := by
    intro P Q U
    dsimp only [fc1iSqDist]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)

  have hHalfSq : ∀ (P Q : Fin N.n → ℝ),
      fc1iSqDist P ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) = (1 / 4 : ℝ) * fc1iSqDist P Q ∧
      fc1iSqDist Q ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) = (1 / 4 : ℝ) * fc1iSqDist P Q := by
    intro P Q
    dsimp only [fc1iSqDist]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact ⟨Finset.sum_congr rfl (fun i _ => by ring),
      Finset.sum_congr rfl (fun i _ => by ring)⟩

  let highPairs (M : ZHCombMan3) (π : (Fin M.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ)) (B : ℝ) :
      Finset (Fin M.n × Fin M.n) :=
    Finset.univ.filter (fun p =>
      p.1 ≠ p.2 ∧
      (∃ t ∈ M.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t) ∧
      (5 / 6 : ℝ) * B < fc1iSqDist (π (Pi.single p.1 1)) (π (Pi.single p.2 1)))

  
  have hEpoch_aux : ∀ (c : ℕ) (B : ℝ) (M : ZHCombMan3)
      (π : (Fin M.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (S_c : Fin m → PBTCCombSurf2)
      (ι_c : (j : Fin m) → Fin (S_c j).n → Fin M.n)
      (π_S : (j : Fin m) → (Fin (S_c j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
      (highPairs M π B).card = c →
      0 < B →
      ValidBundle M π S_c ι_c π_S →
      (∀ t ∈ M.tets, ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t,
        fc1iSqDist (π (Pi.single x 1)) (π (Pi.single y 1)) ≤ B) →
      ∃ (M₁ : ZHCombMan3)
        (π₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
        (S_c₁ : Fin m → PBTCCombSurf2)
        (ι_c₁ : (j : Fin m) → Fin (S_c₁ j).n → Fin M₁.n)
        (π_S₁ : (j : Fin m) → (Fin (S_c₁ j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
        ValidBundle M₁ π₁ S_c₁ ι_c₁ π_S₁ ∧
        (∀ t₁ ∈ M₁.tets, ∀ x ∈ zhTetFinset t₁, ∀ y ∈ zhTetFinset t₁,
          fc1iSqDist (π₁ (Pi.single x 1)) (π₁ (Pi.single y 1)) ≤ (5 / 6 : ℝ) * B) := by
    intro c
    refine Nat.strongRecOn c (fun c ih B M π S_c ι_c π_S hcard hB_pos hVB hBound => ?_)
    rcases (highPairs M π B).eq_empty_or_nonempty with hEmpty | ⟨⟨a, b⟩, hab_mem⟩
    · refine ⟨M, π, S_c, ι_c, π_S, hVB, fun t ht x hx y hy => ?_⟩
      by_cases hxy : x = y
      · subst hxy; rw [hSqDist_self]; positivity
      · by_contra hgt
        have hmem : (x, y) ∈ highPairs M π B := by
          dsimp only [highPairs]
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hxy, ⟨t, ht, hx, hy⟩, not_le.mp hgt⟩
        rw [hEmpty] at hmem
        exact Finset.notMem_empty _ hmem
    · have hab_props : a ≠ b ∧ (∃ t₀ ∈ M.tets, a ∈ zhTetFinset t₀ ∧ b ∈ zhTetFinset t₀) ∧
          (5 / 6 : ℝ) * B < fc1iSqDist (π (Pi.single a 1)) (π (Pi.single b 1)) := by
        dsimp only [highPairs] at hab_mem
        exact (Finset.mem_filter.mp hab_mem).2
      obtain ⟨hab, hab_tet, hQab_gt⟩ := hab_props
      have hQab_le : fc1iSqDist (π (Pi.single a 1)) (π (Pi.single b 1)) ≤ B := by
        rcases hab_tet with ⟨t₀, ht₀, ha₀, hb₀⟩
        exact hBound t₀ ht₀ a ha₀ b hb₀
      let M' : ZHCombMan3 := ⟨M.n + 1, M.tets.flatMap (emitGen zhTetFinset fc1iMapTet4 a b)⟩
      let π_mid := fc1iMidIncl (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) a b
      let π' := π.comp π_mid
      have hSync_res := hValid_sync_step M π S_c ι_c π_S a b hVB hab hab_tet
      change ∃ (S_c' : Fin m → PBTCCombSurf2)
        (ι_c' : (j : Fin m) → Fin (S_c' j).n → Fin M'.n)
        (π_S' : (j : Fin m) → (Fin (S_c' j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
        ValidBundle M' π' S_c' ι_c' π_S' at hSync_res
      obtain ⟨S_c', ι_c', π_S', hVB'⟩ := hSync_res
      have hπ'_cast : ∀ u : Fin M.n, π' (Pi.single u.castSucc 1) = π (Pi.single u 1) := by
        intro u
        have hc := hMidIncl_single_cast (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) a b u
        dsimp only [π', π_mid]
        change π (π_mid (Pi.single u.castSucc 1)) = π (Pi.single u 1)
        rw [hc]
        rfl
      have hπ'_last : π' (Pi.single (Fin.last M.n) 1) =
          (1 / 2 : ℝ) • π (Pi.single a 1) + (1 / 2 : ℝ) • π (Pi.single b 1) := by
        have hl := hMidIncl_single_last (LinearMap.id : (Fin M.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)) a b
        dsimp only [π', π_mid]
        change π (π_mid (Pi.single (Fin.last M.n) 1)) = _
        rw [hl]
        change π ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) = _
        rw [map_add, map_smul, map_smul]
      have hMid_bound_strict : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
          t ∈ M.tets → a ∈ zhTetFinset t → b ∈ zhTetFinset t →
          ∀ u ∈ zhTetFinset t,
            fc1iSqDist (π' (Pi.single u.castSucc 1)) (π' (Pi.single (Fin.last M.n) 1)) ≤
              (5 / 6 : ℝ) * B := by
        intro t ht ha_t hb_t u hu_t
        rw [hπ'_cast u, hπ'_last]
        by_cases hua : u = a
        · subst hua
          rw [(hHalfSq _ _).1]
          linarith
        · by_cases hub : u = b
          · subst hub
            rw [(hHalfSq _ _).2]
            linarith
          · rw [hApollonius]
            have hQua := hBound t ht u hu_t a ha_t
            have hQub := hBound t ht u hu_t b hb_t
            linarith
      have hLift_M' : ∀ t' ∈ M'.tets, ∃ t ∈ M.tets,
          (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧
            (t' = fc1iMapTet4 (fc1iRepVert b) t ∨ t' = fc1iMapTet4 (fc1iRepVert a) t)) ∨
          (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧ t' = fc1iMapTet4 Fin.castSucc t) := by
        intro t' ht'
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, hmem⟩
        dsimp only [emitGen] at hmem
        split_ifs at hmem with hab_in
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact ⟨t, ht, Or.inl ⟨hab_in.1, hab_in.2, hmem⟩⟩
        · simp only [List.mem_singleton] at hmem
          exact ⟨t, ht, Or.inr ⟨hab_in, hmem⟩⟩
      
      have hFine_pair_info : ∀ t' ∈ M'.tets, ∀ x' ∈ zhTetFinset t', ∀ y' ∈ zhTetFinset t',
          fc1iSqDist (π' (Pi.single x' 1)) (π' (Pi.single y' 1)) ≤ B ∧
          ((x' = Fin.last M.n ∨ y' = Fin.last M.n) →
            fc1iSqDist (π' (Pi.single x' 1)) (π' (Pi.single y' 1)) ≤ (5 / 6 : ℝ) * B) := by
        intro t' ht' x' hx' y' hy'
        obtain ⟨t, ht, hbr⟩ := hLift_M' t' ht'
        have hMem_parent : ∀ w' ∈ zhTetFinset t',
            w' = Fin.last M.n ∧ a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∨
            ∃ u ∈ zhTetFinset t, w' = u.castSucc := by
          intro w' hw'
          refine Fin.lastCases ?_ (fun u hu => Or.inr ⟨u, ?_, rfl⟩) w' hw'
          · intro hm
            rcases hbr with ⟨ha_t, hb_t, _⟩ | ⟨_, rfl⟩
            · exact Or.inl ⟨rfl, ha_t, hb_t⟩
            · rw [hMapTet_finset] at hm; exact absurd hm (hLast_not_mem_cast _)
          · rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
            · rw [hMapTet_finset] at hu; exact ((hCast_mem_rep b u _).mp hu).1
            · rw [hMapTet_finset] at hu; exact ((hCast_mem_rep a u _).mp hu).1
            · rw [hMapTet_finset] at hu; exact (hCast_mem_cast u _).mp hu
        rcases hMem_parent x' hx' with ⟨rfl, ha_t, hb_t⟩ | ⟨ux, hux, rfl⟩ <;>
          rcases hMem_parent y' hy' with ⟨rfl, ha_t2, hb_t2⟩ | ⟨uy, huy, rfl⟩
        · rw [hSqDist_self]; exact ⟨hB_pos.le, fun _ => by positivity⟩
        · rw [hSqDist_comm]
          have hle56 := hMid_bound_strict t ht ha_t hb_t uy huy
          exact ⟨by linarith, fun _ => hle56⟩
        · have hle56 := hMid_bound_strict t ht ha_t2 hb_t2 ux hux
          exact ⟨by linarith, fun _ => hle56⟩
        · refine ⟨?_, ?_⟩
          · rw [hπ'_cast ux, hπ'_cast uy]
            exact hBound t ht ux hux uy huy
          · rintro (h1 | h2)
            · exact absurd h1 (Fin.castSucc_ne_last ux)
            · exact absurd h2 (Fin.castSucc_ne_last uy)
      
      have hSub_img : highPairs M' π' B ⊆
          ((highPairs M π B).erase (a, b)).image (fun p => (p.1.castSucc, p.2.castSucc)) := by
        rintro ⟨x', y'⟩ hmem'
        dsimp only [highPairs] at hmem'
        obtain ⟨_, hxy'_ne, ⟨t', ht', hx', hy'⟩, hgt'⟩ := Finset.mem_filter.mp hmem'
        have hnot_m : ¬ (x' = Fin.last M.n ∨ y' = Fin.last M.n) :=
          fun hm_or => not_le_of_gt hgt' ((hFine_pair_info t' ht' x' hx' y' hy').2 hm_or)
        have hex_cast_M : ∀ w' : Fin (M.n + 1), w' ≠ Fin.last M.n → ∃ u : Fin M.n, u.castSucc = w' := by
          intro w' hw'
          refine Fin.lastCases (fun h => absurd rfl h) (fun u _ => ⟨u, rfl⟩) w' hw'
        have hx_cast : ∃ ux : Fin M.n, ux.castSucc = x' :=
          hex_cast_M x' (fun hx => hnot_m (Or.inl hx))
        have hy_cast : ∃ uy : Fin M.n, uy.castSucc = y' :=
          hex_cast_M y' (fun hy => hnot_m (Or.inr hy))
        obtain ⟨ux, rfl⟩ := hx_cast
        obtain ⟨uy, rfl⟩ := hy_cast
        have huxy_ne : ux ≠ uy := fun h => hxy'_ne (congrArg Fin.castSucc h)
        obtain ⟨t, ht, hbr⟩ := hLift_M' t' ht'
        have hux_t : ux ∈ zhTetFinset t := by
          rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
          · rw [hMapTet_finset] at hx'; exact ((hCast_mem_rep b ux _).mp hx').1
          · rw [hMapTet_finset] at hx'; exact ((hCast_mem_rep a ux _).mp hx').1
          · rw [hMapTet_finset] at hx'; exact (hCast_mem_cast ux _).mp hx'
        have huy_t : uy ∈ zhTetFinset t := by
          rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
          · rw [hMapTet_finset] at hy'; exact ((hCast_mem_rep b uy _).mp hy').1
          · rw [hMapTet_finset] at hy'; exact ((hCast_mem_rep a uy _).mp hy').1
          · rw [hMapTet_finset] at hy'; exact (hCast_mem_cast uy _).mp hy'
        have hne_ab : (ux, uy) ≠ (a, b) := by
          rintro hEq
          injection hEq with hxa hyb
          subst hxa; subst hyb
          rcases hbr with ⟨_, _, rfl | rfl⟩ | ⟨hnab_t, _⟩
          · rw [hMapTet_finset] at hy'; exact ((hCast_mem_rep uy uy _).mp hy').2 rfl
          · rw [hMapTet_finset] at hx'; exact ((hCast_mem_rep ux ux _).mp hx').2 rfl
          · exact hnab_t ⟨hux_t, huy_t⟩
        have hmem_old : (ux, uy) ∈ highPairs M π B := by
          dsimp only [highPairs]
          rw [Finset.mem_filter]
          rw [hπ'_cast ux, hπ'_cast uy] at hgt'
          exact ⟨Finset.mem_univ _, huxy_ne, ⟨t, ht, hux_t, huy_t⟩, hgt'⟩
        exact Finset.mem_image.mpr ⟨(ux, uy), Finset.mem_erase.mpr ⟨hne_ab, hmem_old⟩, rfl⟩
      have hCard_lt : (highPairs M' π' B).card < c := by
        have hle1 : (highPairs M' π' B).card ≤
            (((highPairs M π B).erase (a, b)).image (fun p => (p.1.castSucc, p.2.castSucc))).card :=
          Finset.card_le_card hSub_img
        have hinj_pair : Function.Injective
            (fun p : Fin M.n × Fin M.n => (p.1.castSucc, p.2.castSucc)) := by
          rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
          injection hEq with h1 h2
          exact Prod.ext (Fin.castSucc_injective M.n h1) (Fin.castSucc_injective M.n h2)
        rw [Finset.card_image_of_injective _ hinj_pair] at hle1
        have hlt2 : ((highPairs M π B).erase (a, b)).card < (highPairs M π B).card :=
          Finset.card_erase_lt_of_mem hab_mem
        omega
      exact ih (highPairs M' π' B).card hCard_lt B M' π' S_c' ι_c' π_S' rfl hB_pos hVB'
        (fun t' ht' x' hx' y' hy' => (hFine_pair_info t' ht' x' hx' y' hy').1)

  
  have hIter_epochs : ∀ k : ℕ,
      ∃ (M_k : ZHCombMan3)
        (π_k : (Fin M_k.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
        (S_k : Fin m → PBTCCombSurf2)
        (ι_k : (j : Fin m) → Fin (S_k j).n → Fin M_k.n)
        (π_Sk : (j : Fin m) → (Fin (S_k j).n → ℝ) →ₗ[ℝ] (Fin (S_fam j).n → ℝ)),
        ValidBundle M_k π_k S_k ι_k π_Sk ∧
        (∀ t_k ∈ M_k.tets, ∀ x ∈ zhTetFinset t_k, ∀ y ∈ zhTetFinset t_k,
          fc1iSqDist (π_k (Pi.single x 1)) (π_k (Pi.single y 1)) ≤ (5 / 6 : ℝ) ^ k * 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨N, LinearMap.id, S_fam, ι_fam, fun _ => LinearMap.id, hValid_init, ?_⟩
      intro t _ x _ y _
      simp only [pow_zero, one_mul, LinearMap.id_coe, id_eq]
      by_cases hxy : x = y
      · subst hxy; rw [hSqDist_self]; norm_num
      · dsimp only [fc1iSqDist]
        have hle_sum : ∑ i : Fin N.n,
            ((Pi.single x (1 : ℝ) : Fin N.n → ℝ) i - (Pi.single y (1 : ℝ) : Fin N.n → ℝ) i) ^ 2 ≤
            ∑ i : Fin N.n,
              ((Pi.single x (1 : ℝ) : Fin N.n → ℝ) i ^ 2 +
                (Pi.single y (1 : ℝ) : Fin N.n → ℝ) i ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          by_cases hix : i = x
          · subst hix; simp [Pi.single_eq_of_ne hxy]
          · by_cases hiy : i = y
            · subst hiy; simp [Pi.single_eq_of_ne hix]
            · simp [Pi.single_eq_of_ne hix, Pi.single_eq_of_ne hiy]
        have hsum_sq : ∀ z : Fin N.n,
            ∑ i : Fin N.n, (Pi.single z (1 : ℝ) : Fin N.n → ℝ) i ^ 2 = 1 := by
          intro z
          rw [Finset.sum_eq_single z]
          · simp
          · intro i _ hiz; simp [Pi.single_eq_of_ne hiz]
          · intro hz; exact absurd (Finset.mem_univ z) hz
        rw [Finset.sum_add_distrib, hsum_sq x, hsum_sq y] at hle_sum
        linarith
    | succ k ih =>
      obtain ⟨M_k, π_k, S_k, ι_k, π_Sk, hVB_k, hBound_k⟩ := ih
      have hBk_pos : 0 < (5 / 6 : ℝ) ^ k * 2 := by positivity
      obtain ⟨M₁, π₁, S₁, ι₁, π_S₁, hVB₁, hBound₁⟩ :=
        hEpoch_aux (highPairs M_k π_k ((5 / 6 : ℝ) ^ k * 2)).card ((5 / 6 : ℝ) ^ k * 2)
          M_k π_k S_k ι_k π_Sk rfl hBk_pos hVB_k hBound_k
      refine ⟨M₁, π₁, S₁, ι₁, π_S₁, hVB₁, fun t₁ ht₁ x hx y hy => ?_⟩
      have hle := hBound₁ t₁ ht₁ x hx y hy
      calc fc1iSqDist (π₁ (Pi.single x 1)) (π₁ (Pi.single y 1))
          ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ k * 2) := hle
        _ = (5 / 6 : ℝ) ^ (k + 1) * 2 := by rw [pow_succ']; ring

  
  obtain ⟨L, hL_lt⟩ :=
    exists_pow_lt_of_lt_one (div_pos (sq_pos_of_pos hδ_mesh) (by norm_num : (0 : ℝ) < 2))
      (by norm_num : (5 / 6 : ℝ) < 1)
  have hPow_lt : (5 / 6 : ℝ) ^ L * 2 < δ_mesh ^ 2 :=
    (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hL_lt

  obtain ⟨N', π', S_fam', ι_fam', π_S, hVB_f, hBound_f⟩ := hIter_epochs L
  rcases hVB_f with ⟨hAff_f, hInj_f, hCar_f, hBdry_f, hRef_f, hSurf_f⟩

  
  refine ⟨N', π', S_fam', ι_fam', π_S, hAff_f, hInj_f, hCar_f, hBdry_f, hRef_f, ?_, hSurf_f⟩
  intro t' ht' w₁ hw₁ w₂ hw₂
  have hVert_norm_lt : ∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
      ‖π' (Pi.single u 1) - π' (Pi.single v 1)‖ < δ_mesh := by
    intro u hu v hv
    have hsq_lt : fc1iSqDist (π' (Pi.single u 1)) (π' (Pi.single v 1)) < δ_mesh ^ 2 :=
      lt_of_le_of_lt (hBound_f t' ht' u hu v hv) hPow_lt
    refine (pi_norm_lt_iff hδ_mesh).mpr (fun i => ?_)
    rw [Real.norm_eq_abs]
    have hi_sq : ((π' (Pi.single u 1) - π' (Pi.single v 1)) i) ^ 2 < δ_mesh ^ 2 := by
      have hle : ((π' (Pi.single u 1) - π' (Pi.single v 1)) i) ^ 2 ≤
          fc1iSqDist (π' (Pi.single u 1)) (π' (Pi.single v 1)) := by
        dsimp only [fc1iSqDist]
        simpa only [Pi.sub_apply] using
          Finset.single_le_sum (fun k _ => sq_nonneg (π' (Pi.single u 1) k - π' (Pi.single v 1) k))
            (Finset.mem_univ i)
      exact lt_of_le_of_lt hle hsq_lt
    by_contra hge
    have hle_abs : δ_mesh ≤ |(π' (Pi.single u 1) - π' (Pi.single v 1)) i| := not_lt.mp hge
    have hsq_ge : δ_mesh ^ 2 ≤ |(π' (Pi.single u 1) - π' (Pi.single v 1)) i| ^ 2 :=
      pow_le_pow_left₀ hδ_mesh.le hle_abs 2
    rw [sq_abs] at hsq_ge
    linarith
  have hSimp_sum_eq : ∀ w ∈ zhSimplexCarrier N'.n (zhTetFinset t'),
      (∑ u ∈ zhTetFinset t', w u = 1) ∧
      (w = ∑ u ∈ zhTetFinset t', w u • Pi.single u (1 : ℝ)) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw.2.2 u hu)
    · conv_lhs => rw [hDecomp_vec w]
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun u _ hu => by rw [hw.2.2 u hu, zero_smul])).symm
  obtain ⟨hsum1, hw1_eq⟩ := hSimp_sum_eq w₁ hw₁
  obtain ⟨hsum2, hw2_eq⟩ := hSimp_sum_eq w₂ hw₂
  let P_prod := zhTetFinset t' ×ˢ zhTetFinset t'
  have hDiff_prod : π' w₁ - π' w₂ =
      ∑ p ∈ P_prod, (w₁ p.1 * w₂ p.2) • (π' (Pi.single p.1 1) - π' (Pi.single p.2 1)) := by
    have h1 : ∑ p ∈ P_prod, (w₁ p.1 * w₂ p.2) • (π' (Pi.single p.1 1) - π' (Pi.single p.2 1)) =
        (∑ u ∈ zhTetFinset t', ∑ v ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single u 1)) -
        (∑ u ∈ zhTetFinset t', ∑ v ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single v 1)) := by
      dsimp only [P_prod]
      rw [Finset.sum_product]
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hL : ∑ u ∈ zhTetFinset t', ∑ v ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single u 1) =
        π' w₁ := by
      have hinner : ∀ u ∈ zhTetFinset t',
          ∑ v ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single u 1) =
            w₁ u • π' (Pi.single u 1) := by
        intro u _
        calc ∑ v ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single u 1)
            = ∑ v ∈ zhTetFinset t', w₂ v • (w₁ u • π' (Pi.single u 1)) :=
              Finset.sum_congr rfl (fun v _ => by rw [mul_comm, mul_smul])
          _ = (∑ v ∈ zhTetFinset t', w₂ v) • (w₁ u • π' (Pi.single u 1)) :=
              (Finset.sum_smul).symm
          _ = w₁ u • π' (Pi.single u 1) := by rw [hsum2, one_smul]
      rw [Finset.sum_congr rfl hinner]
      conv_rhs => rw [hw1_eq]
      simp only [map_sum, map_smul]
    have hR : ∑ u ∈ zhTetFinset t', ∑ v ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single v 1) =
        π' w₂ := by
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ zhTetFinset t',
          ∑ u ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single v 1) =
            w₂ v • π' (Pi.single v 1) := by
        intro v _
        calc ∑ u ∈ zhTetFinset t', (w₁ u * w₂ v) • π' (Pi.single v 1)
            = ∑ u ∈ zhTetFinset t', w₁ u • (w₂ v • π' (Pi.single v 1)) :=
              Finset.sum_congr rfl (fun u _ => mul_smul _ _ _)
          _ = (∑ u ∈ zhTetFinset t', w₁ u) • (w₂ v • π' (Pi.single v 1)) :=
              (Finset.sum_smul).symm
          _ = w₂ v • π' (Pi.single v 1) := by rw [hsum1, one_smul]
      rw [Finset.sum_congr rfl hinner]
      conv_rhs => rw [hw2_eq]
      simp only [map_sum, map_smul]
    rw [h1, hL, hR]
  have hProd_sum1 : ∑ p ∈ P_prod, w₁ p.1 * w₂ p.2 = 1 := by
    dsimp only [P_prod]
    rw [Finset.sum_product]
    calc ∑ u ∈ zhTetFinset t', ∑ v ∈ zhTetFinset t', w₁ u * w₂ v
        = ∑ u ∈ zhTetFinset t', w₁ u * ∑ v ∈ zhTetFinset t', w₂ v :=
          Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ u ∈ zhTetFinset t', w₁ u * 1 := by simp [hsum2]
      _ = 1 := by simp [hsum1]
  obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hProd_sum1]; norm_num)
  have hp₀_pos : 0 < w₁ p₀.1 * w₂ p₀.2 :=
    lt_of_le_of_ne (mul_nonneg (hw₁.1 p₀.1) (hw₂.1 p₀.2)) hp₀_ne.symm
  rw [hDiff_prod]
  calc ‖∑ p ∈ P_prod, (w₁ p.1 * w₂ p.2) • (π' (Pi.single p.1 1) - π' (Pi.single p.2 1))‖
      ≤ ∑ p ∈ P_prod, ‖(w₁ p.1 * w₂ p.2) • (π' (Pi.single p.1 1) - π' (Pi.single p.2 1))‖ :=
        norm_sum_le _ _
    _ < ∑ p ∈ P_prod, (w₁ p.1 * w₂ p.2) * δ_mesh := by
        refine Finset.sum_lt_sum (fun p hp => ?_) ⟨p₀, hp₀_mem, ?_⟩
        · have hnn : 0 ≤ w₁ p.1 * w₂ p.2 := mul_nonneg (hw₁.1 p.1) (hw₂.1 p.2)
          rw [norm_smul, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            (hVert_norm_lt p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2).le hnn
        · rw [norm_smul, Real.norm_of_nonneg hp₀_pos.le]
          exact mul_lt_mul_of_pos_left
            (hVert_norm_lt p₀.1 (Finset.mem_product.mp hp₀_mem).1
              p₀.2 (Finset.mem_product.mp hp₀_mem).2) hp₀_pos
    _ = (∑ p ∈ P_prod, w₁ p.1 * w₂ p.2) * δ_mesh := (Finset.sum_mul _ _ _).symm
    _ = δ_mesh := by rw [hProd_sum1, one_mul]

