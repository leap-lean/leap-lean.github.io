import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2a_emit_skeleton_and_carrier_surj : ∀ {N_W : ℕ} (K₁ : ZHCombMan3)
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
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      K'.tets ≠ [] ∧
      (K'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
      ι_ref '' K'.carrier = K₁.carrier ∧
      (∀ t' ∈ K'.tets,
        ∃ t ∈ K₁.tets,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (∀ v' : Fin K'.n,
        (∀ i : Fin K₁.n, 0 ≤ c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i) ∧
        (∑ i : Fin K₁.n, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i = 1)) ∧
      (∀ (z : Fin K'.n → ℝ) (s : Fin K₁.n) (hs : s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1),
        ι_ref z s = z (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs)) ∧
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
          ∃ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
            w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) ∧
        (∀ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
          (zhTetFinset t').card = 4 ∧
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t) ∧
          det3Vec
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.1) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1))
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.2.1) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1))
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.2.2) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1)) ≠ 0)) :=
by
  intro N_W K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ
    hArr hNe_K₁ hNodup_K₁ hCard4_K₁ hHasTet_K₁ hGlue
  dsimp only
  obtain ⟨_hG1, _hG2, _hG3, _hG4, hG5, _hG6, _hG7, _hG8,
      hG9, hG10, hG11, hG12, hG13, hG14, _hG15⟩ := hGlue
  let S : Finset (Fin K₁.n) := c2aShellVerts K₁ v_r2_1 v_r3_1
  let Ω : Finset (ArrSign ℒ.length) := c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
  let K' : ZHCombMan3 := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
  let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ

  
  
  
  let coordLin : Fin 3 → (R3 →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun u => u i
      map_add' := fun x y => by simp [PiLp.add_apply]
      map_smul' := fun c x => by simp [PiLp.smul_apply, smul_eq_mul] }

  have hSumCoord : ∀ {m : ℕ} (f : Fin m → R3) (i : Fin 3),
      (∑ k : Fin m, f k) i = ∑ k : Fin m, f k i :=
    fun f i => map_sum (coordLin i) f Finset.univ

  have hSubOpenCube2 : stdTetSet3 ⊆ openCube3 2 := by
    intro u ⟨hu0, hu1, hu2, hsum⟩ i
    fin_cases i
    · change |u 0| < 2; rw [abs_lt]; constructor <;> linarith
    · change |u 1| < 2; rw [abs_lt]; constructor <;> linarith
    · change |u 2| < 2; rw [abs_lt]; constructor <;> linarith

  have hSlotImg : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (Finset.univ : Finset (Fin 4)).image (c2aTetSlot t) = zhTetFinset t := by
    intro t
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp [c2aTetSlot]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

  have hSlotMem : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (r : Fin 4),
      c2aTetSlot t r ∈ zhTetFinset t := by
    intro t r
    rw [← hSlotImg t]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)

  have hSlotInj : ∀ t ∈ K₁.tets, Function.Injective (c2aTetSlot t) := by
    intro t ht r₁ r₂ hEq
    have hcard : ((Finset.univ : Finset (Fin 4)).image (c2aTetSlot t)).card =
        (Finset.univ : Finset (Fin 4)).card := by
      rw [hSlotImg t, hCard4_K₁ t ht]
      decide
    exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ r₁) (Finset.mem_univ r₂) hEq

  have hMemSSlotsIff : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (r : Fin 4),
      r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t ↔ c2aTetSlot t r ∈ S := by
    intro t r
    simp [c2aSSlots, S, List.mem_finRange]

  have hStdBarySum : ∀ u : R3, ∑ r : Fin 4, c2aStdBary u r = 1 := by
    intro u
    rw [Fin.sum_univ_four]
    simp [c2aStdBary]
    ring

  have hStdTetIff : ∀ u : R3, u ∈ stdTetSet3 ↔ ∀ r : Fin 4, 0 ≤ c2aStdBary u r := by
    intro u
    constructor
    · intro ⟨h0, h1, h2, hs⟩ r
      fin_cases r <;> simp [c2aStdBary] <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [c2aStdBary] at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩

  have hOpenTetIff : ∀ u : R3, u ∈ wtOpenTet3 ↔ ∀ r : Fin 4, 0 < c2aStdBary u r := by
    intro u
    constructor
    · intro ⟨h0, h1, h2, hs⟩ r
      fin_cases r <;> simp [c2aStdBary] <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [c2aStdBary] at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩

  have hEmbedSum : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      zhStdTetEmbed K₁.n t u =
        ∑ r : Fin 4, c2aStdBary u r • Pi.single (c2aTetSlot t r) (1 : ℝ) := by
    intro t u
    rw [Fin.sum_univ_four]
    simp [zhStdTetEmbed, zhTetBaryComb, c2aStdBary, c2aTetSlot, add_assoc]

  have hCornerBary : ∀ r s : Fin 4,
      c2aStdBary (c2aStdCorner r) s = if s = r then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [c2aStdCorner, c2aStdBary, BraidClosure.mkR3]

  have hCornerInStd : ∀ r : Fin 4, c2aStdCorner r ∈ stdTetSet3 := by
    intro r
    rw [hStdTetIff]
    intro s
    rw [hCornerBary]
    split_ifs <;> norm_num

  have hEmbedCorner : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (r : Fin 4),
      zhStdTetEmbed K₁.n t (c2aStdCorner r) = Pi.single (c2aTetSlot t r) (1 : ℝ) := by
    intro t r
    rw [hEmbedSum]
    simp [hCornerBary]

  have hPiSingleNonneg : ∀ {m : ℕ} (v i : Fin m),
      (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin m → ℝ) i := by
    intro m v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hPiSingleNe : ∀ {m : ℕ} (v i : Fin m),
      i ≠ v → (Pi.single v (1 : ℝ) : Fin m → ℝ) i = 0 := by
    intro m v i hne
    simp [Pi.single_eq_of_ne hne]

  have hPiSingleInSimplex : ∀ {m : ℕ} (s : Finset (Fin m)) (v : Fin m),
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s v hvs
    refine ⟨fun i => hPiSingleNonneg v i, by simp, fun i hi => ?_⟩
    exact hPiSingleNe v i (fun hEq : i = v => hi (hEq ▸ hvs))

  have hEmbedOut : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (j : Fin K₁.n),
      j ∉ zhTetFinset t → zhStdTetEmbed K₁.n t u j = 0 := by
    intro t u j hj
    rw [hEmbedSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : j ≠ c2aTetSlot t r := fun hEq => hj (hEq ▸ hSlotMem t r)
    simp [Pi.single_eq_of_ne hne]

  have hEmbedInSimplex : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      u ∈ stdTetSet3 → zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t u hu
    have hBary0 := (hStdTetIff u).mp hu
    refine ⟨?_, ?_, fun j hj => hEmbedOut t u j hj⟩
    · intro i
      rw [hEmbedSum, Finset.sum_apply]
      refine Finset.sum_nonneg fun r _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hBary0 r) (hPiSingleNonneg _ i)
    · simp only [hEmbedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      exact hStdBarySum u

  have hBaryAff : ∀ {m : ℕ} (c : Fin m → ℝ) (p : Fin m → R3) (r : Fin 4),
      ∑ k : Fin m, c k = 1 →
      c2aStdBary (∑ k : Fin m, c k • p k) r = ∑ k : Fin m, c k * c2aStdBary (p k) r := by
    intro m c p r hc
    fin_cases r
    · simp only [c2aStdBary, hSumCoord, PiLp.smul_apply, smul_eq_mul]
      calc 1 - (∑ k, c k * p k 0) - (∑ k, c k * p k 1) - (∑ k, c k * p k 2)
          = (∑ k, c k) - (∑ k, c k * p k 0) - (∑ k, c k * p k 1) - (∑ k, c k * p k 2) := by
            rw [hc]
        _ = ∑ k, (c k - c k * p k 0 - c k * p k 1 - c k * p k 2) := by
            simp only [Finset.sum_sub_distrib]
        _ = ∑ k, c k * (1 - p k 0 - p k 1 - p k 2) := by
            refine Finset.sum_congr rfl fun k _ => ?_; ring
    · simp [c2aStdBary, hSumCoord, PiLp.smul_apply, smul_eq_mul]
    · simp [c2aStdBary, hSumCoord, PiLp.smul_apply, smul_eq_mul]
    · simp [c2aStdBary, hSumCoord, PiLp.smul_apply, smul_eq_mul]

  have hEmbedAff : ∀ {m : ℕ} (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (c : Fin m → ℝ) (p : Fin m → R3),
      ∑ k : Fin m, c k = 1 →
      zhStdTetEmbed K₁.n t (∑ k : Fin m, c k • p k) =
        ∑ k : Fin m, c k • zhStdTetEmbed K₁.n t (p k) := by
    intro m t c p hc
    rw [hEmbedSum]
    simp_rw [hBaryAff c p _ hc, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, ← hEmbedSum]

  have hEmbedSlot : ∀ t ∈ K₁.tets, ∀ (u : R3) (r : Fin 4),
      zhStdTetEmbed K₁.n t u (c2aTetSlot t r) = c2aStdBary u r := by
    intro t ht u r
    rw [hEmbedSum, Finset.sum_apply, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      have hne : c2aTetSlot t r ≠ c2aTetSlot t r' := fun hEq => hr' (hSlotInj t ht hEq.symm)
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ r) h

  have hProjEmbed : ∀ t ∈ K₁.tets, ∀ u : R3,
      c2aTetCoordProj t (zhStdTetEmbed K₁.n t u) = u := by
    intro t ht u
    have h1 : zhStdTetEmbed K₁.n t u t.2.1 = u 0 := hEmbedSlot t ht u 1
    have h2 : zhStdTetEmbed K₁.n t u t.2.2.1 = u 1 := hEmbedSlot t ht u 2
    have h3 : zhStdTetEmbed K₁.n t u t.2.2.2 = u 2 := hEmbedSlot t ht u 3
    change BraidClosure.mkR3 (zhStdTetEmbed K₁.n t u t.2.1)
      (zhStdTetEmbed K₁.n t u t.2.2.1) (zhStdTetEmbed K₁.n t u t.2.2.2) = u
    rw [h1, h2, h3]
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  have hProjCorner : ∀ t ∈ K₁.tets, ∀ r : Fin 4,
      c2aTetCoordProj t (Pi.single (c2aTetSlot t r) 1) = c2aStdCorner r := by
    intro t ht r
    rw [← hEmbedCorner t r, hProjEmbed t ht]

  have hSimplexToStd : ∀ t ∈ K₁.tets, ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      c2aTetCoordProj t w ∈ stdTetSet3 ∧
      zhStdTetEmbed K₁.n t (c2aTetCoordProj t w) = w ∧
      (∀ r : Fin 4, c2aStdBary (c2aTetCoordProj t w) r = w (c2aTetSlot t r)) := by
    intro t ht w ⟨hw_nonneg, hw_sum, hw_out⟩
    have hsum_tet : ∑ r : Fin 4, w (c2aTetSlot t r) = 1 := by
      have h1 : ∑ i ∈ zhTetFinset t, w i = ∑ i : Fin K₁.n, w i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw_out i hi
      rw [← hSlotImg t, Finset.sum_image (fun r₁ _ r₂ _ h => hSlotInj t ht h)] at h1
      exact h1.trans hw_sum
    rw [Fin.sum_univ_four] at hsum_tet
    change w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 at hsum_tet
    let u := c2aTetCoordProj t w
    have hu_bary : ∀ r : Fin 4, c2aStdBary u r = w (c2aTetSlot t r) := by
      intro r
      fin_cases r
      · change 1 - u 0 - u 1 - u 2 = w t.1
        have hu0 : u 0 = w t.2.1 := by simp [u, c2aTetCoordProj, BraidClosure.mkR3]
        have hu1 : u 1 = w t.2.2.1 := by simp [u, c2aTetCoordProj, BraidClosure.mkR3]
        have hu2 : u 2 = w t.2.2.2 := by simp [u, c2aTetCoordProj, BraidClosure.mkR3]
        linarith
      · simp [u, c2aStdBary, c2aTetSlot, c2aTetCoordProj, BraidClosure.mkR3]
      · simp [u, c2aStdBary, c2aTetSlot, c2aTetCoordProj, BraidClosure.mkR3]
      · simp [u, c2aStdBary, c2aTetSlot, c2aTetCoordProj, BraidClosure.mkR3]
    have hu_std : u ∈ stdTetSet3 := by
      rw [hStdTetIff]
      intro r
      rw [hu_bary r]
      exact hw_nonneg _
    refine ⟨hu_std, ?_, hu_bary⟩
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · rw [← hSlotImg t] at hj
      rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      rw [hEmbedSlot t ht u r, hu_bary r]
    · rw [hEmbedOut t u j hj, hw_out j hj]

  
  
  
  have hFreeCombPosStd : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht : t ∈ K₁.tets) (h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = [])
      (u : Fin (zhRefTetComb M_grid ℒ t).n),
      (zhRefTetComb M_grid ℒ t).pos u ∈ stdTetSet3 := by
    intro t ht h0 u
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    have hSpec_t := hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
    obtain ⟨hChNe, hChProps, _, _⟩ := hG12 t ht h0
    have hC21 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_t hChNe
      (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
    have hAct := hC21.2.2.2.1 u
    obtain ⟨hσ_real, τ₃, hτ₃_ch, hLe⟩ := (hC21.1 _).mp hAct.1
    have hBaryInClosed : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
        arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) := by
      have hC10 := hSpec_t.2.2.2.2.2.2.2.2.2.1 _ hσ_real
      rw [hC10.2.2.2]
      exact subset_closure hC10.2.2.1
    have hSubClosed : arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) ⊆
        arrClosedFace planes_t 2 τ₃ :=
      (hSpec_t.2.2.2.2.2.1 _ hσ_real _ (hChProps τ₃ hτ₃_ch).1).mpr hLe
    change (arrBuildCombMan3 planes_t 2 ch_t).pos u ∈ stdTetSet3
    rw [hAct.2]
    exact (hChProps τ₃ hτ₃_ch).2.2.2 (hSubClosed hBaryInClosed)

  have hCandInvs : ∀ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ,
      (∀ i : Fin K₁.n, 0 ≤ w i) ∧ (∑ i : Fin K₁.n, w i = 1) ∧ (∀ s ∈ S, w s = 0) := by
    intro w hw
    unfold c2aCandPts at hw
    rcases List.mem_append.mp hw with hw_left | hw_right
    · rcases List.mem_map.mp hw_left with ⟨v, hv_filt, rfl⟩
      have hv_notS : v ∉ S := of_decide_eq_true (List.mem_filter.mp hv_filt).2
      refine ⟨fun i => hPiSingleNonneg v i, by simp, fun s hs => ?_⟩
      exact hPiSingleNe v s (fun hEq : s = v => hv_notS (hEq ▸ hs))
    · rcases List.mem_flatMap.mp hw_right with ⟨t, ht, hw_t⟩
      dsimp only at hw_t
      rcases hS : c2aSSlots K₁ v_r2_1 v_r3_1 t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
      · rw [hS] at hw_t
        rcases List.mem_map.mp hw_t with ⟨u, _, rfl⟩
        have hSimp := hEmbedInSimplex t _ (hFreeCombPosStd t ht hS u)
        refine ⟨hSimp.1, hSimp.2.1, fun s hs => ?_⟩
        have hs_not : s ∉ zhTetFinset t := by
          intro hs_tet
          rw [← hSlotImg t] at hs_tet
          rcases Finset.mem_image.mp hs_tet with ⟨r, _, rfl⟩
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := (hMemSSlotsIff t r).mpr hs
          rw [hS] at hr_in
          exact List.not_mem_nil hr_in
        exact hSimp.2.2 s hs_not
      · rw [hS] at hw_t
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t := Finset.mem_toList.mp hfl_list
        have hFlGeom := (hG13 t ht r₀ hS).2.2.2 fl hfl
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hu_F2 : arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈
            {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact hFlGeom.1
          · exact hFlGeom.2.1
          · exact hFlGeom.2.2.1
        have hSimp := hEmbedInSimplex t _ hu_F2.1
        refine ⟨hSimp.1, hSimp.2.1, fun s hs => ?_⟩
        by_cases hs_tet : s ∈ zhTetFinset t
        · rw [← hSlotImg t] at hs_tet
          rcases Finset.mem_image.mp hs_tet with ⟨r, _, rfl⟩
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := (hMemSSlotsIff t r).mpr hs
          rw [hS, List.mem_singleton] at hr_in
          subst hr_in
          rw [hEmbedSlot t ht _ r]
          exact hu_F2.2
        · exact hSimp.2.2 s hs_tet
      · rw [hS] at hw_t
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t := Finset.mem_toList.mp hfl_list
        have hFlGeom := (hG14 t ht r₀ r₁ hS).2.2.2 fl hfl
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hu_E1 : arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈
            {u ∈ stdTetSet3 | c2aStdBary u r₀ = 0 ∧ c2aStdBary u r₁ = 0} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · exact hFlGeom.1
          · exact hFlGeom.2.1
        have hSimp := hEmbedInSimplex t _ hu_E1.1
        refine ⟨hSimp.1, hSimp.2.1, fun s hs => ?_⟩
        by_cases hs_tet : s ∈ zhTetFinset t
        · rw [← hSlotImg t] at hs_tet
          rcases Finset.mem_image.mp hs_tet with ⟨r, _, rfl⟩
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := (hMemSSlotsIff t r).mpr hs
          rw [hS] at hr_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_in
          rw [hEmbedSlot t ht _ r]
          rcases hr_in with rfl | rfl
          · exact hu_E1.2.1
          · exact hu_E1.2.2
        · exact hSimp.2.2 s hs_tet
      · rw [hS] at hw_t
        exact False.elim (List.not_mem_nil hw_t)

  have hOmegaInvs : ∀ idx : Fin Ω.card,
      c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ ∧
      zhRefGlobSign ℒ (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx) = (Ω.equivFin.symm idx).1 := by
    intro idx
    unfold c2aOmegaPt
    exact Classical.choose_spec
      (List.mem_map.mp (List.mem_toFinset.mp ((c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm idx).2))

  have hVertSimp : ∀ v' : Fin K'.n,
      (∀ i : Fin K₁.n, 0 ≤ c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i) ∧
      (∑ i : Fin K₁.n, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i = 1) := by
    refine Fin.addCases (fun i => ?_) (fun idx => ?_)
    · simp only [c2aVertPt, Fin.addCases_left]
      exact ⟨fun j => hPiSingleNonneg _ j, by simp⟩
    · simp only [c2aVertPt, Fin.addCases_right]
      have hInv := hCandInvs _ (hOmegaInvs idx).1
      exact ⟨hInv.1, hInv.2.1⟩

  have hShellReadout : ∀ (z : Fin K'.n → ℝ) (s : Fin K₁.n) (hs : s ∈ S),
      ι_ref z s = z (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs) := by
    intro z s hs
    let z0 : Fin (S.card + Ω.card) → ℝ := z
    change (∑ v : Fin (S.card + Ω.card), z0 v • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v) s =
      z0 (Fin.castAdd Ω.card (S.equivFin ⟨s, hs⟩))
    rw [Finset.sum_apply, Fin.sum_univ_add]
    have hRightZero : ∑ idx : Fin Ω.card,
        (z0 (Fin.natAdd S.card idx) •
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (Fin.natAdd S.card idx)) s = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      unfold c2aVertPt
      rw [Fin.addCases_right, (hCandInvs _ (hOmegaInvs idx).1).2.2 s hs, mul_zero]
    rw [hRightZero, add_zero]
    let i₀ : Fin S.card := S.equivFin ⟨s, hs⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.smul_apply, smul_eq_mul]
      unfold c2aVertPt
      rw [Fin.addCases_left]
      have hi₀ : (S.equivFin.symm i₀).1 = s := by
        dsimp [i₀]; rw [Equiv.symm_apply_apply]
      rw [hi₀, Pi.single_eq_same, mul_one]
    · intro i _ hi
      rw [Pi.smul_apply, smul_eq_mul]
      unfold c2aVertPt
      rw [Fin.addCases_left]
      have hne : s ≠ ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i).1 := by
        intro hEq
        apply hi
        have hsub : (⟨s, hs⟩ : ↥S) = S.equivFin.symm i := Subtype.ext hEq
        dsimp [i₀]
        rw [hsub, Equiv.apply_symm_apply]
      rw [hPiSingleNe _ s hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h

  
  
  
  have hDetSwap : ∀ u v w : R3, det3Vec v u w = - det3Vec u v w := by
    intro u v w; unfold det3Vec; ring

  have hDetCard4 : ∀ {N : ℕ} (f : Fin N → R3) (q : Fin N × Fin N × Fin N × Fin N),
      det3Vec (f q.2.1 - f q.1) (f q.2.2.1 - f q.1) (f q.2.2.2 - f q.1) ≠ 0 →
      (zhTetFinset q).card = 4 := by
    intro N f q hDet
    unfold zhTetFinset
    have h12 : q.1 ≠ q.2.1 := fun h => hDet (by rw [h, sub_self]; simp [det3Vec])
    have h13 : q.1 ≠ q.2.2.1 := fun h => hDet (by rw [h, sub_self]; simp [det3Vec])
    have h14 : q.1 ≠ q.2.2.2 := fun h => hDet (by rw [h, sub_self]; simp [det3Vec])
    have h23 : q.2.1 ≠ q.2.2.1 := fun h => hDet (by rw [h]; unfold det3Vec; ring)
    have h24 : q.2.1 ≠ q.2.2.2 := fun h => hDet (by rw [h]; unfold det3Vec; ring)
    have h34 : q.2.2.1 ≠ q.2.2.2 := fun h => hDet (by rw [h]; unfold det3Vec; ring)
    have hm1 : q.1 ∉ ({q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin N)) := by simp [h12, h13, h14]
    have hm2 : q.2.1 ∉ ({q.2.2.1, q.2.2.2} : Finset (Fin N)) := by simp [h23, h24]
    have hm3 : q.2.2.1 ∉ ({q.2.2.2} : Finset (Fin N)) := by simp [h34]
    rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
      Finset.card_insert_of_notMem hm3, Finset.card_singleton]

  have hOrientFinset : ∀ {N : ℕ} (p₀ p₁ p₂ p₃ : R3) (q : Fin N × Fin N × Fin N × Fin N),
      zhTetFinset (c2aOrientInStd p₀ p₁ p₂ p₃ q) = zhTetFinset q := by
    intro N p₀ p₁ p₂ p₃ q
    unfold c2aOrientInStd
    split_ifs with h
    · rfl
    · ext x; simp [zhTetFinset]; tauto

  have hOrientDet : ∀ {N : ℕ} (f : Fin N → R3) (p₀ p₁ p₂ p₃ : R3)
      (q : Fin N × Fin N × Fin N × Fin N),
      f q.1 = p₀ → f q.2.1 = p₁ → f q.2.2.1 = p₂ → f q.2.2.2 = p₃ →
      det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0 →
      let t' := c2aOrientInStd p₀ p₁ p₂ p₃ q
      det3Vec (f t'.2.1 - f t'.1) (f t'.2.2.1 - f t'.1) (f t'.2.2.2 - f t'.1) ≠ 0 := by
    intro N f p₀ p₁ p₂ p₃ q h0 h1 h2 h3 hDet
    dsimp only [c2aOrientInStd]
    split_ifs with hpos
    · rw [h0, h1, h2, h3]; exact hDet
    · dsimp only
      rw [h0, h1, h2, h3, hDetSwap]
      exact neg_ne_zero.mpr hDet

  have hMemTetFinset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (x : Fin N),
      x ∈ zhTetFinset q ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
    intro N q x
    simp [zhTetFinset]

  have hMemCombTetFinset : ∀ {N : ℕ} (q : Fin N × Fin N × Fin N × Fin N) (x : Fin N),
      x ∈ tetFinset q ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
    intro N q x
    simp [tetFinset]

  have hMemVerts0 : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
      (τ ν : ArrSign planes.length),
      ν ∈ arrVerts0 planes R_box τ ↔
        ν ∈ arrRealizable planes R_box ∧ arrRank planes ν = 0 ∧ arrSignLe ν τ := by
    intro planes R_box τ ν
    unfold arrVerts0
    exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

  have hMemClassFilter : ∀ {α : Type} (s : Finset α) (p : α → Prop) (x : α),
      x ∈ @Finset.filter α p (Classical.decPred p) s ↔ x ∈ s ∧ p x := by
    intro α s p x
    exact @Finset.mem_filter α p (Classical.decPred p) s x

  classical

  have hIotaSingle : ∀ q : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ),
      c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ (Pi.single q 1) =
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
    intro q
    change ∑ v : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ),
      (Pi.single q (1 : ℝ) : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) → ℝ) v •
        c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v = _
    rw [Finset.sum_eq_single q]
    · simp
    · intro v _ hv
      rw [hPiSingleNe q v hv, zero_smul]
    · intro h; exact absurd (Finset.mem_univ q) h

  have hIotaRefSingle : ∀ q : Fin K'.n,
      ι_ref (Pi.single q (1 : ℝ)) = c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q :=
    hIotaSingle

  have hCandFl3 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (r₀ : Fin 4) (hS : c2aSSlots K₁ v_r2_1 v_r3_1 t = [r₀])
      (fl : ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length)
      (hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t)
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
      τ ∈ [fl.1, fl.2.1, fl.2.2] →
      zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) ∈
        c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
    intro t ht r₀ hS fl hfl τ hτ_in
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
    simp only [hS]
    exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl,
      List.mem_map.mpr ⟨τ, hτ_in, rfl⟩⟩

  have hCandFl2 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (r₀ r₁ : Fin 4) (hS : c2aSSlots K₁ v_r2_1 v_r3_1 t = [r₀, r₁])
      (fl : ArrSign (zhRefTetPlanes M_grid ℒ t).length ×
            ArrSign (zhRefTetPlanes M_grid ℒ t).length)
      (hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t)
      (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
      τ ∈ [fl.1, fl.2] →
      zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) ∈
        c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
    intro t ht r₀ r₁ hS fl hfl τ hτ_in
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
    simp only [hS]
    exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl,
      List.mem_map.mpr ⟨τ, hτ_in, rfl⟩⟩

  have hCandOmega : ∀ w : Fin K₁.n → ℝ,
      w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ →
      zhRefGlobSign ℒ w ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ := by
    intro w hw
    unfold c2aActiveOmega
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)

  have hVertPtShell : ∀ (s : Fin K₁.n) (hs : s ∈ c2aShellVerts K₁ v_r2_1 v_r3_1),
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs) =
        Pi.single s (1 : ℝ) := by
    intro s hs
    unfold c2aEmbShell c2aVertPt
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hVertPtOld : ∀ v : Fin K₁.n,
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ v) =
        Pi.single v (1 : ℝ) := by
    intro v
    rw [← hIotaSingle]
    exact hG10 v

  have hIotaSubSimplex : ∀ (s' : Finset (Fin K'.n)) (s : Finset (Fin K₁.n)),
      (∀ q ∈ s', c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ zhSimplexCarrier K₁.n s) →
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ zhSimplexCarrier K₁.n s := by
    rintro s' s hVerts y ⟨z', ⟨hz'_nonneg, hz'_sum, hz'_out⟩, rfl⟩
    have hz'_eq : ι_ref z' = ∑ q ∈ s', z' q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
      change ∑ q : Fin K'.n, z' q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q = _
      exact (Finset.sum_subset (Finset.subset_univ s') fun q _ hq => by
        rw [hz'_out q hq, zero_smul]).symm
    have hz'_sum_s' : ∑ q ∈ s', z' q = 1 := by
      have h1 : ∑ q ∈ s', z' q = ∑ q : Fin K'.n, z' q :=
        Finset.sum_subset (Finset.subset_univ s') fun q _ hq => hz'_out q hq
      exact h1.trans hz'_sum
    rw [hz'_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun q hq => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hz'_nonneg q) ((hVerts q hq).1 i)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hEach : ∀ q ∈ s',
          z' q * (∑ i : Fin K₁.n, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q i) = z' q := by
        intro q hq
        rw [(hVerts q hq).2.1, mul_one]
      rw [Finset.sum_congr rfl hEach]
      exact hz'_sum_s'
    · intro i hi
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [(hVerts q hq).2.2 i hi, mul_zero]

  have hEmitLocal : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      let emit := c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht
      let f_proj := fun q : Fin K'.n =>
        c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)
      emit ≠ [] ∧
      (emit.map zhTetFinset).Nodup ∧
      ∀ t' ∈ emit,
        (zhTetFinset t').card = 4 ∧
        (∀ q ∈ zhTetFinset t',
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
        det3Vec (f_proj t'.2.1 - f_proj t'.1)
          (f_proj t'.2.2.1 - f_proj t'.1) (f_proj t'.2.2.2 - f_proj t'.1) ≠ 0 ∧
        (∀ r : Fin 4, ∃ q ∈ zhTetFinset t',
          0 < c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q (c2aTetSlot t r)) := by
    intro t ht
    dsimp only
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec_t := hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
    unfold c2aEmitTet
    dsimp only
    split
    · 
      rename_i hS
      let K_t := zhRefTetComb M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      let emb_t := c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS
      obtain ⟨hChNe, hChProps, _, hInj_emb⟩ := hG12 t ht hS
      have hC21 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_t hChNe
        (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
      have hVertEmb : ∀ u : Fin K_t.n,
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb_t u) =
            zhStdTetEmbed K₁.n t (K_t.pos u) := by
        intro u
        have hw : zhStdTetEmbed K₁.n t (K_t.pos u) ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        exact hG9 _ hw _
      have hMapFinset : ∀ s_loc : Fin K_t.n × Fin K_t.n × Fin K_t.n × Fin K_t.n,
          zhTetFinset (zhRefMapTet4 emb_t s_loc) = (tetFinset s_loc).image emb_t := by
        intro s_loc
        ext x
        simp [zhTetFinset, tetFinset, zhRefMapTet4]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ hC21.2.2.2.2.1
        exact List.ne_nil_of_mem (List.mem_map.mpr ⟨s₀, hs₀, rfl⟩)
      · have hEqMap : (K_t.tets.map (zhRefMapTet4 emb_t)).map zhTetFinset =
            (K_t.tets.map tetFinset).map (Finset.image emb_t) := by
          simp only [List.map_map]
          refine List.map_congr_left fun s_loc _ => hMapFinset s_loc
        rw [hEqMap]
        exact List.Nodup.map (Finset.image_injective hInj_emb) hC21.2.2.2.2.2.1
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨s_loc, hs_loc, rfl⟩
        have hProjEmbLoc : ∀ u : Fin K_t.n,
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb_t u)) = K_t.pos u := by
          intro u
          rw [hVertEmb u, hProjEmbed t ht]
        have hDetPos := hC21.2.2.2.2.2.2.2.1 s_loc hs_loc
        have hDetNe : det3Vec
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 emb_t s_loc).2.1) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 emb_t s_loc).1))
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 emb_t s_loc).2.2.1) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 emb_t s_loc).1))
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 emb_t s_loc).2.2.2) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 emb_t s_loc).1)) ≠ 0 := by
          dsimp only [zhRefMapTet4]
          rw [hProjEmbLoc, hProjEmbLoc, hProjEmbLoc, hProjEmbLoc]
          exact ne_of_gt hDetPos
        refine ⟨hDetCard4 (fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q))
          (zhRefMapTet4 emb_t s_loc) hDetNe, ?_, hDetNe, ?_⟩
        · intro q hq
          rw [hMapFinset] at hq
          rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
          rw [hVertEmb u]
          exact hEmbedInSimplex t _ (hFreeCombPosStd t ht hS u)
        · intro r
          have hs_mem : tetFinset s_loc ∈ K_t.tets.map tetFinset :=
            List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩
          obtain ⟨_, F, hF_mem, hF_img⟩ := (hC21.2.2.2.2.2.2.2.2.2.2.2.2.1 _).mp hs_mem
          have hF3_ch : F.2.2.2 ∈ ch_t := (Finset.mem_filter.mp hF_mem).2.2.2.2.1
          have hF3_in : F.2.2.2 ∈ (tetFinset s_loc).image (arrVertOf planes_t 2 ch_t) := by
            rw [hF_img]; simp
          rcases Finset.mem_image.mp hF3_in with ⟨u₃, hu₃_mem, hu₃_eq⟩
          refine ⟨emb_t u₃, ?_, ?_⟩
          · rw [hMapFinset]
            exact Finset.mem_image_of_mem _ hu₃_mem
          · rw [hVertEmb u₃, hEmbedSlot t ht _ r]
            have hpos_u₃ : K_t.pos u₃ = arrBary planes_t 2 F.2.2.2 := by
              change (arrBuildCombMan3 planes_t 2 ch_t).pos u₃ = _
              rw [(hC21.2.2.2.1 u₃).2, hu₃_eq]
            rw [hpos_u₃]
            exact (hOpenTetIff _).mp (hChProps F.2.2.2 hF3_ch).2.2.1 r
    · 
      rename_i r₀ hS
      obtain ⟨hCh2Ne, _, hCh2Open, hFl3Geom⟩ := hG13 t ht r₀ hS
      have hC15 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hC10 := hSpec_t.2.2.2.2.2.2.2.2.2.1
      have hFl3Ne : (c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t).Nonempty := by
        obtain ⟨τ₂, hτ₂⟩ := hCh2Ne
        have hτ₂_f := Finset.mem_filter.mp hτ₂
        dsimp only [planes_t] at hC15
        obtain ⟨τ₁, hτ₁_real, hLt12, hRank1⟩ := hC15 τ₂ hτ₂_f.1 (by omega)
        have hRank1' : arrRank (zhRefTetPlanes M_grid ℒ t) τ₁ = 1 := by omega
        obtain ⟨τ₀, hτ₀_real, hLt01, hRank0⟩ := hC15 τ₁ hτ₁_real (by omega)
        have hRank0' : arrRank (zhRefTetPlanes M_grid ℒ t) τ₀ = 0 := by omega
        refine ⟨(τ₀, τ₁, τ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨hτ₀_real, hτ₁_real, hτ₂, hRank0', hRank1', hLt01.1, hLt12.1⟩
      have hr₀_mem : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀_mem
      have hb₀_val : b₀.val < S.card := by
        dsimp only [b₀, c2aEmbShell, S]
        exact ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin ⟨c2aTetSlot t r₀, hr₀_mem⟩).isLt
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨fl, hfl⟩ := hFl3Ne
        exact List.ne_nil_of_mem (List.mem_map.mpr
          ⟨⟨fl, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl⟩), rfl⟩)
      · rw [List.map_map]
        refine List.Nodup.map_on (fun ⟨fl, hfl⟩ _ ⟨fl', hfl'⟩ _ hEqSet => ?_) (Finset.nodup_toList _)
        dsimp only [Function.comp] at hEqSet
        rw [hOrientFinset, hOrientFinset] at hEqSet
        have hfl_p := (Finset.mem_filter.mp hfl).2
        have hfl'_p := (Finset.mem_filter.mp hfl').2
        have hfl2_real : fl.2.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl_p.2.2.1).1
        have hfl'2_real : fl'.2.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl'_p.2.2.1).1
        have hfl2_rank : arrRank planes_t fl.2.2 = 2 := (Finset.mem_filter.mp hfl_p.2.2.1).2.1
        have hfl'2_rank : arrRank planes_t fl'.2.2 = 2 := (Finset.mem_filter.mp hfl'_p.2.2.1).2.1
        have hMemFree : ∀ (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
            τ ∈ [fl.1, fl.2.1, fl.2.2] →
            ∃ τ' ∈ [fl'.1, fl'.2.1, fl'.2.2],
              arrPtSign planes_t (arrBary planes_t 2 τ) =
                arrPtSign planes_t (arrBary planes_t 2 τ') := by
          intro τ hτ_in
          let w_τ := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ)
          have hw_τ : w_τ ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ :=
            hCandFl3 t ht r₀ hS fl hfl τ hτ_in
          let v_τ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w_τ) (hCandOmega w_τ hw_τ)
          have hv_in_lhs : v_τ ∈ zhTetFinset (b₀,
              c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)))
                (hCandOmega _ (hCandFl3 t ht r₀ hS fl hfl fl.1 (by simp))),
              c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.1)))
                (hCandOmega _ (hCandFl3 t ht r₀ hS fl hfl fl.2.1 (by simp))),
              c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.2)))
                (hCandOmega _ (hCandFl3 t ht r₀ hS fl hfl fl.2.2 (by simp)))) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
            unfold zhTetFinset
            rcases hτ_in with rfl | rfl | rfl <;> simp [v_τ, w_τ]
          dsimp only [b₀] at hv_in_lhs
          rw [hEqSet] at hv_in_lhs
          have hv_val : S.card ≤ v_τ.val := by
            dsimp only [v_τ, c2aEmbOmega, S]; rw [Fin.val_natAdd]; omega
          have hv_ne_b0 : v_τ ≠ b₀ := fun hEq => by rw [hEq] at hv_val; omega
          rw [hMemTetFinset] at hv_in_lhs
          generalize_proofs at hv_in_lhs
          have hProj_vτ : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v_τ) =
              arrBary planes_t 2 τ := by
            dsimp only [v_τ]
            rw [hG9 w_τ hw_τ _, hProjEmbed t ht]
          rcases hv_in_lhs with hEq0 | hEq1 | hEq2 | hEq3
          · exact False.elim (hv_ne_b0 hEq0)
          · refine ⟨fl'.1, by simp, ?_⟩
            rw [← hProj_vτ, hEq1, hG9 _ (hCandFl3 t ht r₀ hS fl' hfl' fl'.1 (by simp)) _,
              hProjEmbed t ht]
          · refine ⟨fl'.2.1, by simp, ?_⟩
            rw [← hProj_vτ, hEq2, hG9 _ (hCandFl3 t ht r₀ hS fl' hfl' fl'.2.1 (by simp)) _,
              hProjEmbed t ht]
          · refine ⟨fl'.2.2, by simp, ?_⟩
            rw [← hProj_vτ, hEq3, hG9 _ (hCandFl3 t ht r₀ hS fl' hfl' fl'.2.2 (by simp)) _,
              hProjEmbed t ht]
        have hSignId : ∀ τ ∈ arrRealizable planes_t 2,
            arrPtSign planes_t (arrBary planes_t 2 τ) = τ :=
          fun τ hτ => (hC10 τ hτ).2.2.1.2
        obtain ⟨τ'₀, hτ'₀_in, hEq0⟩ := hMemFree fl.1 (by simp)
        obtain ⟨τ'₁, hτ'₁_in, hEq1⟩ := hMemFree fl.2.1 (by simp)
        obtain ⟨τ'₂, hτ'₂_in, hEq2⟩ := hMemFree fl.2.2 (by simp)
        rw [hSignId fl.1 hfl_p.1] at hEq0
        rw [hSignId fl.2.1 hfl_p.2.1] at hEq1
        rw [hSignId fl.2.2 hfl2_real] at hEq2
        have hMatch0 : fl.1 = fl'.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'₀_in
          rcases hτ'₀_in with rfl | rfl | rfl
          · exact hEq0.trans (hSignId fl'.1 hfl'_p.1)
          · exfalso
            have h := hEq0.trans (hSignId fl'.2.1 hfl'_p.2.1)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl_p.2.2.2.1, hfl'_p.2.2.2.2.1] at hr; omega
          · exfalso
            have h := hEq0.trans (hSignId fl'.2.2 hfl'2_real)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl_p.2.2.2.1, hfl'2_rank] at hr; omega
        have hMatch1 : fl.2.1 = fl'.2.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'₁_in
          rcases hτ'₁_in with rfl | rfl | rfl
          · exfalso
            have h := hEq1.trans (hSignId fl'.1 hfl'_p.1)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl_p.2.2.2.2.1, hfl'_p.2.2.2.1] at hr; omega
          · exact hEq1.trans (hSignId fl'.2.1 hfl'_p.2.1)
          · exfalso
            have h := hEq1.trans (hSignId fl'.2.2 hfl'2_real)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl_p.2.2.2.2.1, hfl'2_rank] at hr; omega
        have hMatch2 : fl.2.2 = fl'.2.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'₂_in
          rcases hτ'₂_in with rfl | rfl | rfl
          · exfalso
            have h := hEq2.trans (hSignId fl'.1 hfl'_p.1)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl2_rank, hfl'_p.2.2.2.1] at hr; omega
          · exfalso
            have h := hEq2.trans (hSignId fl'.2.1 hfl'_p.2.1)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl2_rank, hfl'_p.2.2.2.2.1] at hr; omega
          · exact hEq2.trans (hSignId fl'.2.2 hfl'2_real)
        exact Subtype.ext (Prod.ext hMatch0 (Prod.ext hMatch1 hMatch2))
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
        dsimp only
        generalize_proofs hp0 hp1 hp2
        let b₀' := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀_mem
        let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp0
        let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp1
        let v₂ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp2
        have hGeom := hFl3Geom fl hfl
        have hfl_ch2 : fl.2.2 ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          (Finset.mem_filter.mp hfl).2.2.2.1
        have hv0_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₀ =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1) :=
          hG9 _ (hCandFl3 t ht r₀ hS fl hfl fl.1 (by simp)) hp0
        have hv1_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₁ =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1) :=
          hG9 _ (hCandFl3 t ht r₀ hS fl hfl fl.2.1 (by simp)) hp1
        have hv2_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₂ =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2) :=
          hG9 _ (hCandFl3 t ht r₀ hS fl hfl fl.2.2 (by simp)) hp2
        have hProjB0 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀') =
            c2aStdCorner r₀ := by
          dsimp [b₀']; rw [hVertPtShell, hProjCorner t ht]
        have hDetNe := hOrientDet
          (fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q))
          (c2aStdCorner r₀) (arrBary planes_t 2 fl.1)
          (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2)
          (b₀', v₀, v₁, v₂)
          hProjB0
          (by rw [hv0_pt, hProjEmbed t ht])
          (by rw [hv1_pt, hProjEmbed t ht])
          (by rw [hv2_pt, hProjEmbed t ht])
          hGeom.2.2.2
        refine ⟨hDetCard4
          (fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)) _ hDetNe,
          ?_, hDetNe, ?_⟩
        · intro q hq
          rw [hOrientFinset, hMemTetFinset] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hVertPtShell]
            exact hPiSingleInSimplex _ _ (hSlotMem t r₀)
          · rw [hv0_pt]; exact hEmbedInSimplex t _ hGeom.1.1
          · rw [hv1_pt]; exact hEmbedInSimplex t _ hGeom.2.1.1
          · rw [hv2_pt]; exact hEmbedInSimplex t _ hGeom.2.2.1.1
        · intro r
          by_cases hr : r = r₀
          · subst hr
            refine ⟨b₀', ?_, ?_⟩
            · rw [hOrientFinset, hMemTetFinset]; simp [b₀']
            · dsimp only [b₀']; rw [hVertPtShell, Pi.single_eq_same]; norm_num
          · refine ⟨v₂, ?_, ?_⟩
            · rw [hOrientFinset, hMemTetFinset]; simp [v₂]
            · rw [hv2_pt, hEmbedSlot t ht _ r]
              exact hCh2Open fl.2.2 hfl_ch2 r hr
    · 
      rename_i r₀ r₁ hS
      obtain ⟨hCh1Ne, _, hCh1Open, hFl2Geom⟩ := hG14 t ht r₀ r₁ hS
      have hC10 := hSpec_t.2.2.2.2.2.2.2.2.2.1
      have hFl2Ne : (c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t).Nonempty := by
        obtain ⟨τ₁, hτ₁⟩ := hCh1Ne
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₁).1
        obtain ⟨τ₀, hτ₀_v0⟩ := (hC10 τ₁ hτ₁_real).1
        have hτ₀_f := (hMemVerts0 planes_t 2 τ₁ τ₀).mp hτ₀_v0
        refine ⟨(τ₀, τ₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact ⟨hτ₀_f.1, hτ₁, hτ₀_f.2.1, hτ₀_f.2.2⟩
      have hr₀_mem : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁_mem : c2aTetSlot t r₁ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀_mem
      let b₁ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁_mem
      have hb₀_val : b₀.val < S.card := by
        dsimp only [b₀, c2aEmbShell, S]
        exact ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin ⟨c2aTetSlot t r₀, hr₀_mem⟩).isLt
      have hb₁_val : b₁.val < S.card := by
        dsimp only [b₁, c2aEmbShell, S]
        exact ((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin ⟨c2aTetSlot t r₁, hr₁_mem⟩).isLt
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨fl, hfl⟩ := hFl2Ne
        exact List.ne_nil_of_mem (List.mem_map.mpr
          ⟨⟨fl, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl⟩), rfl⟩)
      · rw [List.map_map]
        refine List.Nodup.map_on (fun ⟨fl, hfl⟩ _ ⟨fl', hfl'⟩ _ hEqSet => ?_) (Finset.nodup_toList _)
        dsimp only [Function.comp] at hEqSet
        rw [hOrientFinset, hOrientFinset] at hEqSet
        have hfl_p := (Finset.mem_filter.mp hfl).2
        have hfl'_p := (Finset.mem_filter.mp hfl').2
        have hfl1_real : fl.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl_p.2.1).1
        have hfl'1_real : fl'.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl'_p.2.1).1
        have hfl1_rank : arrRank planes_t fl.2 = 1 := (Finset.mem_filter.mp hfl_p.2.1).2.1
        have hfl'1_rank : arrRank planes_t fl'.2 = 1 := (Finset.mem_filter.mp hfl'_p.2.1).2.1
        have hMemFree : ∀ (τ : ArrSign (zhRefTetPlanes M_grid ℒ t).length),
            τ ∈ [fl.1, fl.2] →
            ∃ τ' ∈ [fl'.1, fl'.2],
              arrPtSign planes_t (arrBary planes_t 2 τ) =
                arrPtSign planes_t (arrBary planes_t 2 τ') := by
          intro τ hτ_in
          let w_τ := zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ)
          have hw_τ : w_τ ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ :=
            hCandFl2 t ht r₀ r₁ hS fl hfl τ hτ_in
          let v_τ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w_τ) (hCandOmega w_τ hw_τ)
          have hv_in_lhs : v_τ ∈ zhTetFinset (b₀, b₁,
              c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)))
                (hCandOmega _ (hCandFl2 t ht r₀ r₁ hS fl hfl fl.1 (by simp))),
              c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
                (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2)))
                (hCandOmega _ (hCandFl2 t ht r₀ r₁ hS fl hfl fl.2 (by simp)))) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
            unfold zhTetFinset
            rcases hτ_in with rfl | rfl <;> simp [v_τ, w_τ]
          dsimp only [b₀, b₁] at hv_in_lhs
          rw [hEqSet] at hv_in_lhs
          have hv_val : S.card ≤ v_τ.val := by
            dsimp only [v_τ, c2aEmbOmega, S]; rw [Fin.val_natAdd]; omega
          have hv_ne_b0 : v_τ ≠ b₀ := fun hEq => by rw [hEq] at hv_val; omega
          have hv_ne_b1 : v_τ ≠ b₁ := fun hEq => by rw [hEq] at hv_val; omega
          rw [hMemTetFinset] at hv_in_lhs
          generalize_proofs at hv_in_lhs
          have hProj_vτ : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v_τ) =
              arrBary planes_t 2 τ := by
            dsimp only [v_τ]
            rw [hG9 w_τ hw_τ _, hProjEmbed t ht]
          rcases hv_in_lhs with hEq0 | hEq1 | hEq2 | hEq3
          · exact False.elim (hv_ne_b0 hEq0)
          · exact False.elim (hv_ne_b1 hEq1)
          · refine ⟨fl'.1, by simp, ?_⟩
            rw [← hProj_vτ, hEq2, hG9 _ (hCandFl2 t ht r₀ r₁ hS fl' hfl' fl'.1 (by simp)) _,
              hProjEmbed t ht]
          · refine ⟨fl'.2, by simp, ?_⟩
            rw [← hProj_vτ, hEq3, hG9 _ (hCandFl2 t ht r₀ r₁ hS fl' hfl' fl'.2 (by simp)) _,
              hProjEmbed t ht]
        have hSignId : ∀ τ ∈ arrRealizable planes_t 2,
            arrPtSign planes_t (arrBary planes_t 2 τ) = τ :=
          fun τ hτ => (hC10 τ hτ).2.2.1.2
        obtain ⟨τ'₀, hτ'₀_in, hEq0⟩ := hMemFree fl.1 (by simp)
        obtain ⟨τ'₁, hτ'₁_in, hEq1⟩ := hMemFree fl.2 (by simp)
        rw [hSignId fl.1 hfl_p.1] at hEq0
        rw [hSignId fl.2 hfl1_real] at hEq1
        have hMatch0 : fl.1 = fl'.1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'₀_in
          rcases hτ'₀_in with rfl | rfl
          · exact hEq0.trans (hSignId fl'.1 hfl'_p.1)
          · exfalso
            have h := hEq0.trans (hSignId fl'.2 hfl'1_real)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl_p.2.2.1, hfl'1_rank] at hr; omega
        have hMatch1 : fl.2 = fl'.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ'₁_in
          rcases hτ'₁_in with rfl | rfl
          · exfalso
            have h := hEq1.trans (hSignId fl'.1 hfl'_p.1)
            have hr := congrArg (arrRank planes_t) h
            rw [hfl1_rank, hfl'_p.2.2.1] at hr; omega
          · exact hEq1.trans (hSignId fl'.2 hfl'1_real)
        exact Subtype.ext (Prod.ext hMatch0 hMatch1)
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
        dsimp only
        generalize_proofs hp0 hp1
        let b₀' := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀_mem
        let b₁' := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁_mem
        let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp0
        let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp1
        have hGeom := hFl2Geom fl hfl
        have hfl_ch1 : fl.2 ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          (Finset.mem_filter.mp hfl).2.2.1
        have hv0_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₀ =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1) :=
          hG9 _ (hCandFl2 t ht r₀ r₁ hS fl hfl fl.1 (by simp)) hp0
        have hv1_pt : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₁ =
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2) :=
          hG9 _ (hCandFl2 t ht r₀ r₁ hS fl hfl fl.2 (by simp)) hp1
        have hProjB0 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀') =
            c2aStdCorner r₀ := by
          dsimp [b₀']; rw [hVertPtShell, hProjCorner t ht]
        have hProjB1 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₁') =
            c2aStdCorner r₁ := by
          dsimp [b₁']; rw [hVertPtShell, hProjCorner t ht]
        have hDetNe := hOrientDet
          (fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q))
          (c2aStdCorner r₀) (c2aStdCorner r₁)
          (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2)
          (b₀', b₁', v₀, v₁)
          hProjB0 hProjB1
          (by rw [hv0_pt, hProjEmbed t ht])
          (by rw [hv1_pt, hProjEmbed t ht])
          hGeom.2.2
        refine ⟨hDetCard4
          (fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q)) _ hDetNe,
          ?_, hDetNe, ?_⟩
        · intro q hq
          rw [hOrientFinset, hMemTetFinset] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hVertPtShell]
            exact hPiSingleInSimplex _ _ (hSlotMem t r₀)
          · rw [hVertPtShell]
            exact hPiSingleInSimplex _ _ (hSlotMem t r₁)
          · rw [hv0_pt]; exact hEmbedInSimplex t _ hGeom.1.1
          · rw [hv1_pt]; exact hEmbedInSimplex t _ hGeom.2.1.1
        · intro r
          by_cases hr0 : r = r₀
          · subst hr0
            refine ⟨b₀', ?_, ?_⟩
            · rw [hOrientFinset, hMemTetFinset]; simp [b₀']
            · dsimp only [b₀']; rw [hVertPtShell, Pi.single_eq_same]; norm_num
          · by_cases hr1 : r = r₁
            · subst hr1
              refine ⟨b₁', ?_, ?_⟩
              · rw [hOrientFinset, hMemTetFinset]; simp [b₁']
              · dsimp only [b₁']; rw [hVertPtShell, Pi.single_eq_same]; norm_num
            · refine ⟨v₁, ?_, ?_⟩
              · rw [hOrientFinset, hMemTetFinset]; simp [v₁]
              · rw [hv1_pt, hEmbedSlot t ht _ r]
                exact hCh1Open fl.2 hfl_ch1 r hr0 hr1
    · 
      let mOld := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ
      refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, ?_⟩
      intro t' ht'
      rw [List.mem_singleton] at ht'
      subst ht'
      have hDetNe : det3Vec
          (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 mOld t).2.1) -
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 mOld t).1))
          (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 mOld t).2.2.1) -
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 mOld t).1))
          (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 mOld t).2.2.2) -
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefMapTet4 mOld t).1)) ≠ 0 := by
        dsimp only [zhRefMapTet4]
        have h0 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (mOld t.1)) =
            c2aStdCorner 0 := by
          rw [hVertPtOld]; exact hProjCorner t ht 0
        have h1 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (mOld t.2.1)) =
            c2aStdCorner 1 := by
          rw [hVertPtOld]; exact hProjCorner t ht 1
        have h2 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (mOld t.2.2.1)) =
            c2aStdCorner 2 := by
          rw [hVertPtOld]; exact hProjCorner t ht 2
        have h3 : c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (mOld t.2.2.2)) =
            c2aStdCorner 3 := by
          rw [hVertPtOld]; exact hProjCorner t ht 3
        rw [h0, h1, h2, h3]
        simp [det3Vec, c2aStdCorner, BraidClosure.mkR3]
      refine ⟨hDetCard4
        (fun q => c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q))
        (zhRefMapTet4 mOld t) hDetNe, ?_, hDetNe, ?_⟩
      · intro q hq
        rw [hMemTetFinset] at hq
        dsimp only [zhRefMapTet4] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hVertPtOld]; exact hPiSingleInSimplex _ _ (hSlotMem t 0)
        · rw [hVertPtOld]; exact hPiSingleInSimplex _ _ (hSlotMem t 1)
        · rw [hVertPtOld]; exact hPiSingleInSimplex _ _ (hSlotMem t 2)
        · rw [hVertPtOld]; exact hPiSingleInSimplex _ _ (hSlotMem t 3)
      · intro r
        refine ⟨mOld (c2aTetSlot t r), ?_, ?_⟩
        · rw [hMemTetFinset]; fin_cases r <;> simp [zhRefMapTet4, c2aTetSlot, mOld]
        · rw [hVertPtOld, Pi.single_eq_same]; norm_num

  have hMemTetsIff : ∀ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
      t' ∈ K'.tets ↔ ∃ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht := by
    intro t'
    let t0 : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) ×
             Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) ×
             Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) ×
             Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) := t'
    change t0 ∈ K₁.tets.attach.flatMap (fun ⟨t, ht⟩ => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht) ↔
      ∃ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        t0 ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨t, ht⟩, _, ht'⟩; exact ⟨t, ht, ht'⟩
    · rintro ⟨t, ht, ht'⟩; exact ⟨⟨t, ht⟩, List.mem_attach _ ⟨t, ht⟩, ht'⟩

  have hEmitGeom : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      ∀ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
        (zhTetFinset t').card = 4 ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t) ∧
        det3Vec
          (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.1) -
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1))
          (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.2.1) -
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1))
          (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.2.2) -
            c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1)) ≠ 0 := by
    intro t ht t' ht'
    obtain ⟨hCard, hSubV, hDet, _⟩ := (hEmitLocal t ht).2.2 t' ht'
    exact ⟨hCard, hIotaSubSimplex _ _ hSubV, hDet⟩

  have hTetsNe : K'.tets ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ hNe_K₁
    obtain ⟨t', ht'⟩ := List.exists_mem_of_ne_nil _ (hEmitLocal t₀ ht₀).1
    exact List.ne_nil_of_mem ((hMemTetsIff t').mpr ⟨t₀, ht₀, ht'⟩)

  have hCard4_K' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    obtain ⟨t, ht, ht'_em⟩ := (hMemTetsIff t').mp ht'
    exact (hEmitGeom t ht t' ht'_em).1

  have hParentSub : ∀ t' ∈ K'.tets,
      ∃ t ∈ K₁.tets,
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t' ht'
    obtain ⟨t, ht, ht'_em⟩ := (hMemTetsIff t').mp ht'
    exact ⟨t, ht, (hEmitGeom t ht t' ht'_em).2.1⟩

  have hNodup_K' : (K'.tets.map zhTetFinset).Nodup := by
    have hNodup_tets1 : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K₁
    have hInjOn_tet1 := (List.nodup_map_iff_inj_on hNodup_tets1).mp hNodup_K₁
    change (K₁.tets.attach.flatMap
      (fun ⟨t, ht⟩ => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht)).map zhTetFinset |>.Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun ⟨t, ht⟩ _ => (hEmitLocal t ht).2.1, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne hNodup_tets1.attach ?_
    rintro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hne S₀ hS₁ hS₂
    apply hne
    rcases List.mem_map.mp hS₁ with ⟨t₁', ht₁', hEq₁⟩
    rcases List.mem_map.mp hS₂ with ⟨t₂', ht₂', hEq₂⟩
    have hLoc₁ := (hEmitLocal t₁ ht₁).2.2 t₁' ht₁'
    have hLoc₂ := (hEmitLocal t₂ ht₂).2.2 t₂' ht₂'
    have hFinEq : zhTetFinset t₁ = zhTetFinset t₂ := by
      ext j
      have hChar₁ : j ∈ zhTetFinset t₁ ↔
          ∃ q ∈ S₀, 0 < c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q j := by
        constructor
        · intro hj
          rw [← hSlotImg t₁] at hj
          rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
          obtain ⟨q, hq, hpos⟩ := hLoc₁.2.2.2 r
          exact ⟨q, hEq₁ ▸ hq, hpos⟩
        · rintro ⟨q, hq, hpos⟩
          by_contra hj
          have h0 := (hLoc₁.2.1 q (hEq₁.symm ▸ hq)).2.2 j hj
          linarith
      have hChar₂ : j ∈ zhTetFinset t₂ ↔
          ∃ q ∈ S₀, 0 < c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q j := by
        constructor
        · intro hj
          rw [← hSlotImg t₂] at hj
          rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
          obtain ⟨q, hq, hpos⟩ := hLoc₂.2.2.2 r
          exact ⟨q, hEq₂ ▸ hq, hpos⟩
        · rintro ⟨q, hq, hpos⟩
          by_contra hj
          have h0 := (hLoc₂.2.1 q (hEq₂.symm ▸ hq)).2.2 j hj
          linarith
      exact hChar₁.trans hChar₂.symm
    exact Subtype.ext (hInjOn_tet1 t₁ ht₁ t₂ ht₂ hFinEq)

  
  
  
  have hLiftComb : ∀ {m : ℕ} (s' : Finset (Fin K'.n))
      (q : Fin m → Fin K'.n) (c : Fin m → ℝ),
      (∀ k : Fin m, 0 ≤ c k) →
      (∑ k : Fin m, c k = 1) →
      (∀ k : Fin m, c k = 0 ∨ q k ∈ s') →
      let z' : Fin K'.n → ℝ := ∑ k : Fin m, c k • Pi.single (q k) (1 : ℝ)
      z' ∈ zhSimplexCarrier K'.n s' ∧
      ι_ref z' = ∑ k : Fin m, c k • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q k) := by
    intro m s' q c hc_nonneg hc_sum hq_mem
    dsimp only
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hc_nonneg k) (hPiSingleNonneg (q k) v)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      exact hc_sum
    · intro v hv
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases hq_mem k with hck0 | hqin
      · rw [hck0, zero_mul]
      · have hne : v ≠ q k := fun hEq => hv (hEq ▸ hqin)
        rw [hPiSingleNe (q k) v hne, mul_zero]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hIotaRefSingle]

  have hEmitSurj : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        ∃ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
          w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') := by
    intro t ht w hw
    obtain ⟨hu_std, hu_emb, hu_bary⟩ := hSimplexToStd t ht w hw
    let u := c2aTetCoordProj t w
    have hu_bary_nonneg : ∀ r : Fin 4, 0 ≤ c2aStdBary u r := (hStdTetIff u).mp hu_std
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hSpec_t := hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
    unfold c2aEmitTet
    dsimp only
    split
    · 
      rename_i hS
      let K_t := zhRefTetComb M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      let emb_t := c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS
      obtain ⟨hChNe, hChProps, hCover, _⟩ := hG12 t ht hS
      have hC21 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_t hChNe
        (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
      have hu_img : u ∈ K_t.geomMap '' K_t.carrier := by
        change u ∈ (arrBuildCombMan3 planes_t 2 ch_t).geomMap ''
          (arrBuildCombMan3 planes_t 2 ch_t).carrier
        rw [hC21.2.2.2.2.2.2.2.2.2.1, hCover]
        exact hu_std
      rcases hu_img with ⟨z_loc, ⟨s_loc, hs_loc, hz_loc⟩, hgeom_eq⟩
      let t' := zhRefMapTet4 emb_t s_loc
      refine ⟨t', List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩, ?_⟩
      have hq_mem : ∀ k : Fin K_t.n, z_loc k = 0 ∨ emb_t k ∈ zhTetFinset t' := by
        intro k
        by_cases hk : k ∈ tetFinset s_loc
        · right
          rw [hMemCombTetFinset] at hk
          rcases hk with rfl | rfl | rfl | rfl <;>
            { rw [hMemTetFinset]; simp [t', zhRefMapTet4] }
        · left; exact hz_loc.2.2 k hk
      obtain ⟨hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') emb_t z_loc
        hz_loc.1 hz_loc.2.1 hq_mem
      refine ⟨_, hz'_mem, ?_⟩
      rw [hz'_iota]
      have hVertEmb : ∀ k : Fin K_t.n,
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb_t k) =
            zhStdTetEmbed K₁.n t (K_t.pos k) := by
        intro k
        have hw_k : zhStdTetEmbed K₁.n t (K_t.pos k) ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hS]
          exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
        exact hG9 _ hw_k _
      calc ∑ k : Fin K_t.n, z_loc k • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (emb_t k)
          = ∑ k : Fin K_t.n, z_loc k • zhStdTetEmbed K₁.n t (K_t.pos k) :=
            Finset.sum_congr rfl fun k _ => by rw [hVertEmb k]
        _ = zhStdTetEmbed K₁.n t (∑ k : Fin K_t.n, z_loc k • K_t.pos k) :=
            (hEmbedAff t z_loc K_t.pos hz_loc.2.1).symm
        _ = zhStdTetEmbed K₁.n t (K_t.geomMap z_loc) := rfl
        _ = zhStdTetEmbed K₁.n t u := by rw [hgeom_eq]
        _ = w := hu_emb
    · 
      rename_i r₀ hS
      obtain ⟨hCh2Ne, hCh2Cover, _, _⟩ := hG13 t ht r₀ hS
      have hr₀_mem : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀_mem
      let lam₀ : ℝ := c2aStdBary u r₀
      have hlam0_nonneg : 0 ≤ lam₀ := hu_bary_nonneg r₀
      have hlam0_le : lam₀ ≤ 1 := by
        have hle := Finset.single_le_sum (fun r _ => hu_bary_nonneg r) (Finset.mem_univ r₀)
        rwa [hStdBarySum u] at hle
      rcases lt_or_eq_of_le hlam0_le with hlam0_lt | hlam0_eq
      · 
        let d : ℝ := 1 - lam₀
        have hd_pos : 0 < d := by dsimp [d]; linarith
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        let q : R3 := d⁻¹ • u + (-lam₀ * d⁻¹) • c2aStdCorner r₀
        have hq_eq_sum : q = ∑ k : Fin 2, (![d⁻¹, -lam₀ * d⁻¹] k) • (![u, c2aStdCorner r₀] k) := by
          rw [Fin.sum_univ_two]; rfl
        have hc2_sum : ∑ k : Fin 2, (![d⁻¹, -lam₀ * d⁻¹] : Fin 2 → ℝ) k = 1 := by
          rw [Fin.sum_univ_two]; dsimp [d]; field_simp; ring
        have hq_bary : ∀ r : Fin 4,
            c2aStdBary q r = d⁻¹ * c2aStdBary u r + (-lam₀ * d⁻¹) * c2aStdBary (c2aStdCorner r₀) r := by
          intro r
          rw [hq_eq_sum, hBaryAff _ _ r hc2_sum, Fin.sum_univ_two]; rfl
        have hq_F2 : q ∈ {x ∈ stdTetSet3 | c2aStdBary x r₀ = 0} := by
          refine ⟨(hStdTetIff q).mpr fun r => ?_, ?_⟩
          · rw [hq_bary r]
            by_cases hr : r = r₀
            · subst hr; rw [hCornerBary, if_pos rfl]; dsimp [lam₀]; ring_nf; norm_num
            · rw [hCornerBary, if_neg hr, mul_zero, add_zero]
              exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (hu_bary_nonneg r)
          · rw [hq_bary r₀, hCornerBary, if_pos rfl]; dsimp [lam₀]; ring
        have hu_decomp : lam₀ • c2aStdCorner r₀ + d • q = u := by
          ext i
          simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [d]; field_simp; ring
        have hq_union : q ∈ ⋃ τ₂ ∈ c2aCh2 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
            arrClosedFace planes_t 2 τ₂ := by
          rw [hCh2Cover]; exact hq_F2
        rw [Set.mem_iUnion₂] at hq_union
        obtain ⟨τ₂, hτ₂_ch2, hq_face⟩ := hq_union
        have hτ₂_f := Finset.mem_filter.mp hτ₂_ch2
        have hBary2_cube : arrBary planes_t 2 τ₂ ∈ openCube3 2 :=
          hSubOpenCube2 hτ₂_f.2.2.1
        have hC20 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_f.1 hτ₂_f.2.1 hBary2_cube
        obtain ⟨τ₃, hτ₃_filt⟩ := Finset.card_pos.mp (by rw [hC20]; decide)
        have hτ₃_f := (hMemClassFilter _ _ τ₃).mp hτ₃_filt
        have hC21 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 {τ₃}
          (Finset.singleton_nonempty τ₃)
          (fun τ hτ => by rw [Finset.mem_singleton] at hτ; subst hτ; exact ⟨hτ₃_f.1, hτ₃_f.2.1⟩)
        let K_c := arrBuildCombMan3 planes_t 2 {τ₃}
        have hτ₂_act : τ₂ ∈ arrActiveVerts planes_t 2 {τ₃} :=
          (hC21.1 τ₂).mpr ⟨hτ₂_f.1, τ₃, Finset.mem_singleton_self τ₃, hτ₃_f.2.2⟩
        have hFaceTri := hC21.2.2.2.2.2.2.2.2.2.2.2.2.2 τ₂ hτ₂_act hτ₂_f.2.1
        rw [hFaceTri] at hq_face
        obtain ⟨f, hf_card, ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hR0, hR1, hLe01, hLe12, hf_img⟩,
          z_f, hz_f, hzf_geom⟩ := hq_face
        have hτ₀_real : τ₀ ∈ arrRealizable planes_t 2 := ((hC21.1 τ₀).mp hτ₀_act).1
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := ((hC21.1 τ₁).mp hτ₁_act).1
        have hfl_mem : (τ₀, τ₁, τ₂) ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hτ₀_real, hτ₁_real, hτ₂_ch2, hR0, hR1, hLe01, hLe12⟩
        have h0_im : τ₀ ∈ f.image (arrVertOf planes_t 2 {τ₃}) := by rw [hf_img]; simp
        have h1_im : τ₁ ∈ f.image (arrVertOf planes_t 2 {τ₃}) := by rw [hf_img]; simp
        have h2_im : τ₂ ∈ f.image (arrVertOf planes_t 2 {τ₃}) := by rw [hf_img]; simp
        rcases Finset.mem_image.mp h0_im with ⟨i₀, hi₀_f, hi₀_eq⟩
        rcases Finset.mem_image.mp h1_im with ⟨i₁, hi₁_f, hi₁_eq⟩
        rcases Finset.mem_image.mp h2_im with ⟨i₂, hi₂_f, hi₂_eq⟩
        have hi01 : i₀ ≠ i₁ := fun h => by
          have hr := congrArg (arrRank planes_t ∘ arrVertOf planes_t 2 {τ₃}) h
          dsimp at hr; rw [hi₀_eq, hi₁_eq, hR0, hR1] at hr; omega
        have hi02 : i₀ ≠ i₂ := fun h => by
          have hr := congrArg (arrRank planes_t ∘ arrVertOf planes_t 2 {τ₃}) h
          dsimp at hr; rw [hi₀_eq, hi₂_eq, hR0, hτ₂_f.2.1] at hr; omega
        have hi12 : i₁ ≠ i₂ := fun h => by
          have hr := congrArg (arrRank planes_t ∘ arrVertOf planes_t 2 {τ₃}) h
          dsimp at hr; rw [hi₁_eq, hi₂_eq, hR1, hτ₂_f.2.1] at hr; omega
        have hf_eq : f = {i₀, i₁, i₂} := by
          have hsub : ({i₀, i₁, i₂} : Finset (Fin K_c.n)) ⊆ f := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({i₀, i₁, i₂} : Finset (Fin K_c.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hi01, hi02]),
              Finset.card_insert_of_notMem (by simp [hi12]), Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hzf_sum3 : z_f i₀ + z_f i₁ + z_f i₂ = 1 := by
          have h1 : ∑ i ∈ f, z_f i = ∑ i : Fin K_c.n, z_f i :=
            Finset.sum_subset (Finset.subset_univ f) fun i _ hi => hz_f.2.2 i hi
          rw [hf_eq, Finset.sum_insert (by simp [hi01, hi02]),
            Finset.sum_insert (by simp [hi12]), Finset.sum_singleton, ← add_assoc] at h1
          exact h1.trans hz_f.2.1
        have hq_comb : z_f i₀ • arrBary planes_t 2 τ₀ +
            z_f i₁ • arrBary planes_t 2 τ₁ +
            z_f i₂ • arrBary planes_t 2 τ₂ = q := by
          rw [← hzf_geom]
          change _ = ∑ i : Fin K_c.n, z_f i • K_c.pos i
          have h1 : ∑ i : Fin K_c.n, z_f i • K_c.pos i = ∑ i ∈ f, z_f i • K_c.pos i :=
            (Finset.sum_subset (Finset.subset_univ f) fun i _ hi => by
              rw [hz_f.2.2 i hi, zero_smul]).symm
          rw [h1, hf_eq, Finset.sum_insert (by simp [hi01, hi02]),
            Finset.sum_insert (by simp [hi12]), Finset.sum_singleton, ← add_assoc]
          have hp0 : K_c.pos i₀ = arrBary planes_t 2 τ₀ := by
            rw [(hC21.2.2.2.1 i₀).2, hi₀_eq]
          have hp1 : K_c.pos i₁ = arrBary planes_t 2 τ₁ := by
            rw [(hC21.2.2.2.1 i₁).2, hi₁_eq]
          have hp2 : K_c.pos i₂ = arrBary planes_t 2 τ₂ := by
            rw [(hC21.2.2.2.1 i₂).2, hi₂_eq]
          rw [hp0, hp1, hp2]
        let fl := (τ₀, τ₁, τ₂)
        refine ⟨_, List.mem_map.mpr ⟨⟨fl, hfl_mem⟩,
          Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl_mem⟩), rfl⟩, ?_⟩
        let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
          (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)))
          (hCandOmega _ (hCandFl3 t ht r₀ hS fl hfl_mem fl.1 (by simp)))
        let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
          (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.1)))
          (hCandOmega _ (hCandFl3 t ht r₀ hS fl hfl_mem fl.2.1 (by simp)))
        let v₂ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
          (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.2)))
          (hCandOmega _ (hCandFl3 t ht r₀ hS fl hfl_mem fl.2.2 (by simp)))
        let t' := c2aOrientInStd (c2aStdCorner r₀)
          (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)
          (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.1)
          (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.2)
          (b₀, v₀, v₁, v₂)
        let q4 : Fin 4 → Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) := ![b₀, v₀, v₁, v₂]
        let c4 : Fin 4 → ℝ := ![lam₀, d * z_f i₀, d * z_f i₁, d * z_f i₂]
        have hc4_nonneg : ∀ k : Fin 4, 0 ≤ c4 k := by
          intro k
          fin_cases k
          · exact hlam0_nonneg
          · exact mul_nonneg hd_pos.le (hz_f.1 i₀)
          · exact mul_nonneg hd_pos.le (hz_f.1 i₁)
          · exact mul_nonneg hd_pos.le (hz_f.1 i₂)
        have hc4_sum : ∑ k : Fin 4, c4 k = 1 := by
          rw [Fin.sum_univ_four]
          change lam₀ + d * z_f i₀ + d * z_f i₁ + d * z_f i₂ = 1
          calc lam₀ + d * z_f i₀ + d * z_f i₁ + d * z_f i₂
              = lam₀ + d * (z_f i₀ + z_f i₁ + z_f i₂) := by ring
            _ = lam₀ + (1 - lam₀) * 1 := by rw [hzf_sum3]
            _ = 1 := by ring
        have hq4_mem : ∀ k : Fin 4, c4 k = 0 ∨ q4 k ∈ zhTetFinset t' := by
          intro k
          right
          dsimp only [t']
          rw [hOrientFinset, hMemTetFinset]
          fin_cases k <;> simp [q4]
        obtain ⟨hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') q4 c4
          hc4_nonneg hc4_sum hq4_mem
        refine ⟨_, hz'_mem, ?_⟩
        rw [hz'_iota]
        let p4 : Fin 4 → R3 :=
          ![c2aStdCorner r₀, arrBary planes_t 2 τ₀, arrBary planes_t 2 τ₁, arrBary planes_t 2 τ₂]
        have hVert4 : ∀ k : Fin 4,
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q4 k) = zhStdTetEmbed K₁.n t (p4 k) := by
          intro k
          fin_cases k
          · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ = zhStdTetEmbed K₁.n t (c2aStdCorner r₀)
            dsimp only [b₀]; rw [hVertPtShell, hEmbedCorner]
          · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₀ =
              zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)
            exact hG9 _ (hCandFl3 t ht r₀ hS fl hfl_mem fl.1 (by simp)) _
          · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₁ =
              zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.1)
            exact hG9 _ (hCandFl3 t ht r₀ hS fl hfl_mem fl.2.1 (by simp)) _
          · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₂ =
              zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2.2)
            exact hG9 _ (hCandFl3 t ht r₀ hS fl hfl_mem fl.2.2 (by simp)) _
        simp_rw [hVert4, ← hEmbedAff t c4 p4 hc4_sum]
        have hp4_comb : ∑ k : Fin 4, c4 k • p4 k = u := by
          rw [Fin.sum_univ_four]
          dsimp [c4, p4]
          calc lam₀ • c2aStdCorner r₀ + (d * z_f i₀) • arrBary planes_t 2 τ₀ +
                (d * z_f i₁) • arrBary planes_t 2 τ₁ + (d * z_f i₂) • arrBary planes_t 2 τ₂
              = lam₀ • c2aStdCorner r₀ + d • (z_f i₀ • arrBary planes_t 2 τ₀ +
                  z_f i₁ • arrBary planes_t 2 τ₁ + z_f i₂ • arrBary planes_t 2 τ₂) := by
                simp only [mul_smul, smul_add, add_assoc]
            _ = lam₀ • c2aStdCorner r₀ + d • q := by rw [hq_comb]
            _ = u := hu_decomp
        rw [hp4_comb]
        exact hu_emb
      · 
        have hC15 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [planes_t] at hC15
        obtain ⟨τ₂, hτ₂⟩ := hCh2Ne
        have hτ₂_f := Finset.mem_filter.mp hτ₂
        obtain ⟨τ₁, hτ₁_real, hLt12, hRank1⟩ := hC15 τ₂ hτ₂_f.1 (by omega)
        obtain ⟨τ₀, hτ₀_real, hLt01, hRank0⟩ := hC15 τ₁ hτ₁_real (by omega)
        let fl := (τ₀, τ₁, τ₂)
        have hfl_mem : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hτ₀_real, hτ₁_real, hτ₂, by dsimp [fl]; omega, by dsimp [fl]; omega, hLt01.1, hLt12.1⟩
        refine ⟨_, List.mem_map.mpr ⟨⟨fl, hfl_mem⟩,
          Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl_mem⟩), rfl⟩, ?_⟩
        let b₀_K : Fin K'.n := b₀
        refine ⟨Pi.single b₀_K (1 : ℝ), ?_, ?_⟩
        · refine hPiSingleInSimplex _ b₀_K ?_
          change b₀ ∈ zhTetFinset _
          dsimp only
          generalize_proofs
          rw [hOrientFinset, hMemTetFinset]
          simp [b₀]
        · rw [hIotaRefSingle]
          dsimp [b₀_K, b₀]
          rw [hVertPtShell, ← hEmbedCorner t r₀, ← hu_emb, hEmbedSum, hEmbedSum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r = r₀
          · subst hr; rw [hCornerBary, if_pos rfl]; dsimp [lam₀] at hlam0_eq; rw [hlam0_eq]
          · rw [hCornerBary, if_neg hr]
            have hsub : ({r₀, r} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun s _ _ => hu_bary_nonneg s)
            rw [Finset.sum_pair (Ne.symm hr), hStdBarySum u] at hle
            have h0 : c2aStdBary u r = 0 := by linarith [hu_bary_nonneg r]
            rw [h0]
    · 
      rename_i r₀ r₁ hS
      obtain ⟨hCh1Ne, hCh1Cover, _, _⟩ := hG14 t ht r₀ r₁ hS
      have hC10 := hSpec_t.2.2.2.2.2.2.2.2.2.1
      have hC11 := hSpec_t.2.2.2.2.2.2.2.2.2.2.1
      have hC17 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hr01 : r₀ ≠ r₁ := by
        have hnd : (c2aSSlots K₁ v_r2_1 v_r3_1 t).Nodup :=
          (List.nodup_finRange 4).filter _
        rw [hS] at hnd
        exact fun hEq => (List.nodup_cons.mp hnd).1 (by simp [hEq])
      have hr₀_mem : c2aTetSlot t r₀ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁_mem : c2aTetSlot t r₁ ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀_mem
      let b₁ := c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁_mem
      let lam₀ : ℝ := c2aStdBary u r₀
      let lam₁ : ℝ := c2aStdBary u r₁
      let lamS : ℝ := lam₀ + lam₁
      have hlam0_nonneg : 0 ≤ lam₀ := hu_bary_nonneg r₀
      have hlam1_nonneg : 0 ≤ lam₁ := hu_bary_nonneg r₁
      have hlamS_le : lamS ≤ 1 := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({r₀, r₁} : Finset (Fin 4))) (fun s _ _ => hu_bary_nonneg s)
        rw [Finset.sum_pair hr01, hStdBarySum u] at hle
        exact hle
      rcases lt_or_eq_of_le hlamS_le with hlamS_lt | hlamS_eq
      · 
        let d : ℝ := 1 - lamS
        have hd_pos : 0 < d := by dsimp [d]; linarith
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        let q : R3 :=
          d⁻¹ • u + (-lam₀ * d⁻¹) • c2aStdCorner r₀ + (-lam₁ * d⁻¹) • c2aStdCorner r₁
        have hq_eq_sum : q = ∑ k : Fin 3,
            (![d⁻¹, -lam₀ * d⁻¹, -lam₁ * d⁻¹] k) •
              (![u, c2aStdCorner r₀, c2aStdCorner r₁] k) := by
          rw [Fin.sum_univ_three]; simp [q, add_assoc]
        have hc3_sum : ∑ k : Fin 3, (![d⁻¹, -lam₀ * d⁻¹, -lam₁ * d⁻¹] : Fin 3 → ℝ) k = 1 := by
          rw [Fin.sum_univ_three]
          change d⁻¹ + -lam₀ * d⁻¹ + -lam₁ * d⁻¹ = 1
          calc d⁻¹ + -lam₀ * d⁻¹ + -lam₁ * d⁻¹
              = (1 - (lam₀ + lam₁)) * d⁻¹ := by ring
            _ = d * d⁻¹ := rfl
            _ = 1 := mul_inv_cancel₀ hd_ne
        have hq_bary : ∀ r : Fin 4,
            c2aStdBary q r = d⁻¹ * c2aStdBary u r +
              (-lam₀ * d⁻¹) * c2aStdBary (c2aStdCorner r₀) r +
              (-lam₁ * d⁻¹) * c2aStdBary (c2aStdCorner r₁) r := by
          intro r
          rw [hq_eq_sum, hBaryAff _ _ r hc3_sum, Fin.sum_univ_three]
          simp [add_assoc]
        have hq_E1 : q ∈ {x ∈ stdTetSet3 | c2aStdBary x r₀ = 0 ∧ c2aStdBary x r₁ = 0} := by
          have hr0_zero : c2aStdBary q r₀ = 0 := by
            rw [hq_bary r₀, hCornerBary, if_pos rfl, hCornerBary, if_neg hr01]
            dsimp [lam₀]; ring
          have hr1_zero : c2aStdBary q r₁ = 0 := by
            rw [hq_bary r₁, hCornerBary, if_neg hr01.symm, hCornerBary, if_pos rfl]
            dsimp [lam₁]; ring
          refine ⟨(hStdTetIff q).mpr fun r => ?_, hr0_zero, hr1_zero⟩
          by_cases h0 : r = r₀
          · subst h0; linarith
          · by_cases h1 : r = r₁
            · subst h1; linarith
            · rw [hq_bary r, hCornerBary, if_neg h0, hCornerBary, if_neg h1]
              simp only [mul_zero, add_zero]
              exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (hu_bary_nonneg r)
        have hu_decomp : lam₀ • c2aStdCorner r₀ + lam₁ • c2aStdCorner r₁ + d • q = u := by
          ext i
          dsimp only [q]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc lam₀ * (c2aStdCorner r₀) i + lam₁ * (c2aStdCorner r₁) i +
                d * (d⁻¹ * u i + -lam₀ * d⁻¹ * (c2aStdCorner r₀) i + -lam₁ * d⁻¹ * (c2aStdCorner r₁) i)
              = (d * d⁻¹) * u i + lam₀ * (1 - d * d⁻¹) * (c2aStdCorner r₀) i +
                  lam₁ * (1 - d * d⁻¹) * (c2aStdCorner r₁) i := by ring
            _ = 1 * u i + lam₀ * (1 - 1) * (c2aStdCorner r₀) i +
                  lam₁ * (1 - 1) * (c2aStdCorner r₁) i := by rw [mul_inv_cancel₀ hd_ne]
            _ = u i := by ring
        have hq_union : q ∈ ⋃ τ₁ ∈ c2aCh1 K₁ v_r2_1 v_r3_1 M_grid ℒ t,
            arrClosedFace planes_t 2 τ₁ := by
          rw [hCh1Cover]; exact hq_E1
        rw [Set.mem_iUnion₂] at hq_union
        obtain ⟨τ₁, hτ₁_ch1, hq_face⟩ := hq_union
        have hτ₁_f := Finset.mem_filter.mp hτ₁_ch1
        obtain ⟨ν_a, ν_b, hν_ne, hV0_eq⟩ := Finset.card_eq_two.mp (hC17 τ₁ hτ₁_f.1 hτ₁_f.2.1)
        have hνa_mem : ν_a ∈ arrVerts0 planes_t 2 τ₁ := by rw [hV0_eq]; simp
        have hνb_mem : ν_b ∈ arrVerts0 planes_t 2 τ₁ := by rw [hV0_eq]; simp
        have hνa_f := (hMemVerts0 planes_t 2 τ₁ ν_a).mp hνa_mem
        have hνb_f := (hMemVerts0 planes_t 2 τ₁ ν_b).mp hνb_mem
        have hRepEq : ∀ ν : ArrSign planes_t.length,
            ν ∈ arrRealizable planes_t 2 → arrRank planes_t ν = 0 →
            arrRepPt planes_t 2 ν = arrBary planes_t 2 ν := by
          intro ν hν_real hν_r0
          have hne_rel : (arrRelInt planes_t 2 ν).Nonempty := (Finset.mem_filter.mp hν_real).2
          have hrep_in : arrRepPt planes_t 2 ν ∈ arrRelInt planes_t 2 ν := by
            unfold arrRepPt
            rw [dif_pos hne_rel]
            exact Classical.choose_spec hne_rel
          rw [(hC11 ν hν_real hν_r0).1, Set.mem_singleton_iff] at hrep_in
          exact hrep_in
        let x_a := arrBary planes_t 2 ν_a
        let x_b := arrBary planes_t 2 ν_b
        let u₁ := arrBary planes_t 2 τ₁
        have hu1_mid : u₁ = (2 : ℝ)⁻¹ • (x_a + x_b) := by
          dsimp [u₁, arrBary]
          rw [hV0_eq, Finset.card_pair hν_ne, Finset.sum_pair hν_ne,
            hRepEq ν_a hνa_f.1 hνa_f.2.1, hRepEq ν_b hνb_f.1 hνb_f.2.1]
          norm_num [x_a, x_b]
        have hq_seg : q ∈ segment ℝ x_a x_b := by
          rw [(hC10 τ₁ hτ₁_f.1).2.1, hV0_eq] at hq_face
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
            Set.image_singleton, hRepEq ν_a hνa_f.1 hνa_f.2.1,
            hRepEq ν_b hνb_f.1 hνb_f.2.1, convexHull_pair] at hq_face
          exact hq_face
        rw [segment_eq_image ℝ x_a x_b] at hq_seg
        rcases hq_seg with ⟨θ, ⟨hθ0, hθ1⟩, hq_θ⟩
        have hLiftHalf : ∀ (ν : ArrSign planes_t.length) (c_v c_m : ℝ),
            ν ∈ arrRealizable planes_t 2 →
            arrRank planes_t ν = 0 →
            arrSignLe ν τ₁ →
            0 ≤ c_v → 0 ≤ c_m → c_v + c_m = 1 →
            c_v • arrBary planes_t 2 ν + c_m • u₁ = q →
            ∃ t' ∈ (c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t).attach.toList.map (fun ⟨fl, hfl⟩ =>
              let u₀ := arrBary planes_t 2 fl.1
              let u₁' := arrBary planes_t 2 fl.2
              let w₀ := zhStdTetEmbed K₁.n t u₀
              let w₁ := zhStdTetEmbed K₁.n t u₁'
              have hw_mem : ∀ w ∈ [w₀, w₁], w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
                intro w hw_in
                refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
                simp only [hS]
                exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
              let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₀)
                (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀, hw_mem w₀ (by simp), rfl⟩))
              let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w₁)
                (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁, hw_mem w₁ (by simp), rfl⟩))
              c2aOrientInStd (c2aStdCorner r₀) (c2aStdCorner r₁) u₀ u₁' (b₀, b₁, v₀, v₁)),
              w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') := by
          intro ν c_v c_m hν_r hν_0 hν_le hcv0 hcm0 hcvm_sum hq_half
          let fl := (ν, τ₁)
          have hfl_mem : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν_r, hτ₁_ch1, hν_0, hν_le⟩
          refine ⟨_, List.mem_map.mpr ⟨⟨fl, hfl_mem⟩,
            Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl_mem⟩), rfl⟩, ?_⟩
          let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
            (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)))
            (hCandOmega _ (hCandFl2 t ht r₀ r₁ hS fl hfl_mem fl.1 (by simp)))
          let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
            (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2)))
            (hCandOmega _ (hCandFl2 t ht r₀ r₁ hS fl hfl_mem fl.2 (by simp)))
          let t' := c2aOrientInStd (c2aStdCorner r₀) (c2aStdCorner r₁)
            (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)
            (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2) (b₀, b₁, v₀, v₁)
          let q4 : Fin 4 → Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) := ![b₀, b₁, v₀, v₁]
          let c4 : Fin 4 → ℝ := ![lam₀, lam₁, d * c_v, d * c_m]
          have hc4_nonneg : ∀ k : Fin 4, 0 ≤ c4 k := by
            intro k
            fin_cases k
            · exact hlam0_nonneg
            · exact hlam1_nonneg
            · exact mul_nonneg hd_pos.le hcv0
            · exact mul_nonneg hd_pos.le hcm0
          have hc4_sum : ∑ k : Fin 4, c4 k = 1 := by
            rw [Fin.sum_univ_four]; dsimp [c4, d, lamS]; nlinarith
          have hq4_mem : ∀ k : Fin 4, c4 k = 0 ∨ q4 k ∈ zhTetFinset t' := by
            intro k; right; dsimp only [t']; rw [hOrientFinset, hMemTetFinset]
            fin_cases k <;> simp [q4]
          obtain ⟨hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') q4 c4
            hc4_nonneg hc4_sum hq4_mem
          refine ⟨_, hz'_mem, ?_⟩
          rw [hz'_iota]
          let p4 : Fin 4 → R3 :=
            ![c2aStdCorner r₀, c2aStdCorner r₁, arrBary planes_t 2 ν, u₁]
          have hVert4 : ∀ k : Fin 4,
              c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q4 k) = zhStdTetEmbed K₁.n t (p4 k) := by
            intro k
            fin_cases k
            · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ =
                zhStdTetEmbed K₁.n t (c2aStdCorner r₀)
              dsimp only [b₀]; rw [hVertPtShell, hEmbedCorner]
            · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₁ =
                zhStdTetEmbed K₁.n t (c2aStdCorner r₁)
              dsimp only [b₁]; rw [hVertPtShell, hEmbedCorner]
            · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₀ =
                zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)
              exact hG9 _ (hCandFl2 t ht r₀ r₁ hS fl hfl_mem fl.1 (by simp)) _
            · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v₁ =
                zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2)
              exact hG9 _ (hCandFl2 t ht r₀ r₁ hS fl hfl_mem fl.2 (by simp)) _
          simp_rw [hVert4, ← hEmbedAff t c4 p4 hc4_sum]
          have hp4_comb : ∑ k : Fin 4, c4 k • p4 k = u := by
            rw [Fin.sum_univ_four]
            dsimp [c4, p4]
            calc lam₀ • c2aStdCorner r₀ + lam₁ • c2aStdCorner r₁ +
                  (d * c_v) • arrBary planes_t 2 ν + (d * c_m) • u₁
                = lam₀ • c2aStdCorner r₀ + lam₁ • c2aStdCorner r₁ +
                    d • (c_v • arrBary planes_t 2 ν + c_m • u₁) := by
                  simp only [mul_smul, smul_add, add_assoc]
              _ = lam₀ • c2aStdCorner r₀ + lam₁ • c2aStdCorner r₁ + d • q := by rw [hq_half]
              _ = u := hu_decomp
          rw [hp4_comb]
          exact hu_emb
        by_cases hθ_half : θ ≤ 1 / 2
        · refine hLiftHalf ν_a (1 - 2 * θ) (2 * θ) hνa_f.1 hνa_f.2.1 hνa_f.2.2
            (by linarith) (by linarith) (by ring) ?_
          rw [← hq_θ, hu1_mid]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x_a]
          ring
        · refine hLiftHalf ν_b (2 * θ - 1) (2 - 2 * θ) hνb_f.1 hνb_f.2.1 hνb_f.2.2
            (by linarith) (by linarith) (by ring) ?_
          rw [← hq_θ, hu1_mid]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x_b]
          ring
      · 
        obtain ⟨τ₁, hτ₁⟩ := hCh1Ne
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₁).1
        obtain ⟨τ₀, hτ₀_v0⟩ := (hC10 τ₁ hτ₁_real).1
        have hτ₀_f := (hMemVerts0 planes_t 2 τ₁ τ₀).mp hτ₀_v0
        let fl := (τ₀, τ₁)
        have hfl_mem : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₀_f.1, hτ₁, hτ₀_f.2.1, hτ₀_f.2.2⟩
        refine ⟨_, List.mem_map.mpr ⟨⟨fl, hfl_mem⟩,
          Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl_mem⟩), rfl⟩, ?_⟩
        let v₀ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
          (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)))
          (hCandOmega _ (hCandFl2 t ht r₀ r₁ hS fl hfl_mem fl.1 (by simp)))
        let v₁ := c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
          (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2)))
          (hCandOmega _ (hCandFl2 t ht r₀ r₁ hS fl hfl_mem fl.2 (by simp)))
        let t' := c2aOrientInStd (c2aStdCorner r₀) (c2aStdCorner r₁)
          (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.1)
          (arrBary (zhRefTetPlanes M_grid ℒ t) 2 fl.2) (b₀, b₁, v₀, v₁)
        let q2 : Fin 2 → Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) := ![b₀, b₁]
        let c2 : Fin 2 → ℝ := ![lam₀, lam₁]
        have hc2_nonneg : ∀ k : Fin 2, 0 ≤ c2 k := by
          intro k; fin_cases k <;> [exact hlam0_nonneg; exact hlam1_nonneg]
        have hc2_sum : ∑ k : Fin 2, c2 k = 1 := by
          rw [Fin.sum_univ_two]; exact hlamS_eq
        have hq2_mem : ∀ k : Fin 2, c2 k = 0 ∨ q2 k ∈ zhTetFinset t' := by
          intro k; right; dsimp only [t']; rw [hOrientFinset, hMemTetFinset]
          fin_cases k <;> simp [q2]
        obtain ⟨hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') q2 c2
          hc2_nonneg hc2_sum hq2_mem
        refine ⟨_, hz'_mem, ?_⟩
        let p2 : Fin 2 → R3 := ![c2aStdCorner r₀, c2aStdCorner r₁]
        have hVert2 : ∀ k : Fin 2,
            c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q2 k) = zhStdTetEmbed K₁.n t (p2 k) := by
          intro k; fin_cases k
          · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₀ =
              zhStdTetEmbed K₁.n t (c2aStdCorner r₀)
            dsimp only [b₀]; rw [hVertPtShell, hEmbedCorner]
          · change c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ b₁ =
              zhStdTetEmbed K₁.n t (c2aStdCorner r₁)
            dsimp only [b₁]; rw [hVertPtShell, hEmbedCorner]
        have hComb2 : ∑ k : Fin 2, c2 k • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q2 k) =
            zhStdTetEmbed K₁.n t (∑ k : Fin 2, c2 k • p2 k) := by
          calc ∑ k : Fin 2, c2 k • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q2 k)
              = ∑ k : Fin 2, c2 k • zhStdTetEmbed K₁.n t (p2 k) :=
                Finset.sum_congr rfl fun k _ => by rw [hVert2 k]
            _ = zhStdTetEmbed K₁.n t (∑ k : Fin 2, c2 k • p2 k) :=
                (hEmbedAff t c2 p2 hc2_sum).symm
        rw [hz'_iota, hComb2, ← hu_emb]
        have hOtherZero : ∀ r : Fin 4, r ≠ r₀ → r ≠ r₁ → c2aStdBary u r = 0 := by
          intro r hr0 hr1
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({r, r₀, r₁} : Finset (Fin 4))) (fun s _ _ => hu_bary_nonneg s)
          rw [Finset.sum_insert (by simp [hr0, hr1]), Finset.sum_pair hr01, hStdBarySum u] at hle
          dsimp [lamS, lam₀, lam₁] at hlamS_eq
          linarith [hu_bary_nonneg r]
        congr 1
        have hEqBary : ∀ r : Fin 4,
            c2aStdBary (∑ k : Fin 2, c2 k • p2 k) r = c2aStdBary u r := by
          intro r
          rw [hBaryAff _ _ r hc2_sum, Fin.sum_univ_two]
          dsimp [c2, p2]
          by_cases h0 : r = r₀
          · subst h0; rw [hCornerBary, if_pos rfl, hCornerBary, if_neg hr01]; dsimp [lam₀]; ring
          · by_cases h1 : r = r₁
            · subst h1; rw [hCornerBary, if_neg hr01.symm, hCornerBary, if_pos rfl]; dsimp [lam₁]; ring
            · rw [hCornerBary, if_neg h0, hCornerBary, if_neg h1, hOtherZero r h0 h1]; ring
        ext i
        fin_cases i
        · exact hEqBary 1
        · exact hEqBary 2
        · exact hEqBary 3
    · 
      let mOld := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ
      let t' := zhRefMapTet4 mOld t
      refine ⟨t', List.mem_singleton_self t', ?_⟩
      let q4 : Fin 4 → Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) :=
        fun r => mOld (c2aTetSlot t r)
      let c4 : Fin 4 → ℝ := fun r => c2aStdBary u r
      have hq4_mem : ∀ r : Fin 4, c4 r = 0 ∨ q4 r ∈ zhTetFinset t' := by
        intro r; right
        dsimp only [q4, t', zhRefMapTet4]
        unfold zhTetFinset
        fin_cases r <;> simp [c2aTetSlot]
      obtain ⟨hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') q4 c4
        hu_bary_nonneg (hStdBarySum u) hq4_mem
      refine ⟨_, hz'_mem, ?_⟩
      rw [hz'_iota]
      have hVertQ4 : ∀ r : Fin 4,
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ (q4 r) = Pi.single (c2aTetSlot t r) 1 :=
        fun r => hVertPtOld (c2aTetSlot t r)
      dsimp only [c4]
      simp_rw [hVertQ4, ← hEmbedSum]
      exact hu_emb

  have hCarrEq : ι_ref '' K'.carrier = K₁.carrier := by
    ext y
    constructor
    · rintro ⟨z', ⟨t', ht', hz'⟩, rfl⟩
      obtain ⟨t, ht, hSub⟩ := hParentSub t' ht'
      exact ⟨t, ht, hSub ⟨z', hz', rfl⟩⟩
    · rintro ⟨t, ht, hy_t⟩
      obtain ⟨t', ht'_em, z', hz', rfl⟩ := hEmitSurj t ht y hy_t
      exact ⟨z', ⟨t', (hMemTetsIff t').mpr ⟨t, ht, ht'_em⟩, hz'⟩, rfl⟩

  have hExtVert : ∀ (v' : Fin K'.n) (v : Fin K₁.n),
      c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' = Pi.single v (1 : ℝ) →
      ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := by
    intro v' v hv'
    obtain ⟨t, ht, hv_t⟩ := hHasTet_K₁ v
    have hv_carr : (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) ∈ K₁.carrier :=
      ⟨t, ht, hPiSingleInSimplex _ v hv_t⟩
    rw [← hCarrEq] at hv_carr
    rcases hv_carr with ⟨z', ⟨t', ht', hz'⟩, hIota_z'⟩
    have hsum_s' : ∑ q ∈ zhTetFinset t', z' q = 1 := by
      have h1 : ∑ q ∈ zhTetFinset t', z' q = ∑ q : Fin K'.n, z' q :=
        Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hz'.2.2 q hq
      exact h1.trans hz'.2.1
    obtain ⟨q, hq_in, hzq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum_s']; norm_num)
    have hVertQ_eq : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q = Pi.single v (1 : ℝ) := by
      have hOther : ∀ j : Fin K₁.n, j ≠ v →
          c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q j = 0 := by
        intro j hj
        have h0 : (ι_ref z') j = 0 := by
          rw [hIota_z']
          exact hPiSingleNe v j hj
        change (∑ r : Fin K'.n, z' r • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ r) j = 0 at h0
        rw [Finset.sum_apply] at h0
        have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
          mul_nonneg (hz'.1 r) ((hVertSimp r).1 j)).mp h0 q (Finset.mem_univ q)
        simp only [mul_eq_zero] at hAll0
        exact hAll0.resolve_left hzq_ne
      have hAtV : c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q v = 1 := by
        have h1 := (hVertSimp q).2
        rw [Finset.sum_eq_single v (fun j _ hj => hOther j hj)
          (fun h => absurd (Finset.mem_univ v) h)] at h1
        exact h1
      ext j
      by_cases hj : j = v
      · subst hj; rw [hAtV, Pi.single_eq_same]
      · rw [hOther j hj, hPiSingleNe v j hj]
    have hv'_eq_q : v' = q := hG11 (hv'.trans hVertQ_eq.symm)
    exact ⟨t', ht', hv'_eq_q ▸ hq_in⟩

  have hHasTet_K' : ∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := by
    refine Fin.addCases (fun i => ?_) (fun idx => ?_)
    · refine hExtVert _ (((c2aShellVerts K₁ v_r2_1 v_r3_1).equivFin.symm i).1) ?_
      unfold c2aVertPt
      rw [Fin.addCases_left]
    · obtain ⟨hw_cand, hω_eq⟩ := hOmegaInvs idx
      let w := c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx
      let v_nat : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ) :=
        Fin.natAdd (c2aShellVerts K₁ v_r2_1 v_r3_1).card idx
      have hEmbOmegaEq : ∀ hω : zhRefGlobSign ℒ w ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ,
          c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w) hω = v_nat := by
        intro hω
        unfold c2aEmbOmega
        dsimp only [v_nat]
        congr 1
        have hsub : (⟨zhRefGlobSign ℒ w, hω⟩ : ↥(c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ)) =
            (c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ).equivFin.symm idx :=
          Subtype.ext hω_eq
        rw [hsub, Equiv.apply_symm_apply]
      have hEmbOmegaEqOfEq : ∀ (w' : Fin K₁.n → ℝ) (hw' : w' = w)
          (hω' : zhRefGlobSign ℒ w' ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ),
          c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ (zhRefGlobSign ℒ w') hω' = v_nat := by
        intro w' hw' hω'
        subst hw'
        exact hEmbOmegaEq hω'
      unfold c2aCandPts at hw_cand
      rcases List.mem_append.mp hw_cand with hw_left | hw_right
      · rcases List.mem_map.mp hw_left with ⟨v, _, hw_eq⟩
        refine hExtVert _ v ?_
        simp only [c2aVertPt, Fin.addCases_right]
        exact hw_eq.symm
      · rcases List.mem_flatMap.mp hw_right with ⟨t, ht, hw_t⟩
        dsimp only at hw_t
        suffices hExEmit : ∃ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
            v_nat ∈ zhTetFinset t' by
          obtain ⟨t', ht'_em, hmem⟩ := hExEmit
          exact ⟨t', (hMemTetsIff t').mpr ⟨t, ht, ht'_em⟩, hmem⟩
        unfold c2aEmitTet
        dsimp only
        split
        · rename_i hS
          rw [hS] at hw_t
          rcases List.mem_map.mp hw_t with ⟨u, _, hu_eq⟩
          let K_t := zhRefTetComb M_grid ℒ t
          let ch_t := zhRefTetChambers M_grid ℒ t
          have hSpec_t := hArr (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid)
            (hG5 t ht (hCard4_K₁ t ht))
          obtain ⟨hChNe, hChProps, _, _⟩ := hG12 t ht hS
          have hC21 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_t hChNe
            (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
          obtain ⟨s_loc, hs_loc, hu_in⟩ := hC21.2.2.2.2.2.2.1 u
          refine ⟨zhRefMapTet4 (c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS) s_loc,
            List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩, ?_⟩
          have hEmbU : c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS u = v_nat := by
            unfold c2aEmbFreeTet
            dsimp only
            generalize_proofs hp1
            exact hEmbOmegaEqOfEq _ hu_eq hp1
          rw [← hEmbU, hMemTetFinset]
          have hu_or : u = s_loc.1 ∨ u = s_loc.2.1 ∨ u = s_loc.2.2.1 ∨ u = s_loc.2.2.2 :=
            (hMemCombTetFinset s_loc u).mp hu_in
          rcases hu_or with h | h | h | h <;> simp [zhRefMapTet4, h]
        · rename_i r₀ hS
          rw [hS] at hw_t
          rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
          have hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
            Finset.mem_toList.mp hfl_list
          refine ⟨_, List.mem_map.mpr ⟨⟨fl, hfl⟩,
            Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl⟩), rfl⟩, ?_⟩
          dsimp only
          rw [hOrientFinset, hMemTetFinset]
          rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, hτ_eq⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · generalize_proofs _ hp0 hp1 hp2
            have hEq0 : c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp0 = v_nat :=
              hEmbOmegaEqOfEq _ hτ_eq hp0
            rw [← hEq0]; simp
          · generalize_proofs _ hp0 hp1 hp2
            have hEq1 : c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp1 = v_nat :=
              hEmbOmegaEqOfEq _ hτ_eq hp1
            rw [← hEq1]; simp
          · generalize_proofs _ hp0 hp1 hp2
            have hEq2 : c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp2 = v_nat :=
              hEmbOmegaEqOfEq _ hτ_eq hp2
            rw [← hEq2]; simp
        · rename_i r₀ r₁ hS
          rw [hS] at hw_t
          rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
          have hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t :=
            Finset.mem_toList.mp hfl_list
          refine ⟨_, List.mem_map.mpr ⟨⟨fl, hfl⟩,
            Finset.mem_toList.mpr (Finset.mem_attach _ ⟨fl, hfl⟩), rfl⟩, ?_⟩
          dsimp only
          rw [hOrientFinset, hMemTetFinset]
          rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, hτ_eq⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · generalize_proofs _ _ hp0 hp1
            have hEq0 : c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp0 = v_nat :=
              hEmbOmegaEqOfEq _ hτ_eq hp0
            rw [← hEq0]; simp
          · generalize_proofs _ _ hp0 hp1
            have hEq1 : c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ _ hp1 = v_nat :=
              hEmbOmegaEqOfEq _ hτ_eq hp1
            rw [← hEq1]; simp
        · rename_i hne0 hne1 hne2
          rcases hS_cases : c2aSSlots K₁ v_r2_1 v_r3_1 t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
          · exact False.elim (hne0 hS_cases)
          · exact False.elim (hne1 r₀ hS_cases)
          · exact False.elim (hne2 r₀ r₁ hS_cases)
          · rw [hS_cases] at hw_t
            exact False.elim (List.not_mem_nil hw_t)

  exact ⟨hTetsNe, hNodup_K', hCard4_K', hHasTet_K', hCarrEq, hParentSub,
    hVertSimp, hShellReadout, fun t ht => ⟨hEmitSurj t ht, hEmitGeom t ht⟩⟩


theorem c2a_rel_join_weight_peeling_inj : ∀ {N_W : ℕ} (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin N_W → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      Set.InjOn (c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ) K'.carrier :=
by
  intro N_W K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ hArr hCard4 hGlue
  dsimp only
  let S := c2aShellVerts K₁ v_r2_1 v_r3_1
  let Ω := c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ
  let N := c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ
  let vertPt := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
  let ι_ref := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
  let Φ : Fin N → ArrSign ℒ.length := fun q => zhRefGlobSign ℒ (vertPt q)

  obtain ⟨_hGlue1, _hGlue2, _hGlue3, _hGlue4,
      hGlue5, hGlue6, hGlue7, _hGlue8, _hGlue9, _hGlue10, _hGlue11,
      hGlue12, hGlue13, hGlue14, _hGlue15⟩ := hGlue

  have hSignRefl : ∀ {L : ℕ} (τ : ArrSign L), arrSignLe τ τ :=
    fun _ _ => Or.inl rfl

  have hSignTrans : ∀ {L : ℕ} {τ₁ τ₂ τ₃ : ArrSign L},
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃ := by
    intro L τ₁ τ₂ τ₃ h12 h23 i
    rcases h12 i with hEq | hOne
    · rw [hEq]; exact h23 i
    · exact Or.inr hOne

  
  have hBaryCombSum : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (lam : Fin 4 → ℝ),
      ∑ j : Fin K₁.n, zhTetBaryComb K₁.n t lam j = lam 0 + lam 1 + lam 2 + lam 3 := by
    intro t lam
    unfold zhTetBaryComb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Fintype.sum_pi_single' _ (1 : ℝ), mul_one]

  have hEmbedSum : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      ∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j = 1 := by
    intro t u
    unfold zhStdTetEmbed
    rw [hBaryCombSum]
    change (1 - u 0 - u 1 - u 2) + u 0 + u 1 + u 2 = 1
    ring

  have hEmbedOut : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (s : Fin K₁.n),
      s ∉ zhTetFinset t → zhStdTetEmbed K₁.n t u s = 0 := by
    intro t u s hs
    have hne1 : s ≠ t.1 := fun h => hs (by simp [zhTetFinset, h])
    have hne2 : s ≠ t.2.1 := fun h => hs (by simp [zhTetFinset, h])
    have hne3 : s ≠ t.2.2.1 := fun h => hs (by simp [zhTetFinset, h])
    have hne4 : s ≠ t.2.2.2 := fun h => hs (by simp [zhTetFinset, h])
    unfold zhStdTetEmbed zhTetBaryComb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
      Pi.single_eq_of_ne hne3, Pi.single_eq_of_ne hne4, mul_zero, add_zero]

  have hCard3_le : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K₁.n)).card
        ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hEmbedSlot : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t ∈ K₁.tets → ∀ (u : R3) (r : Fin 4),
      zhStdTetEmbed K₁.n t u (c2aTetSlot t r) = c2aStdBary u r := by
    intro t ht u r
    have h4 : (zhTetFinset t).card = 4 := hCard4 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    have h13 : t.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    have h14 : t.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    fin_cases r
    · change zhStdTetEmbed K₁.n t u t.1 = 1 - u 0 - u 1 - u 2
      unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h14]
      change (1 - u 0 - u 1 - u 2) * 1 + u 0 * 0 + u 1 * 0 + u 2 * 0 = 1 - u 0 - u 1 - u 2
      ring
    · change zhStdTetEmbed K₁.n t u t.2.1 = u 0
      unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h24]
      change (1 - u 0 - u 1 - u 2) * 0 + u 0 * 1 + u 1 * 0 + u 2 * 0 = u 0
      ring
    · change zhStdTetEmbed K₁.n t u t.2.2.1 = u 1
      unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm h13), Pi.single_eq_of_ne (Ne.symm h23), Pi.single_eq_of_ne h34]
      change (1 - u 0 - u 1 - u 2) * 0 + u 0 * 0 + u 1 * 1 + u 2 * 0 = u 1
      ring
    · change zhStdTetEmbed K₁.n t u t.2.2.2 = u 2
      unfold zhStdTetEmbed zhTetBaryComb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm h14), Pi.single_eq_of_ne (Ne.symm h24),
        Pi.single_eq_of_ne (Ne.symm h34)]
      change (1 - u 0 - u 1 - u 2) * 0 + u 0 * 0 + u 1 * 0 + u 2 * 1 = u 2
      ring

  have hMemTetSlot : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (s : Fin K₁.n),
      s ∈ zhTetFinset t → ∃ r : Fin 4, s = c2aTetSlot t r := by
    intro t s hs
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

  have hMemSSlots : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (r : Fin 4),
      c2aTetSlot t r ∈ S → r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by
    intro t r hr
    unfold c2aSSlots
    exact List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩

  have hCandSpec : ∀ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ,
      (∑ j : Fin K₁.n, w j = 1) ∧ (∀ s ∈ S, w s = 0) := by
    intro w hw
    unfold c2aCandPts at hw
    rcases List.mem_append.mp hw with hw_left | hw_right
    · rcases List.mem_map.mp hw_left with ⟨v, hv_filt, rfl⟩
      have hv_notS : v ∉ S := of_decide_eq_true (List.mem_filter.mp hv_filt).2
      refine ⟨Fintype.sum_pi_single' v (1 : ℝ), ?_⟩
      intro s hs
      have hsv : s ≠ v := fun h => hv_notS (h ▸ hs)
      rw [Pi.single_eq_of_ne hsv]
    · rcases List.mem_flatMap.mp hw_right with ⟨t, ht, hw_t⟩
      dsimp only at hw_t
      rcases hS : c2aSSlots K₁ v_r2_1 v_r3_1 t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩ <;>
        rw [hS] at hw_t
      · rcases List.mem_map.mp hw_t with ⟨u, _, rfl⟩
        refine ⟨hEmbedSum t _, ?_⟩
        intro s hs
        by_cases hs_tet : s ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := hMemTetSlot t s hs_tet
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := hMemSSlots t r hs
          rw [hS] at hr_in
          cases hr_in
        · exact hEmbedOut t _ s hs_tet
      · rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ c2aFlags3 K₁ v_r2_1 v_r3_1 M_grid ℒ t := Finset.mem_toList.mp hfl_list
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        refine ⟨hEmbedSum t _, ?_⟩
        obtain ⟨hu₀_F2, hu₁_F2, hu₂_F2, _⟩ := (hGlue13 t ht r₀ hS).2.2.2 fl hfl
        have huτ_zero : c2aStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r₀ = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact hu₀_F2.2
          · exact hu₁_F2.2
          · exact hu₂_F2.2
        intro s hs
        by_cases hs_tet : s ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := hMemTetSlot t s hs_tet
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := hMemSSlots t r hs
          rw [hS] at hr_in
          simp only [List.mem_singleton] at hr_in
          subst hr_in
          rw [hEmbedSlot t ht _ r]
          exact huτ_zero
        · exact hEmbedOut t _ s hs_tet
      · rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ c2aFlags2 K₁ v_r2_1 v_r3_1 M_grid ℒ t := Finset.mem_toList.mp hfl_list
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        refine ⟨hEmbedSum t _, ?_⟩
        obtain ⟨hu₀_E1, hu₁_E1, _⟩ := (hGlue14 t ht r₀ r₁ hS).2.2.2 fl hfl
        have huτ_zero :
            c2aStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r₀ = 0 ∧
            c2aStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r₁ = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · exact hu₀_E1.2
          · exact hu₁_E1.2
        intro s hs
        by_cases hs_tet : s ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := hMemTetSlot t s hs_tet
          have hr_in : r ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := hMemSSlots t r hs
          rw [hS] at hr_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_in
          rw [hEmbedSlot t ht _ r]
          rcases hr_in with rfl | rfl
          · exact huτ_zero.1
          · exact huτ_zero.2
        · exact hEmbedOut t _ s hs_tet
      · cases hw_t

  have hOmegaSpec : ∀ idx : Fin Ω.card,
      c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ ∧
      zhRefGlobSign ℒ (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx) = (Ω.equivFin.symm idx).1 := by
    intro idx
    let ω_sub := Ω.equivFin.symm idx
    let hex : ∃ w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ, zhRefGlobSign ℒ w = ω_sub.1 :=
      List.mem_map.mp (List.mem_toFinset.mp ω_sub.2)
    exact Classical.choose_spec hex

  have hVertSum1 : ∀ v' : Fin N, ∑ j : Fin K₁.n, vertPt v' j = 1 := by
    intro v'
    rcases lt_or_ge v'.val S.card with hlt | hge
    · let i : Fin S.card := ⟨v'.val, hlt⟩
      have hv_eq : v' = Fin.castAdd Ω.card i := by ext; rfl
      have hpt : vertPt (Fin.castAdd Ω.card i) = Pi.single ((S.equivFin.symm i).1) (1 : ℝ) :=
        Fin.addCases_left i
      rw [hv_eq, hpt]
      exact Fintype.sum_pi_single' _ (1 : ℝ)
    · have hv_lt : v'.val < S.card + Ω.card := v'.isLt
      let idx : Fin Ω.card := ⟨v'.val - S.card, by omega⟩
      have hv_eq : v' = Fin.natAdd S.card idx := by ext; dsimp [idx]; omega
      have hpt : vertPt (Fin.natAdd S.card idx) = c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ idx :=
        Fin.addCases_right idx
      rw [hv_eq, hpt]
      exact (hCandSpec _ (hOmegaSpec idx).1).1

  have hReadout : ∀ (z : Fin N → ℝ) (i : Fin S.card),
      ι_ref z ((S.equivFin.symm i).1) = z (Fin.castAdd Ω.card i) := by
    intro z i
    let s_i : Fin K₁.n := (S.equivFin.symm i).1
    have hs_i : s_i ∈ S := (S.equivFin.symm i).2
    change (∑ v : Fin (S.card + Ω.card), z v • vertPt v) s_i = z (Fin.castAdd Ω.card i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add]
    have hLeft : (∑ j : Fin S.card, z (Fin.castAdd Ω.card j) * vertPt (Fin.castAdd Ω.card j) s_i) =
        z (Fin.castAdd Ω.card i) := by
      rw [Finset.sum_eq_single i]
      · change z (Fin.castAdd Ω.card i) *
          Fin.addCases (fun k => Pi.single ((S.equivFin.symm k).1) (1 : ℝ))
            (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ) (Fin.castAdd Ω.card i) s_i = _
        rw [Fin.addCases_left]
        dsimp only [s_i]
        rw [Pi.single_eq_same, mul_one]
      · intro j _ hji
        change z (Fin.castAdd Ω.card j) *
          Fin.addCases (fun k => Pi.single ((S.equivFin.symm k).1) (1 : ℝ))
            (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ) (Fin.castAdd Ω.card j) s_i = 0
        rw [Fin.addCases_left]
        have hne_s : s_i ≠ (S.equivFin.symm j).1 := by
          intro hEq
          exact hji (S.equivFin.symm.injective (Subtype.ext hEq.symm))
        rw [Pi.single_eq_of_ne hne_s, mul_zero]
      · intro hi_univ
        exact absurd (Finset.mem_univ i) hi_univ
    have hRight : (∑ idx : Fin Ω.card, z (Fin.natAdd S.card idx) * vertPt (Fin.natAdd S.card idx) s_i) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      change z (Fin.natAdd S.card idx) *
        Fin.addCases (fun k => Pi.single ((S.equivFin.symm k).1) (1 : ℝ))
          (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ) (Fin.natAdd S.card idx) s_i = 0
      rw [Fin.addCases_right, (hCandSpec _ (hOmegaSpec idx).1).2 s_i hs_i, mul_zero]
    rw [hLeft, hRight, add_zero]

  have hOmegaInj : ∀ q₁ q₂ : Fin N,
      S.card ≤ q₁.val → S.card ≤ q₂.val → Φ q₁ = Φ q₂ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hΦEq
    have hlt₁ : q₁.val < S.card + Ω.card := q₁.isLt
    have hlt₂ : q₂.val < S.card + Ω.card := q₂.isLt
    let idx₁ : Fin Ω.card := ⟨q₁.val - S.card, by omega⟩
    let idx₂ : Fin Ω.card := ⟨q₂.val - S.card, by omega⟩
    have hq₁_eq : q₁ = Fin.natAdd S.card idx₁ := by ext; dsimp [idx₁]; omega
    have hq₂_eq : q₂ = Fin.natAdd S.card idx₂ := by ext; dsimp [idx₂]; omega
    have hΦ₁ : Φ q₁ = (Ω.equivFin.symm idx₁).1 := by
      rw [hq₁_eq]
      change zhRefGlobSign ℒ
        (Fin.addCases (fun k => Pi.single ((S.equivFin.symm k).1) (1 : ℝ))
          (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ) (Fin.natAdd S.card idx₁)) = _
      rw [Fin.addCases_right]
      exact (hOmegaSpec idx₁).2
    have hΦ₂ : Φ q₂ = (Ω.equivFin.symm idx₂).1 := by
      rw [hq₂_eq]
      change zhRefGlobSign ℒ
        (Fin.addCases (fun k => Pi.single ((S.equivFin.symm k).1) (1 : ℝ))
          (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ) (Fin.natAdd S.card idx₂)) = _
      rw [Fin.addCases_right]
      exact (hOmegaSpec idx₂).2
    rw [hΦ₁, hΦ₂] at hΦEq
    have hidx : idx₁ = idx₂ := Ω.equivFin.symm.injective (Subtype.ext hΦEq)
    rw [hq₁_eq, hq₂_eq, hidx]

  
  have hOrientFinset : ∀ (p₀ p₁ p₂ p₃ : R3) (q : Fin N × Fin N × Fin N × Fin N),
      zhTetFinset (c2aOrientInStd p₀ p₁ p₂ p₃ q) = zhTetFinset q := by
    intro p₀ p₁ p₂ p₃ q
    unfold c2aOrientInStd
    split_ifs
    · rfl
    · ext x
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto

  have hEmbShellLt : ∀ (s : Fin K₁.n) (hs : s ∈ S),
      (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ s hs).val < S.card := by
    intro s hs
    unfold c2aEmbShell
    rw [Fin.val_castAdd]
    exact (S.equivFin ⟨s, hs⟩).isLt

  have hEmbOmegaSign : ∀ (ω : ArrSign ℒ.length) (hω : ω ∈ Ω),
      Φ (c2aEmbOmega K₁ v_r2_1 v_r3_1 M_grid ℒ ω hω) = ω := by
    intro ω hω
    change zhRefGlobSign ℒ
      (Fin.addCases (fun k => Pi.single ((S.equivFin.symm k).1) (1 : ℝ))
        (c2aOmegaPt K₁ v_r2_1 v_r3_1 M_grid ℒ)
        (Fin.natAdd S.card (Ω.equivFin ⟨ω, hω⟩))) = ω
    rw [Fin.addCases_right, (hOmegaSpec (Ω.equivFin ⟨ω, hω⟩)).2,
      Ω.equivFin.symm_apply_apply]

  have hEmitChain : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      ∀ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
      ∀ a ∈ zhTetFinset t', ∀ b ∈ zhTetFinset t',
        S.card ≤ a.val → S.card ≤ b.val →
        arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a) := by
    intro t ht t' ht' a ha b hb ha_ge hb_ge
    let planes_t := zhRefTetPlanes M_grid ℒ t
    have hPoset := hArr planes_t 2 (2 * M_grid) (hGlue5 t ht (hCard4 t ht))
    obtain ⟨_hP1, _hP2, _hP3, _hP4, _hP5, hFaceSubIff, _hP7, _hP8, _hP9,
        hBarySpec, _hP11, _hP12, _hP13, _hP14, _hP15, _hP16, _hP17, _hP18, _hP19, _hP20,
        hCombSpec⟩ := hPoset
    have hTransfer : ∀ τ₁ ∈ arrRealizable planes_t 2, ∀ τ₂ ∈ arrRealizable planes_t 2,
        arrBary planes_t 2 τ₁ ∈ stdTetSet3 →
        arrBary planes_t 2 τ₂ ∈ stdTetSet3 →
        arrSignLe τ₁ τ₂ →
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ₁)))
                  (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ₂))) := by
      intro τ₁ hτ₁ τ₂ hτ₂ hb₁ hb₂ hle
      have hpt₁ : arrPtSign planes_t (arrBary planes_t 2 τ₁) = τ₁ :=
        (hBarySpec τ₁ hτ₁).2.2.1.2
      have hpt₂ : arrPtSign planes_t (arrBary planes_t 2 τ₂) = τ₂ :=
        (hBarySpec τ₂ hτ₂).2.2.1.2
      refine (hGlue6 t ht _ hb₁ _ hb₂).mp ?_
      rwa [hpt₁, hpt₂]
    unfold c2aEmitTet at ht'
    dsimp only at ht'
    split at ht'
    · rename_i hS
      rcases List.mem_map.mp ht' with ⟨s_loc, hs_loc, rfl⟩
      let K_t := zhRefTetComb M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      let emb_t := c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht hS
      have hMemMap4 : ∀ q ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          ∃ u ∈ tetFinset s_loc, q = emb_t u := by
        intro q hq
        simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨s_loc.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.2.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.2.2, by simp [tetFinset], rfl⟩
      obtain ⟨u_a, hu_a, rfl⟩ := hMemMap4 a ha
      obtain ⟨u_b, hu_b, rfl⟩ := hMemMap4 b hb
      obtain ⟨hChNe, hChMem, _, _⟩ := hGlue12 t ht hS
      have hCh3 : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
        fun τ hτ => ⟨(hChMem τ hτ).1, (hChMem τ hτ).2.1⟩
      obtain ⟨_hC1, _hC2, _hC3, hPosEq, _hC5, _hC6, _hC7, _hC8, _hC9, _hC10, _hC11, _hC12,
          hTetFlags, _hC14⟩ := hCombSpec ch_t hChNe hCh3
      obtain ⟨_, F, hF_flags, hImgF⟩ :=
        (hTetFlags (tetFinset s_loc)).mp (List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩)
      have hFlag4 : IsArrFlag4 planes_t 2 ch_t F :=
        ((@Finset.mem_filter _ (IsArrFlag4 planes_t 2 ch_t) (Classical.decPred _)
          Finset.univ F).mp hF_flags).2
      obtain ⟨hF1_real, hF2_real, hF3_real, hF4_ch, _, _, _, _, hLe12, hLe23, hLe34⟩ := hFlag4
      have hF4_real : F.2.2.2 ∈ arrRealizable planes_t 2 := (hChMem F.2.2.2 hF4_ch).1
      have hF4_face : arrClosedFace planes_t 2 F.2.2.2 ⊆ stdTetSet3 :=
        (hChMem F.2.2.2 hF4_ch).2.2.2
      have hInStd : ∀ τ : ArrSign planes_t.length,
          (τ = F.1 ∨ τ = F.2.1 ∨ τ = F.2.2.1 ∨ τ = F.2.2.2) →
          τ ∈ arrRealizable planes_t 2 ∧ arrBary planes_t 2 τ ∈ stdTetSet3 := by
        intro τ hτF
        have hReal_le : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ F.2.2.2 := by
          rcases hτF with rfl | rfl | rfl | rfl
          · exact ⟨hF1_real, hSignTrans hLe12 (hSignTrans hLe23 hLe34)⟩
          · exact ⟨hF2_real, hSignTrans hLe23 hLe34⟩
          · exact ⟨hF3_real, hLe34⟩
          · exact ⟨hF4_real, hSignRefl _⟩
        have hSub : arrClosedFace planes_t 2 τ ⊆ stdTetSet3 :=
          ((hFaceSubIff τ hReal_le.1 F.2.2.2 hF4_real).mpr hReal_le.2).trans hF4_face
        exact ⟨hReal_le.1, (hGlue7 t ht τ hReal_le.1).1.mpr hSub⟩
      let τ_a := arrVertOf planes_t 2 ch_t u_a
      let τ_b := arrVertOf planes_t 2 ch_t u_b
      have hτa_mem : τ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
        rw [← hImgF]
        exact Finset.mem_image_of_mem _ hu_a
      have hτb_mem : τ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
        rw [← hImgF]
        exact Finset.mem_image_of_mem _ hu_b
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτa_mem hτb_mem
      have hCompLoc : arrSignLe τ_a τ_b ∨ arrSignLe τ_b τ_a := by
        rcases hτa_mem with haF | haF | haF | haF <;>
          rcases hτb_mem with hbF | hbF | hbF | hbF <;>
          rw [haF, hbF]
        · exact Or.inl (hSignRefl _)
        · exact Or.inl hLe12
        · exact Or.inl (hSignTrans hLe12 hLe23)
        · exact Or.inl (hSignTrans hLe12 (hSignTrans hLe23 hLe34))
        · exact Or.inr hLe12
        · exact Or.inl (hSignRefl _)
        · exact Or.inl hLe23
        · exact Or.inl (hSignTrans hLe23 hLe34)
        · exact Or.inr (hSignTrans hLe12 hLe23)
        · exact Or.inr hLe23
        · exact Or.inl (hSignRefl _)
        · exact Or.inl hLe34
        · exact Or.inr (hSignTrans hLe12 (hSignTrans hLe23 hLe34))
        · exact Or.inr (hSignTrans hLe23 hLe34)
        · exact Or.inr hLe34
        · exact Or.inl (hSignRefl _)
      have hΦ_emb : ∀ u : Fin K_t.n,
          Φ (emb_t u) = zhRefGlobSign ℒ
            (zhStdTetEmbed K₁.n t (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u))) := by
        intro u
        have h1 : Φ (emb_t u) = zhRefGlobSign ℒ
            (zhStdTetEmbed K₁.n t ((arrBuildCombMan3 planes_t 2 ch_t).pos u)) :=
          hEmbOmegaSign _ _
        rw [h1, (hPosEq u).2]
      rw [hΦ_emb u_a, hΦ_emb u_b]
      obtain ⟨hτa_r, hτa_std⟩ := hInStd τ_a hτa_mem
      obtain ⟨hτb_r, hτb_std⟩ := hInStd τ_b hτb_mem
      rcases hCompLoc with hle | hle
      · exact Or.inl (hTransfer τ_a hτa_r τ_b hτb_r hτa_std hτb_std hle)
      · exact Or.inr (hTransfer τ_b hτb_r τ_a hτa_r hτb_std hτa_std hle)
    · rename_i r₀ hS
      have hMemFilterProp : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p}
          {s : Finset α} {x : α}, x ∈ @Finset.filter α p inst s → p x :=
        fun {_} {_} {inst} {_} {_} h => ((@Finset.mem_filter _ _ inst _ _).mp h).2
      have hMemFilterMem : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p}
          {s : Finset α} {x : α}, x ∈ @Finset.filter α p inst s → x ∈ s :=
        fun {_} {_} {inst} {_} {_} h => ((@Finset.mem_filter _ _ inst _ _).mp h).1
      have hByPhi : ∀ {q₁ q₂ : Fin N} {τ₁ τ₂ : ArrSign ℒ.length},
          Φ q₁ = τ₁ → Φ q₂ = τ₂ → arrSignLe τ₁ τ₂ → arrSignLe (Φ q₁) (Φ q₂) := by
        intro q₁ q₂ τ₁ τ₂ h1 h2 hle
        rw [h1, h2]
        exact hle
      rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, ht'_eq⟩
      rw [← ht'_eq, hOrientFinset] at ha hb
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hr₀ : c2aTetSlot t r₀ ∈ S := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hb₀_lt :
          (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀).val < S.card :=
        hEmbShellLt _ hr₀
      have ha_ne_b0 : a ≠ c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀ := by
        intro hEq; rw [hEq] at ha_ge; omega
      have hb_ne_b0 : b ≠ c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀ := by
        intro hEq; rw [hEq] at hb_ge; omega
      have hfl_prop := hMemFilterProp hfl
      have hfl1_r : fl.1 ∈ arrRealizable planes_t 2 := hfl_prop.1
      have hfl2_r : fl.2.1 ∈ arrRealizable planes_t 2 := hfl_prop.2.1
      have hfl3_r : fl.2.2 ∈ arrRealizable planes_t 2 := hMemFilterMem hfl_prop.2.2.1
      have hLe01 : arrSignLe fl.1 fl.2.1 := hfl_prop.2.2.2.2.2.1
      have hLe12 : arrSignLe fl.2.1 fl.2.2 := hfl_prop.2.2.2.2.2.2
      obtain ⟨hu₀_F2, hu₁_F2, hu₂_F2, _⟩ := (hGlue13 t ht r₀ hS).2.2.2 fl hfl
      have hTr01 := hTransfer fl.1 hfl1_r fl.2.1 hfl2_r hu₀_F2.1 hu₁_F2.1 hLe01
      have hTr12 := hTransfer fl.2.1 hfl2_r fl.2.2 hfl3_r hu₁_F2.1 hu₂_F2.1 hLe12
      have hTr02 := hSignTrans hTr01 hTr12
      rcases ha with h_b0 | ha0 | ha1 | ha2
      · exact absurd h_b0 ha_ne_b0
      · have hΦa : Φ a = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)) :=
          (congrArg Φ ha0).trans (hEmbOmegaSign _ _)
        rcases hb with h_b0' | hb0 | hb1 | hb2
        · exact absurd h_b0' hb_ne_b0
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb0).trans (hEmbOmegaSign _ _)) (hSignRefl _))
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb1).trans (hEmbOmegaSign _ _)) hTr01)
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb2).trans (hEmbOmegaSign _ _)) hTr02)
      · have hΦa : Φ a = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)) :=
          (congrArg Φ ha1).trans (hEmbOmegaSign _ _)
        rcases hb with h_b0' | hb0 | hb1 | hb2
        · exact absurd h_b0' hb_ne_b0
        · exact Or.inr (hByPhi ((congrArg Φ hb0).trans (hEmbOmegaSign _ _)) hΦa hTr01)
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb1).trans (hEmbOmegaSign _ _)) (hSignRefl _))
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb2).trans (hEmbOmegaSign _ _)) hTr12)
      · have hΦa : Φ a = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)) :=
          (congrArg Φ ha2).trans (hEmbOmegaSign _ _)
        rcases hb with h_b0' | hb0 | hb1 | hb2
        · exact absurd h_b0' hb_ne_b0
        · exact Or.inr (hByPhi ((congrArg Φ hb0).trans (hEmbOmegaSign _ _)) hΦa hTr02)
        · exact Or.inr (hByPhi ((congrArg Φ hb1).trans (hEmbOmegaSign _ _)) hΦa hTr12)
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb2).trans (hEmbOmegaSign _ _)) (hSignRefl _))
    · rename_i r₀ r₁ hS
      have hMemFilterProp : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p}
          {s : Finset α} {x : α}, x ∈ @Finset.filter α p inst s → p x :=
        fun {_} {_} {inst} {_} {_} h => ((@Finset.mem_filter _ _ inst _ _).mp h).2
      have hMemFilterMem : ∀ {α : Type} {p : α → Prop} {inst : DecidablePred p}
          {s : Finset α} {x : α}, x ∈ @Finset.filter α p inst s → x ∈ s :=
        fun {_} {_} {inst} {_} {_} h => ((@Finset.mem_filter _ _ inst _ _).mp h).1
      have hByPhi : ∀ {q₁ q₂ : Fin N} {τ₁ τ₂ : ArrSign ℒ.length},
          Φ q₁ = τ₁ → Φ q₂ = τ₂ → arrSignLe τ₁ τ₂ → arrSignLe (Φ q₁) (Φ q₂) := by
        intro q₁ q₂ τ₁ τ₂ h1 h2 hle
        rw [h1, h2]
        exact hle
      rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, ht'_eq⟩
      rw [← ht'_eq, hOrientFinset] at ha hb
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hr₀ : c2aTetSlot t r₀ ∈ S := by
        have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁ : c2aTetSlot t r₁ ∈ S := by
        have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hS]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hb₀_lt :
          (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀).val < S.card :=
        hEmbShellLt _ hr₀
      have hb₁_lt :
          (c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁).val < S.card :=
        hEmbShellLt _ hr₁
      have ha_ne_b0 : a ≠ c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀ := by
        intro hEq; rw [hEq] at ha_ge; omega
      have ha_ne_b1 : a ≠ c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁ := by
        intro hEq; rw [hEq] at ha_ge; omega
      have hb_ne_b0 : b ≠ c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₀) hr₀ := by
        intro hEq; rw [hEq] at hb_ge; omega
      have hb_ne_b1 : b ≠ c2aEmbShell K₁ v_r2_1 v_r3_1 M_grid ℒ (c2aTetSlot t r₁) hr₁ := by
        intro hEq; rw [hEq] at hb_ge; omega
      have hfl_prop := hMemFilterProp hfl
      have hfl1_r : fl.1 ∈ arrRealizable planes_t 2 := hfl_prop.1
      have hfl2_r : fl.2 ∈ arrRealizable planes_t 2 := hMemFilterMem hfl_prop.2.1
      have hLe01 : arrSignLe fl.1 fl.2 := hfl_prop.2.2.2
      obtain ⟨hu₀_E1, hu₁_E1, _⟩ := (hGlue14 t ht r₀ r₁ hS).2.2.2 fl hfl
      have hTr01 := hTransfer fl.1 hfl1_r fl.2 hfl2_r hu₀_E1.1 hu₁_E1.1 hLe01
      rcases ha with h_b0 | h_b1 | ha0 | ha1
      · exact absurd h_b0 ha_ne_b0
      · exact absurd h_b1 ha_ne_b1
      · have hΦa : Φ a = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)) :=
          (congrArg Φ ha0).trans (hEmbOmegaSign _ _)
        rcases hb with h_b0' | h_b1' | hb0 | hb1
        · exact absurd h_b0' hb_ne_b0
        · exact absurd h_b1' hb_ne_b1
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb0).trans (hEmbOmegaSign _ _)) (hSignRefl _))
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb1).trans (hEmbOmegaSign _ _)) hTr01)
      · have hΦa : Φ a = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)) :=
          (congrArg Φ ha1).trans (hEmbOmegaSign _ _)
        rcases hb with h_b0' | h_b1' | hb0 | hb1
        · exact absurd h_b0' hb_ne_b0
        · exact absurd h_b1' hb_ne_b1
        · exact Or.inr (hByPhi ((congrArg Φ hb0).trans (hEmbOmegaSign _ _)) hΦa hTr01)
        · exact Or.inl (hByPhi hΦa ((congrArg Φ hb1).trans (hEmbOmegaSign _ _)) (hSignRefl _))
    · simp only [List.mem_singleton] at ht'
      subst ht'
      rcases hSS : c2aSSlots K₁ v_r2_1 v_r3_1 t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
      · simp_all
      · simp_all
      · simp_all
      · have hNodup : (c2aSSlots K₁ v_r2_1 v_r3_1 t).Nodup :=
          (List.nodup_finRange 4).filter _
        rw [hSS] at hNodup
        obtain ⟨hr₀_notin, hNodup1⟩ := List.nodup_cons.mp hNodup
        obtain ⟨hr₁_notin, _⟩ := List.nodup_cons.mp hNodup1
        have hr01 : r₀.val ≠ r₁.val := fun h => hr₀_notin (by simp [Fin.ext h])
        have hr02 : r₀.val ≠ r₂.val := fun h => hr₀_notin (by simp [Fin.ext h])
        have hr12 : r₁.val ≠ r₂.val := fun h => hr₁_notin (by simp [Fin.ext h])
        let mOld := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ
        have hOmegaOld : ∀ q ∈ zhTetFinset (zhRefMapTet4 mOld t),
            S.card ≤ q.val →
            ∃ r : Fin 4, q = mOld (c2aTetSlot t r) ∧ c2aTetSlot t r ∉ S := by
          intro q hq hq_ge
          have hSlotEx : ∃ r : Fin 4, q = mOld (c2aTetSlot t r) := by
            simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          obtain ⟨r, rfl⟩ := hSlotEx
          refine ⟨r, rfl, ?_⟩
          intro hvS
          have hlt : (mOld (c2aTetSlot t r)).val < S.card := by
            dsimp [mOld]
            unfold c2aMapOldVert
            split_ifs with h_in
            · exact hEmbShellLt _ h_in
            · exact absurd hvS h_in
          omega
        obtain ⟨r_a, rfl, hra_notS⟩ := hOmegaOld a ha ha_ge
        obtain ⟨r_b, rfl, hrb_notS⟩ := hOmegaOld b hb hb_ge
        have hr₀_inS : c2aTetSlot t r₀ ∈ S := by
          have hm : r₀ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hSS]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        have hr₁_inS : c2aTetSlot t r₁ ∈ S := by
          have hm : r₁ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hSS]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        have hr₂_inS : c2aTetSlot t r₂ ∈ S := by
          have hm : r₂ ∈ c2aSSlots K₁ v_r2_1 v_r3_1 t := by rw [hSS]; simp
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        have ha0 : r_a.val ≠ r₀.val := fun h => hra_notS (Fin.ext h ▸ hr₀_inS)
        have ha1 : r_a.val ≠ r₁.val := fun h => hra_notS (Fin.ext h ▸ hr₁_inS)
        have ha2 : r_a.val ≠ r₂.val := fun h => hra_notS (Fin.ext h ▸ hr₂_inS)
        have hb0 : r_b.val ≠ r₀.val := fun h => hrb_notS (Fin.ext h ▸ hr₀_inS)
        have hb1 : r_b.val ≠ r₁.val := fun h => hrb_notS (Fin.ext h ▸ hr₁_inS)
        have hb2 : r_b.val ≠ r₂.val := fun h => hrb_notS (Fin.ext h ▸ hr₂_inS)
        have hrab : r_a = r_b := by
          ext
          have := r₀.isLt; have := r₁.isLt; have := r₂.isLt
          have := r_a.isLt; have := r_b.isLt
          omega
        rw [hrab]
        exact Or.inl (hSignRefl _)

  
  have hPeeling : ∀ (S₁ S₂ : Finset (Fin N)) (y₁ y₂ : Fin N → ℝ),
      (∀ q₁ ∈ S₁, ∀ q₂ ∈ S₂, Φ q₁ = Φ q₂ → q₁ = q₂) →
      (∀ a ∈ S₁, ∀ b ∈ S₁, arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a)) →
      (∀ a ∈ S₂, ∀ b ∈ S₂, arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a)) →
      (∀ q : Fin N, 0 ≤ y₁ q) →
      (∀ q : Fin N, 0 ≤ y₂ q) →
      (∀ q : Fin N, q ∉ S₁ → y₁ q = 0) →
      (∀ q : Fin N, q ∉ S₂ → y₂ q = 0) →
      (∑ q : Fin N, y₁ q • vertPt q) = (∑ q : Fin N, y₂ q • vertPt q) →
      y₁ = y₂ := by
    classical
    intro S₁ S₂ y₁₀ y₂₀ hCrossInj hChain₁ hChain₂ hy₁₀_nn hy₂₀_nn hy₁₀_supp hy₂₀_supp hComb₀
    have hChainMax : ∀ (U : Finset (Fin N)),
        U.Nonempty →
        (∀ a ∈ U, ∀ b ∈ U, arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a)) →
        ∃ v_max ∈ U, ∀ q ∈ U, arrSignLe (Φ q) (Φ v_max) := by
      intro U
      refine Finset.induction_on U ?_ ?_
      · intro hne
        exact absurd hne Finset.not_nonempty_empty
      · intro a s _ha_not_in ih _hne hCh
        by_cases hs : s.Nonempty
        · have hCh_s : ∀ x ∈ s, ∀ y ∈ s, arrSignLe (Φ x) (Φ y) ∨ arrSignLe (Φ y) (Φ x) :=
            fun x hx y hy => hCh x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
          obtain ⟨m₀, hm₀_in, hm₀_max⟩ := ih hs hCh_s
          rcases hCh a (Finset.mem_insert_self a s) m₀ (Finset.mem_insert_of_mem hm₀_in) with ham | hma
          · refine ⟨m₀, Finset.mem_insert_of_mem hm₀_in, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq_s
            · exact ham
            · exact hm₀_max q hq_s
          · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq_s
            · exact hSignRefl _
            · exact hSignTrans (hm₀_max q hq_s) hma
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
          intro q hq
          simp at hq
          rw [hq]
          exact hSignRefl _
    have hTopSign : ∀ (y : Fin N → ℝ),
        (∀ q : Fin N, 0 ≤ y q) →
        let U := Finset.univ.filter (fun q : Fin N => 0 < y q)
        ∀ v_max ∈ U,
          (∀ q ∈ U, arrSignLe (Φ q) (Φ v_max)) →
          zhRefGlobSign ℒ (∑ q : Fin N, y q • vertPt q) = Φ v_max := by
      intro y hy_nn U v_max hv_max hMax
      funext idx
      let α : Fin K₁.n → ℝ := ℒ[idx.val]'idx.isLt
      have hEvalComb : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) =
          y v_max * zhRefEvalLin α (vertPt v_max) +
            ∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q) := by
        have h1 : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) =
            ∑ q : Fin N, y q * zhRefEvalLin α (vertPt q) := by
          unfold zhRefEvalLin
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
        have h2 : (∑ q : Fin N, y q * zhRefEvalLin α (vertPt q)) =
            ∑ q ∈ U, y q * zhRefEvalLin α (vertPt q) := by
          refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
          intro q _ hq_not
          have h_not_pos : ¬ 0 < y q := fun hp =>
            hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩)
          have hy0 : y q = 0 := le_antisymm (not_lt.mp h_not_pos) (hy_nn q)
          rw [hy0, zero_mul]
        rw [h1, h2, ← Finset.add_sum_erase U _ hv_max]
      have hv_pos : 0 < y v_max := (Finset.mem_filter.mp hv_max).2
      have hSignVal : ∀ w : Fin K₁.n → ℝ,
          (zhRefGlobSign ℒ w idx = 0 ↔ zhRefEvalLin α w < 0) ∧
          (zhRefGlobSign ℒ w idx = 1 ↔ zhRefEvalLin α w = 0) ∧
          (zhRefGlobSign ℒ w idx = 2 ↔ 0 < zhRefEvalLin α w) := by
        intro w
        change ((if zhRefEvalLin α w < 0 then (0 : Fin 3) else if zhRefEvalLin α w = 0 then 1 else 2) = 0 ↔ _) ∧
               ((if zhRefEvalLin α w < 0 then (0 : Fin 3) else if zhRefEvalLin α w = 0 then 1 else 2) = 1 ↔ _) ∧
               ((if zhRefEvalLin α w < 0 then (0 : Fin 3) else if zhRefEvalLin α w = 0 then 1 else 2) = 2 ↔ _)
        rcases lt_trichotomy (zhRefEvalLin α w) 0 with hlt | heq | hgt
        · have hne : zhRefEvalLin α w ≠ 0 := ne_of_lt hlt
          have hng : ¬ 0 < zhRefEvalLin α w := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hne, hng]
        · simp [heq]
        · have hnl : ¬ zhRefEvalLin α w < 0 := not_lt.mpr (le_of_lt hgt)
          have hne : zhRefEvalLin α w ≠ 0 := ne_of_gt hgt
          simp [hgt, hnl, hne]
      rcases lt_trichotomy (zhRefEvalLin α (vertPt v_max)) 0 with hlt | heq | hgt
      · have hΦ_max : Φ v_max idx = 0 := (hSignVal (vertPt v_max)).1.mpr hlt
        have hRest : ∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q) ≤ 0 := by
          refine Finset.sum_nonpos fun q hq => ?_
          have hqU : q ∈ U := Finset.mem_of_mem_erase hq
          have hle_sign := hMax q hqU idx
          rw [hΦ_max] at hle_sign
          have hval_le : zhRefEvalLin α (vertPt q) ≤ 0 := by
            rcases hle_sign with h0 | h1
            · exact le_of_lt ((hSignVal (vertPt q)).1.mp h0)
            · exact le_of_eq ((hSignVal (vertPt q)).2.1.mp h1)
          exact mul_nonpos_of_nonneg_of_nonpos (hy_nn q) hval_le
        have hMain : y v_max * zhRefEvalLin α (vertPt v_max) < 0 :=
          mul_neg_of_pos_of_neg hv_pos hlt
        have hTot : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) < 0 := by linarith [hEvalComb]
        rw [hΦ_max]
        exact (hSignVal _).1.mpr hTot
      · have hΦ_max : Φ v_max idx = 1 := (hSignVal (vertPt v_max)).2.1.mpr heq
        have hRest : ∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqU : q ∈ U := Finset.mem_of_mem_erase hq
          have hle_sign := hMax q hqU idx
          rw [hΦ_max] at hle_sign
          have h1 : Φ q idx = 1 := by rcases hle_sign with h | h <;> exact h
          rw [(hSignVal (vertPt q)).2.1.mp h1, mul_zero]
        have hTot : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) = 0 := by
          rw [hEvalComb, heq, mul_zero, hRest, add_zero]
        rw [hΦ_max]
        exact (hSignVal _).2.1.mpr hTot
      · have hΦ_max : Φ v_max idx = 2 := (hSignVal (vertPt v_max)).2.2.mpr hgt
        have hRest : 0 ≤ ∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q) := by
          refine Finset.sum_nonneg fun q hq => ?_
          have hqU : q ∈ U := Finset.mem_of_mem_erase hq
          have hle_sign := hMax q hqU idx
          rw [hΦ_max] at hle_sign
          have hval_ge : 0 ≤ zhRefEvalLin α (vertPt q) := by
            rcases hle_sign with h2 | h1
            · exact le_of_lt ((hSignVal (vertPt q)).2.2.mp h2)
            · exact le_of_eq ((hSignVal (vertPt q)).2.1.mp h1).symm
          exact mul_nonneg (hy_nn q) hval_ge
        have hMain : 0 < y v_max * zhRefEvalLin α (vertPt v_max) :=
          mul_pos hv_pos hgt
        have hTot : 0 < zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) := by linarith [hEvalComb]
        rw [hΦ_max]
        exact (hSignVal _).2.2.mpr hTot
    have hSumCons : ∀ (y : Fin N → ℝ),
        ∑ j : Fin K₁.n, (∑ q : Fin N, y q • vertPt q) j = ∑ q : Fin N, y q := by
      intro y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum, hVertSum1 q, mul_one]
    have hStrong : ∀ (m : ℕ) (y₁ y₂ : Fin N → ℝ),
        (∀ q : Fin N, 0 ≤ y₁ q) →
        (∀ q : Fin N, 0 ≤ y₂ q) →
        (∀ q : Fin N, q ∉ S₁ → y₁ q = 0) →
        (∀ q : Fin N, q ∉ S₂ → y₂ q = 0) →
        (∑ q : Fin N, y₁ q • vertPt q) = (∑ q : Fin N, y₂ q • vertPt q) →
        (Finset.univ.filter (fun q : Fin N => 0 < y₁ q)).card +
          (Finset.univ.filter (fun q : Fin N => 0 < y₂ q)).card = m →
        y₁ = y₂ := by
      intro m
      refine Nat.strongRecOn m ?_
      intro m ih y₁ y₂ hy₁_nn hy₂_nn hy₁_supp hy₂_supp hComb hCardEq
      let U₁ := Finset.univ.filter (fun q : Fin N => 0 < y₁ q)
      let U₂ := Finset.univ.filter (fun q : Fin N => 0 < y₂ q)
      have hSumEq : (∑ q : Fin N, y₁ q) = ∑ q : Fin N, y₂ q := by
        rw [← hSumCons y₁, ← hSumCons y₂, hComb]
      by_cases hU₁ : U₁.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hU₁
        have hq₀_pos : 0 < y₁ q₀ := (Finset.mem_filter.mp hq₀).2
        have hSum₁_pos : 0 < ∑ q : Fin N, y₁ q :=
          lt_of_lt_of_le hq₀_pos (Finset.single_le_sum (fun q _ => hy₁_nn q) (Finset.mem_univ q₀))
        have hSum₂_pos : 0 < ∑ q : Fin N, y₂ q := hSumEq ▸ hSum₁_pos
        have hU₂ : U₂.Nonempty := by
          by_contra hNot₂
          rw [Finset.not_nonempty_iff_eq_empty] at hNot₂
          have hy₂_zero : ∀ q : Fin N, y₂ q = 0 := by
            intro q
            have hnp : ¬ 0 < y₂ q := by
              intro hp
              have hmem : q ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩
              rw [hNot₂] at hmem
              simp at hmem
            exact le_antisymm (not_lt.mp hnp) (hy₂_nn q)
          have hSum₂_zero : ∑ q : Fin N, y₂ q = 0 :=
            Finset.sum_eq_zero (fun q _ => hy₂_zero q)
          linarith
        have hU₁_sub : U₁ ⊆ S₁ := by
          intro q hq
          by_contra hns
          have hp : 0 < y₁ q := (Finset.mem_filter.mp hq).2
          linarith [hy₁_supp q hns]
        have hU₂_sub : U₂ ⊆ S₂ := by
          intro q hq
          by_contra hns
          have hp : 0 < y₂ q := (Finset.mem_filter.mp hq).2
          linarith [hy₂_supp q hns]
        obtain ⟨v₁, hv₁_U₁, hv₁_max⟩ :=
          hChainMax U₁ ⟨q₀, hq₀⟩ (fun a ha b hb => hChain₁ a (hU₁_sub ha) b (hU₁_sub hb))
        obtain ⟨v₂, hv₂_U₂, hv₂_max⟩ :=
          hChainMax U₂ hU₂ (fun a ha b hb => hChain₂ a (hU₂_sub ha) b (hU₂_sub hb))
        have hTop₁ := hTopSign y₁ hy₁_nn v₁ hv₁_U₁ hv₁_max
        have hTop₂ := hTopSign y₂ hy₂_nn v₂ hv₂_U₂ hv₂_max
        have hΦ_eq : Φ v₁ = Φ v₂ := by
          rw [← hTop₁, ← hTop₂, hComb]
        have hv_eq : v₁ = v₂ := hCrossInj v₁ (hU₁_sub hv₁_U₁) v₂ (hU₂_sub hv₂_U₂) hΦ_eq
        subst hv_eq
        have hv₁_pos₁ : 0 < y₁ v₁ := (Finset.mem_filter.mp hv₁_U₁).2
        have hv₁_pos₂ : 0 < y₂ v₁ := (Finset.mem_filter.mp hv₂_U₂).2
        let c : ℝ := min (y₁ v₁) (y₂ v₁)
        have hc_pos : 0 < c := lt_min hv₁_pos₁ hv₁_pos₂
        let y₁' : Fin N → ℝ := fun q => y₁ q - if q = v₁ then c else 0
        let y₂' : Fin N → ℝ := fun q => y₂ q - if q = v₁ then c else 0
        have hy₁'_nn : ∀ q : Fin N, 0 ≤ y₁' q := by
          intro q; dsimp [y₁']
          by_cases hq : q = v₁
          · subst hq; simp only [↓reduceIte]; linarith [min_le_left (y₁ q) (y₂ q)]
          · simp only [hq, ↓reduceIte, sub_zero]; exact hy₁_nn q
        have hy₂'_nn : ∀ q : Fin N, 0 ≤ y₂' q := by
          intro q; dsimp [y₂']
          by_cases hq : q = v₁
          · subst hq; simp only [↓reduceIte]; linarith [min_le_right (y₁ q) (y₂ q)]
          · simp only [hq, ↓reduceIte, sub_zero]; exact hy₂_nn q
        have hy₁'_supp : ∀ q : Fin N, q ∉ S₁ → y₁' q = 0 := by
          intro q hns; dsimp [y₁']
          have hne : q ≠ v₁ := fun h => hns (h ▸ hU₁_sub hv₁_U₁)
          simp only [hne, ↓reduceIte, sub_zero, hy₁_supp q hns]
        have hy₂'_supp : ∀ q : Fin N, q ∉ S₂ → y₂' q = 0 := by
          intro q hns; dsimp [y₂']
          have hne : q ≠ v₁ := fun h => hns (h ▸ hU₂_sub hv₂_U₂)
          simp only [hne, ↓reduceIte, sub_zero, hy₂_supp q hns]
        have hComb' : (∑ q : Fin N, y₁' q • vertPt q) = ∑ q : Fin N, y₂' q • vertPt q := by
          simp only [y₁', y₂', sub_smul, Finset.sum_sub_distrib, hComb]
        let U₁' := Finset.univ.filter (fun q : Fin N => 0 < y₁' q)
        let U₂' := Finset.univ.filter (fun q : Fin N => 0 < y₂' q)
        have hSub₁' : U₁' ⊆ U₁ := by
          intro q hq
          have hp' : 0 < y₁' q := (Finset.mem_filter.mp hq).2
          have hle : y₁' q ≤ y₁ q := by
            dsimp [y₁']; split_ifs <;> linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, lt_of_lt_of_le hp' hle⟩
        have hSub₂' : U₂' ⊆ U₂ := by
          intro q hq
          have hp' : 0 < y₂' q := (Finset.mem_filter.mp hq).2
          have hle : y₂' q ≤ y₂ q := by
            dsimp [y₂']; split_ifs <;> linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, lt_of_lt_of_le hp' hle⟩
        have hCardLt : U₁'.card + U₂'.card < m := by
          rcases le_total (y₁ v₁) (y₂ v₁) with hle | hle
          · have hc_eq : c = y₁ v₁ := min_eq_left hle
            have hv₁_not : v₁ ∉ U₁' := by
              intro hmem
              have hp' : 0 < y₁' v₁ := (Finset.mem_filter.mp hmem).2
              dsimp [y₁'] at hp'
              simp only [↓reduceIte, hc_eq, sub_self] at hp'
              exact lt_irrefl 0 hp'
            have hssub : U₁' ⊂ U₁ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hSub₁', fun hEq => hv₁_not (hEq ▸ hv₁_U₁)⟩
            have hlt₁ : U₁'.card < U₁.card := Finset.card_lt_card hssub
            have hle₂ : U₂'.card ≤ U₂.card := Finset.card_le_card hSub₂'
            have hCardEq' : U₁.card + U₂.card = m := hCardEq
            omega
          · have hc_eq : c = y₂ v₁ := min_eq_right hle
            have hv₁_not : v₁ ∉ U₂' := by
              intro hmem
              have hp' : 0 < y₂' v₁ := (Finset.mem_filter.mp hmem).2
              dsimp [y₂'] at hp'
              simp only [↓reduceIte, hc_eq, sub_self] at hp'
              exact lt_irrefl 0 hp'
            have hssub : U₂' ⊂ U₂ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hSub₂', fun hEq => hv₁_not (hEq ▸ hv₂_U₂)⟩
            have hlt₂ : U₂'.card < U₂.card := Finset.card_lt_card hssub
            have hle₁ : U₁'.card ≤ U₁.card := Finset.card_le_card hSub₁'
            have hCardEq' : U₁.card + U₂.card = m := hCardEq
            omega
        have hEq' : y₁' = y₂' :=
          ih (U₁'.card + U₂'.card) hCardLt y₁' y₂'
            hy₁'_nn hy₂'_nn hy₁'_supp hy₂'_supp hComb' rfl
        funext q
        have hq_eq : y₁' q = y₂' q := congrFun hEq' q
        dsimp [y₁', y₂'] at hq_eq
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hU₁
        have hy₁_zero : ∀ q : Fin N, y₁ q = 0 := by
          intro q
          have hnp : ¬ 0 < y₁ q := by
            intro hp
            have hmem : q ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩
            rw [hU₁] at hmem
            simp at hmem
          exact le_antisymm (not_lt.mp hnp) (hy₁_nn q)
        have hSum₂_zero : ∑ q : Fin N, y₂ q = 0 := by
          rw [← hSumEq]
          exact Finset.sum_eq_zero (fun q _ => hy₁_zero q)
        have hy₂_zero : ∀ q : Fin N, y₂ q = 0 := fun q =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy₂_nn i)).mp hSum₂_zero q (Finset.mem_univ q)
        funext q
        rw [hy₁_zero q, hy₂_zero q]
    exact hStrong _ y₁₀ y₂₀ hy₁₀_nn hy₂₀_nn hy₁₀_supp hy₂₀_supp hComb₀ rfl

  
  intro z₁ hz₁ z₂ hz₂ hEq
  rcases hz₁ with ⟨t₁', ht₁'_mem, hz₁_simp⟩
  rcases hz₂ with ⟨t₂', ht₂'_mem, hz₂_simp⟩
  change t₁' ∈ K₁.tets.attach.flatMap _ at ht₁'_mem
  change t₂' ∈ K₁.tets.attach.flatMap _ at ht₂'_mem
  rcases List.mem_flatMap.mp ht₁'_mem with ⟨⟨t₁, ht₁⟩, _, ht₁'_emit⟩
  rcases List.mem_flatMap.mp ht₂'_mem with ⟨⟨t₂, ht₂⟩, _, ht₂'_emit⟩

  let zShell : (Fin N → ℝ) → (Fin N → ℝ) := fun z q => if q.val < S.card then z q else 0
  let zOmega : (Fin N → ℝ) → (Fin N → ℝ) := fun z q => if S.card ≤ q.val then z q else 0

  have hSplit : ∀ z : Fin N → ℝ, z = zShell z + zOmega z := by
    intro z
    funext q
    simp only [zShell, zOmega, Pi.add_apply]
    rcases lt_or_ge q.val S.card with hlt | hge
    · have hnge : ¬ S.card ≤ q.val := not_le.mpr hlt
      simp [hlt, hnge]
    · have hnlt : ¬ q.val < S.card := not_lt.mpr hge
      simp [hge, hnlt]

  have hzShell_eq : zShell z₁ = zShell z₂ := by
    funext q
    dsimp only [zShell]
    by_cases hlt : q.val < S.card
    · simp only [hlt, ↓reduceIte]
      let i : Fin S.card := ⟨q.val, hlt⟩
      have hcast : Fin.castAdd Ω.card i = q := by ext; rfl
      calc z₁ q = z₁ (Fin.castAdd Ω.card i) := by rw [hcast]
        _ = ι_ref z₁ ((S.equivFin.symm i).1) := (hReadout z₁ i).symm
        _ = ι_ref z₂ ((S.equivFin.symm i).1) := congrFun hEq _
        _ = z₂ (Fin.castAdd Ω.card i) := hReadout z₂ i
        _ = z₂ q := by rw [hcast]
    · simp only [hlt, ↓reduceIte]

  have hIotaOmega : ι_ref (zOmega z₁) = ι_ref (zOmega z₂) := by
    have hEq' : ι_ref (zShell z₁ + zOmega z₁) = ι_ref (zShell z₂ + zOmega z₂) := by
      rw [← hSplit z₁, ← hSplit z₂]
      exact hEq
    rw [map_add, map_add, hzShell_eq] at hEq'
    exact add_left_cancel hEq'

  let S₁ : Finset (Fin N) := (zhTetFinset t₁').filter (fun q : Fin N => S.card ≤ q.val)
  let S₂ : Finset (Fin N) := (zhTetFinset t₂').filter (fun q : Fin N => S.card ≤ q.val)

  have hzOmega_eq : zOmega z₁ = zOmega z₂ := by
    refine hPeeling S₁ S₂ (zOmega z₁) (zOmega z₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hIotaOmega
    · intro q₁ hq₁ q₂ hq₂ hΦEq
      exact hOmegaInj q₁ q₂ (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 hΦEq
    · intro a ha b hb
      exact hEmitChain t₁ ht₁ t₁' ht₁'_emit
        a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · intro a ha b hb
      exact hEmitChain t₂ ht₂ t₂' ht₂'_emit
        a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · intro q
      dsimp only [zOmega]
      split_ifs
      · exact hz₁_simp.1 q
      · exact le_rfl
    · intro q
      dsimp only [zOmega]
      split_ifs
      · exact hz₂_simp.1 q
      · exact le_rfl
    · intro q hq_not
      dsimp only [zOmega]
      split_ifs with hge
      · have hnot_tet : q ∉ zhTetFinset t₁' := fun htet =>
          hq_not (Finset.mem_filter.mpr ⟨htet, hge⟩)
        exact hz₁_simp.2.2 q hnot_tet
      · rfl
    · intro q hq_not
      dsimp only [zOmega]
      split_ifs with hge
      · have hnot_tet : q ∉ zhTetFinset t₂' := fun htet =>
          hq_not (Finset.mem_filter.mpr ⟨htet, hge⟩)
        exact hz₂_simp.2.2 q hnot_tet
      · rfl

  rw [hSplit z₁, hSplit z₂, hzShell_eq, hzOmega_eq]


theorem c2a_cramer_facet_mult_and_bdry_bij : ∀ (K₁ : ZHCombMan3)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → (∃ t ∈ K₁.tets, f ⊆ zhTetFinset t) →
        (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      (K'.tets.map zhTetFinset).Nodup →
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      (∀ v' : Fin K'.n,
        (∀ i : Fin K₁.n, 0 ≤ c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i) ∧
        (∑ i : Fin K₁.n, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i = 1)) →
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
          ∃ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
            w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) ∧
        (∀ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
          (zhTetFinset t').card = 4 ∧
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t) ∧
          det3Vec
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.1) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1))
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.2.1) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1))
            (c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.2.2.2) -
              c2aTetCoordProj t (c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ t'.1)) ≠ 0)) →
      (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier ∧
      (∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ↔
          (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
           ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_b)) ∧
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ι_ref (Pi.single v' 1) ∈ K₁.bdryCarrier) :=
by
  intro K₁ v_r2_1 v_r3_1 M_grid ℒ hNodup_K₁ hCard4_K₁ hMult_K₁ K' ι_ref
    hNodup_K' hHasTet_K' hInj_ref _hImg_ref hVertSimp hLocalEmit

  
  
  
  have hCramerPoly : ∀ (e₁ e₂ v₁ v₂ : R3) (i : Fin 3),
      det3Vec e₁ e₂ v₁ * v₂ i =
        det3Vec v₂ e₂ v₁ * e₁ i + det3Vec e₁ v₂ v₁ * e₂ i + det3Vec e₁ e₂ v₂ * v₁ i := by
    intro e₁ e₂ v₁ v₂ i
    fin_cases i
    · change det3Vec e₁ e₂ v₁ * v₂ 0 =
        det3Vec v₂ e₂ v₁ * e₁ 0 + det3Vec e₁ v₂ v₁ * e₂ 0 + det3Vec e₁ e₂ v₂ * v₁ 0
      simp only [det3Vec]; ring
    · change det3Vec e₁ e₂ v₁ * v₂ 1 =
        det3Vec v₂ e₂ v₁ * e₁ 1 + det3Vec e₁ v₂ v₁ * e₂ 1 + det3Vec e₁ e₂ v₂ * v₁ 1
      simp only [det3Vec]; ring
    · change det3Vec e₁ e₂ v₁ * v₂ 2 =
        det3Vec v₂ e₂ v₁ * e₁ 2 + det3Vec e₁ v₂ v₁ * e₂ 2 + det3Vec e₁ e₂ v₂ * v₁ 2
      simp only [det3Vec]; ring

  have hAffineDecomp : ∀ (y₀ y₁ y₂ z₁ z₂ : R3),
      det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) ≠ 0 →
      ∃ (α₀ α₁ α₂ : ℝ),
        let D₁ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀)
        let D₂ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀)
        let γ := D₂ / D₁
        α₀ + α₁ + α₂ + γ = 1 ∧
        z₂ = α₀ • y₀ + α₁ • y₁ + α₂ • y₂ + γ • z₁ := by
    intro y₀ y₁ y₂ z₁ z₂ hD₁
    let e₁ := y₁ - y₀
    let e₂ := y₂ - y₀
    let v₁ := z₁ - y₀
    let v₂ := z₂ - y₀
    let D₁ := det3Vec e₁ e₂ v₁
    let D₂ := det3Vec e₁ e₂ v₂
    let α₁ := det3Vec v₂ e₂ v₁ / D₁
    let α₂ := det3Vec e₁ v₂ v₁ / D₁
    let γ := D₂ / D₁
    let α₀ := 1 - α₁ - α₂ - γ
    refine ⟨α₀, α₁, α₂, by dsimp [α₀]; ring, ?_⟩
    ext i
    have hmul : D₁ * z₂ i = D₁ * (α₀ * y₀ i + α₁ * y₁ i + α₂ * y₂ i + γ * z₁ i) := by
      have hp := hCramerPoly e₁ e₂ v₁ v₂ i
      have h1 : D₁ * α₁ = det3Vec v₂ e₂ v₁ := mul_div_cancel₀ _ hD₁
      have h2 : D₁ * α₂ = det3Vec e₁ v₂ v₁ := mul_div_cancel₀ _ hD₁
      have h3 : D₁ * γ = D₂ := mul_div_cancel₀ _ hD₁
      have h4 : α₀ = 1 - α₁ - α₂ - γ := rfl
      have he₁ : e₁ i = y₁ i - y₀ i := rfl
      have he₂ : e₂ i = y₂ i - y₀ i := rfl
      have hv₁ : v₁ i = z₁ i - y₀ i := rfl
      have hv₂ : v₂ i = z₂ i - y₀ i := rfl
      change D₁ * v₂ i = det3Vec v₂ e₂ v₁ * e₁ i + det3Vec e₁ v₂ v₁ * e₂ i + D₂ * v₁ i at hp
      calc D₁ * z₂ i
          = D₁ * v₂ i + D₁ * y₀ i := by rw [hv₂]; ring
        _ = det3Vec v₂ e₂ v₁ * e₁ i + det3Vec e₁ v₂ v₁ * e₂ i + D₂ * v₁ i + D₁ * y₀ i := by rw [hp]
        _ = (D₁ * α₁) * (y₁ i - y₀ i) + (D₁ * α₂) * (y₂ i - y₀ i) +
            (D₁ * γ) * (z₁ i - y₀ i) + D₁ * y₀ i := by rw [h1, h2, h3, he₁, he₂, hv₁]
        _ = D₁ * (α₀ * y₀ i + α₁ * y₁ i + α₂ * y₂ i + γ * z₁ i) := by rw [h4]; ring
    have heq := mul_left_cancel₀ hD₁ hmul
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using heq

  have hCoplanarZero : ∀ (r_opp : Fin 4) (y₀ y₁ y₂ z : R3),
      c2aStdBary y₀ r_opp = 0 →
      c2aStdBary y₁ r_opp = 0 →
      c2aStdBary y₂ r_opp = 0 →
      c2aStdBary z r_opp = 0 →
      det3Vec (y₁ - y₀) (y₂ - y₀) (z - y₀) = 0 := by
    intro r_opp y₀ y₁ y₂ z hy₀ hy₁ hy₂ hz
    fin_cases r_opp
    · simp only [c2aStdBary] at hy₀ hy₁ hy₂ hz
      have h0 : y₀ 0 = 1 - y₀ 1 - y₀ 2 := by linarith
      have h1 : y₁ 0 = 1 - y₁ 1 - y₁ 2 := by linarith
      have h2 : y₂ 0 = 1 - y₂ 1 - y₂ 2 := by linarith
      have h3 : z 0 = 1 - z 1 - z 2 := by linarith
      simp only [det3Vec, PiLp.sub_apply, h0, h1, h2, h3]
      ring
    · simp only [c2aStdBary] at hy₀ hy₁ hy₂ hz
      simp only [det3Vec, PiLp.sub_apply, hy₀, hy₁, hy₂, hz]
      ring
    · simp only [c2aStdBary] at hy₀ hy₁ hy₂ hz
      simp only [det3Vec, PiLp.sub_apply, hy₀, hy₁, hy₂, hz]
      ring
    · simp only [c2aStdBary] at hy₀ hy₁ hy₂ hz
      simp only [det3Vec, PiLp.sub_apply, hy₀, hy₁, hy₂, hz]
      ring

  have hTetProjSlot : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      Set.InjOn (c2aTetCoordProj t) (zhSimplexCarrier n (zhTetFinset t)) ∧
      (∀ w ∈ zhSimplexCarrier n (zhTetFinset t), ∀ r : Fin 4,
        c2aStdBary (c2aTetCoordProj t w) r = w (c2aTetSlot t r)) ∧
      (∀ r : Fin 4, c2aTetSlot t r ∈ zhTetFinset t) ∧
      (∀ j ∈ zhTetFinset t, ∃ r : Fin 4, c2aTetSlot t r = j) := by
    intro n t hCard4
    have hCard3_le : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
      intro a b c
      calc ({a, b, c} : Finset (Fin n)).card
          ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le a {b, c}
        _ ≤ ({c} : Finset (Fin n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
        _ = 3 := by simp
    have h01 : t.1 ≠ t.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h02 : t.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h03 : t.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h12 : t.2.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h13 : t.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have hReadout : ∀ w ∈ zhSimplexCarrier n (zhTetFinset t), ∀ r : Fin 4,
        c2aStdBary (c2aTetCoordProj t w) r = w (c2aTetSlot t r) := by
      intro w hw r
      have hsum_tet : ∑ i ∈ zhTetFinset t, w i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ (zhTetFinset t)) (fun i _ hi => hw.2.2 i hi)]
        exact hw.2.1
      dsimp [zhTetFinset] at hsum_tet
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hsum_tet
      fin_cases r
      · change 1 - (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 0 -
            (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 1 -
            (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 2 = w t.1
        simp only [BraidClosure.mkR3, WithLp.ofLp_toLp]
        norm_num
        linarith
      · simp [c2aStdBary, c2aTetSlot, c2aTetCoordProj, BraidClosure.mkR3]
      · simp [c2aStdBary, c2aTetSlot, c2aTetCoordProj, BraidClosure.mkR3]
      · simp [c2aStdBary, c2aTetSlot, c2aTetCoordProj, BraidClosure.mkR3]
    have hSlotMem : ∀ r : Fin 4, c2aTetSlot t r ∈ zhTetFinset t := by
      intro r; fin_cases r <;> simp [c2aTetSlot, zhTetFinset]
    have hSlotSurj : ∀ j ∈ zhTetFinset t, ∃ r : Fin 4, c2aTetSlot t r = j := by
      intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    refine ⟨?_, hReadout, hSlotMem, hSlotSurj⟩
    intro w₁ hw₁ w₂ hw₂ hEq
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · rcases hSlotSurj j hj with ⟨r, rfl⟩
      rw [← hReadout w₁ hw₁ r, ← hReadout w₂ hw₂ r, hEq]
    · rw [hw₁.2.2 j hj, hw₂.2.2 j hj]

  have hSub4DetNe : ∀ {α : Type} [DecidableEq α] (x : α → R3) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : α),
      ({a₀, a₁, a₂, a₃} : Finset α) ⊆ {b₀, b₁, b₂, b₃} →
      det3Vec (x a₁ - x a₀) (x a₂ - x a₀) (x a₃ - x a₀) ≠ 0 →
      det3Vec (x b₁ - x b₀) (x b₂ - x b₀) (x b₃ - x b₀) ≠ 0 := by
    intro α _ x a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ hSub hNe
    have hDetMul : ∀ B₁ B₂ B₃ u₁ u₂ u₃ : R3,
        det3Vec (u₁ 0 • B₁ + u₁ 1 • B₂ + u₁ 2 • B₃)
                (u₂ 0 • B₁ + u₂ 1 • B₂ + u₂ 2 • B₃)
                (u₃ 0 • B₁ + u₃ 1 • B₂ + u₃ 2 • B₃) =
          det3Vec B₁ B₂ B₃ * det3Vec u₁ u₂ u₃ := by
      intro B₁ B₂ B₃ u₁ u₂ u₃
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    let B₁ := x b₁ - x b₀
    let B₂ := x b₂ - x b₀
    let B₃ := x b₃ - x b₀
    have hBasis : ∀ q ∈ ({b₀, b₁, b₂, b₃} : Finset α),
        ∃ c : R3, x q - x b₀ = c 0 • B₁ + c 1 • B₂ + c 2 • B₃ := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine ⟨0, ?_⟩
        ext i; simp
      · refine ⟨BraidClosure.mkR3 1 0 0, ?_⟩
        dsimp [B₁, B₂, B₃]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      · refine ⟨BraidClosure.mkR3 0 1 0, ?_⟩
        dsimp [B₁, B₂, B₃]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      · refine ⟨BraidClosure.mkR3 0 0 1, ?_⟩
        dsimp [B₁, B₂, B₃]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    obtain ⟨c₀, hc₀⟩ := hBasis a₀ (hSub (by simp))
    obtain ⟨c₁, hc₁⟩ := hBasis a₁ (hSub (by simp))
    obtain ⟨c₂, hc₂⟩ := hBasis a₂ (hSub (by simp))
    obtain ⟨c₃, hc₃⟩ := hBasis a₃ (hSub (by simp))
    have hDiff : ∀ (a : α) (c : R3),
        x a - x b₀ = c 0 • B₁ + c 1 • B₂ + c 2 • B₃ →
        x a - x a₀ = (c - c₀) 0 • B₁ + (c - c₀) 1 • B₂ + (c - c₀) 2 • B₃ := by
      intro a c hc
      have hsub_eq : x a - x a₀ = (x a - x b₀) - (x a₀ - x b₀) := by abel
      rw [hsub_eq, hc, hc₀]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hDiff a₁ c₁ hc₁, hDiff a₂ c₂ hc₂, hDiff a₃ c₃ hc₃,
        hDetMul B₁ B₂ B₃ (c₁ - c₀) (c₂ - c₀) (c₃ - c₀)] at hNe
    exact left_ne_zero_of_mul hNe

  have hCollinearZero : ∀ (u w : R3) (s₁ s₂ : ℝ), det3Vec (s₁ • u) (s₂ • u) w = 0 := by
    intro u w s₁ s₂
    simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetLin3 : ∀ (e₁ e₂ v : R3) (c₁ c₂ c₃ : ℝ),
      det3Vec e₁ e₂ (c₁ • e₁ + c₂ • e₂ + c₃ • v) = c₃ * det3Vec e₁ e₂ v := by
    intro e₁ e₂ v c₁ c₂ c₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hSameSideCramer : ∀ (y₀ y₁ y₂ z₁ z₂ : R3),
      0 < det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) *
          det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀) →
      ∃ (lam₁ lam₂ : Fin 4 → ℝ),
        (∀ j : Fin 4, 0 ≤ lam₁ j) ∧
        (∑ j : Fin 4, lam₁ j = 1) ∧
        (∀ j : Fin 4, 0 ≤ lam₂ j) ∧
        (∑ j : Fin 4, lam₂ j = 1) ∧
        0 < lam₂ 3 ∧
        lam₁ 0 • y₀ + lam₁ 1 • y₁ + lam₁ 2 • y₂ + lam₁ 3 • z₁ =
          lam₂ 0 • y₀ + lam₂ 1 • y₁ + lam₂ 2 • y₂ + lam₂ 3 • z₂ := by
    intro y₀ y₁ y₂ z₁ z₂ hProdPos
    let D₁ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀)
    let D₂ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀)
    have hD₁_ne : D₁ ≠ 0 := by
      intro h0
      change 0 < D₁ * D₂ at hProdPos
      rw [h0, zero_mul] at hProdPos
      exact lt_irrefl 0 hProdPos
    obtain ⟨α₀, α₁, α₂, hSumα, hz₂_eq⟩ := hAffineDecomp y₀ y₁ y₂ z₁ z₂ hD₁_ne
    let γ := D₂ / D₁
    have hγ_pos : 0 < γ := by
      have hsq : 0 < D₁ * D₁ := mul_self_pos.mpr hD₁_ne
      have hprod_eq : (D₁ * D₁) * γ = D₁ * D₂ := by
        dsimp [γ]
        calc (D₁ * D₁) * (D₂ / D₁) = D₁ * (D₁ * (D₂ / D₁)) := by ring
          _ = D₁ * D₂ := by rw [mul_div_cancel₀ D₂ hD₁_ne]
      change 0 < D₁ * D₂ at hProdPos
      nlinarith
    let M : ℝ := 1 + |α₀| + |α₁| + |α₂|
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]
      linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
    have h6M_ne : 6 * M ≠ 0 := by linarith
    let ε : ℝ := 1 / (6 * M)
    have hε_pos : 0 < ε := div_pos one_pos (by linarith)
    have hεM : ε * M = 1 / 6 := by
      dsimp [ε]
      field_simp [h6M_ne]
    have hε_le : ε ≤ 1 / 6 := by nlinarith
    have hbd0 : -(1 / 6 : ℝ) ≤ ε * α₀ := by
      have hlo : -M ≤ α₀ := by
        dsimp [M]; linarith [neg_abs_le α₀, abs_nonneg α₁, abs_nonneg α₂]
      linarith [mul_le_mul_of_nonneg_left hlo (le_of_lt hε_pos)]
    have hbd1 : -(1 / 6 : ℝ) ≤ ε * α₁ := by
      have hlo : -M ≤ α₁ := by
        dsimp [M]; linarith [neg_abs_le α₁, abs_nonneg α₀, abs_nonneg α₂]
      linarith [mul_le_mul_of_nonneg_left hlo (le_of_lt hε_pos)]
    have hbd2 : -(1 / 6 : ℝ) ≤ ε * α₂ := by
      have hlo : -M ≤ α₂ := by
        dsimp [M]; linarith [neg_abs_le α₂, abs_nonneg α₀, abs_nonneg α₁]
      linarith [mul_le_mul_of_nonneg_left hlo (le_of_lt hε_pos)]
    let lam₁ : Fin 4 → ℝ :=
      ![(1 - ε) / 3 + ε * α₀, (1 - ε) / 3 + ε * α₁, (1 - ε) / 3 + ε * α₂, ε * γ]
    let lam₂ : Fin 4 → ℝ :=
      ![(1 - ε) / 3, (1 - ε) / 3, (1 - ε) / 3, ε]
    refine ⟨lam₁, lam₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> dsimp [lam₁]
      · linarith
      · linarith
      · linarith
      · exact le_of_lt (mul_pos hε_pos hγ_pos)
    · rw [Fin.sum_univ_four]
      dsimp [lam₁]
      calc (1 - ε) / 3 + ε * α₀ + ((1 - ε) / 3 + ε * α₁) +
            ((1 - ε) / 3 + ε * α₂) + ε * γ
          = (1 - ε) + ε * (α₀ + α₁ + α₂ + γ) := by ring
        _ = (1 - ε) + ε * 1 := by rw [hSumα]
        _ = 1 := by ring
    · intro j
      fin_cases j <;> dsimp [lam₂] <;> linarith
    · rw [Fin.sum_univ_four]
      dsimp [lam₂]
      ring
    · dsimp [lam₂]
      exact hε_pos
    · dsimp [lam₁, lam₂]
      rw [hz₂_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hOppSlotSign : ∀ (r_opp : Fin 4) (y₀ y₁ y₂ z₁ z₂ : R3),
      c2aStdBary y₀ r_opp = 0 →
      c2aStdBary y₁ r_opp = 0 →
      c2aStdBary y₂ r_opp = 0 →
      0 ≤ c2aStdBary z₁ r_opp →
      0 ≤ c2aStdBary z₂ r_opp →
      det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) ≠ 0 →
      det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀) ≠ 0 →
      0 < det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) *
          det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀) := by
    intro r_opp y₀ y₁ y₂ z₁ z₂ hy₀ hy₁ hy₂ hz₁_nn hz₂_nn hD₁ hD₂
    have hz₁_ne : c2aStdBary z₁ r_opp ≠ 0 :=
      fun h0 => hD₁ (hCoplanarZero r_opp y₀ y₁ y₂ z₁ hy₀ hy₁ hy₂ h0)
    have hz₂_ne : c2aStdBary z₂ r_opp ≠ 0 :=
      fun h0 => hD₂ (hCoplanarZero r_opp y₀ y₁ y₂ z₂ hy₀ hy₁ hy₂ h0)
    have hz₁_pos : 0 < c2aStdBary z₁ r_opp := lt_of_le_of_ne hz₁_nn (Ne.symm hz₁_ne)
    have hz₂_pos : 0 < c2aStdBary z₂ r_opp := lt_of_le_of_ne hz₂_nn (Ne.symm hz₂_ne)
    obtain ⟨α₀, α₁, α₂, hSumα, hz₂_eq⟩ := hAffineDecomp y₀ y₁ y₂ z₁ z₂ hD₁
    let D₁ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀)
    let D₂ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀)
    let γ := D₂ / D₁
    have hBaryEq : c2aStdBary z₂ r_opp = γ * c2aStdBary z₁ r_opp := by
      have hAff : c2aStdBary (α₀ • y₀ + α₁ • y₁ + α₂ • y₂ + γ • z₁) r_opp =
          α₀ * c2aStdBary y₀ r_opp + α₁ * c2aStdBary y₁ r_opp +
          α₂ * c2aStdBary y₂ r_opp + γ * c2aStdBary z₁ r_opp := by
        fin_cases r_opp
        · dsimp [c2aStdBary]
          calc 1 - (α₀ * y₀ 0 + α₁ * y₁ 0 + α₂ * y₂ 0 + γ * z₁ 0) -
                (α₀ * y₀ 1 + α₁ * y₁ 1 + α₂ * y₂ 1 + γ * z₁ 1) -
                (α₀ * y₀ 2 + α₁ * y₁ 2 + α₂ * y₂ 2 + γ * z₁ 2)
              = (α₀ + α₁ + α₂ + γ) - (α₀ * y₀ 0 + α₁ * y₁ 0 + α₂ * y₂ 0 + γ * z₁ 0) -
                (α₀ * y₀ 1 + α₁ * y₁ 1 + α₂ * y₂ 1 + γ * z₁ 1) -
                (α₀ * y₀ 2 + α₁ * y₁ 2 + α₂ * y₂ 2 + γ * z₁ 2) := by rw [hSumα]
            _ = α₀ * (1 - y₀ 0 - y₀ 1 - y₀ 2) + α₁ * (1 - y₁ 0 - y₁ 1 - y₁ 2) +
                α₂ * (1 - y₂ 0 - y₂ 1 - y₂ 2) + γ * (1 - z₁ 0 - z₁ 1 - z₁ 2) := by ring
        · simp only [c2aStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · simp only [c2aStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        · simp only [c2aStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change z₂ = α₀ • y₀ + α₁ • y₁ + α₂ • y₂ + γ • z₁ at hz₂_eq
      rw [hz₂_eq, hAff, hy₀, hy₁, hy₂]
      ring
    rw [hBaryEq] at hz₂_pos
    have hγ_pos : 0 < γ := by nlinarith
    have hsq : 0 < D₁ * D₁ := mul_self_pos.mpr hD₁
    have hprod_eq : D₁ * D₂ = (D₁ * D₁) * γ := by
      dsimp [γ]
      calc D₁ * D₂ = D₁ * (D₁ * (D₂ / D₁)) := by rw [mul_div_cancel₀ D₂ hD₁]
        _ = (D₁ * D₁) * (D₂ / D₁) := by ring
    change 0 < D₁ * D₂
    rw [hprod_eq]
    exact mul_pos hsq hγ_pos

  have hPigeonhole1D : ∀ {ι : Type} [Fintype ι] (val : ι → ℝ) (c ρ : ℝ),
      0 < ρ →
      ∃ t ∈ Set.Ioo (c - ρ) (c + ρ), ∀ i : ι, t ≠ val i := by
    intro ι _ val c ρ hρ
    classical
    let F : Finset ℝ := Finset.univ.image val
    let g : Fin (F.card + 1) → ℝ := fun k => c + ρ / ((k.val : ℝ) + 2)
    have hg_in : ∀ k : Fin (F.card + 1), g k ∈ Set.Ioo (c - ρ) (c + ρ) := by
      intro k
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hd_pos : (0 : ℝ) < (k.val : ℝ) + 2 := by linarith
      have hdiv_pos : 0 < ρ / ((k.val : ℝ) + 2) := div_pos hρ hd_pos
      have hdiv_lt : ρ / ((k.val : ℝ) + 2) < ρ := by
        rw [div_lt_iff₀ hd_pos]
        nlinarith
      exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hEq
      dsimp [g] at hEq
      have hdiv_eq : ρ / ((k₁.val : ℝ) + 2) = ρ / ((k₂.val : ℝ) + 2) := by linarith
      have hd1 : ((k₁.val : ℝ) + 2) ≠ 0 := by
        have : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg k₁.val
        linarith
      have hd2 : ((k₂.val : ℝ) + 2) ≠ 0 := by
        have : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg k₂.val
        linarith
      rw [div_eq_div_iff hd1 hd2] at hdiv_eq
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
      have hden_eq : (k₁.val : ℝ) + 2 = (k₂.val : ℝ) + 2 :=
        mul_left_cancel₀ hρ_ne hdiv_eq.symm
      have hcast_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_inj.mp hcast_eq)
    have hex_out : ∃ k : Fin (F.card + 1), g k ∉ F := by
      by_contra hNoOut
      have hSub : Finset.univ.image g ⊆ F := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        by_contra hk_not
        exact hNoOut ⟨k, hk_not⟩
      have hCardLe : (Finset.univ.image g).card ≤ F.card := Finset.card_le_card hSub
      rw [Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_fin] at hCardLe
      omega
    obtain ⟨k₀, hk₀_out⟩ := hex_out
    refine ⟨g k₀, hg_in k₀, ?_⟩
    intro i hEq
    apply hk₀_out
    rw [hEq]
    exact Finset.mem_image_of_mem val (Finset.mem_univ i)

  
  
  
  let pPt : Fin K'.n → (Fin K₁.n → ℝ) := c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ
  let emitTet : (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → t ∈ K₁.tets →
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    fun t ht => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht
  have hLocalEmit' : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        ∃ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          t' ∈ emitTet t ht ∧
          w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) ∧
      (∀ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n, t' ∈ emitTet t ht →
        (zhTetFinset t').card = 4 ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t) ∧
        det3Vec
          (c2aTetCoordProj t (pPt t'.2.1) - c2aTetCoordProj t (pPt t'.1))
          (c2aTetCoordProj t (pPt t'.2.2.1) - c2aTetCoordProj t (pPt t'.1))
          (c2aTetCoordProj t (pPt t'.2.2.2) - c2aTetCoordProj t (pPt t'.1)) ≠ 0) :=
    hLocalEmit
  have hIotaApply : ∀ (z : Fin K'.n → ℝ) (j : Fin K₁.n),
      ι_ref z j = ∑ v : Fin K'.n, z v * pPt v j := by
    intro z j
    change (∑ v : Fin K'.n, z v • pPt v) j = ∑ v : Fin K'.n, z v * pPt v j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hIotaSingle : ∀ q : Fin K'.n, ι_ref (Pi.single q (1 : ℝ)) = pPt q := by
    intro q
    ext j
    rw [hIotaApply, Finset.sum_eq_single q]
    · simp
    · intro b _ hbq
      simp [Pi.single_eq_of_ne hbq]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  have hSingleInSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {q : Fin n},
      q ∈ s → (Pi.single q (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s q hq
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = q <;> simp [hi]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hbq
        simp [Pi.single_eq_of_ne hbq]
      · intro habs
        exact absurd (Finset.mem_univ q) habs
    · intro i hi
      have hne : i ≠ q := fun hEq => hi (hEq ▸ hq)
      exact Pi.single_eq_of_ne hne 1
  have hVertInParent : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (_ht' : t' ∈ emitTet t ht)
      (q : Fin K'.n), q ∈ zhTetFinset t' →
      pPt q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t ht t' ht' q hq
    have hSub := ((hLocalEmit' t ht).2 t' ht').2.1
    rw [← hIotaSingle q]
    exact hSub ⟨Pi.single q 1, hSingleInSimp hq, rfl⟩
  have hK'Nodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K'
  have hSimpCompact : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
    intro s
    let Box : Set (Fin K'.n → ℝ) := Set.pi Set.univ (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)
    have hBoxCompact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier K'.n s) := by
      have hEq : zhSimplexCarrier K'.n s =
          (((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | (0 : ℝ) ≤ w i}) ∩
            {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = (1 : ℝ)}) ∩
           (⋂ i : Fin K'.n, ⋂ (_ : i ∉ s), {w : Fin K'.n → ℝ | w i = (0 : ℝ)})) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (1 : ℝ)))).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i)
            (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (0 : ℝ)))
    have hSubBox : zhSimplexCarrier K'.n s ⊆ Box := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin K'.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    exact IsCompact.of_isClosed_subset hBoxCompact hClosedSimp hSubBox
  have hCont_ref : Continuous ⇑ι_ref := ι_ref.continuous_of_finiteDimensional
  have hSumFilter : ∀ {α : Type} (L : List α) (Q : α → Bool),
      (L.map (fun t => if Q t then (1 : ℕ) else 0)).sum = (L.filter Q).length := by
    intro α L Q
    induction L with
    | nil => simp
    | cons hd tl ih =>
      cases hq : Q hd <;> simp [List.filter, hq, ih, Nat.add_comm]

  
  
  
  have hDichot : ∀ f' : Finset (Fin K'.n),
      f'.card = 3 →
      (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      let w_star : Fin K₁.n → ℝ :=
        ι_ref ((1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ))
      ∃ σ : Finset (Fin K₁.n),
        (∀ j : Fin K₁.n, j ∈ σ ↔ 0 < w_star j) ∧
        ((σ.card = 4 ∧
            (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∨
         (σ.card = 3 ∧
            (∃ t ∈ K₁.tets, σ ⊆ zhTetFinset t) ∧
            (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length =
              (K₁.tets.filter (fun t => decide (σ ⊆ zhTetFinset t))).length)) := by
    intro f' hf'3 hex_t' w_star
    obtain ⟨t'₀, ht'₀_K', hf'_sub0⟩ := hex_t'
    obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hf'_eq⟩ := Finset.card_eq_three.mp hf'3
    let c_f' : Fin K'.n → ℝ :=
      (1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)
    have hc_sum_eq : ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) =
        Pi.single q₀ 1 + Pi.single q₁ 1 + Pi.single q₂ 1 := by
      rw [hf'_eq, Finset.sum_insert (by simp [hq01, hq02]),
          Finset.sum_insert (by simp [hq12]), Finset.sum_singleton, ← add_assoc]
    have hc_f'_eq : c_f' =
        (1 / 3 : ℝ) • (Pi.single q₀ (1 : ℝ) + Pi.single q₁ (1 : ℝ) + Pi.single q₂ (1 : ℝ)) := by
      dsimp [c_f']
      rw [hc_sum_eq]
    have hw_star_eq : w_star = (1 / 3 : ℝ) • (pPt q₀ + pPt q₁ + pPt q₂) := by
      change ι_ref c_f' = _
      rw [hc_f'_eq, map_smul, map_add, map_add, hIotaSingle, hIotaSingle, hIotaSingle]
    have hc_f'_in_sub : ∀ {s : Finset (Fin K'.n)},
        f' ⊆ s → c_f' ∈ zhSimplexCarrier K'.n s := by
      intro s hSub
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hc_f'_eq]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have h0 : (0 : ℝ) ≤ (Pi.single q₀ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₀ <;> simp [h]
        have h1 : (0 : ℝ) ≤ (Pi.single q₁ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₁ <;> simp [h]
        have h2 : (0 : ℝ) ≤ (Pi.single q₂ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₂ <;> simp [h]
        linarith
      · rw [hc_f'_eq]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib]
        rw [(hSingleInSimp (Finset.mem_univ q₀)).2.1,
            (hSingleInSimp (Finset.mem_univ q₁)).2.1,
            (hSingleInSimp (Finset.mem_univ q₂)).2.1]
        ring
      · intro i hi
        have hif : i ∉ f' := fun h => hi (hSub h)
        have hne0 : i ≠ q₀ := fun h => hif (by rw [hf'_eq, h]; simp)
        have hne1 : i ≠ q₁ := fun h => hif (by rw [hf'_eq, h]; simp)
        have hne2 : i ≠ q₂ := fun h => hif (by rw [hf'_eq, h]; simp)
        rw [hc_f'_eq]
        simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    have hc_f'_pos_on_f' : ∀ q ∈ f', c_f' q = 1 / 3 := by
      intro q hq
      rw [hf'_eq] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [hc_f'_eq]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rcases hq with rfl | rfl | rfl
      · simp [Pi.single_eq_of_ne hq01, Pi.single_eq_of_ne hq02]
      · simp [Pi.single_eq_of_ne (Ne.symm hq01), Pi.single_eq_of_ne hq12]
      · simp [Pi.single_eq_of_ne (Ne.symm hq02), Pi.single_eq_of_ne (Ne.symm hq12)]
    have hc_f'_carr : c_f' ∈ K'.carrier :=
      ⟨t'₀, ht'₀_K', hc_f'_in_sub hf'_sub0⟩
    have hFaceIff : ∀ t' ∈ K'.tets,
        f' ⊆ zhTetFinset t' ↔ w_star ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') := by
      intro t' ht'
      constructor
      · intro hSub
        exact ⟨c_f', hc_f'_in_sub hSub, rfl⟩
      · rintro ⟨z', hz'_t', hz'_eq⟩
        have hz'_carr : z' ∈ K'.carrier := ⟨t', ht', hz'_t'⟩
        have hz'_eq_cf : z' = c_f' := hInj_ref hz'_carr hc_f'_carr hz'_eq
        intro q hq
        by_contra hq_not
        have hz0 : z' q = 0 := hz'_t'.2.2 q hq_not
        rw [hz'_eq_cf, hc_f'_pos_on_f' q hq] at hz0
        norm_num at hz0

    have ht'₀_flat : t'₀ ∈ K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2) := ht'₀_K'
    rcases List.mem_flatMap.mp ht'₀_flat with ⟨⟨t₀, ht₀⟩, _, ht'₀_emit⟩
    have hw_star_in_t0 : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
      ((hLocalEmit' t₀ ht₀).2 t'₀ ht'₀_emit).2.1 ((hFaceIff t'₀ ht'₀_K').mp hf'_sub0)

    let σ : Finset (Fin K₁.n) :=
      @Finset.filter (Fin K₁.n) (fun j => 0 < w_star j) (Classical.decPred _) Finset.univ
    have hσ_iff : ∀ j : Fin K₁.n, j ∈ σ ↔ 0 < w_star j := by
      intro j; simp [σ]
    have hσ_sub_t0 : σ ⊆ zhTetFinset t₀ := by
      intro j hj
      have hpos : 0 < w_star j := (hσ_iff j).mp hj
      by_contra hj_not
      linarith [hw_star_in_t0.2.2 j hj_not]
    have hσ_card_le4 : σ.card ≤ 4 := by
      calc σ.card ≤ (zhTetFinset t₀).card := Finset.card_le_card hσ_sub_t0
        _ = 4 := hCard4_K₁ t₀ ht₀
    have hw_star_zero : ∀ j : Fin K₁.n, j ∉ σ → w_star j = 0 := by
      intro j hj
      have hle : w_star j ≤ 0 := not_lt.mp (fun hlt => hj ((hσ_iff j).mpr hlt))
      exact le_antisymm hle (hw_star_in_t0.1 j)
    have hp_zero_of_not_σ : ∀ j : Fin K₁.n, j ∉ σ →
        pPt q₀ j = 0 ∧ pPt q₁ j = 0 ∧ pPt q₂ j = 0 := by
      intro j hj
      have hw0 : w_star j = 0 := hw_star_zero j hj
      rw [hw_star_eq] at hw0
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hw0
      have h0 := (hVertSimp q₀).1 j
      have h1 := (hVertSimp q₁).1 j
      have h2 := (hVertSimp q₂).1 j
      exact ⟨by linarith, by linarith, by linarith⟩

    let xProj : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K'.n → R3 :=
      fun t q => c2aTetCoordProj t (pPt q)
    let detOf : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K'.n → ℝ :=
      fun t d =>
        det3Vec (xProj t q₁ - xProj t q₀) (xProj t q₂ - xProj t q₀) (xProj t d - xProj t q₀)

    have hFourthVert : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
        (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (_ht' : t' ∈ emitTet t ht),
        f' ⊆ zhTetFinset t' →
        ∃ d : Fin K'.n, d ∉ f' ∧ zhTetFinset t' = {q₀, q₁, q₂, d} ∧ detOf t d ≠ 0 := by
      intro t ht t' ht' hSub
      have hCard4' : (zhTetFinset t').card = 4 := ((hLocalEmit' t ht).2 t' ht').1
      have hsdiff : (zhTetFinset t' \ f').card = 1 := by
        rw [Finset.card_sdiff_of_subset hSub, hCard4', hf'3]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hd_mem : d ∈ zhTetFinset t' \ f' := hd_eq ▸ Finset.mem_singleton_self d
      obtain ⟨hd_in, hd_not_f'⟩ := Finset.mem_sdiff.mp hd_mem
      have hSetEq : zhTetFinset t' = {q₀, q₁, q₂, d} := by
        ext x
        constructor
        · intro hx
          by_cases hxf : x ∈ f'
          · rw [hf'_eq] at hxf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxf ⊢
            tauto
          · have hx_sd : x ∈ zhTetFinset t' \ f' := Finset.mem_sdiff.mpr ⟨hx, hxf⟩
            rw [hd_eq, Finset.mem_singleton] at hx_sd
            simp [hx_sd]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hSub (by rw [hf'_eq]; simp)
          · exact hSub (by rw [hf'_eq]; simp)
          · exact hSub (by rw [hf'_eq]; simp)
          · exact hd_in
      have hSubTuple : ({t'.1, t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin K'.n)) ⊆
          {q₀, q₁, q₂, d} := by
        change zhTetFinset t' ⊆ {q₀, q₁, q₂, d}
        rw [hSetEq]
      have hDetNe : detOf t d ≠ 0 :=
        hSub4DetNe (xProj t) t'.1 t'.2.1 t'.2.2.1 t'.2.2.2 q₀ q₁ q₂ d hSubTuple
          ((hLocalEmit' t ht).2 t' ht').2.2
      exact ⟨d, hd_not_f', hSetEq, hDetNe⟩

    obtain ⟨d₀, hd₀_not_f', ht'₀_set, hD0_ne⟩ := hFourthVert t₀ ht₀ t'₀ ht'₀_emit hf'_sub0

    have hσ_card_ge3 : 3 ≤ σ.card := by
      by_contra hlt3
      have hle2 : σ.card ≤ 2 := by omega
      have hσ_ne : σ.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hAllZero : ∀ j : Fin K₁.n, w_star j = 0 := by
          intro j
          apply hw_star_zero j
          rw [hEmpty]
          exact Finset.notMem_empty j
        have hSum1 := hw_star_in_t0.2.1
        simp only [hAllZero, Finset.sum_const_zero] at hSum1
        norm_num at hSum1
      have hex_ab : ∃ a b : Fin K₁.n, σ ⊆ {a, b} := by
        have hpos : 1 ≤ σ.card := Finset.one_le_card.mpr hσ_ne
        have h12 : σ.card = 1 ∨ σ.card = 2 := by omega
        rcases h12 with hc1 | hc2
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
          exact ⟨a, a, by rw [ha]; intro x hx; simp_all⟩
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hc2
          exact ⟨a, b, by rw [hab]⟩
      obtain ⟨a, b, hσ_ab⟩ := hex_ab
      let u_ab : Fin K₁.n → ℝ := Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ)
      have hLine : ∀ q : Fin K'.n,
          (∀ j : Fin K₁.n, j ∉ σ → pPt q j = 0) →
          ∃ θ : ℝ, pPt q = Pi.single a (1 : ℝ) + θ • u_ab := by
        intro q hq_zero
        have hOut : ∀ j : Fin K₁.n, j ∉ ({a, b} : Finset (Fin K₁.n)) → pPt q j = 0 :=
          fun j hj => hq_zero j (fun hs => hj (hσ_ab hs))
        have hSumAB : ∑ j ∈ ({a, b} : Finset (Fin K₁.n)), pPt q j = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hOut j hj)]
          exact (hVertSimp q).2
        by_cases hab : a = b
        · subst hab
          simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hSumAB
          refine ⟨0, ?_⟩
          ext j
          by_cases hja : j = a
          · subst hja; simp [hSumAB]
          · have hj_out : j ∉ ({a, a} : Finset (Fin K₁.n)) := by simp [hja]
            simp [hOut j hj_out, Pi.single_eq_of_ne hja]
        · rw [Finset.sum_pair hab] at hSumAB
          refine ⟨pPt q b, ?_⟩
          ext j
          simp only [u_ab, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          by_cases hja : j = a
          · subst hja
            simp [Pi.single_eq_of_ne hab]
            linarith
          · by_cases hjb : j = b
            · subst hjb
              simp [Pi.single_eq_of_ne (Ne.symm hab)]
            · have hj_out : j ∉ ({a, b} : Finset (Fin K₁.n)) := by simp [hja, hjb]
              simp [hOut j hj_out, Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb]
      obtain ⟨θ₀, hθ₀⟩ := hLine q₀ (fun j hj => (hp_zero_of_not_σ j hj).1)
      obtain ⟨θ₁, hθ₁⟩ := hLine q₁ (fun j hj => (hp_zero_of_not_σ j hj).2.1)
      obtain ⟨θ₂, hθ₂⟩ := hLine q₂ (fun j hj => (hp_zero_of_not_σ j hj).2.2)
      let v_dir : R3 := c2aTetCoordProj t₀ u_ab
      have hx1 : xProj t₀ q₁ - xProj t₀ q₀ = (θ₁ - θ₀) • v_dir := by
        dsimp [xProj, v_dir]
        rw [hθ₁, hθ₀, map_add, map_add, map_smul, map_smul]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hx2 : xProj t₀ q₂ - xProj t₀ q₀ = (θ₂ - θ₀) • v_dir := by
        dsimp [xProj, v_dir]
        rw [hθ₂, hθ₀, map_add, map_add, map_smul, map_smul]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hDetZero : detOf t₀ d₀ = 0 := by
        dsimp [detOf]
        rw [hx1, hx2]
        exact hCollinearZero v_dir (xProj t₀ d₀ - xProj t₀ q₀) (θ₁ - θ₀) (θ₂ - θ₀)
      exact hD0_ne hDetZero

    have hConvComb4InSimp : ∀ (d : Fin K'.n) (lam : Fin 4 → ℝ),
        (∀ j : Fin 4, 0 ≤ lam j) →
        (∑ j : Fin 4, lam j = 1) →
        (lam 0 • Pi.single q₀ (1 : ℝ) + lam 1 • Pi.single q₁ (1 : ℝ) +
          lam 2 • Pi.single q₂ (1 : ℝ) + lam 3 • Pi.single d (1 : ℝ)) ∈
          zhSimplexCarrier K'.n {q₀, q₁, q₂, d} := by
      intro d lam hnn hsum
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have p0 : (0 : ℝ) ≤ (Pi.single q₀ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₀ <;> simp [h]
        have p1 : (0 : ℝ) ≤ (Pi.single q₁ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₁ <;> simp [h]
        have p2 : (0 : ℝ) ≤ (Pi.single q₂ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₂ <;> simp [h]
        have p3 : (0 : ℝ) ≤ (Pi.single d (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = d <;> simp [h]
        exact add_nonneg
          (add_nonneg (add_nonneg (mul_nonneg (hnn 0) p0) (mul_nonneg (hnn 1) p1))
            (mul_nonneg (hnn 2) p2))
          (mul_nonneg (hnn 3) p3)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [(hSingleInSimp (Finset.mem_univ q₀)).2.1,
            (hSingleInSimp (Finset.mem_univ q₁)).2.1,
            (hSingleInSimp (Finset.mem_univ q₂)).2.1,
            (hSingleInSimp (Finset.mem_univ d)).2.1]
        rw [Fin.sum_univ_four] at hsum
        linarith
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2.1,
          Pi.single_eq_of_ne hi.2.2.1, Pi.single_eq_of_ne hi.2.2.2]

    have hHalfUnique : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
        (t'₁ t'₂ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (_ht'₁ : t'₁ ∈ emitTet t ht) (_ht'₂ : t'₂ ∈ emitTet t ht)
        (d₁ d₂ : Fin K'.n),
        d₁ ∉ f' → d₂ ∉ f' →
        zhTetFinset t'₁ = {q₀, q₁, q₂, d₁} →
        zhTetFinset t'₂ = {q₀, q₁, q₂, d₂} →
        0 < detOf t d₁ * detOf t d₂ →
        t'₁ = t'₂ := by
      intro t ht t'₁ t'₂ ht'₁ ht'₂ d₁ d₂ _hd₁ hd₂ hset₁ hset₂ hProdPos
      obtain ⟨lam₁, lam₂, hlam₁_nn, hlam₁_sum, hlam₂_nn, hlam₂_sum, hlam₂_3_pos, hCombEq⟩ :=
        hSameSideCramer (xProj t q₀) (xProj t q₁) (xProj t q₂) (xProj t d₁) (xProj t d₂) hProdPos
      let z'₁ : Fin K'.n → ℝ :=
        lam₁ 0 • Pi.single q₀ (1 : ℝ) + lam₁ 1 • Pi.single q₁ (1 : ℝ) +
          lam₁ 2 • Pi.single q₂ (1 : ℝ) + lam₁ 3 • Pi.single d₁ (1 : ℝ)
      let z'₂ : Fin K'.n → ℝ :=
        lam₂ 0 • Pi.single q₀ (1 : ℝ) + lam₂ 1 • Pi.single q₁ (1 : ℝ) +
          lam₂ 2 • Pi.single q₂ (1 : ℝ) + lam₂ 3 • Pi.single d₂ (1 : ℝ)
      have hz'₁_in : z'₁ ∈ zhSimplexCarrier K'.n (zhTetFinset t'₁) := by
        rw [hset₁]; exact hConvComb4InSimp d₁ lam₁ hlam₁_nn hlam₁_sum
      have hz'₂_in : z'₂ ∈ zhSimplexCarrier K'.n (zhTetFinset t'₂) := by
        rw [hset₂]; exact hConvComb4InSimp d₂ lam₂ hlam₂_nn hlam₂_sum
      have ht'₁_K' : t'₁ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'₁⟩
      have ht'₂_K' : t'₂ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'₂⟩
      have hw₁_in_t : ι_ref z'₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ((hLocalEmit' t ht).2 t'₁ ht'₁).2.1 ⟨z'₁, hz'₁_in, rfl⟩
      have hw₂_in_t : ι_ref z'₂ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ((hLocalEmit' t ht).2 t'₂ ht'₂).2.1 ⟨z'₂, hz'₂_in, rfl⟩
      have hProjEq : c2aTetCoordProj t (ι_ref z'₁) = c2aTetCoordProj t (ι_ref z'₂) := by
        dsimp [z'₁, z'₂]
        simp only [map_add, map_smul, hIotaSingle]
        exact hCombEq
      have hIotaEq : ι_ref z'₁ = ι_ref z'₂ :=
        (hTetProjSlot K₁.n t (hCard4_K₁ t ht)).1 hw₁_in_t hw₂_in_t hProjEq
      have hzEq : z'₁ = z'₂ :=
        hInj_ref ⟨t'₁, ht'₁_K', hz'₁_in⟩ ⟨t'₂, ht'₂_K', hz'₂_in⟩ hIotaEq
      have hd₂_ne0 : d₂ ≠ q₀ := fun h => hd₂ (by rw [hf'_eq, h]; simp)
      have hd₂_ne1 : d₂ ≠ q₁ := fun h => hd₂ (by rw [hf'_eq, h]; simp)
      have hd₂_ne2 : d₂ ≠ q₂ := fun h => hd₂ (by rw [hf'_eq, h]; simp)
      have heval : z'₁ d₂ = z'₂ d₂ := congrFun hzEq d₂
      dsimp [z'₁, z'₂] at heval
      simp only [Pi.single_eq_of_ne hd₂_ne0, Pi.single_eq_of_ne hd₂_ne1,
        Pi.single_eq_of_ne hd₂_ne2, Pi.single_eq_same, mul_zero, add_zero, zero_add,
        mul_one] at heval
      have hd_eq : d₁ = d₂ := by
        by_contra hne
        rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero] at heval
        linarith
      subst hd_eq
      exact List.inj_on_of_nodup_map hNodup_K' ht'₁_K' ht'₂_K' (by rw [hset₁, hset₂])

    let P_f' : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Bool :=
      fun t' => decide (f' ⊆ zhTetFinset t')

    refine ⟨σ, hσ_iff, ?_⟩
    have hCard34 : σ.card = 4 ∨ σ.card = 3 := by omega
    rcases hCard34 with hσ4 | hσ3
    · 
      left
      refine ⟨hσ4, ?_⟩
      have hσ_eq_t0 : σ = zhTetFinset t₀ :=
        Finset.eq_of_subset_of_card_le hσ_sub_t0 (by rw [hCard4_K₁ t₀ ht₀, hσ4])
      have hOnlyT0 : ∀ t' ∈ K'.tets, f' ⊆ zhTetFinset t' → t' ∈ emitTet t₀ ht₀ := by
        intro t' ht'_K' hSub
        have ht'_flat : t' ∈ K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2) := ht'_K'
        rcases List.mem_flatMap.mp ht'_flat with ⟨⟨t, ht⟩, _, ht'_emit⟩
        have hw_in_t : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          ((hLocalEmit' t ht).2 t' ht'_emit).2.1 ((hFaceIff t' ht'_K').mp hSub)
        have ht0_sub_t : zhTetFinset t₀ ⊆ zhTetFinset t := by
          rw [← hσ_eq_t0]
          intro j hj
          have hpos : 0 < w_star j := (hσ_iff j).mp hj
          by_contra hj_not
          linarith [hw_in_t.2.2 j hj_not]
        have hSetEq : zhTetFinset t₀ = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le ht0_sub_t
            (by rw [hCard4_K₁ t ht, hCard4_K₁ t₀ ht₀])
        have ht_eq : t₀ = t := List.inj_on_of_nodup_map hNodup_K₁ ht₀ ht hSetEq
        subst ht_eq
        exact ht'_emit

      let S_miss : Set (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
        {t'' | t'' ∈ emitTet t₀ ht₀ ∧ w_star ∉ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'')}
      let B_miss : Set (Fin K₁.n → ℝ) :=
        ⋃ t'' ∈ S_miss, ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'')
      have hClosed_Bmiss : IsClosed B_miss :=
        S_miss.toFinite.isClosed_biUnion fun t'' _ =>
          ((hSimpCompact (zhTetFinset t'')).image hCont_ref).isClosed
      have hw_not_Bmiss : w_star ∉ B_miss := by
        intro hw_in
        rcases Set.mem_iUnion₂.mp hw_in with ⟨t'', ht''_S, hw_img⟩
        exact ht''_S.2 hw_img
      obtain ⟨r_open, hr_open_pos, hBallSub⟩ :=
        Metric.isOpen_iff.mp hClosed_Bmiss.isOpen_compl w_star hw_not_Bmiss

      have hw_pos_t0 : ∀ j ∈ zhTetFinset t₀, 0 < w_star j := by
        intro j hj
        rw [← hσ_eq_t0] at hj
        exact (hσ_iff j).mp hj
      let μ : ℝ :=
        min (min (w_star t₀.1) (w_star t₀.2.1)) (min (w_star t₀.2.2.1) (w_star t₀.2.2.2))
      have hμ_pos : 0 < μ :=
        lt_min
          (lt_min (hw_pos_t0 t₀.1 (by simp [zhTetFinset]))
                  (hw_pos_t0 t₀.2.1 (by simp [zhTetFinset])))
          (lt_min (hw_pos_t0 t₀.2.2.1 (by simp [zhTetFinset]))
                  (hw_pos_t0 t₀.2.2.2 (by simp [zhTetFinset])))
      let ε : ℝ := min μ (r_open / 2)
      have hε_pos : 0 < ε := lt_min hμ_pos (half_pos hr_open_pos)
      have hε_le_μ : ε ≤ μ := min_le_left _ _
      have hε_le_r : ε ≤ r_open / 2 := min_le_right _ _

      have hp_d0_in_t0 : pPt d₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
        hVertInParent t₀ ht₀ t'₀ ht'₀_emit d₀ (by rw [ht'₀_set]; simp)

      let w_ε : Fin K₁.n → ℝ := (1 + ε) • w_star - ε • pPt d₀
      have hw_ε_in_t0 : w_ε ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          dsimp [w_ε]
          have hp_le1 : pPt d₀ j ≤ 1 := by
            have hle := Finset.single_le_sum (fun i _ => (hVertSimp d₀).1 i) (Finset.mem_univ j)
            linarith [(hVertSimp d₀).2]
          by_cases hj : j ∈ zhTetFinset t₀
          · have hμ_le_w : μ ≤ w_star j := by
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl | rfl | rfl
              · exact le_trans (min_le_left _ _) (min_le_left _ _)
              · exact le_trans (min_le_left _ _) (min_le_right _ _)
              · exact le_trans (min_le_right _ _) (min_le_left _ _)
              · exact le_trans (min_le_right _ _) (min_le_right _ _)
            have hw_nn := hw_star_in_t0.1 j
            nlinarith
          · rw [hw_star_in_t0.2.2 j hj, hp_d0_in_t0.2.2 j hj]
            ring_nf
            exact le_rfl
        · dsimp [w_ε]
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hw_star_in_t0.2.1, (hVertSimp d₀).2]
          ring
        · intro j hj
          dsimp [w_ε]
          rw [hw_star_in_t0.2.2 j hj, hp_d0_in_t0.2.2 j hj]
          ring

      have hw_ε_ball : w_ε ∈ Metric.ball w_star r_open := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr_open_pos]
        intro j
        rw [Real.dist_eq]
        have hdiff : w_ε j - w_star j = ε * (w_star j - pPt d₀ j) := by
          dsimp [w_ε]; ring
        rw [hdiff, abs_mul, abs_of_pos hε_pos]
        have hw_nn : 0 ≤ w_star j := hw_star_in_t0.1 j
        have hw_le1 : w_star j ≤ 1 := by
          have hle := Finset.single_le_sum (fun i _ => hw_star_in_t0.1 i) (Finset.mem_univ j)
          linarith [hw_star_in_t0.2.1]
        have hp_nn : 0 ≤ pPt d₀ j := (hVertSimp d₀).1 j
        have hp_le1 : pPt d₀ j ≤ 1 := by
          have hle := Finset.single_le_sum (fun i _ => (hVertSimp d₀).1 i) (Finset.mem_univ j)
          linarith [(hVertSimp d₀).2]
        have habs : |w_star j - pPt d₀ j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith

      have hw_ε_not_Bmiss : w_ε ∉ B_miss := hBallSub hw_ε_ball
      obtain ⟨t'₁, ht'₁_emit, hz'_ε_img⟩ := (hLocalEmit' t₀ ht₀).1 w_ε hw_ε_in_t0
      have ht'₁_K' : t'₁ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, ht'₁_emit⟩
      have hw_star_in_t'₁ : w_star ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'₁) := by
        by_contra hNot
        exact hw_ε_not_Bmiss (Set.mem_iUnion₂.mpr ⟨t'₁, ⟨ht'₁_emit, hNot⟩, hz'_ε_img⟩)
      have hf'_sub1 : f' ⊆ zhTetFinset t'₁ := (hFaceIff t'₁ ht'₁_K').mpr hw_star_in_t'₁
      obtain ⟨d₁, hd₁_not_f', ht'₁_set, hD1_ne⟩ := hFourthVert t₀ ht₀ t'₁ ht'₁_emit hf'_sub1
      rcases hz'_ε_img with ⟨z'_ε, hz'_ε_in, hz'_ε_eq⟩

      have hd₁_ne0 : q₀ ≠ d₁ := fun h => hd₁_not_f' (by rw [hf'_eq, ← h]; simp)
      have hd₁_ne1 : q₁ ≠ d₁ := fun h => hd₁_not_f' (by rw [hf'_eq, ← h]; simp)
      have hd₁_ne2 : q₂ ≠ d₁ := fun h => hd₁_not_f' (by rw [hf'_eq, ← h]; simp)
      have hz_sum4 : z'_ε q₀ + z'_ε q₁ + z'_ε q₂ + z'_ε d₁ = 1 := by
        have hs : ∑ q ∈ zhTetFinset t'₁, z'_ε q = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz'_ε_in.2.2 q hq)]
          exact hz'_ε_in.2.1
        rw [ht'₁_set,
            Finset.sum_insert (by simp [hq01, hq02, hd₁_ne0]),
            Finset.sum_insert (by simp [hq12, hd₁_ne1]),
            Finset.sum_insert (by simp [hd₁_ne2]),
            Finset.sum_singleton] at hs
        linarith
      have hIota_zε : ι_ref z'_ε =
          z'_ε q₀ • pPt q₀ + z'_ε q₁ • pPt q₁ + z'_ε q₂ • pPt q₂ + z'_ε d₁ • pPt d₁ := by
        ext j
        rw [hIotaApply, ← Finset.sum_subset (Finset.subset_univ (zhTetFinset t'₁))
          (fun q _ hq => by rw [hz'_ε_in.2.2 q hq, zero_mul])]
        rw [ht'₁_set,
            Finset.sum_insert (by simp [hq01, hq02, hd₁_ne0]),
            Finset.sum_insert (by simp [hq12, hd₁_ne1]),
            Finset.sum_insert (by simp [hd₁_ne2]),
            Finset.sum_singleton]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring

      have hLHS_proj : c2aTetCoordProj t₀ (ι_ref z'_ε) - xProj t₀ q₀ =
          z'_ε q₁ • (xProj t₀ q₁ - xProj t₀ q₀) +
          z'_ε q₂ • (xProj t₀ q₂ - xProj t₀ q₀) +
          z'_ε d₁ • (xProj t₀ d₁ - xProj t₀ q₀) := by
        rw [hIota_zε]
        simp only [map_add, map_smul]
        ext i
        change (z'_ε q₀ * xProj t₀ q₀ i + z'_ε q₁ * xProj t₀ q₁ i +
                z'_ε q₂ * xProj t₀ q₂ i + z'_ε d₁ * xProj t₀ d₁ i) - xProj t₀ q₀ i = _
        have h1 : xProj t₀ q₀ i =
            (z'_ε q₀ + z'_ε q₁ + z'_ε q₂ + z'_ε d₁) * xProj t₀ q₀ i := by
          rw [hz_sum4, one_mul]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linarith

      have hRHS_proj : c2aTetCoordProj t₀ w_ε - xProj t₀ q₀ =
          ((1 + ε) / 3) • (xProj t₀ q₁ - xProj t₀ q₀) +
          ((1 + ε) / 3) • (xProj t₀ q₂ - xProj t₀ q₀) +
          (-ε) • (xProj t₀ d₀ - xProj t₀ q₀) := by
        dsimp [w_ε]
        rw [hw_star_eq]
        simp only [map_sub, map_smul, map_add]
        ext i
        change (1 + ε) * ((1 / 3 : ℝ) * (xProj t₀ q₀ i + xProj t₀ q₁ i + xProj t₀ q₂ i)) -
            ε * xProj t₀ d₀ i - xProj t₀ q₀ i = _
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring

      have hDetRel : z'_ε d₁ * detOf t₀ d₁ = (-ε) * detOf t₀ d₀ := by
        have hProjEq : c2aTetCoordProj t₀ (ι_ref z'_ε) - xProj t₀ q₀ =
            c2aTetCoordProj t₀ w_ε - xProj t₀ q₀ := by rw [hz'_ε_eq]
        have hD_eq := congrArg
          (det3Vec (xProj t₀ q₁ - xProj t₀ q₀) (xProj t₀ q₂ - xProj t₀ q₀)) hProjEq
        rw [hLHS_proj, hRHS_proj,
            hDetLin3 _ _ _ (z'_ε q₁) (z'_ε q₂) (z'_ε d₁),
            hDetLin3 _ _ _ ((1 + ε) / 3) ((1 + ε) / 3) (-ε)] at hD_eq
        exact hD_eq

      have hc3_nn : 0 ≤ z'_ε d₁ := hz'_ε_in.1 d₁
      have hc3_ne : z'_ε d₁ ≠ 0 := by
        intro hc0
        rw [hc0, zero_mul] at hDetRel
        have hne : (-ε) * detOf t₀ d₀ ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hε_pos)) hD0_ne
        exact hne hDetRel.symm
      have hc3_pos : 0 < z'_ε d₁ := lt_of_le_of_ne hc3_nn (Ne.symm hc3_ne)
      have hOppSign : detOf t₀ d₀ * detOf t₀ d₁ < 0 := by
        have hsq : 0 < detOf t₀ d₀ * detOf t₀ d₀ := mul_self_pos.mpr hD0_ne
        have hmul : z'_ε d₁ * (detOf t₀ d₀ * detOf t₀ d₁) =
            (-ε) * (detOf t₀ d₀ * detOf t₀ d₀) := by
          calc z'_ε d₁ * (detOf t₀ d₀ * detOf t₀ d₁)
              = detOf t₀ d₀ * (z'_ε d₁ * detOf t₀ d₁) := by ring
            _ = detOf t₀ d₀ * ((-ε) * detOf t₀ d₀) := by rw [hDetRel]
            _ = (-ε) * (detOf t₀ d₀ * detOf t₀ d₀) := by ring
        nlinarith
      have ht01_ne : t'₀ ≠ t'₁ := by
        intro hEq
        have hd_eq : d₀ = d₁ := by
          have hs : ({q₀, q₁, q₂, d₀} : Finset (Fin K'.n)) = {q₀, q₁, q₂, d₁} := by
            rw [← ht'₀_set, ← ht'₁_set, hEq]
          have hd0_in : d₀ ∈ ({q₀, q₁, q₂, d₁} : Finset (Fin K'.n)) := by
            rw [← hs]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd0_in
          rcases hd0_in with rfl | rfl | rfl | rfl
          · exfalso; exact hd₀_not_f' (by rw [hf'_eq]; simp)
          · exfalso; exact hd₀_not_f' (by rw [hf'_eq]; simp)
          · exfalso; exact hd₀_not_f' (by rw [hf'_eq]; simp)
          · rfl
        rw [hd_eq] at hOppSign
        linarith [mul_self_nonneg (detOf t₀ d₁)]

      have hFilterFinset : (K'.tets.filter P_f').toFinset = {t'₀, t'₁} := by
        ext t'
        simp only [List.mem_toFinset, List.mem_filter, P_f', decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ht'_K', hSub⟩
          have ht'_emit : t' ∈ emitTet t₀ ht₀ := hOnlyT0 t' ht'_K' hSub
          obtain ⟨d, hd_not_f', ht'_set, hD_ne⟩ := hFourthVert t₀ ht₀ t' ht'_emit hSub
          have hProdNe : detOf t₀ d₀ * detOf t₀ d ≠ 0 := mul_ne_zero hD0_ne hD_ne
          rcases lt_or_gt_of_ne hProdNe with hNeg | hPos
          · right
            have hPos1 : 0 < detOf t₀ d₁ * detOf t₀ d := by
              have hsq : 0 < detOf t₀ d₀ * detOf t₀ d₀ := mul_self_pos.mpr hD0_ne
              have hpos_prod : 0 < (detOf t₀ d₀ * detOf t₀ d₁) * (detOf t₀ d₀ * detOf t₀ d) :=
                mul_pos_of_neg_of_neg hOppSign hNeg
              have hid : (detOf t₀ d₀ * detOf t₀ d₁) * (detOf t₀ d₀ * detOf t₀ d) =
                  (detOf t₀ d₀ * detOf t₀ d₀) * (detOf t₀ d₁ * detOf t₀ d) := by ring
              rw [hid] at hpos_prod
              nlinarith
            exact (hHalfUnique t₀ ht₀ t'₁ t' ht'₁_emit ht'_emit d₁ d
              hd₁_not_f' hd_not_f' ht'₁_set ht'_set hPos1).symm
          · left
            exact (hHalfUnique t₀ ht₀ t'₀ t' ht'₀_emit ht'_emit d₀ d
              hd₀_not_f' hd_not_f' ht'₀_set ht'_set hPos).symm
        · rintro (rfl | rfl)
          · exact ⟨ht'₀_K', hf'_sub0⟩
          · exact ⟨ht'₁_K', hf'_sub1⟩

      rw [← List.toFinset_card_of_nodup (hK'Nodup.filter P_f'), hFilterFinset,
          Finset.card_pair ht01_ne]

    · 
      right
      refine ⟨hσ3, ⟨t₀, ht₀, hσ_sub_t0⟩, ?_⟩
      let Q_σ : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool :=
        fun t => decide (σ ⊆ zhTetFinset t)
      have hPerParent : ∀ x : {t // t ∈ K₁.tets},
          ((emitTet x.1 x.2).filter P_f').length = if Q_σ x.1 then 1 else 0 := by
        rintro ⟨t, ht⟩
        have hEmitNodup : (emitTet t ht).Nodup :=
          (List.nodup_flatMap.mp hK'Nodup).1 ⟨t, ht⟩ (List.mem_attach _ _)
        by_cases hSub_σ : σ ⊆ zhTetFinset t
        · have hQ_true : Q_σ t = true := decide_eq_true hSub_σ
          rw [hQ_true]
          simp only [↓reduceIte]
          have hw_in_t : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
            refine ⟨hw_star_in_t0.1, hw_star_in_t0.2.1, ?_⟩
            intro j hj
            exact hw_star_zero j (fun hs => hj (hSub_σ hs))
          obtain ⟨t'₁, ht'₁_emit, hw_img1⟩ := (hLocalEmit' t ht).1 w_star hw_in_t
          have ht'₁_K' : t'₁ ∈ K'.tets :=
            List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'₁_emit⟩
          have hf'_sub1 : f' ⊆ zhTetFinset t'₁ := (hFaceIff t'₁ ht'₁_K').mpr hw_img1
          obtain ⟨d₁, hd₁_not_f', ht'₁_set, hD1_ne⟩ := hFourthVert t ht t'₁ ht'₁_emit hf'_sub1

          have hsdiff_opp : (zhTetFinset t \ σ).card = 1 := by
            rw [Finset.card_sdiff_of_subset hSub_σ, hCard4_K₁ t ht, hσ3]
          obtain ⟨v_opp, hv_opp_eq⟩ := Finset.card_eq_one.mp hsdiff_opp
          have hv_opp_mem : v_opp ∈ zhTetFinset t \ σ :=
            hv_opp_eq ▸ Finset.mem_singleton_self v_opp
          obtain ⟨hv_opp_in, hv_opp_not_σ⟩ := Finset.mem_sdiff.mp hv_opp_mem
          obtain ⟨r_opp, hr_opp⟩ :=
            (hTetProjSlot K₁.n t (hCard4_K₁ t ht)).2.2.2 v_opp hv_opp_in
          have hReadout_t := (hTetProjSlot K₁.n t (hCard4_K₁ t ht)).2.1
          have hp_zero_opp := hp_zero_of_not_σ v_opp hv_opp_not_σ
          have hy0_opp : c2aStdBary (xProj t q₀) r_opp = 0 := by
            rw [hReadout_t (pPt q₀)
                  (hVertInParent t ht t'₁ ht'₁_emit q₀ (by rw [ht'₁_set]; simp)) r_opp,
                hr_opp, hp_zero_opp.1]
          have hy1_opp : c2aStdBary (xProj t q₁) r_opp = 0 := by
            rw [hReadout_t (pPt q₁)
                  (hVertInParent t ht t'₁ ht'₁_emit q₁ (by rw [ht'₁_set]; simp)) r_opp,
                hr_opp, hp_zero_opp.2.1]
          have hy2_opp : c2aStdBary (xProj t q₂) r_opp = 0 := by
            rw [hReadout_t (pPt q₂)
                  (hVertInParent t ht t'₁ ht'₁_emit q₂ (by rw [ht'₁_set]; simp)) r_opp,
                hr_opp, hp_zero_opp.2.2]
          have hz1_opp_nn : 0 ≤ c2aStdBary (xProj t d₁) r_opp := by
            rw [hReadout_t (pPt d₁)
                  (hVertInParent t ht t'₁ ht'₁_emit d₁ (by rw [ht'₁_set]; simp)) r_opp,
                hr_opp]
            exact (hVertSimp d₁).1 v_opp

          have hFilterSingleton : ((emitTet t ht).filter P_f').toFinset = {t'₁} := by
            ext t'
            simp only [List.mem_toFinset, List.mem_filter, P_f', decide_eq_true_eq,
              Finset.mem_singleton]
            constructor
            · rintro ⟨ht'_emit, hSub⟩
              obtain ⟨d, hd_not_f', ht'_set, hD_ne⟩ := hFourthVert t ht t' ht'_emit hSub
              have hz_opp_nn : 0 ≤ c2aStdBary (xProj t d) r_opp := by
                rw [hReadout_t (pPt d)
                      (hVertInParent t ht t' ht'_emit d (by rw [ht'_set]; simp)) r_opp,
                    hr_opp]
                exact (hVertSimp d).1 v_opp
              have hSameSide : 0 < detOf t d₁ * detOf t d :=
                hOppSlotSign r_opp (xProj t q₀) (xProj t q₁) (xProj t q₂)
                  (xProj t d₁) (xProj t d)
                  hy0_opp hy1_opp hy2_opp hz1_opp_nn hz_opp_nn hD1_ne hD_ne
              exact (hHalfUnique t ht t'₁ t' ht'₁_emit ht'_emit d₁ d
                hd₁_not_f' hd_not_f' ht'₁_set ht'_set hSameSide).symm
            · rintro rfl
              exact ⟨ht'₁_emit, hf'_sub1⟩
          rw [← List.toFinset_card_of_nodup (hEmitNodup.filter P_f'), hFilterSingleton,
              Finset.card_singleton]
        · have hQ_false : Q_σ t = false := decide_eq_false hSub_σ
          rw [hQ_false]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff,
            List.filter_eq_nil_iff, P_f', decide_eq_true_eq]
          intro t' ht'_emit hSub
          have ht'_K' : t' ∈ K'.tets :=
            List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'_emit⟩
          have hw_in_t : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
            ((hLocalEmit' t ht).2 t' ht'_emit).2.1 ((hFaceIff t' ht'_K').mp hSub)
          apply hSub_σ
          intro j hj
          have hpos : 0 < w_star j := (hσ_iff j).mp hj
          by_contra hj_not
          linarith [hw_in_t.2.2 j hj_not]

      have hFlatLen : (K'.tets.filter P_f').length =
          (K₁.tets.attach.map (fun x => ((emitTet x.1 x.2).filter P_f').length)).sum := by
        change ((K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2)).filter P_f').length = _
        rw [List.filter_flatMap, List.length_flatMap]
      rw [hFlatLen]
      have hMapEq : K₁.tets.attach.map (fun x => ((emitTet x.1 x.2).filter P_f').length) =
          K₁.tets.map (fun t => if Q_σ t then (1 : ℕ) else 0) := by
        calc K₁.tets.attach.map (fun x => ((emitTet x.1 x.2).filter P_f').length)
            = K₁.tets.attach.map (fun x => if Q_σ x.1 then (1 : ℕ) else 0) := by
              congr 1; ext x; exact hPerParent x
          _ = (K₁.tets.attach.map Subtype.val).map (fun t => if Q_σ t then (1 : ℕ) else 0) := by
              rw [List.map_map]; rfl
          _ = K₁.tets.map (fun t => if Q_σ t then (1 : ℕ) else 0) := by
              rw [List.attach_map_subtype_val]
      rw [hMapEq, hSumFilter]

  
  
  
  have hBdryFaceHasTet : ∀ (M : ZHCombMan3) (g : Finset (Fin M.n)),
      M.isBdryFace g → ∃ t ∈ M.tets, g ⊆ zhTetFinset t := by
    intro M g ⟨_, hlen⟩
    cases hfl : M.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hg_dec⟩ := List.mem_filter.mp ht_mem
      exact ⟨t, ht_tets, of_decide_eq_true hg_dec⟩

  
  have hC5 : ∀ f' : Finset (Fin K'.n), f'.card = 3 →
      (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
      (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    intro f' hf'3 hex_t'
    obtain ⟨σ, _, hCases⟩ := hDichot f' hf'3 hex_t'
    rcases hCases with ⟨_, hlen2⟩ | ⟨hσ3, hex_t, hlen_eq⟩
    · exact Or.inr hlen2
    · rw [hlen_eq]
      exact hMult_K₁ σ hσ3 hex_t

  
  have hMapSimpSub : ∀ (s' : Finset (Fin K'.n)) (s : Finset (Fin K₁.n)),
      (∀ q ∈ s', ∀ j : Fin K₁.n, j ∉ s → pPt q j = 0) →
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ zhSimplexCarrier K₁.n s := by
    intro s' s hZero y hy
    rcases hy with ⟨z', hz', rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hIotaApply]
      exact Finset.sum_nonneg fun q _ => mul_nonneg (hz'.1 q) ((hVertSimp q).1 i)
    · simp_rw [hIotaApply]
      rw [Finset.sum_comm]
      have hrow : ∀ q : Fin K'.n, ∑ i : Fin K₁.n, z' q * pPt q i = z' q := by
        intro q
        rw [← Finset.mul_sum, (hVertSimp q).2, mul_one]
      simp_rw [hrow]
      exact hz'.2.1
    · intro j hj
      rw [hIotaApply]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hqs : q ∈ s'
      · rw [hZero q hqs j hj, mul_zero]
      · rw [hz'.2.2 q hqs, zero_mul]

  have hSuppEquiv : ∀ (f' : Finset (Fin K'.n)) (_hf'3 : f'.card = 3)
      (σ : Finset (Fin K₁.n)),
      (∀ j : Fin K₁.n, j ∈ σ ↔
        0 < ι_ref ((1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)) j) →
      ∀ (f_b : Finset (Fin K₁.n)),
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_b ↔ σ ⊆ f_b := by
    intro f' hf'3 σ hσ_iff f_b
    let c_f' : Fin K'.n → ℝ :=
      (1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)
    let w_star : Fin K₁.n → ℝ := ι_ref c_f'
    obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hf'_eq⟩ := Finset.card_eq_three.mp hf'3
    have hc_sum : ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) =
        Pi.single q₀ 1 + Pi.single q₁ 1 + Pi.single q₂ 1 := by
      rw [hf'_eq, Finset.sum_insert (by simp [hq01, hq02]),
          Finset.sum_insert (by simp [hq12]), Finset.sum_singleton, ← add_assoc]
    have hc_in : c_f' ∈ zhSimplexCarrier K'.n f' := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp [c_f']
        rw [hc_sum]
        simp only [Pi.add_apply]
        have p0 : (0 : ℝ) ≤ (Pi.single q₀ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₀ <;> simp [h]
        have p1 : (0 : ℝ) ≤ (Pi.single q₁ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₁ <;> simp [h]
        have p2 : (0 : ℝ) ≤ (Pi.single q₂ (1 : ℝ) : Fin K'.n → ℝ) i := by
          by_cases h : i = q₂ <;> simp [h]
        linarith
      · dsimp [c_f']
        rw [hc_sum]
        simp only [Pi.add_apply, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [(hSingleInSimp (Finset.mem_univ q₀)).2.1,
            (hSingleInSimp (Finset.mem_univ q₁)).2.1,
            (hSingleInSimp (Finset.mem_univ q₂)).2.1]
        ring
      · intro i hi
        have hne0 : i ≠ q₀ := fun h => hi (by rw [hf'_eq, h]; simp)
        have hne1 : i ≠ q₁ := fun h => hi (by rw [hf'_eq, h]; simp)
        have hne2 : i ≠ q₂ := fun h => hi (by rw [hf'_eq, h]; simp)
        dsimp [c_f']
        rw [hc_sum]
        simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    constructor
    · intro hSub j hj
      have hw_fb : w_star ∈ zhSimplexCarrier K₁.n f_b := hSub ⟨c_f', hc_in, rfl⟩
      have hpos : 0 < w_star j := (hσ_iff j).mp hj
      by_contra hj_not
      linarith [hw_fb.2.2 j hj_not]
    · intro hσ_sub
      refine hMapSimpSub f' f_b ?_
      intro q hq j hj_not_fb
      have hj_not_σ : j ∉ σ := fun hs => hj_not_fb (hσ_sub hs)
      have hw_le0 : w_star j ≤ 0 :=
        not_lt.mp (fun hlt => hj_not_σ ((hσ_iff j).mpr hlt))
      have hw_sum : w_star j = (1 / 3 : ℝ) * ∑ r ∈ f', pPt r j := by
        dsimp [w_star, c_f']
        rw [map_smul, map_sum]
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hIotaSingle]
      have hsingle : pPt q j ≤ ∑ r ∈ f', pPt r j :=
        Finset.single_le_sum (fun r _ => (hVertSimp r).1 j) hq
      have hp_nn : 0 ≤ pPt q j := (hVertSimp q).1 j
      linarith

  have hC12 : ∀ f' : Finset (Fin K'.n),
      K'.isBdryFace f' ↔
        (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
         ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
           ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_b) := by
    intro f'
    constructor
    · intro hf'
      have hex_t' : ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := hBdryFaceHasTet K' f' hf'
      obtain ⟨σ, hσ_iff, hCases⟩ := hDichot f' hf'.1 hex_t'
      rcases hCases with ⟨_, hlen2⟩ | ⟨hσ3, _, hlen_eq⟩
      · have h1 : (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 := hf'.2
        rw [h1] at hlen2
        norm_num at hlen2
      · have hσ_bdry : K₁.isBdryFace σ := ⟨hσ3, hlen_eq.symm.trans hf'.2⟩
        have hSub_σ : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n σ :=
          (hSuppEquiv f' hf'.1 σ hσ_iff σ).mpr (Finset.Subset.refl σ)
        exact ⟨hf'.1, hex_t', σ, hσ_bdry, hSub_σ⟩
    · rintro ⟨hf'3, hex_t', f_b, hf_b, hSub_img⟩
      obtain ⟨σ, hσ_iff, hCases⟩ := hDichot f' hf'3 hex_t'
      have hσ_sub_fb : σ ⊆ f_b := (hSuppEquiv f' hf'3 σ hσ_iff f_b).mp hSub_img
      have hσ_le3 : σ.card ≤ 3 := by
        calc σ.card ≤ f_b.card := Finset.card_le_card hσ_sub_fb
          _ = 3 := hf_b.1
      rcases hCases with ⟨hσ4, _⟩ | ⟨hσ3, _, hlen_eq⟩
      · omega
      · have hσ_eq : σ = f_b :=
          Finset.eq_of_subset_of_card_le hσ_sub_fb (by rw [hf_b.1, hσ3])
        subst hσ_eq
        exact ⟨hf'3, hlen_eq.trans hf_b.2⟩

  
  have hClosedBdryImg : IsClosed (ι_ref '' K'.bdryCarrier) := by
    let S_bdry : Set (Finset (Fin K'.n)) := {f' | K'.isBdryFace f'}
    have hEqUnion : ι_ref '' K'.bdryCarrier =
        ⋃ f' ∈ S_bdry, ι_ref '' zhSimplexCarrier K'.n f' := by
      ext y
      constructor
      · rintro ⟨x, ⟨f, hf, hx⟩, rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨f, hf, x, hx, rfl⟩
      · intro hy
        rcases Set.mem_iUnion₂.mp hy with ⟨f, hf, x, hx, rfl⟩
        exact ⟨x, ⟨f, hf, hx⟩, rfl⟩
    rw [hEqUnion]
    exact S_bdry.toFinite.isClosed_biUnion fun f' _ =>
      ((hSimpCompact f').image hCont_ref).isClosed

  have hC8 : ι_ref '' K'.bdryCarrier = K₁.bdryCarrier := by
    apply Set.Subset.antisymm
    · rintro y ⟨z', ⟨f', hf'_bdry, hz'_f'⟩, rfl⟩
      obtain ⟨_, _, f_b, hf_b, hSub⟩ := (hC12 f').mp hf'_bdry
      exact ⟨f_b, hf_b, hSub ⟨z', hz'_f', rfl⟩⟩
    · rintro w ⟨f_b, hf_b, hw_fb⟩
      rw [← hClosedBdryImg.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hfb_eq⟩ := Finset.card_eq_three.mp hf_b.1
      obtain ⟨t₀, ht₀, hfb_sub_t0⟩ := hBdryFaceHasTet K₁ f_b hf_b
      have hsdiff_opp : (zhTetFinset t₀ \ f_b).card = 1 := by
        rw [Finset.card_sdiff_of_subset hfb_sub_t0, hCard4_K₁ t₀ ht₀, hf_b.1]
      obtain ⟨v_opp, hv_opp_eq⟩ := Finset.card_eq_one.mp hsdiff_opp
      have hv_opp_mem : v_opp ∈ zhTetFinset t₀ \ f_b :=
        hv_opp_eq ▸ Finset.mem_singleton_self v_opp
      obtain ⟨hv_opp_in, hv_opp_not_fb⟩ := Finset.mem_sdiff.mp hv_opp_mem
      obtain ⟨r_opp, hr_opp⟩ :=
        (hTetProjSlot K₁.n t₀ (hCard4_K₁ t₀ ht₀)).2.2.2 v_opp hv_opp_in
      have hReadout_t0 := (hTetProjSlot K₁.n t₀ (hCard4_K₁ t₀ ht₀)).2.1

      have hw_sum3 : w u₀ + w u₁ + w u₂ = 1 := by
        have hs : ∑ j ∈ f_b, w j = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw_fb.2.2 j hj)]
          exact hw_fb.2.1
        rw [hfb_eq, Finset.sum_insert (by simp [hu01, hu02]),
            Finset.sum_insert (by simp [hu12]), Finset.sum_singleton] at hs
        linarith
      have hw_le1 : ∀ j : Fin K₁.n, w j ≤ 1 := by
        intro j
        have hle := Finset.single_le_sum (fun i _ => hw_fb.1 i) (Finset.mem_univ j)
        linarith [hw_fb.2.1]

      let δ : ℝ := min (1 / 2) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_eps4 : δ ≤ ε / 4 := min_le_right _ _

      let c_fb : Fin K₁.n → ℝ :=
        (1 / 3 : ℝ) • (Pi.single u₀ (1 : ℝ) + Pi.single u₁ (1 : ℝ) + Pi.single u₂ (1 : ℝ))
      have hcfb_u0 : c_fb u₀ = 1 / 3 := by
        dsimp [c_fb]
        simp [Pi.single_eq_of_ne hu01, Pi.single_eq_of_ne hu02]
      have hcfb_u1 : c_fb u₁ = 1 / 3 := by
        dsimp [c_fb]
        simp [Pi.single_eq_of_ne (Ne.symm hu01), Pi.single_eq_of_ne hu12]
      have hcfb_u2 : c_fb u₂ = 1 / 3 := by
        dsimp [c_fb]
        simp [Pi.single_eq_of_ne (Ne.symm hu02), Pi.single_eq_of_ne (Ne.symm hu12)]
      have hcfb_out : ∀ j : Fin K₁.n, j ∉ f_b → c_fb j = 0 := by
        intro j hj
        rw [hfb_eq] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        dsimp [c_fb]
        simp [Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2.1, Pi.single_eq_of_ne hj.2.2]
      have hcfb_bounds : ∀ j : Fin K₁.n, 0 ≤ c_fb j ∧ c_fb j ≤ 1 := by
        intro j
        by_cases hj : j ∈ f_b
        · rw [hfb_eq] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · rw [hcfb_u0]; constructor <;> norm_num
          · rw [hcfb_u1]; constructor <;> norm_num
          · rw [hcfb_u2]; constructor <;> norm_num
        · rw [hcfb_out j hj]; constructor <;> norm_num

      let w₀ : Fin K₁.n → ℝ := (1 - δ) • w + δ • c_fb
      let x₀ : ℝ := w₀ u₁
      let y₀ : ℝ := w₀ u₂
      have hx₀_ge : δ / 3 ≤ x₀ := by
        change δ / 3 ≤ (1 - δ) * w u₁ + δ * c_fb u₁
        rw [hcfb_u1]
        nlinarith [hw_fb.1 u₁]
      have hy₀_ge : δ / 3 ≤ y₀ := by
        change δ / 3 ≤ (1 - δ) * w u₂ + δ * c_fb u₂
        rw [hcfb_u2]
        nlinarith [hw_fb.1 u₂]
      have hw₀_u0_eq : w₀ u₀ = 1 - x₀ - y₀ := by
        change (1 - δ) * w u₀ + δ * c_fb u₀ =
          1 - ((1 - δ) * w u₁ + δ * c_fb u₁) - ((1 - δ) * w u₂ + δ * c_fb u₂)
        rw [hcfb_u0, hcfb_u1, hcfb_u2]
        nlinarith [hw_sum3]
      have hz₀_ge : δ / 3 ≤ 1 - x₀ - y₀ := by
        rw [← hw₀_u0_eq]
        change δ / 3 ≤ (1 - δ) * w u₀ + δ * c_fb u₀
        rw [hcfb_u0]
        nlinarith [hw_fb.1 u₀]
      have hw₀_out : ∀ j : Fin K₁.n, j ∉ f_b → w₀ j = 0 := by
        intro j hj
        change (1 - δ) * w j + δ * c_fb j = 0
        rw [hw_fb.2.2 j hj, hcfb_out j hj]
        ring
      have hdist_w_w0 : dist w w₀ < ε / 2 := by
        rw [dist_pi_lt_iff (half_pos hε)]
        intro j
        rw [Real.dist_eq]
        have hdiff : w j - w₀ j = δ * (w j - c_fb j) := by dsimp [w₀]; ring
        rw [hdiff, abs_mul, abs_of_pos hδ_pos]
        have habs : |w j - c_fb j| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hw_fb.1 j, (hcfb_bounds j).2],
                      by linarith [hw_le1 j, (hcfb_bounds j).1]⟩
        nlinarith

      let ρ : ℝ := min (δ / 9) (ε / 8)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      have hρ_le_δ9 : ρ ≤ δ / 9 := min_le_left _ _
      have hρ_le_ε8 : ρ ≤ ε / 8 := min_le_right _ _

      obtain ⟨x_star, hx_star_ioo, hx_avoid⟩ :=
        hPigeonhole1D (fun q : Fin K'.n => pPt q u₁) x₀ ρ hρ_pos
      let val_y : Fin K'.n × Fin K'.n → ℝ :=
        fun p =>
          pPt p.1 u₂ +
            ((x_star - pPt p.1 u₁) / (pPt p.2 u₁ - pPt p.1 u₁)) * (pPt p.2 u₂ - pPt p.1 u₂)
      obtain ⟨y_star, hy_star_ioo, hy_avoid⟩ :=
        hPigeonhole1D val_y y₀ ρ hρ_pos

      let y : Fin K₁.n → ℝ :=
        (1 - x_star - y_star) • Pi.single u₀ (1 : ℝ) +
          x_star • Pi.single u₁ (1 : ℝ) +
          y_star • Pi.single u₂ (1 : ℝ)
      have hy_u0 : y u₀ = 1 - x_star - y_star := by
        dsimp [y]
        simp [Pi.single_eq_of_ne hu01, Pi.single_eq_of_ne hu02]
      have hy_u1 : y u₁ = x_star := by
        dsimp [y]
        simp [Pi.single_eq_of_ne (Ne.symm hu01), Pi.single_eq_of_ne hu12]
      have hy_u2 : y u₂ = y_star := by
        dsimp [y]
        simp [Pi.single_eq_of_ne (Ne.symm hu02), Pi.single_eq_of_ne (Ne.symm hu12)]
      have hy_out : ∀ j : Fin K₁.n, j ∉ f_b → y j = 0 := by
        intro j hj
        rw [hfb_eq] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        dsimp [y]
        simp [Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2.1, Pi.single_eq_of_ne hj.2.2]
      have hx_star_pos : 0 < x_star := by linarith [hx_star_ioo.1]
      have hy_star_pos : 0 < y_star := by linarith [hy_star_ioo.1]
      have hz_star_pos : 0 < 1 - x_star - y_star := by
        linarith [hx_star_ioo.2, hy_star_ioo.2]
      have hy_in_t0 : y ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          by_cases hj : j ∈ f_b
          · rw [hfb_eq] at hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl
            · rw [hy_u0]; linarith
            · rw [hy_u1]; linarith
            · rw [hy_u2]; linarith
          · rw [hy_out j hj]
        · dsimp [y]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [(hSingleInSimp (Finset.mem_univ u₀)).2.1,
              (hSingleInSimp (Finset.mem_univ u₁)).2.1,
              (hSingleInSimp (Finset.mem_univ u₂)).2.1]
          ring
        · intro j hj
          exact hy_out j (fun h => hj (hfb_sub_t0 h))

      have hdist_w0_y : dist w₀ y < ε / 2 := by
        rw [dist_pi_lt_iff (half_pos hε)]
        intro j
        rw [Real.dist_eq]
        by_cases hj : j ∈ f_b
        · rw [hfb_eq] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · rw [hw₀_u0_eq, hy_u0]
            have h1 : |(1 - x₀ - y₀) - (1 - x_star - y_star)| ≤
                |x_star - x₀| + |y_star - y₀| := by
              have heq : (1 - x₀ - y₀) - (1 - x_star - y_star) =
                  (x_star - x₀) + (y_star - y₀) := by ring
              rw [heq]
              exact abs_add_le _ _
            have hx_abs : |x_star - x₀| < ρ :=
              abs_lt.mpr ⟨by linarith [hx_star_ioo.1], by linarith [hx_star_ioo.2]⟩
            have hy_abs : |y_star - y₀| < ρ :=
              abs_lt.mpr ⟨by linarith [hy_star_ioo.1], by linarith [hy_star_ioo.2]⟩
            linarith
          · rw [hy_u1]
            have hx_abs : |x₀ - x_star| < ρ :=
              abs_lt.mpr ⟨by linarith [hx_star_ioo.2], by linarith [hx_star_ioo.1]⟩
            linarith
          · rw [hy_u2]
            have hy_abs : |y₀ - y_star| < ρ :=
              abs_lt.mpr ⟨by linarith [hy_star_ioo.2], by linarith [hy_star_ioo.1]⟩
            linarith
        · rw [hw₀_out j hj, hy_out j hj, sub_self, abs_zero]
          exact half_pos hε

      have hdist_w_y : dist w y < ε := by
        calc dist w y ≤ dist w w₀ + dist w₀ y := dist_triangle w w₀ y
          _ < ε / 2 + ε / 2 := add_lt_add hdist_w_w0 hdist_w0_y
          _ = ε := add_halves ε

      obtain ⟨t', ht'_emit, hz'_img⟩ := (hLocalEmit' t₀ ht₀).1 y hy_in_t0
      rcases hz'_img with ⟨z', hz'_t', hz'_eq⟩
      have ht'_K' : t' ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, ht'_emit⟩
      let V : Finset (Fin K'.n) :=
        @Finset.filter (Fin K'.n) (fun q => pPt q v_opp = 0) (Classical.decPred _)
          (zhTetFinset t')
      have hV_iff : ∀ q : Fin K'.n, q ∈ V ↔ q ∈ zhTetFinset t' ∧ pPt q v_opp = 0 := by
        intro q
        exact @Finset.mem_filter (Fin K'.n) (fun r => pPt r v_opp = 0) (Classical.decPred _)
          (zhTetFinset t') q
      have hV_sub_t' : V ⊆ zhTetFinset t' := fun q hq => ((hV_iff q).mp hq).1

      have hz'_in_V : z' ∈ zhSimplexCarrier K'.n V := by
        refine ⟨hz'_t'.1, hz'_t'.2.1, ?_⟩
        intro q hq_not_V
        by_cases hq_t' : q ∈ zhTetFinset t'
        · have hp_ne : pPt q v_opp ≠ 0 :=
            fun hp0 => hq_not_V ((hV_iff q).mpr ⟨hq_t', hp0⟩)
          have hp_pos : 0 < pPt q v_opp :=
            lt_of_le_of_ne ((hVertSimp q).1 v_opp) (Ne.symm hp_ne)
          have hy_vopp : y v_opp = 0 := hy_out v_opp hv_opp_not_fb
          have hsum_vopp : ∑ r : Fin K'.n, z' r * pPt r v_opp = 0 := by
            rw [← hIotaApply z' v_opp, hz'_eq, hy_vopp]
          have hle_sum : z' q * pPt q v_opp ≤ ∑ r : Fin K'.n, z' r * pPt r v_opp :=
            Finset.single_le_sum (fun r _ => mul_nonneg (hz'_t'.1 r) ((hVertSimp r).1 v_opp))
              (Finset.mem_univ q)
          have hz_nn : 0 ≤ z' q := hz'_t'.1 q
          nlinarith
        · exact hz'_t'.2.2 q hq_t'

      have hV_card_le4 : V.card ≤ 4 := by
        calc V.card ≤ (zhTetFinset t').card := Finset.card_le_card hV_sub_t'
          _ = 4 := ((hLocalEmit' t₀ ht₀).2 t' ht'_emit).1

      have hV_card_ne4 : V.card ≠ 4 := by
        intro hc4
        have hV_eq : V = zhTetFinset t' :=
          Finset.eq_of_subset_of_card_le hV_sub_t'
            (by rw [((hLocalEmit' t₀ ht₀).2 t' ht'_emit).1, hc4])
        have hBary0 : ∀ q ∈ zhTetFinset t',
            c2aStdBary (c2aTetCoordProj t₀ (pPt q)) r_opp = 0 := by
          intro q hq
          have hq_V : q ∈ V := hV_eq ▸ hq
          have hp_t0 : pPt q ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
            hVertInParent t₀ ht₀ t' ht'_emit q hq
          rw [hReadout_t0 (pPt q) hp_t0 r_opp, hr_opp]
          exact ((hV_iff q).mp hq_V).2
        have hDet0 : det3Vec
            (c2aTetCoordProj t₀ (pPt t'.2.1) - c2aTetCoordProj t₀ (pPt t'.1))
            (c2aTetCoordProj t₀ (pPt t'.2.2.1) - c2aTetCoordProj t₀ (pPt t'.1))
            (c2aTetCoordProj t₀ (pPt t'.2.2.2) - c2aTetCoordProj t₀ (pPt t'.1)) = 0 :=
          hCoplanarZero r_opp
            (c2aTetCoordProj t₀ (pPt t'.1))
            (c2aTetCoordProj t₀ (pPt t'.2.1))
            (c2aTetCoordProj t₀ (pPt t'.2.2.1))
            (c2aTetCoordProj t₀ (pPt t'.2.2.2))
            (hBary0 t'.1 (by simp [zhTetFinset]))
            (hBary0 t'.2.1 (by simp [zhTetFinset]))
            (hBary0 t'.2.2.1 (by simp [zhTetFinset]))
            (hBary0 t'.2.2.2 (by simp [zhTetFinset]))
        exact ((hLocalEmit' t₀ ht₀).2 t' ht'_emit).2.2 hDet0

      have hz'_sum_V : ∑ q ∈ V, z' q = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ V) (fun q _ hq => hz'_in_V.2.2 q hq)]
        exact hz'_in_V.2.1
      have hy_sum_V : ∀ j : Fin K₁.n, y j = ∑ q ∈ V, z' q * pPt q j := by
        intro j
        rw [← hz'_eq, hIotaApply z' j,
            ← Finset.sum_subset (Finset.subset_univ V)
              (fun q _ hq => by rw [hz'_in_V.2.2 q hq, zero_mul])]

      have hV_card_ne0 : V.card ≠ 0 := by
        intro hc0
        rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hz'_sum_V
        norm_num at hz'_sum_V

      have hV_card_ne1 : V.card ≠ 1 := by
        intro hc1
        obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hc1
        have hz1 : z' q₁ = 1 := by
          rw [hq₁_eq, Finset.sum_singleton] at hz'_sum_V
          exact hz'_sum_V
        have hx_eq : x_star = pPt q₁ u₁ := by
          have hy1 := hy_sum_V u₁
          rw [hy_u1, hq₁_eq, Finset.sum_singleton, hz1, one_mul] at hy1
          exact hy1
        exact hx_avoid q₁ hx_eq

      have hV_card_ne2 : V.card ≠ 2 := by
        intro hc2
        obtain ⟨q₁, q₂, hq12, hV_eq⟩ := Finset.card_eq_two.mp hc2
        have hz12 : z' q₁ + z' q₂ = 1 := by
          rw [hV_eq, Finset.sum_pair hq12] at hz'_sum_V
          exact hz'_sum_V
        have hx_comb : x_star = z' q₁ * pPt q₁ u₁ + z' q₂ * pPt q₂ u₁ := by
          have hy1 := hy_sum_V u₁
          rw [hy_u1, hV_eq, Finset.sum_pair hq12] at hy1
          exact hy1
        have hy_comb : y_star = z' q₁ * pPt q₁ u₂ + z' q₂ * pPt q₂ u₂ := by
          have hy2 := hy_sum_V u₂
          rw [hy_u2, hV_eq, Finset.sum_pair hq12] at hy2
          exact hy2
        have hz1_eq : z' q₁ = 1 - z' q₂ := by linarith
        have hx_rel : x_star - pPt q₁ u₁ = z' q₂ * (pPt q₂ u₁ - pPt q₁ u₁) := by
          rw [hz1_eq] at hx_comb
          ring_nf at hx_comb ⊢
          linarith
        have hden_ne : pPt q₂ u₁ - pPt q₁ u₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hx_rel
          exact hx_avoid q₁ (by linarith)
        have hz2_eq : z' q₂ = (x_star - pPt q₁ u₁) / (pPt q₂ u₁ - pPt q₁ u₁) := by
          rw [eq_div_iff hden_ne]
          linarith
        have hy_val : y_star = val_y (q₁, q₂) := by
          dsimp [val_y]
          rw [← hz2_eq]
          rw [hz1_eq] at hy_comb
          ring_nf at hy_comb ⊢
          linarith
        exact hy_avoid (q₁, q₂) hy_val

      have hV_card3 : V.card = 3 := by omega
      have hV_sub_fb : ι_ref '' zhSimplexCarrier K'.n V ⊆ zhSimplexCarrier K₁.n f_b := by
        refine hMapSimpSub V f_b ?_
        intro q hq j hj_not_fb
        obtain ⟨hq_t', hq_vopp⟩ := (hV_iff q).mp hq
        have hp_t0 : pPt q ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
          hVertInParent t₀ ht₀ t' ht'_emit q hq_t'
        by_cases hj_t0 : j ∈ zhTetFinset t₀
        · have hj_sdiff : j ∈ zhTetFinset t₀ \ f_b := Finset.mem_sdiff.mpr ⟨hj_t0, hj_not_fb⟩
          rw [hv_opp_eq, Finset.mem_singleton] at hj_sdiff
          rw [hj_sdiff]
          exact hq_vopp
        · exact hp_t0.2.2 j hj_t0

      have hV_bdry : K'.isBdryFace V :=
        (hC12 V).mpr ⟨hV_card3, ⟨t', ht'_K', hV_sub_t'⟩, f_b, hf_b, hV_sub_fb⟩
      exact ⟨y, ⟨z', ⟨V, hV_bdry, hz'_in_V⟩, hz'_eq⟩, hdist_w_y⟩

  
  have hC13 : ∀ v' : Fin K'.n,
      (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
        ι_ref (Pi.single v' 1) ∈ K₁.bdryCarrier := by
    intro v'
    constructor
    · rintro ⟨f', hf'_bdry, hv'_f'⟩
      rw [← hC8]
      exact ⟨Pi.single v' 1, ⟨f', hf'_bdry, hSingleInSimp hv'_f'⟩, rfl⟩
    · intro hv'_bdry
      rw [← hC8] at hv'_bdry
      rcases hv'_bdry with ⟨z', ⟨f', hf'_bdry, hz'_f'⟩, hz'_eq⟩
      obtain ⟨t'_f, ht'_f, hf'_sub⟩ := hBdryFaceHasTet K' f' hf'_bdry
      have hz'_carr : z' ∈ K'.carrier :=
        ⟨t'_f, ht'_f, hz'_f'.1, hz'_f'.2.1,
          fun i hi => hz'_f'.2.2 i (fun hf => hi (hf'_sub hf))⟩
      obtain ⟨t'_v, ht'_v, hv'_in⟩ := hHasTet_K' v'
      have hv'_carr : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier :=
        ⟨t'_v, ht'_v, hSingleInSimp hv'_in⟩
      have hz_eq_single : z' = Pi.single v' (1 : ℝ) :=
        hInj_ref hz'_carr hv'_carr hz'_eq
      refine ⟨f', hf'_bdry, ?_⟩
      by_contra hv'_not
      have hz0 : z' v' = 0 := hz'_f'.2.2 v' hv'_not
      rw [hz_eq_single, Pi.single_eq_same] at hz0
      norm_num at hz0

  exact ⟨hC5, hC8, hC12, hC13⟩


theorem c2a_shell12_free_tets_and_edge_chains : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (r₂ r₃ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      wtHasOuterShell12 W₁₁ K₁ t₀ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1 →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K₁.comp ι_ref
      let v_r2_K' := fun j => c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (v_r2_1 j)
      let v_r3_K' := fun j => c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (v_r3_1 j)
      let S_mid_K' := ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2_K')
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      (∀ v' : Fin K'.n,
        (∀ i : Fin K₁.n, 0 ≤ c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i) ∧
        (∑ i : Fin K₁.n, c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ v' i = 1)) →
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        ∀ t' ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) →
      ι_ref '' S_mid_K' = S_mid_K₁ ∧
      S_mid_K' ⊆ K'.carrier ∧
      wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2_K' v_r3_K' ∧
      (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1,
        HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
            zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
            ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
            ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
              dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
              dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
          (∀ t' ∈ K'.tets,
            (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
              zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
            ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc)) ∧
      (∀ t' ∈ K'.tets,
        ((∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
            dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
            dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
         ∃ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
           Function.Injective emb_t ∧
           (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
             ι_ref (Pi.single (emb_t v) 1) =
               zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
           ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∨
        (∃ t ∈ K₁.tets, (zhTetFinset t ∩ c2aShellVerts K₁ v_r2_1 v_r3_1).Nonempty ∧
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t))) ∧
      (∀ (u_old v_old : Fin K₁.n),
        u_old ≠ v_old →
        (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
        ∃ ch : List (Fin K'.n),
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ι_ref (Pi.single (ch[0]'h0) 1) = Pi.single u_old 1) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_ref (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single v_old 1) ∧
          (∀ m : ℕ, ∀ hm : m + 1 < ch.length,
            let a := ch[m]'(Nat.lt_of_succ_lt hm)
            let b := ch[m + 1]'hm
            (∃ t' ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
            ∃ θ₀ θ₁ : ℝ, 0 ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ 1 ∧
              ι_ref (Pi.single a 1) =
                (1 - θ₀) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
                  θ₀ • (Pi.single v_old 1 : Fin K₁.n → ℝ) ∧
              ι_ref (Pi.single b 1) =
                (1 - θ₁) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
                  θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ)) ∧
          (∀ w' : Fin K'.n,
            ι_ref (Pi.single w' 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} ↔ w' ∈ ch) ∧
          (∀ e' : Finset (Fin K'.n), e'.card = 2 →
            (∃ t' ∈ K'.tets, e' ⊆ zhTetFinset t') →
            ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {u_old, v_old} →
            ∃ m : ℕ, ∃ hm : m + 1 < ch.length,
              e' = {ch[m]'(Nat.lt_of_succ_lt hm), ch[m + 1]'hm})) :=
by
  intro W₁₁ t₀ K₁ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1 δ_mesh M_grid ℒ
    hArr hNodup_K₁ hCard4_K₁ hShell_K₁ hLoc
    K' ι_ref ι_K' v_r2_K' v_r3_K' S_mid_K'
    hHasTet_K' hInj_ref hImg_ref hVertSimp hEmitSub

  rcases hLoc with ⟨_hG1, _hG2, _hG3, _hG4, hG5, _hG6, _hG7, _hG8, hG9,
    hG10, hG11, hG12, _hG13, _hG14, hG15⟩
  clear _hG1 _hG2 _hG3 _hG4 _hG6 _hG7 _hG8 _hG13 _hG14

  
  have hIotaApply : ∀ (z : Fin K'.n → ℝ) (j : Fin K₁.n),
      ι_ref z j = ∑ q : Fin K'.n, z q * c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q j := by
    intro z j
    change (∑ q : Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ),
      z q • c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q) j = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl

  have hIotaSingle : ∀ q : Fin K'.n,
      ι_ref (Pi.single q 1) = c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q := by
    intro q
    ext j
    rw [hIotaApply, Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      rw [Pi.single_eq_of_ne hr, zero_mul]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))

  have hSingleNonneg : ∀ {n : ℕ} (x i : Fin n),
      0 ≤ (Pi.single x (1 : ℝ) : Fin n → ℝ) i := by
    intro n x i
    by_cases h : i = x
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]

  have hSingleSum : ∀ {n : ℕ} (x : Fin n),
      ∑ i : Fin n, (Pi.single x (1 : ℝ) : Fin n → ℝ) i = 1 := by
    intro n x
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; exact Pi.single_eq_of_ne hix 1
    · intro hnx; exact False.elim (hnx (Finset.mem_univ x))

  have hSingleInSimp : ∀ {n : ℕ} (s : Finset (Fin n)) {x : Fin n},
      x ∈ s → (Pi.single x (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s x hx
    refine ⟨fun i => hSingleNonneg x i, hSingleSum x, fun i hi => ?_⟩
    have hne : i ≠ x := fun h => hi (h ▸ hx)
    exact Pi.single_eq_of_ne hne 1

  let VertRaw := Fin (c2aVertCard K₁ v_r2_1 v_r3_1 M_grid ℒ)
  let TetRaw := VertRaw × VertRaw × VertRaw × VertRaw

  have hMemTets_iff : ∀ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
      t' ∈ K'.tets ↔
        ∃ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
          (t' : TetRaw) ∈ c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht := by
    intro t'
    exact ⟨fun h => by
      have h' : (t' : TetRaw) ∈ K₁.tets.attach.flatMap
          (fun x => c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ x.1 x.2) := h
      rcases List.mem_flatMap.mp h' with ⟨⟨t, ht⟩, _, hmem⟩
      exact ⟨t, ht, hmem⟩,
      fun ⟨t, ht, hmem⟩ =>
        List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hmem⟩⟩

  let mOld : Fin K₁.n → Fin K'.n := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ

  have hMapOld : ∀ v : Fin K₁.n, ι_ref (Pi.single (mOld v) 1) = Pi.single v 1 :=
    fun v => hG10 v

  have hmOld_inj : Function.Injective mOld := by
    intro u v huv_eq
    by_contra hne
    have h1 : ι_ref (Pi.single (mOld u) 1) u = ι_ref (Pi.single (mOld v) 1) u := by
      rw [huv_eq]
    rw [hMapOld u, hMapOld v, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    norm_num at h1

  
  
  
  have hSimpImg : ∀ s : Finset (Fin K₁.n),
      ι_ref '' zhSimplexCarrier K'.n (s.image mOld) = zhSimplexCarrier K₁.n s := by
    intro s
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      have hw'_exp : w' = ∑ i ∈ s, w' (mOld i) • (Pi.single (mOld i) (1 : ℝ) : Fin K'.n → ℝ) := by
        ext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hq : q ∈ s.image mOld
        · rcases Finset.mem_image.mp hq with ⟨i₀, hi₀, rfl⟩
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi_ne
            have hm_ne : mOld i₀ ≠ mOld i := fun h => hi_ne (hmOld_inj h.symm)
            rw [Pi.single_eq_of_ne hm_ne, mul_zero]
          · intro hni; exact False.elim (hni hi₀)
        · rw [hw'.2.2 q hq]
          symm
          refine Finset.sum_eq_zero fun i hi => ?_
          have hm_ne : q ≠ mOld i := fun h => hq (h ▸ Finset.mem_image_of_mem mOld hi)
          rw [Pi.single_eq_of_ne hm_ne, mul_zero]
      have hιw' : ι_ref w' = ∑ i ∈ s, w' (mOld i) • (Pi.single i (1 : ℝ) : Fin K₁.n → ℝ) := by
        calc ι_ref w'
            = ι_ref (∑ i ∈ s, w' (mOld i) • (Pi.single (mOld i) (1 : ℝ) : Fin K'.n → ℝ)) :=
              congrArg ι_ref hw'_exp
          _ = ∑ i ∈ s, w' (mOld i) • ι_ref (Pi.single (mOld i) 1) := by
              simp only [map_sum, map_smul]
          _ = ∑ i ∈ s, w' (mOld i) • (Pi.single i (1 : ℝ) : Fin K₁.n → ℝ) := by
              simp only [hMapOld]
      have hEvalIn : ∀ j ∈ s, ι_ref w' j = w' (mOld j) := by
        intro j hj
        rw [hιw']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; rw [Pi.single_eq_of_ne hij.symm, mul_zero]
        · intro hnj; exact False.elim (hnj hj)
      have hEvalOut : ∀ j : Fin K₁.n, j ∉ s → ι_ref w' j = 0 := by
        intro j hj
        rw [hιw']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : j ≠ i := fun h => hj (h ▸ hi)
        rw [Pi.single_eq_of_ne hij, mul_zero]
      refine ⟨fun j => ?_, ?_, hEvalOut⟩
      · by_cases hj : j ∈ s
        · rw [hEvalIn j hj]; exact hw'.1 (mOld j)
        · rw [hEvalOut j hj]
      · calc ∑ j : Fin K₁.n, ι_ref w' j
            = ∑ j ∈ s, ι_ref w' j :=
              (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hEvalOut j hj)).symm
          _ = ∑ j ∈ s, w' (mOld j) := Finset.sum_congr rfl (fun j hj => hEvalIn j hj)
          _ = ∑ q ∈ s.image mOld, w' q :=
              (Finset.sum_image (fun x _ y _ h => hmOld_inj h)).symm
          _ = ∑ q : Fin K'.n, w' q :=
              Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hw'.2.2 q hq)
          _ = 1 := hw'.2.1
    · intro hw
      let w' : Fin K'.n → ℝ := ∑ i ∈ s, w i • (Pi.single (mOld i) (1 : ℝ) : Fin K'.n → ℝ)
      have hw'_in : ∀ i ∈ s, w' (mOld i) = w i := by
        intro i hi
        dsimp only [w']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          have hm_ne : mOld i ≠ mOld k := fun h => hki (hmOld_inj h).symm
          rw [Pi.single_eq_of_ne hm_ne, mul_zero]
        · intro hni; exact False.elim (hni hi)
      have hw'_out : ∀ q : Fin K'.n, q ∉ s.image mOld → w' q = 0 := by
        intro q hq
        dsimp only [w']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hm_ne : q ≠ mOld i := fun h => hq (h ▸ Finset.mem_image_of_mem mOld hi)
        rw [Pi.single_eq_of_ne hm_ne, mul_zero]
      refine ⟨w', ⟨fun q => ?_, ?_, hw'_out⟩, ?_⟩
      · by_cases hq : q ∈ s.image mOld
        · rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
          rw [hw'_in i hi]
          exact hw.1 i
        · rw [hw'_out q hq]
      · calc ∑ q : Fin K'.n, w' q
            = ∑ q ∈ s.image mOld, w' q :=
              (Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hw'_out q hq)).symm
          _ = ∑ i ∈ s, w' (mOld i) :=
              Finset.sum_image (fun x _ y _ h => hmOld_inj h)
          _ = ∑ i ∈ s, w i := Finset.sum_congr rfl (fun i hi => hw'_in i hi)
          _ = ∑ i : Fin K₁.n, w i :=
              Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
          _ = 1 := hw.2.1
      · have hιw' : ι_ref w' = ∑ i ∈ s, w i • (Pi.single i (1 : ℝ) : Fin K₁.n → ℝ) := by
          dsimp only [w']
          simp only [map_sum, map_smul, hMapOld]
        ext j
        rw [hιw']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ s
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; rw [Pi.single_eq_of_ne hij.symm, mul_zero]
          · intro hnj; exact False.elim (hnj hj)
        · rw [hw.2.2 j hj]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hij : j ≠ i := fun h => hj (h ▸ hi)
          rw [Pi.single_eq_of_ne hij, mul_zero]

  rcases hShell_K₁ with ⟨hInj_r2, hInj_r3, hNe_23, hImg_r2, hImg_r3, hSmid_eq, hPatIn, hPatOnly⟩

  have hC9 : ι_ref '' S_mid_K' = S_mid_K₁ := by
    change ι_ref '' (⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2_K')) = S_mid_K₁
    rw [Set.image_iUnion]
    let mOldRaw := c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ
    have hEachRaw : ∀ i : Fin 4,
        (Finset.univ.erase i).image v_r2_K' =
          ((Finset.univ.erase i).image v_r2_1).image mOldRaw := by
      intro i
      rw [Finset.image_image]
      rfl
    have hEachImg : ∀ i : Fin 4,
        ι_ref '' zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2_K') =
          zhSimplexCarrier K₁.n ((Finset.univ.erase i).image v_r2_1) :=
      fun i =>
        (congrArg (fun s => ι_ref '' zhSimplexCarrier K'.n s) (hEachRaw i)).trans
          (hSimpImg ((Finset.univ.erase i).image v_r2_1))
    simp_rw [hEachImg]
    exact hSmid_eq.symm

  have hEmit4 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      (∀ r : Fin 4, c2aTetSlot t r ∈ c2aShellVerts K₁ v_r2_1 v_r3_1) →
      c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht =
        [zhRefMapTet4 (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ) t] := by
    intro t ht hAll
    have hSlots : c2aSSlots K₁ v_r2_1 v_r3_1 t = List.finRange 4 := by
      unfold c2aSSlots
      exact List.filter_eq_self.mpr (fun r _ => decide_eq_true (hAll r))
    have hLen : (c2aSSlots K₁ v_r2_1 v_r3_1 t).length = 4 := by
      rw [hSlots, List.length_finRange]
    unfold c2aEmitTet
    dsimp only
    split
    · next hS =>
      have h0 := congrArg List.length hS
      rw [hLen] at h0; simp at h0
    · next r₀ hS =>
      have h1 := congrArg List.length hS
      rw [hLen] at h1; simp at h1
    · next r₀ r₁ hS =>
      have h2 := congrArg List.length hS
      rw [hLen] at h2; simp at h2
    · rfl

  have hv2_shell : ∀ k : Fin 4, v_r2_1 k ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
    fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hv3_shell : ∀ k : Fin 4, v_r3_1 k ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
    fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

  have hPatMap : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      let u0 := if pat.2.2.2.2.1 then v_r2_1 pat.1 else v_r3_1 pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2_1 pat.2.1 else v_r3_1 pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2_1 pat.2.2.1 else v_r3_1 pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2_1 pat.2.2.2.1 else v_r3_1 pat.2.2.2.1
      zhRefMapTet4 (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ) (u0, u1, u2, u3) =
        (if pat.2.2.2.2.1 then v_r2_K' pat.1 else v_r3_K' pat.1,
         if pat.2.2.2.2.2.1 then v_r2_K' pat.2.1 else v_r3_K' pat.2.1,
         if pat.2.2.2.2.2.2.1 then v_r2_K' pat.2.2.1 else v_r3_K' pat.2.2.1,
         if pat.2.2.2.2.2.2.2 then v_r2_K' pat.2.2.2.1 else v_r3_K' pat.2.2.2.1) := by
    intro pat
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp [zhRefMapTet4, v_r2_K', v_r3_K']; split_ifs <;> rfl
    · dsimp [zhRefMapTet4, v_r2_K', v_r3_K']; split_ifs <;> rfl
    · dsimp [zhRefMapTet4, v_r2_K', v_r3_K']; split_ifs <;> rfl
    · dsimp [zhRefMapTet4, v_r2_K', v_r3_K']; split_ifs <;> rfl

  have hPatIn_K' : ∀ pat ∈ wtShell12Pattern,
      let u0' := if pat.2.2.2.2.1 then v_r2_K' pat.1 else v_r3_K' pat.1
      let u1' := if pat.2.2.2.2.2.1 then v_r2_K' pat.2.1 else v_r3_K' pat.2.1
      let u2' := if pat.2.2.2.2.2.2.1 then v_r2_K' pat.2.2.1 else v_r3_K' pat.2.2.1
      let u3' := if pat.2.2.2.2.2.2.2 then v_r2_K' pat.2.2.2.1 else v_r3_K' pat.2.2.2.1
      (u0', u1', u2', u3') ∈ K'.tets := by
    intro pat hpat
    dsimp only
    let u0 := if pat.2.2.2.2.1 then v_r2_1 pat.1 else v_r3_1 pat.1
    let u1 := if pat.2.2.2.2.2.1 then v_r2_1 pat.2.1 else v_r3_1 pat.2.1
    let u2 := if pat.2.2.2.2.2.2.1 then v_r2_1 pat.2.2.1 else v_r3_1 pat.2.2.1
    let u3 := if pat.2.2.2.2.2.2.2 then v_r2_1 pat.2.2.2.1 else v_r3_1 pat.2.2.2.1
    have ht : (u0, u1, u2, u3) ∈ K₁.tets := hPatIn pat hpat
    have hAll : ∀ r : Fin 4, c2aTetSlot (u0, u1, u2, u3) r ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
      intro r
      fin_cases r <;> dsimp [c2aTetSlot, u0, u1, u2, u3] <;>
        split_ifs <;> first | exact hv2_shell _ | exact hv3_shell _
    refine (hMemTets_iff _).mpr ⟨(u0, u1, u2, u3), ht, ?_⟩
    rw [hEmit4 (u0, u1, u2, u3) ht hAll, hPatMap pat]
    exact List.mem_singleton.mpr rfl

  have hC11 : wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2_K' v_r3_K' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, hPatIn_K', ?_⟩
    · intro i j hij
      exact hInj_r2 (hmOld_inj hij)
    · intro i j hij
      exact hInj_r3 (hmOld_inj hij)
    · intro i j hij
      exact hNe_23 i j (hmOld_inj hij)
    · intro j
      change ι_K₁ (ι_ref (Pi.single (mOld (v_r2_1 j)) 1)) = _
      rw [hMapOld (v_r2_1 j), hImg_r2 j]
    · intro j
      change ι_K₁ (ι_ref (Pi.single (mOld (v_r3_1 j)) 1)) = _
      rw [hMapOld (v_r3_1 j), hImg_r3 j]
    · intro t' ht' hex
      rcases hex with ⟨j, hj_in⟩
      rcases (hMemTets_iff t').mp ht' with ⟨t, ht, ht'_emit⟩
      have hp_t' : (Pi.single (v_r2_K' j) (1 : ℝ) : Fin K'.n → ℝ) ∈
          zhSimplexCarrier K'.n (zhTetFinset t') :=
        hSingleInSimp (zhTetFinset t') hj_in
      have hp_img : ι_ref (Pi.single (v_r2_K' j) 1) ∈
          zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hEmitSub t ht t' ht'_emit ⟨Pi.single (v_r2_K' j) 1, hp_t', rfl⟩
      have hp_eq : ι_ref (Pi.single (v_r2_K' j) 1) = Pi.single (v_r2_1 j) 1 :=
        hMapOld (v_r2_1 j)
      rw [hp_eq] at hp_img
      have hv_in_t : v_r2_1 j ∈ zhTetFinset t := by
        by_contra hnot
        have hzero := hp_img.2.2 (v_r2_1 j) hnot
        rw [Pi.single_eq_same] at hzero
        norm_num at hzero
      rcases hPatOnly t ht ⟨j, hv_in_t⟩ with ⟨pat, hpat, ht_eq⟩
      refine ⟨pat, hpat, ?_⟩
      dsimp only
      let u0 := if pat.2.2.2.2.1 then v_r2_1 pat.1 else v_r3_1 pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2_1 pat.2.1 else v_r3_1 pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2_1 pat.2.2.1 else v_r3_1 pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2_1 pat.2.2.2.1 else v_r3_1 pat.2.2.2.1
      have ht_eq' : t = (u0, u1, u2, u3) := ht_eq
      have hAll : ∀ r : Fin 4, c2aTetSlot t r ∈ c2aShellVerts K₁ v_r2_1 v_r3_1 := by
        intro r
        rw [ht_eq']
        fin_cases r <;> dsimp [c2aTetSlot, u0, u1, u2, u3] <;>
          split_ifs <;> first | exact hv2_shell _ | exact hv3_shell _
      let t'_raw : TetRaw := t'
      have ht'_in_sing : t'_raw ∈ [zhRefMapTet4 (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ) t] := by
        rw [← hEmit4 t ht hAll]
        exact ht'_emit
      have ht'_eq_map : t'_raw = zhRefMapTet4 (c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ) t :=
        List.mem_singleton.mp ht'_in_sing
      have hgoal_raw : t'_raw =
          (if pat.2.2.2.2.1 then v_r2_K' pat.1 else v_r3_K' pat.1,
           if pat.2.2.2.2.2.1 then v_r2_K' pat.2.1 else v_r3_K' pat.2.1,
           if pat.2.2.2.2.2.2.1 then v_r2_K' pat.2.2.1 else v_r3_K' pat.2.2.1,
           if pat.2.2.2.2.2.2.2 then v_r2_K' pat.2.2.2.1 else v_r3_K' pat.2.2.2.1) := by
        rw [ht'_eq_map, ht_eq']
        exact hPatMap pat
      exact hgoal_raw

  have hC10 : S_mid_K' ⊆ K'.carrier := by
    intro w' hw'
    change w' ∈ ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2_K') at hw'
    rcases Set.mem_iUnion.mp hw' with ⟨i, hw'_i⟩
    have hMono : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ⊆ s₂ →
        zhSimplexCarrier K'.n s₁ ⊆ zhSimplexCarrier K'.n s₂ := by
      intro s₁ s₂ hsub z hz
      exact ⟨hz.1, hz.2.1, fun q hq => hz.2.2 q (fun hq1 => hq (hsub hq1))⟩
    have hMemTet2 : ∀ x₀ x₁ x₂ x₃ : Fin K'.n, x₁ ∈ zhTetFinset (x₀, x₁, x₂, x₃) :=
      fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hMemTet3 : ∀ x₀ x₁ x₂ x₃ : Fin K'.n, x₂ ∈ zhTetFinset (x₀, x₁, x₂, x₃) :=
      fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hMemTet4 : ∀ x₀ x₁ x₂ x₃ : Fin K'.n, x₃ ∈ zhTetFinset (x₀, x₁, x₂, x₃) :=
      fun _ _ _ _ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    fin_cases i
    · let pat0 : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool :=
        (1, 1, 3, 2, false, true, true, true)
      have hpat0 : pat0 ∈ wtShell12Pattern := by simp [pat0, wtShell12Pattern]
      have ht0' := hPatIn_K' pat0 hpat0
      dsimp [pat0] at ht0'
      refine ⟨(v_r3_K' 1, v_r2_K' 1, v_r2_K' 3, v_r2_K' 2), ht0', hMono ?_ hw'_i⟩
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · exact False.elim (hk0 rfl)
      · exact hMemTet2 _ _ _ _
      · exact hMemTet4 _ _ _ _
      · exact hMemTet3 _ _ _ _
    · let pat1 : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool :=
        (0, 0, 2, 3, false, true, true, true)
      have hpat1 : pat1 ∈ wtShell12Pattern := by simp [pat1, wtShell12Pattern]
      have ht1' := hPatIn_K' pat1 hpat1
      dsimp [pat1] at ht1'
      refine ⟨(v_r3_K' 0, v_r2_K' 0, v_r2_K' 2, v_r2_K' 3), ht1', hMono ?_ hw'_i⟩
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · exact hMemTet2 _ _ _ _
      · exact False.elim (hk1 rfl)
      · exact hMemTet3 _ _ _ _
      · exact hMemTet4 _ _ _ _
    · let pat2 : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool :=
        (0, 0, 3, 1, false, true, true, true)
      have hpat2 : pat2 ∈ wtShell12Pattern := by simp [pat2, wtShell12Pattern]
      have ht2' := hPatIn_K' pat2 hpat2
      dsimp [pat2] at ht2'
      refine ⟨(v_r3_K' 0, v_r2_K' 0, v_r2_K' 3, v_r2_K' 1), ht2', hMono ?_ hw'_i⟩
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      have hk2 : k ≠ 2 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · exact hMemTet2 _ _ _ _
      · exact hMemTet4 _ _ _ _
      · exact False.elim (hk2 rfl)
      · exact hMemTet3 _ _ _ _
    · let pat3 : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool :=
        (0, 0, 1, 2, false, true, true, true)
      have hpat3 : pat3 ∈ wtShell12Pattern := by simp [pat3, wtShell12Pattern]
      have ht3' := hPatIn_K' pat3 hpat3
      dsimp [pat3] at ht3'
      refine ⟨(v_r3_K' 0, v_r2_K' 0, v_r2_K' 1, v_r2_K' 2), ht3', hMono ?_ hw'_i⟩
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      have hk3 : k ≠ 3 := (Finset.mem_erase.mp hk).1
      fin_cases k
      · exact hMemTet2 _ _ _ _
      · exact hMemTet3 _ _ _ _
      · exact hMemTet4 _ _ _ _
      · exact False.elim (hk3 rfl)

  
  
  
  have hFreeSlots : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t ∈ K₁.tets → Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) →
      c2aSSlots K₁ v_r2_1 v_r3_1 t = [] := by
    intro t _ht hDisj
    unfold c2aSSlots
    rw [List.filter_eq_nil_iff]
    intro r _
    have hr_in : c2aTetSlot t r ∈ zhTetFinset t := by
      fin_cases r <;> simp [c2aTetSlot, zhTetFinset]
    have hr_not : c2aTetSlot t r ∉ c2aShellVerts K₁ v_r2_1 v_r3_1 :=
      Finset.disjoint_left.mp hDisj hr_in
    simp [hr_not]

  have hEmitFree : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht : t ∈ K₁.tets) (h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = []),
      c2aEmitTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht =
        (zhRefTetComb M_grid ℒ t).tets.map
          (zhRefMapTet4 (c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0)) := by
    intro t ht h0
    unfold c2aEmitTet
    dsimp only
    split
    · next hS =>
      have hEq : hS = h0 := Subsingleton.elim hS h0
      rw [hEq]
    · next r₀ hS => rw [h0] at hS; nomatch hS
    · next r₀ r₁ hS => rw [h0] at hS; nomatch hS
    · simp_all

  have hFreeCore : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht : t ∈ K₁.tets) (h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = []),
      let emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n :=
        c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0
      HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
      Function.Injective emb_t ∧
      (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
      (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
        zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
        ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
        ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
          dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) := by
    intro t ht h0 emb_t
    have hGrid : HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) :=
      hG5 t ht (hCard4_K₁ t ht)
    obtain ⟨hChNe, hChProp, _hChUnion, hEmbInj⟩ := hG12 t ht h0
    have hEmbPos : ∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v) := by
      intro v
      rw [hIotaSingle (emb_t v)]
      let w := zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)
      have hw : w ∈ c2aCandPts K₁ v_r2_1 v_r3_1 M_grid ℒ := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
        simp only [h0]
        exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
      have hω : zhRefGlobSign ℒ w ∈ c2aActiveOmega K₁ v_r2_1 v_r3_1 M_grid ℒ :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
      exact hG9 w hw hω
    refine ⟨hGrid, hEmbInj, hEmbPos, ?_⟩
    intro s_loc hs_loc
    have hs_in_K' : zhRefMapTet4 emb_t s_loc ∈ K'.tets := by
      refine (hMemTets_iff _).mpr ⟨t, ht, ?_⟩
      rw [hEmitFree t ht h0]
      exact List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩
    refine ⟨hs_in_K', ?_⟩
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    obtain ⟨hRefl, hTrans, _, _, _, hFaceSub, _, _, _, hBarySpec,
      _, _, _, _, _, _, _, _, _, _, hCombSpec⟩ := hArr planes_t 2 (2 * M_grid) hGrid
    have hChReal : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
      fun τ hτ => ⟨(hChProp τ hτ).1, (hChProp τ hτ).2.1⟩
    obtain ⟨_, _, _, hVertPos, _, _, _, _, _, _, _, _, hTetMap, _⟩ :=
      hCombSpec ch_t hChNe hChReal
    have hs_map : tetFinset s_loc ∈ (zhRefTetComb M_grid ℒ t).tets.map tetFinset :=
      List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩
    obtain ⟨_, F, hF_mem, hF_img⟩ := (hTetMap (tetFinset s_loc)).mp hs_map
    letI : DecidablePred (IsArrFlag4 planes_t 2 ch_t) := Classical.decPred _
    have hF_flag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_mem).2
    rcases hF_flag with ⟨hF0_real, hF1_real, hF2_real, hF3_ch,
      _, _, _, _, h01, h12, h23⟩
    have hF3_real : F.2.2.2 ∈ arrRealizable planes_t 2 := (hChProp F.2.2.2 hF3_ch).1
    have h02 : arrSignLe F.1 F.2.2.1 := hTrans _ _ _ h01 h12
    have h03 : arrSignLe F.1 F.2.2.2 := hTrans _ _ _ h02 h23
    have h13 : arrSignLe F.2.1 F.2.2.2 := hTrans _ _ _ h12 h23
    have hBaryInStd : ∀ τ : ArrSign planes_t.length,
        τ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) →
        τ ∈ arrRealizable planes_t 2 ∧ arrBary planes_t 2 τ ∈ stdTetSet3 := by
      intro τ hτ_set
      have hτ_le3 : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ F.2.2.2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_set
        rcases hτ_set with rfl | rfl | rfl | rfl
        · exact ⟨hF0_real, h03⟩
        · exact ⟨hF1_real, h13⟩
        · exact ⟨hF2_real, h23⟩
        · exact ⟨hF3_real, hRefl F.2.2.2⟩
      refine ⟨hτ_le3.1, ?_⟩
      have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
        (hBarySpec τ hτ_le3.1).2.2.1
      have hb_cl : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 τ := by
        rw [(hBarySpec τ hτ_le3.1).2.2.2]
        exact subset_closure hb_rel
      have hsub_F3 : arrClosedFace planes_t 2 τ ⊆ arrClosedFace planes_t 2 F.2.2.2 :=
        (hFaceSub τ hτ_le3.1 F.2.2.2 hF3_real).mpr hτ_le3.2
      exact (hChProp F.2.2.2 hF3_ch).2.2.2 (hsub_F3 hb_cl)
    have hComp4 : ∀ τ_a τ_b : ArrSign planes_t.length,
        τ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) →
        τ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) →
        arrSignLe τ_a τ_b ∨ arrSignLe τ_b τ_a := by
      intro τ_a τ_b ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl
      · exact Or.inl (hRefl _)
      · exact Or.inl h01
      · exact Or.inl h02
      · exact Or.inl h03
      · exact Or.inr h01
      · exact Or.inl (hRefl _)
      · exact Or.inl h12
      · exact Or.inl h13
      · exact Or.inr h02
      · exact Or.inr h12
      · exact Or.inl (hRefl _)
      · exact Or.inl h23
      · exact Or.inr h03
      · exact Or.inr h13
      · exact Or.inr h23
      · exact Or.inl (hRefl _)
    have hMemMapTet : ∀ q ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
        ∃ a ∈ tetFinset s_loc, q = emb_t a := by
      intro q hq
      simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨s_loc.1, by simp [tetFinset], rfl⟩
      · exact ⟨s_loc.2.1, by simp [tetFinset], rfl⟩
      · exact ⟨s_loc.2.2.1, by simp [tetFinset], rfl⟩
      · exact ⟨s_loc.2.2.2, by simp [tetFinset], rfl⟩
    intro u hu v hv
    obtain ⟨a, ha_in, rfl⟩ := hMemMapTet u hu
    obtain ⟨b, hb_in, rfl⟩ := hMemMapTet v hv
    let τ_a := arrVertOf planes_t 2 ch_t a
    let τ_b := arrVertOf planes_t 2 ch_t b
    have hτa_set : τ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
      rw [← hF_img]; exact Finset.mem_image_of_mem _ ha_in
    have hτb_set : τ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
      rw [← hF_img]; exact Finset.mem_image_of_mem _ hb_in
    obtain ⟨hτa_real, hτa_std⟩ := hBaryInStd τ_a hτa_set
    obtain ⟨hτb_real, hτb_std⟩ := hBaryInStd τ_b hτb_set
    have hpos_a : (zhRefTetComb M_grid ℒ t).pos a = arrBary planes_t 2 τ_a := (hVertPos a).2
    have hpos_b : (zhRefTetComb M_grid ℒ t).pos b = arrBary planes_t 2 τ_b := (hVertPos b).2
    let w_a := zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_a)
    let w_b := zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_b)
    have hu_eq : ι_ref (Pi.single (emb_t a) 1) = w_a := by
      rw [hEmbPos a, hpos_a]
    have hv_eq : ι_ref (Pi.single (emb_t b) 1) = w_b := by
      rw [hEmbPos b, hpos_b]
    have hu_K' : ι_K' (Pi.single (emb_t a) 1) = ι_K₁ w_a := by
      change ι_K₁ (ι_ref (Pi.single (emb_t a) 1)) = ι_K₁ w_a
      rw [hu_eq]
    have hv_K' : ι_K' (Pi.single (emb_t b) 1) = ι_K₁ w_b := by
      change ι_K₁ (ι_ref (Pi.single (emb_t b) 1)) = ι_K₁ w_b
      rw [hv_eq]
    rw [hu_eq, hv_eq, hu_K', hv_K']
    rcases hComp4 τ_a τ_b hτa_set hτb_set with hab | hba
    · exact hG15 t ht τ_a hτa_real τ_b hτb_real hab hτb_std
    · obtain ⟨hd1, hd2⟩ := hG15 t ht τ_b hτb_real τ_a hτa_real hba hτa_std
      exact ⟨by rwa [dist_comm], by rwa [dist_comm]⟩

  have hNodupTets_K₁ : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K₁
  have hTetSetInj : ∀ {t₁ t₂}, t₁ ∈ K₁.tets → t₂ ∈ K₁.tets →
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ hEq => (List.nodup_map_iff_inj_on hNodupTets_K₁).mp hNodup_K₁ _ ht₁ _ ht₂ hEq

  have hC15 : ∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1,
      HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
      ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
        Function.Injective emb_t ∧
        (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
          ι_ref (Pi.single (emb_t v) 1) =
            zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
        (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
          zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
          ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
            dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
            dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
        (∀ t' ∈ K'.tets,
          (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
            zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) := by
    intro t ht_free
    rw [c2aFreeTets, List.mem_filter] at ht_free
    have ht : t ∈ K₁.tets := ht_free.1
    have hDisj : Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1) :=
      of_decide_eq_true ht_free.2
    have h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = [] := hFreeSlots ht hDisj
    let emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n :=
      c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0
    obtain ⟨hGrid, hEmbInj, hEmbPos, hEmbTets⟩ := hFreeCore t ht h0
    refine ⟨hGrid, emb_t, hEmbInj, hEmbPos, hEmbTets, ?_⟩
    intro t' ht' hInter
    rcases hInter with ⟨w, hw_t', u, hu_open, hw_eq⟩
    rcases hu_open with ⟨hu0, hu1, hu2, hu_sum⟩
    have hc0 : 0 < 1 - u 0 - u 1 - u 2 := by linarith only [hu_sum]
    have hw_pos : ∀ j ∈ zhTetFinset t, 0 < w j := by
      intro j hj
      rw [← hw_eq]
      dsimp only [zhStdTetEmbed, zhTetBaryComb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hn0 : 0 ≤ (1 - u 0 - u 1 - u 2) * (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j :=
        mul_nonneg (le_of_lt hc0) (hSingleNonneg t.1 j)
      have hn1 : 0 ≤ u 0 * (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j :=
        mul_nonneg (le_of_lt hu0) (hSingleNonneg t.2.1 j)
      have hn2 : 0 ≤ u 1 * (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j :=
        mul_nonneg (le_of_lt hu1) (hSingleNonneg t.2.2.1 j)
      have hn3 : 0 ≤ u 2 * (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) j :=
        mul_nonneg (le_of_lt hu2) (hSingleNonneg t.2.2.2 j)
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · have hp : (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) t.1 = 1 := Pi.single_eq_same _ _
        rw [hp, mul_one] at hn0 ⊢
        linarith only [hc0, hn1, hn2, hn3]
      · have hp : (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) t.2.1 = 1 := Pi.single_eq_same _ _
        rw [hp, mul_one] at hn1 ⊢
        linarith only [hn0, hu0, hn2, hn3]
      · have hp : (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) t.2.2.1 = 1 := Pi.single_eq_same _ _
        rw [hp, mul_one] at hn2 ⊢
        linarith only [hn0, hn1, hu1, hn3]
      · have hp : (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) t.2.2.2 = 1 := Pi.single_eq_same _ _
        rw [hp, mul_one] at hn3 ⊢
        linarith only [hn0, hn1, hn2, hu2]
    rcases (hMemTets_iff t').mp ht' with ⟨t_par, ht_par, ht'_emit⟩
    have hw_par : w ∈ zhSimplexCarrier K₁.n (zhTetFinset t_par) :=
      hEmitSub t_par ht_par t' ht'_emit hw_t'
    have hSubSet : zhTetFinset t ⊆ zhTetFinset t_par := by
      intro j hj
      by_contra hnot
      have hzero := hw_par.2.2 j hnot
      exact absurd hzero (ne_of_gt (hw_pos j hj))
    have hSetEq : zhTetFinset t = zhTetFinset t_par :=
      Finset.eq_of_subset_of_card_le hSubSet (by rw [hCard4_K₁ t ht, hCard4_K₁ t_par ht_par])
    have ht_eq_par : t = t_par := hTetSetInj ht ht_par hSetEq
    subst ht_eq_par
    rw [hEmitFree t ht h0] at ht'_emit
    rcases List.mem_map.mp ht'_emit with ⟨s_loc, hs_loc, h_eq⟩
    have h_eq' : t' = zhRefMapTet4 emb_t s_loc := h_eq.symm
    exact ⟨s_loc, hs_loc, h_eq'⟩

  have hC16 : ∀ t' ∈ K'.tets,
      ((∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
          dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
       ∃ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
         Function.Injective emb_t ∧
         (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
           ι_ref (Pi.single (emb_t v) 1) =
             zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
         ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∨
      (∃ t ∈ K₁.tets, (zhTetFinset t ∩ c2aShellVerts K₁ v_r2_1 v_r3_1).Nonempty ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t)) := by
    intro t' ht'
    rcases (hMemTets_iff t').mp ht' with ⟨t, ht, ht'_emit⟩
    by_cases hDisj : Disjoint (zhTetFinset t) (c2aShellVerts K₁ v_r2_1 v_r3_1)
    · left
      have ht_free : t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1 :=
        List.mem_filter.mpr ⟨ht, decide_eq_true hDisj⟩
      have h0 : c2aSSlots K₁ v_r2_1 v_r3_1 t = [] := hFreeSlots ht hDisj
      let emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n :=
        c2aEmbFreeTet K₁ v_r2_1 v_r3_1 M_grid ℒ t ht h0
      obtain ⟨_hGrid, hEmbInj, hEmbPos, hEmbTets⟩ := hFreeCore t ht h0
      rw [hEmitFree t ht h0] at ht'_emit
      rcases List.mem_map.mp ht'_emit with ⟨s_loc, hs_loc, ht'_eq⟩
      have ht'_eq' : zhRefMapTet4 emb_t s_loc = t' := ht'_eq
      have hDist := (hEmbTets s_loc hs_loc).2
      change ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
        ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
          dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh at hDist
      rw [ht'_eq'] at hDist
      exact ⟨hDist, t, ht_free, emb_t, hEmbInj, hEmbPos, s_loc, hs_loc, ht'_eq'.symm⟩
    · right
      exact ⟨t, ht, Finset.not_disjoint_iff_nonempty_inter.mp hDisj,
        hEmitSub t ht t' ht'_emit⟩

  
  
  
  have hC17 : ∀ (u_old v_old : Fin K₁.n),
      u_old ≠ v_old →
      (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
      ∃ ch : List (Fin K'.n),
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_ref (Pi.single (ch[0]'h0) 1) = Pi.single u_old 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_ref (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single v_old 1) ∧
        (∀ m : ℕ, ∀ hm : m + 1 < ch.length,
          let a := ch[m]'(Nat.lt_of_succ_lt hm)
          let b := ch[m + 1]'hm
          (∃ t' ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
          ∃ θ₀ θ₁ : ℝ, 0 ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ 1 ∧
            ι_ref (Pi.single a 1) =
              (1 - θ₀) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
                θ₀ • (Pi.single v_old 1 : Fin K₁.n → ℝ) ∧
            ι_ref (Pi.single b 1) =
              (1 - θ₁) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
                θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ)) ∧
        (∀ w' : Fin K'.n,
          ι_ref (Pi.single w' 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} ↔ w' ∈ ch) ∧
        (∀ e' : Finset (Fin K'.n), e'.card = 2 →
          (∃ t' ∈ K'.tets, e' ⊆ zhTetFinset t') →
          ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {u_old, v_old} →
          ∃ m : ℕ, ∃ hm : m + 1 < ch.length,
            e' = {ch[m]'(Nat.lt_of_succ_lt hm), ch[m + 1]'hm}) := by
    clear hArr hNodup_K₁ hCard4_K₁ hInj_r2 hInj_r3 hNe_23 hImg_r2 hImg_r3 hSmid_eq
      hPatIn hPatOnly hEmit4 hv2_shell hv3_shell hPatMap hPatIn_K'
      hFreeSlots hEmitFree hFreeCore hNodupTets_K₁ hTetSetInj hEmitSub
      hSimpImg hMemTets_iff hG5 hG9 hG12 hG15
    intro u_old v_old huv hex_tet
    rcases hex_tet with ⟨t_old, ht_old, huv_sub⟩
    obtain ⟨V_seg, hV_seg⟩ : ∃ V_seg : Finset (Fin K'.n),
        ∀ q : Fin K'.n, q ∈ V_seg ↔
          ι_ref (Pi.single q 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} := by
      letI : DecidablePred (fun q : Fin K'.n =>
          ι_ref (Pi.single q 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old}) :=
        Classical.decPred _
      refine ⟨Finset.univ.filter (fun q : Fin K'.n =>
        ι_ref (Pi.single q 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old}), ?_⟩
      intro q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let θ : Fin K'.n → ℝ := fun q => ι_ref (Pi.single q 1) v_old

    have hAff : ∀ q ∈ V_seg,
        0 ≤ θ q ∧ θ q ≤ 1 ∧
        ι_ref (Pi.single q 1) =
          (1 - θ q) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
            θ q • (Pi.single v_old 1 : Fin K₁.n → ℝ) := by
      intro q hq
      have hw : ι_ref (Pi.single q 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} :=
        (hV_seg q).mp hq
      have hsum_pair : ι_ref (Pi.single q 1) u_old + ι_ref (Pi.single q 1) v_old = 1 := by
        calc ι_ref (Pi.single q 1) u_old + ι_ref (Pi.single q 1) v_old
            = ∑ j ∈ ({u_old, v_old} : Finset (Fin K₁.n)), ι_ref (Pi.single q 1) j :=
              (Finset.sum_pair huv).symm
          _ = ∑ j : Fin K₁.n, ι_ref (Pi.single q 1) j :=
              Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw.2.2 j hj)
          _ = 1 := hw.2.1
      have hθ0 : 0 ≤ θ q := hw.1 v_old
      have hu0 : 0 ≤ ι_ref (Pi.single q 1) u_old := hw.1 u_old
      have hθ1 : θ q ≤ 1 := by dsimp [θ]; linarith only [hsum_pair, hu0]
      refine ⟨hθ0, hθ1, ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hju : j = u_old
      · subst hju
        rw [Pi.single_eq_same, Pi.single_eq_of_ne huv]
        dsimp [θ]; linarith only [hsum_pair]
      · by_cases hjv : j = v_old
        · subst hjv
          rw [Pi.single_eq_of_ne huv.symm, Pi.single_eq_same]
          dsimp [θ]; ring
        · have hj_not : j ∉ ({u_old, v_old} : Finset (Fin K₁.n)) := by
            simp [hju, hjv]
          rw [hw.2.2 j hj_not, Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv]
          ring

    have hThetaInj : ∀ {p q : Fin K'.n}, p ∈ V_seg → q ∈ V_seg → θ p = θ q → p = q := by
      intro p q hp hq hEq
      have hp_aff := (hAff p hp).2.2
      have hq_aff := (hAff q hq).2.2
      rw [hEq] at hp_aff
      have h_iota_eq : ι_ref (Pi.single p 1) = ι_ref (Pi.single q 1) :=
        hp_aff.trans hq_aff.symm
      rw [hIotaSingle p, hIotaSingle q] at h_iota_eq
      exact hG11 h_iota_eq

    have hNoChordGeneral : ∀ {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
        t' ∈ K'.tets →
        ∀ {q_lo q_hi c : Fin K'.n},
          q_lo ∈ V_seg → q_hi ∈ V_seg → c ∈ V_seg →
          q_lo ∈ zhTetFinset t' → q_hi ∈ zhTetFinset t' →
          θ q_lo < θ c → θ c < θ q_hi → False := by
      intro t' ht' q_lo q_hi c hlo_seg hhi_seg hc_seg hlo_tet hhi_tet hlt_lo hlt_hi
      have hlt_all : θ q_lo < θ q_hi := lt_trans hlt_lo hlt_hi
      have hq_ne : q_lo ≠ q_hi := fun h => (ne_of_lt hlt_all) (congrArg θ h)
      have hden_pos : 0 < θ q_hi - θ q_lo := sub_pos.mpr hlt_all
      let α : ℝ := (θ q_hi - θ c) / (θ q_hi - θ q_lo)
      have hα_pos : 0 < α := div_pos (sub_pos.mpr hlt_hi) hden_pos
      have hα_lt1 : α < 1 := (div_lt_one hden_pos).mpr (by linarith only [hlt_lo])
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
      let z_seg : Fin K'.n → ℝ :=
        α • (Pi.single q_lo (1 : ℝ) : Fin K'.n → ℝ) +
        (1 - α) • (Pi.single q_hi (1 : ℝ) : Fin K'.n → ℝ)
      have hz_tet : z_seg ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
        refine ⟨fun r => ?_, ?_, fun r hr => ?_⟩
        · dsimp [z_seg]
          exact add_nonneg (mul_nonneg (le_of_lt hα_pos) (hSingleNonneg q_lo r))
            (mul_nonneg (le_of_lt h1α_pos) (hSingleNonneg q_hi r))
        · dsimp [z_seg]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingleSum]
          ring
        · have hr_lo : r ≠ q_lo := fun h => hr (h ▸ hlo_tet)
          have hr_hi : r ≠ q_hi := fun h => hr (h ▸ hhi_tet)
          dsimp [z_seg]
          simp [Pi.single_eq_of_ne hr_lo, Pi.single_eq_of_ne hr_hi]
      have hz_carr : z_seg ∈ K'.carrier := ⟨t', ht', hz_tet⟩
      obtain ⟨t'_c, ht'_c, hc_in_tc⟩ := hHasTet_K' c
      have hc_carr : (Pi.single c (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier :=
        ⟨t'_c, ht'_c, hSingleInSimp (zhTetFinset t'_c) hc_in_tc⟩
      have hcomb_θ : α * θ q_lo + (1 - α) * θ q_hi = θ c := by
        have hden_ne : θ q_hi - θ q_lo ≠ 0 := ne_of_gt hden_pos
        dsimp [α]
        field_simp [hden_ne]
        ring
      have hι_eq : ι_ref z_seg = ι_ref (Pi.single c 1) := by
        dsimp [z_seg]
        rw [map_add, map_smul, map_smul,
          (hAff q_lo hlo_seg).2.2, (hAff q_hi hhi_seg).2.2, (hAff c hc_seg).2.2]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc α * ((1 - θ q_lo) * (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) j +
                θ q_lo * (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) j) +
              (1 - α) * ((1 - θ q_hi) * (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) j +
                θ q_hi * (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) j)
            = (1 - (α * θ q_lo + (1 - α) * θ q_hi)) *
                (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) j +
              (α * θ q_lo + (1 - α) * θ q_hi) *
                (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) j := by ring
          _ = (1 - θ c) * (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) j +
              θ c * (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) j := by rw [hcomb_θ]
      have hz_eq_c : z_seg = Pi.single c 1 := hInj_ref hz_carr hc_carr hι_eq
      have heval_lo : z_seg q_lo = (Pi.single c (1 : ℝ) : Fin K'.n → ℝ) q_lo :=
        congrFun hz_eq_c q_lo
      have hz_lo_val : z_seg q_lo = α := by
        dsimp [z_seg]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hq_ne]
      rw [hz_lo_val] at heval_lo
      by_cases hqc : q_lo = c
      · subst hqc; rw [Pi.single_eq_same] at heval_lo; exact (ne_of_lt hα_lt1) heval_lo
      · rw [Pi.single_eq_of_ne hqc] at heval_lo; exact (ne_of_gt hα_pos) heval_lo

    let q₀ : Fin K'.n := mOld u_old
    let q₁ : Fin K'.n := mOld v_old
    have hq₀_seg : q₀ ∈ V_seg := by
      refine (hV_seg q₀).mpr ?_
      rw [hMapOld u_old]
      exact hSingleInSimp {u_old, v_old} (by simp)
    have hq₁_seg : q₁ ∈ V_seg := by
      refine (hV_seg q₁).mpr ?_
      rw [hMapOld v_old]
      exact hSingleInSimp {u_old, v_old} (by simp)
    have hθ_q₀ : θ q₀ = 0 := by
      dsimp [θ, q₀]
      rw [hMapOld u_old, Pi.single_eq_of_ne huv.symm]
    have hθ_q₁ : θ q₁ = 1 := by
      dsimp [θ, q₁]
      rw [hMapOld v_old, Pi.single_eq_same]

    obtain ⟨Θ_seg, hΘ_mem⟩ : ∃ Θ_seg : Finset ℝ,
        ∀ t_val : ℝ, t_val ∈ Θ_seg ↔ ∃ q ∈ V_seg, θ q = t_val := by
      letI : DecidableEq ℝ := Classical.decEq ℝ
      exact ⟨V_seg.image θ, fun t_val => Finset.mem_image⟩
    obtain ⟨K_len, hK_card, ⟨iso⟩⟩ :
        ∃ (K_len : ℕ), Θ_seg.card = K_len ∧ Nonempty (Fin K_len ≃o ↥Θ_seg) :=
      ⟨Θ_seg.card, rfl, ⟨Θ_seg.orderIsoOfFin rfl⟩⟩
    obtain ⟨ch_fn, h_fn⟩ : ∃ ch_fn : Fin K_len → Fin K'.n,
        ∀ k : Fin K_len, ch_fn k ∈ V_seg ∧ θ (ch_fn k) = (iso k).1 :=
      ⟨fun k => Classical.choose ((hΘ_mem (iso k).1).mp (iso k).2),
       fun k => Classical.choose_spec ((hΘ_mem (iso k).1).mp (iso k).2)⟩
    let ch : List (Fin K'.n) := List.ofFn ch_fn
    have hChLen : ch.length = K_len := List.length_ofFn

    have h0_mem_Θ : (0 : ℝ) ∈ Θ_seg :=
      (hΘ_mem 0).mpr ⟨q₀, hq₀_seg, hθ_q₀⟩
    have h1_mem_Θ : (1 : ℝ) ∈ Θ_seg :=
      (hΘ_mem 1).mpr ⟨q₁, hq₁_seg, hθ_q₁⟩

    have hLen_ge2 : 2 ≤ ch.length := by
      letI : DecidableEq ℝ := Classical.decEq ℝ
      rw [hChLen, ← hK_card]
      have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ Θ_seg := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h0_mem_Θ
        · exact h1_mem_Θ
      have hcard2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 :=
        Finset.card_pair (by norm_num)
      calc 2 = ({(0 : ℝ), 1} : Finset ℝ).card := hcard2.symm
        _ ≤ Θ_seg.card := Finset.card_le_card hsub

    have hFnInj : Function.Injective ch_fn := by
      intro k₁ k₂ hk
      have hval : (iso k₁).1 = (iso k₂).1 := by
        rw [← (h_fn k₁).2, ← (h_fn k₂).2, hk]
      exact iso.injective (Subtype.ext hval)

    have hNodup_ch : ch.Nodup := List.nodup_ofFn.mpr hFnInj

    have hEnd0 : ∀ h0 : 0 < ch.length, ι_ref (Pi.single (ch[0]'h0) 1) = Pi.single u_old 1 := by
      intro h0
      have h0K : 0 < K_len := by rwa [← hChLen]
      let idx₀ : Fin K_len := ⟨0, h0K⟩
      let k₀ : Fin K_len := iso.symm ⟨0, h0_mem_Θ⟩
      have hk₀_val : (iso k₀).1 = 0 := congrArg Subtype.val (iso.apply_symm_apply ⟨0, h0_mem_Θ⟩)
      have hle_0 : iso k₀ ≤ iso idx₀ := by
        change (iso k₀).1 ≤ (iso idx₀).1
        rw [hk₀_val, ← (h_fn idx₀).2]
        exact (hAff (ch_fn idx₀) (h_fn idx₀).1).1
      have hk₀_le : k₀ ≤ idx₀ := iso.le_iff_le.mp hle_0
      have hk₀_eq : idx₀ = k₀ := Fin.ext (by
        have hle_val : k₀.val ≤ 0 := Fin.le_iff_val_le_val.mp hk₀_le
        dsimp [idx₀]
        omega)
      have hfn0_eq : ch_fn idx₀ = q₀ := by
        apply hThetaInj (h_fn idx₀).1 hq₀_seg
        rw [(h_fn idx₀).2, hk₀_eq, hk₀_val, hθ_q₀]
      have hget0 : ch[0]'h0 = ch_fn idx₀ := by
        dsimp only [ch, idx₀]
        rw [List.getElem_ofFn]
      rw [hget0, hfn0_eq]
      exact hMapOld u_old

    have hEndL : ∀ hL : ch.length - 1 < ch.length,
        ι_ref (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single v_old 1 := by
      intro hL
      have hLK : K_len - 1 < K_len := by rwa [← hChLen]
      let idx_L : Fin K_len := ⟨K_len - 1, hLK⟩
      let k₁ : Fin K_len := iso.symm ⟨1, h1_mem_Θ⟩
      have hk₁_val : (iso k₁).1 = 1 := congrArg Subtype.val (iso.apply_symm_apply ⟨1, h1_mem_Θ⟩)
      have hle_1 : iso idx_L ≤ iso k₁ := by
        change (iso idx_L).1 ≤ (iso k₁).1
        rw [hk₁_val, ← (h_fn idx_L).2]
        exact (hAff (ch_fn idx_L) (h_fn idx_L).1).2.1
      have hidx_le : idx_L ≤ k₁ := iso.le_iff_le.mp hle_1
      have hk₁_eq : idx_L = k₁ := Fin.ext (by
        have h1' : K_len - 1 ≤ k₁.val := Fin.le_iff_val_le_val.mp hidx_le
        have h2' : k₁.val < K_len := k₁.isLt
        dsimp [idx_L]
        omega)
      have hfnL_eq : ch_fn idx_L = q₁ := by
        apply hThetaInj (h_fn idx_L).1 hq₁_seg
        rw [(h_fn idx_L).2, hk₁_eq, hk₁_val, hθ_q₁]
      have hgetL : ch[ch.length - 1]'hL = ch_fn idx_L := by
        dsimp only [ch]
        rw [List.getElem_ofFn]
        apply congrArg ch_fn
        apply Fin.ext
        dsimp only [idx_L]
        rw [List.length_ofFn]
      rw [hgetL, hfnL_eq]
      exact hMapOld v_old

    have hVertIff : ∀ w' : Fin K'.n,
        ι_ref (Pi.single w' 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} ↔ w' ∈ ch := by
      intro w'
      constructor
      · intro hw'
        have hw'_seg : w' ∈ V_seg := (hV_seg w').mpr hw'
        let k : Fin K_len := iso.symm ⟨θ w', (hΘ_mem (θ w')).mpr ⟨w', hw'_seg, rfl⟩⟩
        have hk_θ : θ (ch_fn k) = θ w' := by
          rw [(h_fn k).2]
          exact congrArg Subtype.val (iso.apply_symm_apply _)
        have hk_eq : ch_fn k = w' := hThetaInj (h_fn k).1 hw'_seg hk_θ
        exact List.mem_ofFn.mpr ⟨k, hk_eq⟩
      · intro hw'_ch
        rcases List.mem_ofFn.mp hw'_ch with ⟨k, rfl⟩
        exact (hV_seg (ch_fn k)).mp (h_fn k).1

    have hSteps : ∀ m : ℕ, ∀ hm : m + 1 < ch.length,
        let a := ch[m]'(Nat.lt_of_succ_lt hm)
        let b := ch[m + 1]'hm
        (∃ t' ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
        ∃ θ₀ θ₁ : ℝ, 0 ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ 1 ∧
          ι_ref (Pi.single a 1) =
            (1 - θ₀) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
              θ₀ • (Pi.single v_old 1 : Fin K₁.n → ℝ) ∧
          ι_ref (Pi.single b 1) =
            (1 - θ₁) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
              θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ) := by
      intro m hm
      have hmK1 : m + 1 < K_len := by rwa [← hChLen]
      have hmK0 : m < K_len := Nat.lt_of_succ_lt hmK1
      let i₀ : Fin K_len := ⟨m, hmK0⟩
      let i₁ : Fin K_len := ⟨m + 1, hmK1⟩
      have hi_lt : i₀ < i₁ := Nat.lt_succ_self m
      let a := ch[m]'(Nat.lt_of_succ_lt hm)
      let b := ch[m + 1]'hm
      have ha_eq : a = ch_fn i₀ := by
        dsimp only [a, ch, i₀]
        rw [List.getElem_ofFn]
      have hb_eq : b = ch_fn i₁ := by
        dsimp only [b, ch, i₁]
        rw [List.getElem_ofFn]
      have ha_seg : a ∈ V_seg := ha_eq ▸ (h_fn i₀).1
      have hb_seg : b ∈ V_seg := hb_eq ▸ (h_fn i₁).1
      let θ₀ := θ a
      let θ₁ := θ b
      have hθ₀_iso : θ₀ = (iso i₀).1 := by dsimp [θ₀]; rw [ha_eq, (h_fn i₀).2]
      have hθ₁_iso : θ₁ = (iso i₁).1 := by dsimp [θ₁]; rw [hb_eq, (h_fn i₁).2]
      have hθ_lt : θ₀ < θ₁ := by
        rw [hθ₀_iso, hθ₁_iso]
        exact iso.strictMono hi_lt
      obtain ⟨hθ₀_nn, _, ha_aff⟩ := hAff a ha_seg
      obtain ⟨_, hθ₁_le1, hb_aff⟩ := hAff b hb_seg

      have hGapBelow : ∀ q ∈ V_seg, θ q < θ₁ → θ q ≤ θ₀ := by
        intro q hq hlt
        let k_q : Fin K_len := iso.symm ⟨θ q, (hΘ_mem (θ q)).mpr ⟨q, hq, rfl⟩⟩
        have hkq_val : (iso k_q).1 = θ q :=
          congrArg Subtype.val (iso.apply_symm_apply _)
        have hiso_lt : iso k_q < iso i₁ := by
          change (iso k_q).1 < (iso i₁).1
          rwa [hkq_val, ← hθ₁_iso]
        have hkq_lt : k_q < i₁ := iso.lt_iff_lt.mp hiso_lt
        have hkq_le : k_q ≤ i₀ := Nat.le_of_lt_succ hkq_lt
        have hiso_le : iso k_q ≤ iso i₀ := iso.monotone hkq_le
        change (iso k_q).1 ≤ (iso i₀).1 at hiso_le
        rwa [hkq_val, ← hθ₀_iso] at hiso_le

      have hGapAbove : ∀ q ∈ V_seg, θ₀ < θ q → θ₁ ≤ θ q := by
        intro q hq hgt
        let k_q : Fin K_len := iso.symm ⟨θ q, (hΘ_mem (θ q)).mpr ⟨q, hq, rfl⟩⟩
        have hkq_val : (iso k_q).1 = θ q :=
          congrArg Subtype.val (iso.apply_symm_apply _)
        have hiso_gt : iso i₀ < iso k_q := by
          change (iso i₀).1 < (iso k_q).1
          rwa [← hθ₀_iso, hkq_val]
        have hkq_gt : i₀ < k_q := iso.lt_iff_lt.mp hiso_gt
        have hkq_ge : i₁ ≤ k_q := Nat.succ_le_of_lt hkq_gt
        have hiso_ge : iso i₁ ≤ iso k_q := iso.monotone hkq_ge
        change (iso i₁).1 ≤ (iso k_q).1 at hiso_ge
        rwa [← hθ₁_iso, hkq_val] at hiso_ge

      let μ : ℝ := (θ₀ + θ₁) / 2
      have hμ_gt : θ₀ < μ := by dsimp [μ]; linarith only [hθ_lt]
      have hμ_lt : μ < θ₁ := by dsimp [μ]; linarith only [hθ_lt]
      have hμ_nn : 0 ≤ μ := le_of_lt (lt_of_le_of_lt hθ₀_nn hμ_gt)
      have h1μ_nn : 0 ≤ 1 - μ := sub_nonneg.mpr (le_of_lt (lt_of_lt_of_le hμ_lt hθ₁_le1))
      let w_mid : Fin K₁.n → ℝ :=
        (1 - μ) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
          μ • (Pi.single v_old 1 : Fin K₁.n → ℝ)
      have hw_mid_tet : w_mid ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old) := by
        refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
        · dsimp [w_mid]
          exact add_nonneg (mul_nonneg h1μ_nn (hSingleNonneg u_old j))
            (mul_nonneg hμ_nn (hSingleNonneg v_old j))
        · dsimp [w_mid]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingleSum]
          ring
        · have hju : j ≠ u_old := fun h => hj (huv_sub (by simp [h]))
          have hjv : j ≠ v_old := fun h => hj (huv_sub (by simp [h]))
          dsimp [w_mid]
          simp [Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv]
      have hw_mid_carr : w_mid ∈ K₁.carrier := ⟨t_old, ht_old, hw_mid_tet⟩
      rw [← hImg_ref] at hw_mid_carr
      rcases hw_mid_carr with ⟨z', ⟨t', ht'_mem, hz'_tet⟩, hz'_img⟩

      have hz'_supp : ∀ q : Fin K'.n, 0 < z' q → q ∈ zhTetFinset t' ∧ q ∈ V_seg := by
        intro q hzq_pos
        have hq_tet : q ∈ zhTetFinset t' := by
          by_contra hnot
          exact (ne_of_gt hzq_pos) (hz'_tet.2.2 q hnot)
        refine ⟨hq_tet, (hV_seg q).mpr ?_⟩
        rw [hIotaSingle q]
        refine ⟨(hVertSimp q).1, (hVertSimp q).2, fun j hj => ?_⟩
        have hju : j ≠ u_old := fun h => hj (by simp [h])
        have hjv : j ≠ v_old := fun h => hj (by simp [h])
        have hw_j : w_mid j = 0 := by
          dsimp [w_mid]
          simp [Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv]
        have hsum_j : ∑ r : Fin K'.n, z' r * c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ r j = 0 := by
          rw [← hIotaApply z' j, hz'_img, hw_j]
        have hterm_zero : z' q * c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
            mul_nonneg (hz'_tet.1 r) ((hVertSimp r).1 j))).mp hsum_j q (Finset.mem_univ q)
        rcases mul_eq_zero.mp hterm_zero with hzq0 | hpt0
        · exact False.elim ((ne_of_gt hzq_pos) hzq0)
        · exact hpt0

      have hsum_θ : ∑ q : Fin K'.n, z' q * θ q = μ := by
        have hv_eq : w_mid v_old = μ := by
          dsimp [w_mid]
          rw [Pi.single_eq_of_ne huv.symm, Pi.single_eq_same]
          ring
        calc ∑ q : Fin K'.n, z' q * θ q
            = ∑ q : Fin K'.n, z' q * c2aVertPt K₁ v_r2_1 v_r3_1 M_grid ℒ q v_old := by
              refine Finset.sum_congr rfl fun q _ => ?_
              dsimp [θ]; rw [hIotaSingle q]
          _ = ι_ref z' v_old := (hIotaApply z' v_old).symm
          _ = w_mid v_old := by rw [hz'_img]
          _ = μ := hv_eq

      have hex_lo : ∃ q_lo : Fin K'.n, 0 < z' q_lo ∧ θ q_lo ≤ θ₀ := by
        by_contra hno
        push Not at hno
        have hge_θ₁ : ∀ q : Fin K'.n, z' q * θ₁ ≤ z' q * θ q := by
          intro q
          rcases eq_or_lt_of_le (hz'_tet.1 q) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · have hgt : θ₀ < θ q := hno q hpos
            have hge : θ₁ ≤ θ q := hGapAbove q (hz'_supp q hpos).2 hgt
            exact mul_le_mul_of_nonneg_left hge (le_of_lt hpos)
        have hsum_ge : θ₁ ≤ μ := by
          calc θ₁ = (∑ q : Fin K'.n, z' q) * θ₁ := by rw [hz'_tet.2.1, one_mul]
            _ = ∑ q : Fin K'.n, z' q * θ₁ := Finset.sum_mul _ _ _
            _ ≤ ∑ q : Fin K'.n, z' q * θ q := Finset.sum_le_sum (fun q _ => hge_θ₁ q)
            _ = μ := hsum_θ
        exact absurd hsum_ge (not_le_of_gt hμ_lt)

      have hex_hi : ∃ q_hi : Fin K'.n, 0 < z' q_hi ∧ θ₁ ≤ θ q_hi := by
        by_contra hno
        push Not at hno
        have hle_θ₀ : ∀ q : Fin K'.n, z' q * θ q ≤ z' q * θ₀ := by
          intro q
          rcases eq_or_lt_of_le (hz'_tet.1 q) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · have hlt : θ q < θ₁ := hno q hpos
            have hle : θ q ≤ θ₀ := hGapBelow q (hz'_supp q hpos).2 hlt
            exact mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
        have hsum_le : μ ≤ θ₀ := by
          calc μ = ∑ q : Fin K'.n, z' q * θ q := hsum_θ.symm
            _ ≤ ∑ q : Fin K'.n, z' q * θ₀ := Finset.sum_le_sum (fun q _ => hle_θ₀ q)
            _ = (∑ q : Fin K'.n, z' q) * θ₀ := (Finset.sum_mul _ _ _).symm
            _ = θ₀ := by rw [hz'_tet.2.1, one_mul]
        exact absurd hsum_le (not_le_of_gt hμ_gt)

      rcases hex_lo with ⟨q_lo, hlo_pos, hlo_le⟩
      rcases hex_hi with ⟨q_hi, hhi_pos, hhi_ge⟩
      obtain ⟨hlo_tet, hlo_seg⟩ := hz'_supp q_lo hlo_pos
      obtain ⟨hhi_tet, hhi_seg⟩ := hz'_supp q_hi hhi_pos

      have hlo_eq : θ q_lo = θ₀ := by
        rcases lt_or_eq_of_le hlo_le with hlt | heq
        · exfalso
          exact hNoChordGeneral ht'_mem hlo_seg hhi_seg ha_seg hlo_tet hhi_tet hlt
            (lt_of_lt_of_le hθ_lt hhi_ge)
        · exact heq

      have hhi_eq : θ q_hi = θ₁ := by
        rcases lt_or_eq_of_le hhi_ge with hgt | heq
        · exfalso
          exact hNoChordGeneral ht'_mem hlo_seg hhi_seg hb_seg hlo_tet hhi_tet
            (lt_of_le_of_lt hlo_le hθ_lt) hgt
        · exact heq.symm

      have ha_qlo : a = q_lo := hThetaInj ha_seg hlo_seg hlo_eq.symm
      have hb_qhi : b = q_hi := hThetaInj hb_seg hhi_seg hhi_eq.symm

      refine ⟨⟨t', ht'_mem, ?_⟩, θ₀, θ₁, hθ₀_nn, hθ_lt, hθ₁_le1, ha_aff, hb_aff⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · change a ∈ zhTetFinset t'
        rwa [ha_qlo]
      · change b ∈ zhTetFinset t'
        rwa [hb_qhi]

    have hEdges : ∀ e' : Finset (Fin K'.n), e'.card = 2 →
        (∃ t' ∈ K'.tets, e' ⊆ zhTetFinset t') →
        ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {u_old, v_old} →
        ∃ m : ℕ, ∃ hm : m + 1 < ch.length,
          e' = {ch[m]'(Nat.lt_of_succ_lt hm), ch[m + 1]'hm} := by
      intro e' he'_card hex_t' he'_img
      rcases hex_t' with ⟨t', ht'_mem, he'_tet⟩
      have h1lt : 1 < e'.card := by omega
      obtain ⟨x, hx_in_e', y, hy_in_e', hxy⟩ := Finset.one_lt_card.mp h1lt
      have hx_ch : x ∈ ch := (hVertIff x).mp
        (he'_img ⟨Pi.single x 1, hSingleInSimp e' hx_in_e', rfl⟩)
      have hy_ch : y ∈ ch := (hVertIff y).mp
        (he'_img ⟨Pi.single y 1, hSingleInSimp e' hy_in_e', rfl⟩)
      rcases List.mem_ofFn.mp hx_ch with ⟨i, rfl⟩
      rcases List.mem_ofFn.mp hy_ch with ⟨j, rfl⟩
      have hij_ne : i.val ≠ j.val := fun h => hxy (congrArg ch_fn (Fin.ext h))

      have hConsec : ∀ i_a i_b : Fin K_len, i_a < i_b →
          ch_fn i_a ∈ zhTetFinset t' → ch_fn i_b ∈ zhTetFinset t' →
          i_b.val = i_a.val + 1 := by
        intro i_a i_b hab ha_tet hb_tet
        by_contra hne
        have hlt_mid : i_a.val + 1 < i_b.val := by
          have : i_a.val < i_b.val := hab
          omega
        let k_mid : Fin K_len := ⟨i_a.val + 1, lt_trans hlt_mid i_b.isLt⟩
        have h1 : i_a < k_mid := Nat.lt_succ_self i_a.val
        have h2 : k_mid < i_b := hlt_mid
        have hθ1 : θ (ch_fn i_a) < θ (ch_fn k_mid) := by
          rw [(h_fn i_a).2, (h_fn k_mid).2]
          exact iso.strictMono h1
        have hθ2 : θ (ch_fn k_mid) < θ (ch_fn i_b) := by
          rw [(h_fn k_mid).2, (h_fn i_b).2]
          exact iso.strictMono h2
        exact hNoChordGeneral ht'_mem (h_fn i_a).1 (h_fn i_b).1 (h_fn k_mid).1
          ha_tet hb_tet hθ1 hθ2

      have hx_tet : ch_fn i ∈ zhTetFinset t' := he'_tet hx_in_e'
      have hy_tet : ch_fn j ∈ zhTetFinset t' := he'_tet hy_in_e'
      rcases lt_or_gt_of_ne hij_ne with h_ij | h_ji
      · have hj_eq : j.val = i.val + 1 := hConsec i j h_ij hx_tet hy_tet
        have hm : i.val + 1 < ch.length := by
          rw [hChLen, ← hj_eq]; exact j.isLt
        refine ⟨i.val, hm, ?_⟩
        have h0_get : ch[i.val]'(Nat.lt_of_succ_lt hm) = ch_fn i := by
          dsimp only [ch]
          rw [List.getElem_ofFn]
        have h1_get : ch[i.val + 1]'hm = ch_fn j := by
          dsimp only [ch]
          rw [List.getElem_ofFn]
          exact congrArg ch_fn (Fin.ext hj_eq.symm)
        have hsub_pair : ({ch[i.val]'(Nat.lt_of_succ_lt hm), ch[i.val + 1]'hm} :
            Finset (Fin K'.n)) ⊆ e' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [h0_get]; exact hx_in_e'
          · rw [h1_get]; exact hy_in_e'
        have hne_pair : ch[i.val]'(Nat.lt_of_succ_lt hm) ≠ ch[i.val + 1]'hm := by
          rw [h0_get, h1_get]; exact hxy
        exact (Finset.eq_of_subset_of_card_le hsub_pair
          (by rw [he'_card, Finset.card_pair hne_pair])).symm
      · have hi_eq : i.val = j.val + 1 := hConsec j i h_ji hy_tet hx_tet
        have hm : j.val + 1 < ch.length := by
          rw [hChLen, ← hi_eq]; exact i.isLt
        refine ⟨j.val, hm, ?_⟩
        have h0_get : ch[j.val]'(Nat.lt_of_succ_lt hm) = ch_fn j := by
          dsimp only [ch]
          rw [List.getElem_ofFn]
        have h1_get : ch[j.val + 1]'hm = ch_fn i := by
          dsimp only [ch]
          rw [List.getElem_ofFn]
          exact congrArg ch_fn (Fin.ext hi_eq.symm)
        have hsub_pair : ({ch[j.val]'(Nat.lt_of_succ_lt hm), ch[j.val + 1]'hm} :
            Finset (Fin K'.n)) ⊆ e' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [h0_get]; exact hy_in_e'
          · rw [h1_get]; exact hx_in_e'
        have hne_pair : ch[j.val]'(Nat.lt_of_succ_lt hm) ≠ ch[j.val + 1]'hm := by
          rw [h0_get, h1_get]; exact hxy.symm
        exact (Finset.eq_of_subset_of_card_le hsub_pair
          (by rw [he'_card, Finset.card_pair hne_pair])).symm

    exact ⟨ch, hLen_ge2, hNodup_ch, hEnd0, hEndL, hSteps, hVertIff, hEdges⟩

  exact ⟨hC9, hC10, hC11, hC15, hC16, hC17⟩


theorem c2a_rel_join_carrier_bij_facets_and_chains : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (r₂ r₃ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      IsFC1CombMan3 K₁ →
      wtHasOuterShell12 W₁₁ K₁ t₀ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1 →
      Cut2ADShellIsolated K₁ v_r2_1 v_r3_1 →
      C2ALocalArrGlueSpec K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ →
      let K' := c2aBuildCombMan K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := c2aIotaRef K₁ v_r2_1 v_r3_1 M_grid ℒ
      let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K₁.comp ι_ref
      let v_r2_K' := fun j => c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (v_r2_1 j)
      let v_r3_K' := fun j => c2aMapOldVert K₁ v_r2_1 v_r3_1 M_grid ℒ (v_r3_1 j)
      let S_mid_K' := ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2_K')
      K'.tets ≠ [] ∧
      (K'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
      (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      Set.InjOn ι_ref K'.carrier ∧
      ι_ref '' K'.carrier = K₁.carrier ∧
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier ∧
      ι_ref '' S_mid_K' = S_mid_K₁ ∧
      S_mid_K' ⊆ K'.carrier ∧
      wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2_K' v_r3_K' ∧
      (∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ↔
          (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
           ∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_b)) ∧
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ι_ref (Pi.single v' 1) ∈ K₁.bdryCarrier) ∧
      (∀ t' ∈ K'.tets,
        ∃ t ∈ K₁.tets,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (∀ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1,
        HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) ∧
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
            zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
            ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
            ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
              dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
              dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
          (∀ t' ∈ K'.tets,
            (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
              zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
            ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc)) ∧
      (∀ t' ∈ K'.tets,
        ((∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
            dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh ∧
            dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v 1)) < δ_mesh) ∧
         ∃ t ∈ c2aFreeTets K₁ v_r2_1 v_r3_1, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
           Function.Injective emb_t ∧
           (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
             ι_ref (Pi.single (emb_t v) 1) =
               zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
           ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∨
        (∃ t ∈ K₁.tets, (zhTetFinset t ∩ c2aShellVerts K₁ v_r2_1 v_r3_1).Nonempty ∧
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t))) ∧
      (∀ (u_old v_old : Fin K₁.n),
        u_old ≠ v_old →
        (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
        ∃ ch : List (Fin K'.n),
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ι_ref (Pi.single (ch[0]'h0) 1) = Pi.single u_old 1) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_ref (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single v_old 1) ∧
          (∀ m : ℕ, ∀ hm : m + 1 < ch.length,
            let a := ch[m]'(Nat.lt_of_succ_lt hm)
            let b := ch[m + 1]'hm
            (∃ t' ∈ K'.tets, ({a, b} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
            ∃ θ₀ θ₁ : ℝ, 0 ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ 1 ∧
              ι_ref (Pi.single a 1) =
                (1 - θ₀) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
                  θ₀ • (Pi.single v_old 1 : Fin K₁.n → ℝ) ∧
              ι_ref (Pi.single b 1) =
                (1 - θ₁) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
                  θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ)) ∧
          (∀ w' : Fin K'.n,
            ι_ref (Pi.single w' 1) ∈ zhSimplexCarrier K₁.n {u_old, v_old} ↔ w' ∈ ch) ∧
          (∀ e' : Finset (Fin K'.n), e'.card = 2 →
            (∃ t' ∈ K'.tets, e' ⊆ zhTetFinset t') →
            ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {u_old, v_old} →
            ∃ m : ℕ, ∃ hm : m + 1 < ch.length,
              e' = {ch[m]'(Nat.lt_of_succ_lt hm), ch[m + 1]'hm})) :=
by
  intro W₁₁ t₀ K₁ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1 δ_mesh M_grid ℒ
    hArr hFC1 hShell _hIso hLoc
  obtain ⟨hNe_K₁, hNodup_K₁, hCard4_K₁, hHasTet_K₁, hMult_K₁, _, _⟩ := hFC1
  obtain ⟨hC1, hC2, hC3, hC4, hC7, hC14, hVertSimp, _hShellReadout, hLocalEmit⟩ :=
    c2a_emit_skeleton_and_carrier_surj K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ
      hArr hNe_K₁ hNodup_K₁ hCard4_K₁ hHasTet_K₁ hLoc
  have hC6 :=
    c2a_rel_join_weight_peeling_inj K₁ ι_K₁ v_r2_1 v_r3_1 δ_mesh M_grid ℒ
      hArr hCard4_K₁ hLoc
  obtain ⟨hC5, hC8, hC12, hC13⟩ :=
    c2a_cramer_facet_mult_and_bdry_bij K₁ v_r2_1 v_r3_1 M_grid ℒ
      hNodup_K₁ hCard4_K₁ hMult_K₁ hC2 hC4 hC6 hC7 hVertSimp hLocalEmit
  obtain ⟨hC9, hC10, hC11, hC15, hC16, hC17⟩ :=
    c2a_shell12_free_tets_and_edge_chains W₁₁ t₀ K₁ ι_K₁ S_mid_K₁ r₂ r₃ v_r2_1 v_r3_1
      δ_mesh M_grid ℒ hArr hNodup_K₁ hCard4_K₁ hShell hLoc
      hC4 hC6 hC7 hVertSimp (fun t ht t' ht' => ((hLocalEmit t ht).2 t' ht').2.1)
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13,
    hC14, hC15, hC16, hC17⟩

