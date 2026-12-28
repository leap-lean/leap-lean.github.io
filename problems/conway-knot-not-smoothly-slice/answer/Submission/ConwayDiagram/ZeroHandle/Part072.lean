import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sb_emit_skeleton_and_carrier_surj : ∀ (K₁ : ZHCombMan3) (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      K₁.tets ≠ [] →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin K₁.n, ∃ t ∈ K₁.tets, v ∈ zhTetFinset t) →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1sbIotaRef K₁ M_grid ℒ
      K'.tets ≠ [] ∧
      (K'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') ∧
      ι_ref '' K'.carrier = K₁.carrier ∧
      (∀ t' ∈ K'.tets, ∃ t ∈ K₁.tets,
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (∀ v' : Fin K'.n,
        (∀ i : Fin K₁.n, 0 ≤ fc1sbVertPt K₁ M_grid ℒ v' i) ∧
        (∑ i : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ v' i = 1)) ∧
      (∀ (z : Fin K'.n → ℝ) (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁),
        ι_ref z b = z (fc1sbEmbBdry K₁ M_grid ℒ b hb)) ∧
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
          ∃ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
            w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) ∧
        (∀ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
          (zhTetFinset t').card = 4 ∧
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t) ∧
          det3Vec
            (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.1) -
              fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
            (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.1) -
              fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
            (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.2) -
              fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1)) ≠ 0)) :=
by
  have hMemZhTet : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m) (x : Fin m),
      x ∈ zhTetFinset q ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
    intro m q x; simp [zhTetFinset]
  have hMemTet : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m) (x : Fin m),
      x ∈ tetFinset q ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2 := by
    intro m q x; simp [tetFinset]
  classical
  intro K₁ δ_mesh M_grid ℒ hArr hNe_K₁ hNodup_K₁ hCard4_K₁ hHasTet_K₁ hGlue K' ι_ref
  obtain ⟨_, _, _, _, hG5, _, _, _, hG9, hG10, hG11, hG12, hG13, hG14, _⟩ := hGlue

  
  
  
  have hIotaSingle : ∀ q : Fin K'.n, ι_ref (Pi.single q 1) = fc1sbVertPt K₁ M_grid ℒ q := by
    intro q
    dsimp only [K', fc1sbBuildCombMan] at q
    change ∑ v : Fin (fc1sbVertCard K₁ M_grid ℒ),
      ((Pi.single q (1 : ℝ) : Fin (fc1sbVertCard K₁ M_grid ℒ) → ℝ) v) • fc1sbVertPt K₁ M_grid ℒ v =
      fc1sbVertPt K₁ M_grid ℒ q
    rw [Finset.sum_eq_single q]
    · simp
    · intro v _ hvq
      simp [Pi.single_eq_of_ne hvq]
    · intro hq
      exact absurd (Finset.mem_univ q) hq

  have hVertMapOld : ∀ v : Fin K₁.n,
      fc1sbVertPt K₁ M_grid ℒ (fc1sbMapOldVert K₁ M_grid ℒ v) = Pi.single v 1 := by
    intro v
    rw [← hIotaSingle (fc1sbMapOldVert K₁ M_grid ℒ v)]
    exact hG10 v

  have hVertEmbBdry : ∀ (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁),
      fc1sbVertPt K₁ M_grid ℒ (fc1sbEmbBdry K₁ M_grid ℒ b hb) = Pi.single b 1 := by
    intro b hb
    unfold fc1sbVertPt fc1sbEmbBdry
    rw [Fin.addCases_left]
    simp

  have hCard3_le : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card ≤ 3 := by
    intro α _ a b c
    calc ({a, b, c} : Finset α).card
        ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hSlotDist : ∀ t ∈ K₁.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have h4 : (zhTetFinset t).card = 4 := hCard4_K₁ t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega
    · intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, h4] at hle; omega

  have hMemTetIffSlot : ∀ t (j : Fin K₁.n),
      j ∈ zhTetFinset t ↔ ∃ r : Fin 4, fc1sbTetSlot t r = j := by
    intro t j
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨r, rfl⟩
      fin_cases r <;> simp [fc1sbTetSlot]

  have hEmbedSlot : ∀ t ∈ K₁.tets, ∀ (u : R3) (r : Fin 4),
      zhStdTetEmbed K₁.n t u (fc1sbTetSlot t r) = fc1sbStdBary u r := by
    intro t ht u r
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hSlotDist t ht
    fin_cases r <;>
      simp [zhStdTetEmbed, zhTetBaryComb, fc1sbTetSlot, fc1sbStdBary,
        h12, h13, h14, h23, h24, h34,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]

  have hEmbedOut : ∀ t (u : R3) (j : Fin K₁.n),
      j ∉ zhTetFinset t → zhStdTetEmbed K₁.n t u j = 0 := by
    intro t u j hj
    have hj' : j ≠ t.1 ∧ j ≠ t.2.1 ∧ j ≠ t.2.2.1 ∧ j ≠ t.2.2.2 := by
      simpa [zhTetFinset] using hj
    rcases hj' with ⟨hn1, hn2, hn3, hn4⟩
    simp [zhStdTetEmbed, zhTetBaryComb, hn1, hn2, hn3, hn4]

  have hSingleNonneg : ∀ {m : ℕ} (v i : Fin m), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin m → ℝ) i := by
    intro m v i
    by_cases h : i = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

  have hEmbedCarrier : ∀ t (u : R3), u ∈ stdTetSet3 →
      zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t u hu
    rcases hu with ⟨hu0, hu1, hu2, hu123⟩
    have hu_0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    refine ⟨?_, ?_, fun i hi => hEmbedOut t u i hi⟩
    · intro i
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hu_0 (hSingleNonneg t.1 i))
                      (mul_nonneg hu0 (hSingleNonneg t.2.1 i)))
          (mul_nonneg hu1 (hSingleNonneg t.2.2.1 i)))
        (mul_nonneg hu2 (hSingleNonneg t.2.2.2 i))
    · simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      simp
      ring

  have hSingleCarrier : ∀ (s : Finset (Fin K₁.n)) (v : Fin K₁.n), v ∈ s →
      Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K₁.n s := by
    intro s v hv
    refine ⟨fun i => hSingleNonneg v i, Fintype.sum_pi_single' v (1 : ℝ), ?_⟩
    intro i hi
    have hne : i ≠ v := fun h => hi (h ▸ hv)
    simp [Pi.single_eq_of_ne hne]

  
  
  
  have hCandProps : ∀ w ∈ fc1sbCandPts K₁ M_grid ℒ,
      (∀ i : Fin K₁.n, 0 ≤ w i) ∧ (∑ i : Fin K₁.n, w i = 1) ∧
      (∀ b ∈ fc1sbBdryVerts K₁, w b = 0) := by
    intro w hw
    unfold fc1sbCandPts at hw
    rcases List.mem_append.mp hw with hwL | hwR
    · rcases List.mem_map.mp hwL with ⟨v, hv_filt, rfl⟩
      have hv_not : v ∉ fc1sbBdryVerts K₁ := of_decide_eq_true (List.mem_filter.mp hv_filt).2
      refine ⟨fun i => hSingleNonneg v i, Fintype.sum_pi_single' v (1 : ℝ), ?_⟩
      intro b hb
      have hbv : b ≠ v := fun h => hv_not (h ▸ hb)
      simp [Pi.single_eq_of_ne hbv]
    · rcases List.mem_flatMap.mp hwR with ⟨t, ht, hw_t⟩
      dsimp only at hw_t
      let planes_t := zhRefTetPlanes M_grid ℒ t
      obtain ⟨_, _, _, _, _, hC6, _, _, _, hC10, _, _, _, _, _, _, _, _, _, _, hC21⟩ :=
        hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
      rcases hB : fc1sbBSlots K₁ t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
      · rw [hB] at hw_t
        rcases List.mem_map.mp hw_t with ⟨u, _, rfl⟩
        obtain ⟨hch_ne, hch_sub, _, _⟩ := hG12 t ht hB
        have hComb := hC21 (zhRefTetChambers M_grid ℒ t) hch_ne
          (fun τ hτ => ⟨(hch_sub τ hτ).1, (hch_sub τ hτ).2.1⟩)
        obtain ⟨hσ_act, hpos_eq⟩ := hComb.2.2.2.1 u
        obtain ⟨hσ_real, τ₃, hτ₃_ch, hle_στ₃⟩ := (hComb.1 _).mp hσ_act
        have hbary_cl : arrBary planes_t 2 (arrVertOf planes_t 2 (zhRefTetChambers M_grid ℒ t) u) ∈
            arrClosedFace planes_t 2 (arrVertOf planes_t 2 (zhRefTetChambers M_grid ℒ t) u) := by
          rw [(hC10 _ hσ_real).2.2.2]
          exact subset_closure (hC10 _ hσ_real).2.2.1
        have hcl_sub :
            arrClosedFace planes_t 2 (arrVertOf planes_t 2 (zhRefTetChambers M_grid ℒ t) u) ⊆
              arrClosedFace planes_t 2 τ₃ :=
          (hC6 _ hσ_real τ₃ (hch_sub τ₃ hτ₃_ch).1).mpr hle_στ₃
        have hu_std : (zhRefTetComb M_grid ℒ t).pos u ∈ stdTetSet3 := by
          change (arrBuildCombMan3 planes_t 2 (zhRefTetChambers M_grid ℒ t)).pos u ∈ stdTetSet3
          rw [hpos_eq]
          exact (hch_sub τ₃ hτ₃_ch).2.2.2 (hcl_sub hbary_cl)
        have hw_carr := hEmbedCarrier t _ hu_std
        refine ⟨hw_carr.1, hw_carr.2.1, ?_⟩
        intro b hb
        by_cases hb_tet : b ∈ zhTetFinset t
        · exfalso
          obtain ⟨r, rfl⟩ := (hMemTetIffSlot t b).mp hb_tet
          have hr_mem : r ∈ fc1sbBSlots K₁ t :=
            List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hb⟩
          rw [hB] at hr_mem
          exact List.not_mem_nil hr_mem
        · exact hw_carr.2.2 b hb_tet
      · rw [hB] at hw_t
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ fc1sbFlags3 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
        obtain ⟨_, _, _, hFlGeom⟩ := hG13 t ht r₀ hB
        obtain ⟨hu0, hu1, hu2, _⟩ := hFlGeom fl hfl
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hu_F2 : arrBary planes_t 2 τ ∈ {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact hu0
          · exact hu1
          · exact hu2
        have hw_carr := hEmbedCarrier t _ hu_F2.1
        refine ⟨hw_carr.1, hw_carr.2.1, ?_⟩
        intro b hb
        by_cases hb_tet : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := (hMemTetIffSlot t b).mp hb_tet
          have hr_mem : r ∈ fc1sbBSlots K₁ t :=
            List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hb⟩
          rw [hB, List.mem_singleton] at hr_mem
          subst hr_mem
          rw [hEmbedSlot t ht _ r]
          exact hu_F2.2
        · exact hw_carr.2.2 b hb_tet
      · rw [hB] at hw_t
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ fc1sbFlags2 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
        obtain ⟨_, _, _, hFlGeom⟩ := hG14 t ht r₀ r₁ hB
        obtain ⟨hu0, hu1, _⟩ := hFlGeom fl hfl
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hu_E1 : arrBary planes_t 2 τ ∈
            {u ∈ stdTetSet3 | fc1sbStdBary u r₀ = 0 ∧ fc1sbStdBary u r₁ = 0} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · exact hu0
          · exact hu1
        have hw_carr := hEmbedCarrier t _ hu_E1.1
        refine ⟨hw_carr.1, hw_carr.2.1, ?_⟩
        intro b hb
        by_cases hb_tet : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := (hMemTetIffSlot t b).mp hb_tet
          have hr_mem : r ∈ fc1sbBSlots K₁ t :=
            List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hb⟩
          rw [hB] at hr_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rw [hEmbedSlot t ht _ r]
          rcases hr_mem with rfl | rfl
          · exact hu_E1.2.1
          · exact hu_E1.2.2
        · exact hw_carr.2.2 b hb_tet
      · rw [hB] at hw_t
        exact False.elim (List.not_mem_nil hw_t)

  have hOmegaCand : ∀ idx : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card,
      fc1sbOmegaPt K₁ M_grid ℒ idx ∈ fc1sbCandPts K₁ M_grid ℒ ∧
      zhRefGlobSign ℒ (fc1sbOmegaPt K₁ M_grid ℒ idx) =
        ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx).1 := by
    intro idx
    unfold fc1sbOmegaPt
    dsimp only
    exact Classical.choose_spec
      (List.mem_map.mp (List.mem_toFinset.mp ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx).2))

  have hVertSimp : ∀ v' : Fin K'.n,
      (∀ i : Fin K₁.n, 0 ≤ fc1sbVertPt K₁ M_grid ℒ v' i) ∧
      (∑ i : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ v' i = 1) := by
    intro v'
    refine Fin.addCases (fun i => ?_) (fun idx => ?_) v'
    · unfold fc1sbVertPt
      rw [Fin.addCases_left]
      exact ⟨fun j => hSingleNonneg _ j, Fintype.sum_pi_single' _ (1 : ℝ)⟩
    · unfold fc1sbVertPt
      rw [Fin.addCases_right]
      have hc := hCandProps _ (hOmegaCand idx).1
      exact ⟨hc.1, hc.2.1⟩

  have hBdryReadout : ∀ (z : Fin K'.n → ℝ) (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁),
      ι_ref z b = z (fc1sbEmbBdry K₁ M_grid ℒ b hb) := by
    intro z b hb
    change (∑ v : Fin ((fc1sbBdryVerts K₁).card + (fc1sbActiveOmega K₁ M_grid ℒ).card),
      z v • fc1sbVertPt K₁ M_grid ℒ v) b = z (fc1sbEmbBdry K₁ M_grid ℒ b hb)
    rw [Finset.sum_apply, Fin.sum_univ_add]
    have hRightZero :
        (∑ idx : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card,
          (z (Fin.natAdd (fc1sbBdryVerts K₁).card idx) •
            fc1sbVertPt K₁ M_grid ℒ (Fin.natAdd (fc1sbBdryVerts K₁).card idx)) b) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold fc1sbVertPt
      rw [Fin.addCases_right, (hCandProps _ (hOmegaCand idx).1).2.2 b hb, mul_zero]
    rw [hRightZero, add_zero]
    let i₀ := (fc1sbBdryVerts K₁).equivFin ⟨b, hb⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [Pi.smul_apply, smul_eq_mul]
      unfold fc1sbVertPt fc1sbEmbBdry
      rw [Fin.addCases_left]
      have hbi₀ : ((fc1sbBdryVerts K₁).equivFin.symm i₀).1 = b := by
        dsimp [i₀]; simp
      rw [hbi₀, Pi.single_eq_same, mul_one]
    · intro i _ hi
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold fc1sbVertPt
      rw [Fin.addCases_left]
      have hne : b ≠ ((fc1sbBdryVerts K₁).equivFin.symm i).1 := by
        intro hEq
        apply hi
        have hsub : ((fc1sbBdryVerts K₁).equivFin.symm i) = ⟨b, hb⟩ := Subtype.ext hEq.symm
        dsimp [i₀]
        rw [← hsub, Equiv.apply_symm_apply]
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀

  
  
  
  have hDetSwap12 : ∀ a b c : R3, det3Vec b a c = - det3Vec a b c := by
    intro a b c; unfold det3Vec; ring

  have hMemVerts0 : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (τ ν : ArrSign planes.length),
      ν ∈ arrVerts0 planes R_box τ →
      ν ∈ arrRealizable planes R_box ∧ arrRank planes ν = 0 ∧ arrSignLe ν τ :=
    fun _ _ _ _ h => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h

  have hOrientSet : ∀ {m : ℕ} (p₀ p₁ p₂ p₃ : R3) (q : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (fc1sbOrientInStd p₀ p₁ p₂ p₃ q) = zhTetFinset q := by
    intro m p₀ p₁ p₂ p₃ q
    unfold fc1sbOrientInStd
    split_ifs
    · rfl
    · ext x; rw [hMemZhTet, hMemZhTet]; dsimp only; tauto

  have hCard4OfDetNe : ∀ {α : Type} [DecidableEq α] (f : α → R3) (q : α × α × α × α),
      det3Vec (f q.2.1 - f q.1) (f q.2.2.1 - f q.1) (f q.2.2.2 - f q.1) ≠ 0 →
      ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset α).card = 4 := by
    intro α _ f q hdet
    have h12 : q.1 ≠ q.2.1 := fun h => hdet (by rw [h]; unfold det3Vec; simp)
    have h13 : q.1 ≠ q.2.2.1 := fun h => hdet (by rw [h]; unfold det3Vec; simp)
    have h14 : q.1 ≠ q.2.2.2 := fun h => hdet (by rw [h]; unfold det3Vec; simp)
    have h23 : q.2.1 ≠ q.2.2.1 := fun h => hdet (by rw [h]; unfold det3Vec; simp; ring)
    have h24 : q.2.1 ≠ q.2.2.2 := fun h => hdet (by rw [h]; unfold det3Vec; simp; ring)
    have h34 : q.2.2.1 ≠ q.2.2.2 := fun h => hdet (by rw [h]; unfold det3Vec; simp; ring)
    simp [h12, h13, h14, h23, h24, h34]

  have hOrientProps : ∀ {m : ℕ} (p₀ p₁ p₂ p₃ : R3)
      (q : Fin m × Fin m × Fin m × Fin m) (f : Fin m → R3),
      f q.1 = p₀ → f q.2.1 = p₁ → f q.2.2.1 = p₂ → f q.2.2.2 = p₃ →
      det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0 →
      let t' := fc1sbOrientInStd p₀ p₁ p₂ p₃ q
      zhTetFinset t' = zhTetFinset q ∧
      det3Vec (f t'.2.1 - f t'.1) (f t'.2.2.1 - f t'.1) (f t'.2.2.2 - f t'.1) ≠ 0 := by
    intro m p₀ p₁ p₂ p₃ q f hq0 hq1 hq2 hq3 hdet
    dsimp only
    unfold fc1sbOrientInStd
    split_ifs
    · refine ⟨rfl, ?_⟩
      rw [hq0, hq1, hq2, hq3]
      exact hdet
    · refine ⟨by ext x; simp [zhTetFinset]; tauto, ?_⟩
      dsimp only
      rw [hq0, hq1, hq2, hq3, hDetSwap12]
      exact neg_ne_zero.mpr hdet

  have hSimpPush : ∀ (s' : Finset (Fin K'.n)) (s : Finset (Fin K₁.n)),
      (∀ q ∈ s', fc1sbVertPt K₁ M_grid ℒ q ∈ zhSimplexCarrier K₁.n s) →
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ zhSimplexCarrier K₁.n s := by
    rintro s' s hvs _ ⟨z', hz', rfl⟩
    have hz'_sum_s' : ∑ q ∈ s', z' q = 1 := by
      have hEq : ∑ q ∈ s', z' q = ∑ q : Fin K'.n, z' q :=
        Finset.sum_subset (Finset.subset_univ s') (fun q _ hq => hz'.2.2 q hq)
      rw [hEq, hz'.2.1]
    have hIotaEq : ι_ref z' = ∑ q ∈ s', z' q • fc1sbVertPt K₁ M_grid ℒ q := by
      change (∑ q : Fin K'.n, z' q • fc1sbVertPt K₁ M_grid ℒ q) = _
      exact (Finset.sum_subset (Finset.subset_univ s')
        (fun q _ hq => by rw [hz'.2.2 q hq, zero_smul])).symm
    rw [hIotaEq]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun q hq => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hz'.1 q) ((hvs q hq).1 i)
    · simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hInner : ∀ q ∈ s', z' q * (∑ i : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ q i) = z' q := by
        intro q hq
        rw [(hvs q hq).2.1, mul_one]
      calc (∑ q ∈ s', ∑ i : Fin K₁.n, z' q * fc1sbVertPt K₁ M_grid ℒ q i)
          = ∑ q ∈ s', z' q * (∑ i : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ q i) :=
            Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ q ∈ s', z' q := Finset.sum_congr rfl hInner
        _ = 1 := hz'_sum_s'
    · intro i hi
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      simp only [Pi.smul_apply, smul_eq_mul, (hvs q hq).2.2 i hi, mul_zero]

  have hProjEmbed : ∀ t ∈ K₁.tets, ∀ u : R3,
      fc1sbTetCoordProj t (zhStdTetEmbed K₁.n t u) = u := by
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
      fc1sbTetCoordProj t (Pi.single (fc1sbTetSlot t r) 1) = fc1sbStdCorner r := by
    intro t ht r
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hSlotDist t ht
    fin_cases r <;>
      (ext i; fin_cases i <;>
        simp [fc1sbTetCoordProj, fc1sbTetSlot, fc1sbStdCorner, BraidClosure.mkR3,
          h23, h24, h34,
          Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34])

  have hEmitStage2 : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      let emit := fc1sbEmitTet K₁ M_grid ℒ t ht
      emit ≠ [] ∧
      (emit.map zhTetFinset).Nodup ∧
      (∀ t' ∈ emit,
        (zhTetFinset t').card = 4 ∧
        (∀ q ∈ zhTetFinset t',
          fc1sbVertPt K₁ M_grid ℒ q ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
        det3Vec
          (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.1) -
            fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
          (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.1) -
            fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
          (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.2) -
            fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1)) ≠ 0 ∧
        (∀ r : Fin 4, ∃ q ∈ zhTetFinset t',
          0 < fc1sbVertPt K₁ M_grid ℒ q (fc1sbTetSlot t r))) := by
    intro t ht
    dsimp only
    let planes_t := zhRefTetPlanes M_grid ℒ t
    obtain ⟨_, _, _, _, _, hC6, _, _, _, hC10, _, _, _, _, hC15, _, _, _, _, _, hC21⟩ :=
      hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
    let fProj : Fin (fc1sbVertCard K₁ M_grid ℒ) → R3 :=
      fun q => fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ q)
    unfold fc1sbEmitTet
    dsimp only
    split
    · 
      rename_i hB
      let ch_t := zhRefTetChambers M_grid ℒ t
      let K_t := zhRefTetComb M_grid ℒ t
      let emb_t := fc1sbEmbIntTet K₁ M_grid ℒ t ht hB
      obtain ⟨hch_ne, hch_sub, _, hInj_emb⟩ := hG12 t ht hB
      have hComb := hC21 ch_t hch_ne (fun τ hτ => ⟨(hch_sub τ hτ).1, (hch_sub τ hτ).2.1⟩)
      have hVertEmb : ∀ u : Fin K_t.n,
          fc1sbVertPt K₁ M_grid ℒ (emb_t u) = zhStdTetEmbed K₁.n t (K_t.pos u) := by
        intro u
        have hw_cand : zhStdTetEmbed K₁.n t (K_t.pos u) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        exact hG9 _ hw_cand _
      have hPosStd : ∀ u : Fin K_t.n, K_t.pos u ∈ stdTetSet3 := by
        intro u
        obtain ⟨hσ_act, hpos_eq⟩ := hComb.2.2.2.1 u
        obtain ⟨hσ_real, τ₃, hτ₃_ch, hle_στ₃⟩ := (hComb.1 _).mp hσ_act
        have hbary_cl : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t u) ∈
            arrClosedFace planes_t 2 (arrVertOf planes_t 2 ch_t u) := by
          rw [(hC10 _ hσ_real).2.2.2]
          exact subset_closure (hC10 _ hσ_real).2.2.1
        have hcl_sub := (hC6 _ hσ_real τ₃ (hch_sub τ₃ hτ₃_ch).1).mpr hle_στ₃
        change (arrBuildCombMan3 planes_t 2 ch_t).pos u ∈ stdTetSet3
        rw [hpos_eq]
        exact (hch_sub τ₃ hτ₃_ch).2.2.2 (hcl_sub hbary_cl)
      have hMapSet : ∀ s_loc, zhTetFinset (zhRefMapTet4 emb_t s_loc) = (tetFinset s_loc).image emb_t := by
        intro s_loc
        ext x; simp [zhTetFinset, tetFinset, zhRefMapTet4]
      refine ⟨?_, ?_, ?_⟩
      · cases hK : (zhRefTetComb M_grid ℒ t).tets with
        | nil => exact absurd hK hComb.2.2.2.2.1
        | cons _ _ => simp
      · rw [List.map_map]
        have hFnEq : (zhTetFinset ∘ zhRefMapTet4 emb_t) = (Finset.image emb_t ∘ tetFinset) := by
          funext s_loc; exact hMapSet s_loc
        rw [hFnEq, ← List.map_map]
        exact List.Nodup.map (Finset.image_injective hInj_emb) hComb.2.2.2.2.2.1
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨s_loc, hs_loc, rfl⟩
        have hf_eq : ∀ u : Fin K_t.n, fProj (emb_t u) = K_t.pos u := by
          intro u
          dsimp [fProj]
          rw [hVertEmb u, hProjEmbed t ht (K_t.pos u)]
        have hdet_pos : 0 < det3Vec (K_t.pos s_loc.2.1 - K_t.pos s_loc.1)
            (K_t.pos s_loc.2.2.1 - K_t.pos s_loc.1)
            (K_t.pos s_loc.2.2.2 - K_t.pos s_loc.1) :=
          hComb.2.2.2.2.2.2.2.1 s_loc hs_loc
        have hdet_ne : det3Vec (fProj (zhRefMapTet4 emb_t s_loc).2.1 - fProj (zhRefMapTet4 emb_t s_loc).1)
            (fProj (zhRefMapTet4 emb_t s_loc).2.2.1 - fProj (zhRefMapTet4 emb_t s_loc).1)
            (fProj (zhRefMapTet4 emb_t s_loc).2.2.2 - fProj (zhRefMapTet4 emb_t s_loc).1) ≠ 0 := by
          dsimp [zhRefMapTet4]
          rw [hf_eq, hf_eq, hf_eq, hf_eq]
          exact ne_of_gt hdet_pos
        refine ⟨hCard4OfDetNe fProj _ hdet_ne, ?_, hdet_ne, ?_⟩
        · intro q hq
          rw [hMapSet] at hq
          rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
          rw [hVertEmb u]
          exact hEmbedCarrier t (K_t.pos u) (hPosStd u)
        · have hs_in : tetFinset s_loc ∈ K_t.tets.map tetFinset :=
            List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩
          obtain ⟨_, F, hF_mem, hF_img⟩ := (hComb.2.2.2.2.2.2.2.2.2.2.2.2.1 (tetFinset s_loc)).mp hs_in
          have hF3_in : F.2.2.2 ∈ (tetFinset s_loc).image (arrVertOf planes_t 2 ch_t) :=
            hF_img.symm ▸ (by simp)
          rcases Finset.mem_image.mp hF3_in with ⟨u₃, hu₃_mem, hu₃_eq⟩
          have hF_flag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_mem).2
          have hu₃_open : K_t.pos u₃ ∈ wtOpenTet3 := by
            change (arrBuildCombMan3 planes_t 2 ch_t).pos u₃ ∈ wtOpenTet3
            rw [(hComb.2.2.2.1 u₃).2, hu₃_eq]
            exact (hch_sub F.2.2.2 hF_flag.2.2.2.1).2.2.1
          rcases hu₃_open with ⟨ho0, ho1, ho2, ho123⟩
          intro r
          refine ⟨emb_t u₃, ?_, ?_⟩
          · rw [hMapSet]
            exact Finset.mem_image_of_mem emb_t hu₃_mem
          · rw [hVertEmb u₃, hEmbedSlot t ht (K_t.pos u₃) r]
            fin_cases r <;> simp only [fc1sbStdBary, Fin.isValue] <;> linarith
    · 
      rename_i r₀ hB
      obtain ⟨hCh2_ne, _, hCh2_pos, hFl3_geom⟩ := hG13 t ht r₀ hB
      have hr₀_bdry : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀_bdry
      have hb₀_pt : fc1sbVertPt K₁ M_grid ℒ b₀ = Pi.single (fc1sbTetSlot t r₀) 1 :=
        hVertEmbBdry _ hr₀_bdry
      have hb₀_proj : fProj b₀ = fc1sbStdCorner r₀ := by
        dsimp [fProj]; rw [hb₀_pt]; exact hProjCorner t ht r₀
      have hb₀_lt : b₀.val < (fc1sbBdryVerts K₁).card := by
        dsimp [b₀, fc1sbEmbBdry]
        exact ((fc1sbBdryVerts K₁).equivFin _).isLt
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨τ₂, hτ₂⟩ := hCh2_ne
        have hτ₂_real : τ₂ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₂).1
        have hτ₂_rk : arrRank planes_t τ₂ = 2 := ((Finset.mem_filter.mp hτ₂).2).1
        obtain ⟨τ₁, hτ₁_real, hlt₁₂, hrk₁_eq⟩ := hC15 τ₂ hτ₂_real (by omega)
        have hτ₁_rk : arrRank planes_t τ₁ = 1 := by omega
        obtain ⟨τ₀, hτ₀_real, hlt₀₁, hrk₀_eq⟩ := hC15 τ₁ hτ₁_real (by omega)
        have hτ₀_rk : arrRank planes_t τ₀ = 0 := by omega
        have hfl_mem : (τ₀, τ₁, τ₂) ∈ fc1sbFlags3 K₁ M_grid ℒ t := by
          rw [fc1sbFlags3, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂, hτ₀_rk, hτ₁_rk, hlt₀₁.1, hlt₁₂.1⟩
        have hmem_to : (⟨(τ₀, τ₁, τ₂), hfl_mem⟩ : {x // x ∈ fc1sbFlags3 K₁ M_grid ℒ t}) ∈
            (fc1sbFlags3 K₁ M_grid ℒ t).attach.toList :=
          Finset.mem_toList.mpr (Finset.mem_attach _ _)
        cases hL : (fc1sbFlags3 K₁ M_grid ℒ t).attach.toList with
        | nil => rw [hL] at hmem_to; exact False.elim (List.not_mem_nil hmem_to)
        | cons _ _ => simp
      · rw [List.map_map]
        refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
        rintro ⟨fl, hfl⟩ _ ⟨fl', hfl'⟩ _ hSetEq
        dsimp only [Function.comp_apply] at hSetEq
        have hfl_f := (Finset.mem_filter.mp hfl).2
        have hfl'_f := (Finset.mem_filter.mp hfl').2
        have hτ₂_real : fl.2.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl_f.2.2.1).1
        have hτ₂_rk : arrRank planes_t fl.2.2 = 2 := ((Finset.mem_filter.mp hfl_f.2.2.1).2).1
        have hτ₂'_real : fl'.2.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl'_f.2.2.1).1
        have hτ₂'_rk : arrRank planes_t fl'.2.2 = 2 := ((Finset.mem_filter.mp hfl'_f.2.2.1).2).1
        have hw_cand : ∀ (g : ArrSign planes_t.length × ArrSign planes_t.length × ArrSign planes_t.length),
            g ∈ fc1sbFlags3 K₁ M_grid ℒ t →
            ∀ τ ∈ [g.1, g.2.1, g.2.2],
              zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro g hg τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr hg, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let mkV := fun (g : ArrSign planes_t.length × ArrSign planes_t.length × ArrSign planes_t.length)
            (hg : g ∈ fc1sbFlags3 K₁ M_grid ℒ t) (τ : ArrSign planes_t.length)
            (hτ : τ ∈ [g.1, g.2.1, g.2.2]) =>
          fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)))
            (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand g hg τ hτ, rfl⟩))
        have hmkV_proj : ∀ g hg τ hτ, fProj (mkV g hg τ hτ) = arrBary planes_t 2 τ := by
          intro g hg τ hτ
          dsimp [fProj, mkV]
          rw [hG9 _ (hw_cand g hg τ hτ) _, hProjEmbed t ht]
        have hmkV_ge : ∀ g hg τ hτ, (fc1sbBdryVerts K₁).card ≤ (mkV g hg τ hτ).val := by
          intro g hg τ hτ
          dsimp [mkV, fc1sbEmbOmega]
          omega
        let v₀ := mkV fl hfl fl.1 (by simp)
        let v₁ := mkV fl hfl fl.2.1 (by simp)
        let v₂ := mkV fl hfl fl.2.2 (by simp)
        let v₀' := mkV fl' hfl' fl'.1 (by simp)
        let v₁' := mkV fl' hfl' fl'.2.1 (by simp)
        let v₂' := mkV fl' hfl' fl'.2.2 (by simp)
        change zhTetFinset (fc1sbOrientInStd (fc1sbStdCorner r₀) (arrBary planes_t 2 fl.1)
            (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2) (b₀, v₀, v₁, v₂)) =
          zhTetFinset (fc1sbOrientInStd (fc1sbStdCorner r₀) (arrBary planes_t 2 fl'.1)
            (arrBary planes_t 2 fl'.2.1) (arrBary planes_t 2 fl'.2.2) (b₀, v₀', v₁', v₂')) at hSetEq
        rw [hOrientSet, hOrientSet] at hSetEq
        have hSgn : ∀ τ ∈ arrRealizable planes_t 2, arrPtSign planes_t (arrBary planes_t 2 τ) = τ :=
          fun τ hτ => ((hC10 τ hτ).2.2.1).2
        have hv_in : ∀ q : Fin (fc1sbVertCard K₁ M_grid ℒ), (fc1sbBdryVerts K₁).card ≤ q.val →
            q ∈ zhTetFinset (b₀, v₀, v₁, v₂) →
            arrPtSign planes_t (fProj q) ∈ ({fl'.1, fl'.2.1, fl'.2.2} : Set _) := by
          intro q hq_ge hq_mem
          rw [hSetEq, hMemZhTet] at hq_mem
          dsimp only at hq_mem
          rcases hq_mem with rfl | rfl | rfl | rfl
          · exfalso; omega
          · rw [show fProj v₀' = arrBary planes_t 2 fl'.1 from hmkV_proj fl' hfl' fl'.1 (by simp),
              hSgn fl'.1 hfl'_f.1]; simp
          · rw [show fProj v₁' = arrBary planes_t 2 fl'.2.1 from hmkV_proj fl' hfl' fl'.2.1 (by simp),
              hSgn fl'.2.1 hfl'_f.2.1]; simp
          · rw [show fProj v₂' = arrBary planes_t 2 fl'.2.2 from hmkV_proj fl' hfl' fl'.2.2 (by simp),
              hSgn fl'.2.2 hτ₂'_real]; simp
        have h0_mem := hv_in v₀ (hmkV_ge fl hfl fl.1 (by simp)) ((hMemZhTet _ _).mpr (by simp))
        rw [show fProj v₀ = arrBary planes_t 2 fl.1 from hmkV_proj fl hfl fl.1 (by simp),
            hSgn fl.1 hfl_f.1] at h0_mem
        have h1_mem := hv_in v₁ (hmkV_ge fl hfl fl.2.1 (by simp)) ((hMemZhTet _ _).mpr (by simp))
        rw [show fProj v₁ = arrBary planes_t 2 fl.2.1 from hmkV_proj fl hfl fl.2.1 (by simp),
            hSgn fl.2.1 hfl_f.2.1] at h1_mem
        have h2_mem := hv_in v₂ (hmkV_ge fl hfl fl.2.2 (by simp)) ((hMemZhTet _ _).mpr (by simp))
        rw [show fProj v₂ = arrBary planes_t 2 fl.2.2 from hmkV_proj fl hfl fl.2.2 (by simp),
            hSgn fl.2.2 hτ₂_real] at h2_mem
        have heq1 : fl.1 = fl'.1 := by
          rcases h0_mem with h | h | h
          · exact h
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hfl_f.2.2.2.1, hfl'_f.2.2.2.2.1] at hr; omega
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hfl_f.2.2.2.1, hτ₂'_rk] at hr; omega
        have heq2 : fl.2.1 = fl'.2.1 := by
          rcases h1_mem with h | h | h
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hfl_f.2.2.2.2.1, hfl'_f.2.2.2.1] at hr; omega
          · exact h
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hfl_f.2.2.2.2.1, hτ₂'_rk] at hr; omega
        have heq3 : fl.2.2 = fl'.2.2 := by
          rcases h2_mem with h | h | h
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hτ₂_rk, hfl'_f.2.2.2.1] at hr; omega
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hτ₂_rk, hfl'_f.2.2.2.2.1] at hr; omega
          · exact h
        exact Subtype.ext (Prod.ext heq1 (Prod.ext heq2 heq3))
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, ht'_eq⟩
        obtain ⟨hu0, hu1, hu2, hdet_fl⟩ := hFl3_geom fl hfl
        have hw_cand : ∀ τ ∈ [fl.1, fl.2.1, fl.2.2],
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.1 (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.2.1 (by simp), rfl⟩))
        let v₂ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.2.2 (by simp), rfl⟩))
        have ht'_def : t' = fc1sbOrientInStd (fc1sbStdCorner r₀)
            (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2)
            (b₀, v₀, v₁, v₂) := ht'_eq.symm
        subst ht'_def
        have hv0_pt : fc1sbVertPt K₁ M_grid ℒ v₀ = zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1) :=
          hG9 _ (hw_cand fl.1 (by simp)) _
        have hv1_pt : fc1sbVertPt K₁ M_grid ℒ v₁ = zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1) :=
          hG9 _ (hw_cand fl.2.1 (by simp)) _
        have hv2_pt : fc1sbVertPt K₁ M_grid ℒ v₂ = zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2) :=
          hG9 _ (hw_cand fl.2.2 (by simp)) _
        obtain ⟨hSet_ori, hDet_ori⟩ := hOrientProps (fc1sbStdCorner r₀)
          (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2)
          (b₀, v₀, v₁, v₂) fProj hb₀_proj
          (by dsimp [fProj]; rw [hv0_pt, hProjEmbed t ht])
          (by dsimp [fProj]; rw [hv1_pt, hProjEmbed t ht])
          (by dsimp [fProj]; rw [hv2_pt, hProjEmbed t ht])
          hdet_fl
        refine ⟨hCard4OfDetNe fProj _ hDet_ori, ?_, hDet_ori, ?_⟩
        · intro q hq
          rw [hSet_ori] at hq
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hb₀_pt]
            exact hSingleCarrier _ _ ((hMemTetIffSlot t _).mpr ⟨r₀, rfl⟩)
          · rw [hv0_pt]; exact hEmbedCarrier t _ hu0.1
          · rw [hv1_pt]; exact hEmbedCarrier t _ hu1.1
          · rw [hv2_pt]; exact hEmbedCarrier t _ hu2.1
        · intro r
          by_cases hrr₀ : r = r₀
          · subst hrr₀
            refine ⟨b₀, ?_, ?_⟩
            · rw [hSet_ori]; simp [zhTetFinset]
            · rw [hb₀_pt, Pi.single_eq_same]; norm_num
          · refine ⟨v₂, ?_, ?_⟩
            · rw [hSet_ori]; simp [zhTetFinset]
            · rw [hv2_pt, hEmbedSlot t ht _ r]
              exact hCh2_pos fl.2.2 ((Finset.mem_filter.mp hfl).2).2.2.1 r hrr₀
    · 
      rename_i r₀ r₁ hB
      obtain ⟨hCh1_ne, _, hCh1_pos, hFl2_geom⟩ := hG14 t ht r₀ r₁ hB
      have hr₀_bdry : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁_bdry : fc1sbTetSlot t r₁ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₁ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀_bdry
      let b₁ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₁) hr₁_bdry
      have hb₀_pt : fc1sbVertPt K₁ M_grid ℒ b₀ = Pi.single (fc1sbTetSlot t r₀) 1 :=
        hVertEmbBdry _ hr₀_bdry
      have hb₁_pt : fc1sbVertPt K₁ M_grid ℒ b₁ = Pi.single (fc1sbTetSlot t r₁) 1 :=
        hVertEmbBdry _ hr₁_bdry
      have hb₀_proj : fProj b₀ = fc1sbStdCorner r₀ := by
        dsimp [fProj]; rw [hb₀_pt]; exact hProjCorner t ht r₀
      have hb₁_proj : fProj b₁ = fc1sbStdCorner r₁ := by
        dsimp [fProj]; rw [hb₁_pt]; exact hProjCorner t ht r₁
      have hb₀_lt : b₀.val < (fc1sbBdryVerts K₁).card := by
        dsimp [b₀, fc1sbEmbBdry]; exact ((fc1sbBdryVerts K₁).equivFin _).isLt
      have hb₁_lt : b₁.val < (fc1sbBdryVerts K₁).card := by
        dsimp [b₁, fc1sbEmbBdry]; exact ((fc1sbBdryVerts K₁).equivFin _).isLt
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨τ₁, hτ₁⟩ := hCh1_ne
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₁).1
        obtain ⟨τ₀, hτ₀_v0⟩ := (hC10 τ₁ hτ₁_real).1
        obtain ⟨hτ₀_real, hτ₀_rk, hle₀₁⟩ := hMemVerts0 _ _ _ _ hτ₀_v0
        have hfl_mem : (τ₀, τ₁) ∈ fc1sbFlags2 K₁ M_grid ℒ t := by
          rw [fc1sbFlags2, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hτ₀_real, hτ₁, hτ₀_rk, hle₀₁⟩
        have hmem_to : (⟨(τ₀, τ₁), hfl_mem⟩ : {x // x ∈ fc1sbFlags2 K₁ M_grid ℒ t}) ∈
            (fc1sbFlags2 K₁ M_grid ℒ t).attach.toList :=
          Finset.mem_toList.mpr (Finset.mem_attach _ _)
        cases hL : (fc1sbFlags2 K₁ M_grid ℒ t).attach.toList with
        | nil => rw [hL] at hmem_to; exact False.elim (List.not_mem_nil hmem_to)
        | cons _ _ => simp
      · rw [List.map_map]
        refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
        rintro ⟨fl, hfl⟩ _ ⟨fl', hfl'⟩ _ hSetEq
        dsimp only [Function.comp_apply] at hSetEq
        have hfl_f := (Finset.mem_filter.mp hfl).2
        have hfl'_f := (Finset.mem_filter.mp hfl').2
        have hτ₁_real : fl.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl_f.2.1).1
        have hτ₁_rk : arrRank planes_t fl.2 = 1 := ((Finset.mem_filter.mp hfl_f.2.1).2).1
        have hτ₁'_real : fl'.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl'_f.2.1).1
        have hτ₁'_rk : arrRank planes_t fl'.2 = 1 := ((Finset.mem_filter.mp hfl'_f.2.1).2).1
        have hw_cand : ∀ (g : ArrSign planes_t.length × ArrSign planes_t.length),
            g ∈ fc1sbFlags2 K₁ M_grid ℒ t →
            ∀ τ ∈ [g.1, g.2],
              zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro g hg τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨g, Finset.mem_toList.mpr hg, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let mkV := fun (g : ArrSign planes_t.length × ArrSign planes_t.length)
            (hg : g ∈ fc1sbFlags2 K₁ M_grid ℒ t) (τ : ArrSign planes_t.length)
            (hτ : τ ∈ [g.1, g.2]) =>
          fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ)))
            (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand g hg τ hτ, rfl⟩))
        have hmkV_proj : ∀ g hg τ hτ, fProj (mkV g hg τ hτ) = arrBary planes_t 2 τ := by
          intro g hg τ hτ
          dsimp [fProj, mkV]
          rw [hG9 _ (hw_cand g hg τ hτ) _, hProjEmbed t ht]
        have hmkV_ge : ∀ g hg τ hτ, (fc1sbBdryVerts K₁).card ≤ (mkV g hg τ hτ).val := by
          intro g hg τ hτ
          dsimp [mkV, fc1sbEmbOmega]; omega
        let v₀ := mkV fl hfl fl.1 (by simp)
        let v₁ := mkV fl hfl fl.2 (by simp)
        let v₀' := mkV fl' hfl' fl'.1 (by simp)
        let v₁' := mkV fl' hfl' fl'.2 (by simp)
        change zhTetFinset (fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
            (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁)) =
          zhTetFinset (fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
            (arrBary planes_t 2 fl'.1) (arrBary planes_t 2 fl'.2) (b₀, b₁, v₀', v₁')) at hSetEq
        rw [hOrientSet, hOrientSet] at hSetEq
        have hSgn : ∀ τ ∈ arrRealizable planes_t 2, arrPtSign planes_t (arrBary planes_t 2 τ) = τ :=
          fun τ hτ => ((hC10 τ hτ).2.2.1).2
        have hv_in : ∀ q : Fin (fc1sbVertCard K₁ M_grid ℒ), (fc1sbBdryVerts K₁).card ≤ q.val →
            q ∈ zhTetFinset (b₀, b₁, v₀, v₁) →
            arrPtSign planes_t (fProj q) ∈ ({fl'.1, fl'.2} : Set _) := by
          intro q hq_ge hq_mem
          rw [hSetEq, hMemZhTet] at hq_mem
          dsimp only at hq_mem
          rcases hq_mem with rfl | rfl | rfl | rfl
          · exfalso; omega
          · exfalso; omega
          · rw [show fProj v₀' = arrBary planes_t 2 fl'.1 from hmkV_proj fl' hfl' fl'.1 (by simp),
              hSgn fl'.1 hfl'_f.1]; simp
          · rw [show fProj v₁' = arrBary planes_t 2 fl'.2 from hmkV_proj fl' hfl' fl'.2 (by simp),
              hSgn fl'.2 hτ₁'_real]; simp
        have h0_mem := hv_in v₀ (hmkV_ge fl hfl fl.1 (by simp)) ((hMemZhTet _ _).mpr (by simp))
        rw [show fProj v₀ = arrBary planes_t 2 fl.1 from hmkV_proj fl hfl fl.1 (by simp),
            hSgn fl.1 hfl_f.1] at h0_mem
        have h1_mem := hv_in v₁ (hmkV_ge fl hfl fl.2 (by simp)) ((hMemZhTet _ _).mpr (by simp))
        rw [show fProj v₁ = arrBary planes_t 2 fl.2 from hmkV_proj fl hfl fl.2 (by simp),
            hSgn fl.2 hτ₁_real] at h1_mem
        have heq1 : fl.1 = fl'.1 := by
          rcases h0_mem with h | h
          · exact h
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hfl_f.2.2.1, hτ₁'_rk] at hr; omega
        have heq2 : fl.2 = fl'.2 := by
          rcases h1_mem with h | h
          · exfalso; have hr := congrArg (arrRank planes_t) h; rw [hτ₁_rk, hfl'_f.2.2.1] at hr; omega
          · exact h
        exact Subtype.ext (Prod.ext heq1 heq2)
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, ht'_eq⟩
        obtain ⟨hu0, hu1, hdet_fl⟩ := hFl2_geom fl hfl
        have hw_cand : ∀ τ ∈ [fl.1, fl.2],
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.1 (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.2 (by simp), rfl⟩))
        have ht'_def : t' = fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
            (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁) := ht'_eq.symm
        subst ht'_def
        have hv0_pt : fc1sbVertPt K₁ M_grid ℒ v₀ = zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1) :=
          hG9 _ (hw_cand fl.1 (by simp)) _
        have hv1_pt : fc1sbVertPt K₁ M_grid ℒ v₁ = zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2) :=
          hG9 _ (hw_cand fl.2 (by simp)) _
        obtain ⟨hSet_ori, hDet_ori⟩ := hOrientProps (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
          (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2)
          (b₀, b₁, v₀, v₁) fProj hb₀_proj hb₁_proj
          (by dsimp [fProj]; rw [hv0_pt, hProjEmbed t ht])
          (by dsimp [fProj]; rw [hv1_pt, hProjEmbed t ht])
          hdet_fl
        refine ⟨hCard4OfDetNe fProj _ hDet_ori, ?_, hDet_ori, ?_⟩
        · intro q hq
          rw [hSet_ori] at hq
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hb₀_pt]; exact hSingleCarrier _ _ ((hMemTetIffSlot t _).mpr ⟨r₀, rfl⟩)
          · rw [hb₁_pt]; exact hSingleCarrier _ _ ((hMemTetIffSlot t _).mpr ⟨r₁, rfl⟩)
          · rw [hv0_pt]; exact hEmbedCarrier t _ hu0.1
          · rw [hv1_pt]; exact hEmbedCarrier t _ hu1.1
        · intro r
          by_cases hrr₀ : r = r₀
          · subst hrr₀
            refine ⟨b₀, ?_, ?_⟩
            · rw [hSet_ori]; simp [zhTetFinset]
            · rw [hb₀_pt, Pi.single_eq_same]; norm_num
          · by_cases hrr₁ : r = r₁
            · subst hrr₁
              refine ⟨b₁, ?_, ?_⟩
              · rw [hSet_ori]; simp [zhTetFinset]
              · rw [hb₁_pt, Pi.single_eq_same]; norm_num
            · refine ⟨v₁, ?_, ?_⟩
              · rw [hSet_ori]; simp [zhTetFinset]
              · rw [hv1_pt, hEmbedSlot t ht _ r]
                exact hCh1_pos fl.2 ((Finset.mem_filter.mp hfl).2).2.1 r hrr₀ hrr₁
    · 
      let mOld := fc1sbMapOldVert K₁ M_grid ℒ
      refine ⟨by simp, by simp, ?_⟩
      intro t' ht'
      rw [List.mem_singleton] at ht'
      subst ht'
      have hp0 : fProj (mOld t.1) = fc1sbStdCorner 0 := by
        dsimp [fProj]; rw [hVertMapOld]; exact hProjCorner t ht 0
      have hp1 : fProj (mOld t.2.1) = fc1sbStdCorner 1 := by
        dsimp [fProj]; rw [hVertMapOld]; exact hProjCorner t ht 1
      have hp2 : fProj (mOld t.2.2.1) = fc1sbStdCorner 2 := by
        dsimp [fProj]; rw [hVertMapOld]; exact hProjCorner t ht 2
      have hp3 : fProj (mOld t.2.2.2) = fc1sbStdCorner 3 := by
        dsimp [fProj]; rw [hVertMapOld]; exact hProjCorner t ht 3
      have hDet1 : det3Vec (fProj (zhRefMapTet4 mOld t).2.1 - fProj (zhRefMapTet4 mOld t).1)
          (fProj (zhRefMapTet4 mOld t).2.2.1 - fProj (zhRefMapTet4 mOld t).1)
          (fProj (zhRefMapTet4 mOld t).2.2.2 - fProj (zhRefMapTet4 mOld t).1) ≠ 0 := by
        dsimp [zhRefMapTet4]
        rw [hp0, hp1, hp2, hp3]
        unfold det3Vec fc1sbStdCorner
        simp [BraidClosure.mkR3]
      refine ⟨hCard4OfDetNe fProj _ hDet1, ?_, hDet1, ?_⟩
      · intro q hq
        simp only [zhRefMapTet4, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hVertMapOld]; exact hSingleCarrier _ _ (by simp [zhTetFinset])
        · rw [hVertMapOld]; exact hSingleCarrier _ _ (by simp [zhTetFinset])
        · rw [hVertMapOld]; exact hSingleCarrier _ _ (by simp [zhTetFinset])
        · rw [hVertMapOld]; exact hSingleCarrier _ _ (by simp [zhTetFinset])
      · intro r
        refine ⟨mOld (fc1sbTetSlot t r), ?_, ?_⟩
        · fin_cases r <;> simp [mOld, zhRefMapTet4, zhTetFinset, fc1sbTetSlot]
        · rw [hVertMapOld, Pi.single_eq_same]; norm_num

  have hTetsNe : K'.tets ≠ [] := by
    cases hL : K₁.tets with
    | nil => exact absurd hL hNe_K₁
    | cons t₀ tl =>
      have ht₀ : t₀ ∈ K₁.tets := by rw [hL]; exact List.mem_cons_self
      obtain ⟨t'₀, ht'₀⟩ := List.exists_mem_of_ne_nil _ (hEmitStage2 t₀ ht₀).1
      intro hEmpty
      have hmem : t'₀ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, ht'₀⟩
      rw [hEmpty] at hmem
      exact List.not_mem_nil hmem

  have hNodup_K' : (K'.tets.map zhTetFinset).Nodup := by
    have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K₁
    have hTetSetInj : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hTetsNodup).mp hNodup_K₁
    change ((K₁.tets.attach.flatMap
      (fun x => fc1sbEmitTet K₁ M_grid ℒ x.1 x.2)).map zhTetFinset).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun x _ => (hEmitStage2 x.1 x.2).2.1, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne (List.nodup_attach.mpr hTetsNodup) ?_
    rintro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hne S hS₁ hS₂
    apply hne
    rcases List.mem_map.mp hS₁ with ⟨t₁', ht₁', rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨t₂', ht₂', hSetEq⟩
    obtain ⟨_, hSub₁, _, hPos₁⟩ := (hEmitStage2 t₁ ht₁).2.2 t₁' ht₁'
    obtain ⟨_, hSub₂, _, hPos₂⟩ := (hEmitStage2 t₂ ht₂).2.2 t₂' ht₂'
    have hSupp : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (S₀ : Finset (Fin (fc1sbVertCard K₁ M_grid ℒ))),
        (∀ q ∈ S₀, fc1sbVertPt K₁ M_grid ℒ q ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) →
        (∀ r : Fin 4, ∃ q ∈ S₀, 0 < fc1sbVertPt K₁ M_grid ℒ q (fc1sbTetSlot t r)) →
        ∀ j : Fin K₁.n, j ∈ zhTetFinset t ↔ ∃ q ∈ S₀, 0 < fc1sbVertPt K₁ M_grid ℒ q j := by
      intro t S₀ hSub hPos j
      constructor
      · intro hj
        obtain ⟨r, rfl⟩ := (hMemTetIffSlot t j).mp hj
        exact hPos r
      · rintro ⟨q, hq, hpos⟩
        by_contra hj_not
        have hz := (hSub q hq).2.2 j hj_not
        linarith
    have hEqFin : zhTetFinset t₁ = zhTetFinset t₂ := by
      ext j
      rw [hSupp t₁ (zhTetFinset t₁') hSub₁ hPos₁ j, ← hSetEq,
          ← hSupp t₂ (zhTetFinset t₂') hSub₂ hPos₂ j]
    exact Subtype.ext (hTetSetInj t₁ ht₁ t₂ ht₂ hEqFin)

  have hEmitGeom : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      ∀ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
        (zhTetFinset t').card = 4 ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t) ∧
        det3Vec
          (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.1) -
            fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
          (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.1) -
            fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
          (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.2) -
            fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1)) ≠ 0 := by
    intro t ht t' ht'
    obtain ⟨hc4, hsub, hdet, _⟩ := (hEmitStage2 t ht).2.2 t' ht'
    exact ⟨hc4, hSimpPush _ _ hsub, hdet⟩

  have hCard4_K' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
    exact (hEmitGeom t ht t' ht'_emit).1

  have hParentSub : ∀ t' ∈ K'.tets, ∃ t ∈ K₁.tets,
      ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
    exact ⟨t, ht, (hEmitGeom t ht t' ht'_emit).2.1⟩

  
  
  
  have hEmbedInv : ∀ t ∈ K₁.tets, ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      fc1sbTetCoordProj t w ∈ stdTetSet3 ∧
      zhStdTetEmbed K₁.n t (fc1sbTetCoordProj t w) = w := by
    intro t ht w hw
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hSlotDist t ht
    let u := fc1sbTetCoordProj t w
    have hu0 : u 0 = w t.2.1 := by simp [u, fc1sbTetCoordProj, BraidClosure.mkR3]
    have hu1 : u 1 = w t.2.2.1 := by simp [u, fc1sbTetCoordProj, BraidClosure.mkR3]
    have hu2 : u 2 = w t.2.2.2 := by simp [u, fc1sbTetCoordProj, BraidClosure.mkR3]
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      have hEq : ∑ i ∈ zhTetFinset t, w i = ∑ i : Fin K₁.n, w i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
      rw [hw.2.1] at hEq
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
        h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.sum_insert,
        Finset.sum_singleton] at hEq
      linarith
    have hu_std : u ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hu0]; exact hw.1 t.2.1
      · rw [hu1]; exact hw.1 t.2.2.1
      · rw [hu2]; exact hw.1 t.2.2.2
      · rw [hu0, hu1, hu2]; linarith [hw.1 t.1]
    refine ⟨hu_std, ?_⟩
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · obtain ⟨r, rfl⟩ := (hMemTetIffSlot t j).mp hj
      rw [hEmbedSlot t ht u r]
      fin_cases r <;> simp only [fc1sbTetSlot, fc1sbStdBary, Fin.isValue]
      · rw [hu0, hu1, hu2]; linarith
      · exact hu0
      · exact hu1
      · exact hu2
    · rw [hEmbedOut t u j hj, hw.2.2 j hj]

  have hEmbedAffSum : ∀ t {m : ℕ} (cs : Fin m → ℝ) (ps : Fin m → R3),
      ∑ k : Fin m, cs k = 1 →
      ∑ k : Fin m, cs k • zhStdTetEmbed K₁.n t (ps k) =
        zhStdTetEmbed K₁.n t (∑ k : Fin m, cs k • ps k) := by
    intro t m cs ps hsum
    ext j
    rw [Finset.sum_apply]
    simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    simp
    have h1 : (1 : ℝ) - (∑ k : Fin m, cs k * ps k 0) - (∑ k : Fin m, cs k * ps k 1) -
        (∑ k : Fin m, cs k * ps k 2) =
        ∑ k : Fin m, cs k * (1 - ps k 0 - ps k 1 - ps k 2) := by
      conv_lhs => rw [← hsum]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring

  have hLiftComb : ∀ (s' : Finset (Fin (fc1sbVertCard K₁ M_grid ℒ))) {m : ℕ}
      (qs : Fin m → Fin (fc1sbVertCard K₁ M_grid ℒ)) (cs : Fin m → ℝ),
      (∀ k : Fin m, cs k = 0 ∨ qs k ∈ s') →
      (∀ k : Fin m, 0 ≤ cs k) →
      ∑ k : Fin m, cs k = 1 →
      ∃ z' ∈ zhSimplexCarrier K'.n s',
        ι_ref z' = ∑ k : Fin m, cs k • fc1sbVertPt K₁ M_grid ℒ (qs k) := by
    intro s' m qs cs hqs hcs_nn hcs_sum
    let n' := fc1sbVertCard K₁ M_grid ℒ
    let e : Fin n' → (Fin n' → ℝ) := fun q => (Pi.single q (1 : ℝ) : Fin n' → ℝ)
    let z' : Fin n' → ℝ := ∑ k : Fin m, cs k • e (qs k)
    change ∃ z₀ ∈ zhSimplexCarrier n' s',
      fc1sbIotaRef K₁ M_grid ℒ z₀ = ∑ k : Fin m, cs k • fc1sbVertPt K₁ M_grid ℒ (qs k)
    refine ⟨z', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp [z', e]
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hcs_nn k) (hSingleNonneg (qs k) i)
    · dsimp [z', e]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hInner : ∀ k : Fin m,
          (∑ i : Fin n', cs k * (Pi.single (qs k) (1 : ℝ) : Fin n' → ℝ) i) = cs k := by
        intro k
        rw [← Finset.mul_sum, Fintype.sum_pi_single' (qs k) (1 : ℝ), mul_one]
      rw [Finset.sum_congr rfl fun k _ => hInner k]
      exact hcs_sum
    · intro i hi
      dsimp [z', e]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases hqs k with hk0 | hkin
      · rw [hk0, zero_mul]
      · have hne : i ≠ qs k := fun h => hi (h ▸ hkin)
        rw [Pi.single_eq_of_ne hne, mul_zero]
    · dsimp [z', e]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      exact congrArg (cs k • ·) (hIotaSingle (qs k))

  have hStdBaryNonnegIff : ∀ u : R3, u ∈ stdTetSet3 ↔ ∀ r : Fin 4, 0 ≤ fc1sbStdBary u r := by
    intro u
    constructor
    · rintro ⟨h0, h1, h2, h123⟩ r
      fin_cases r <;> simp [fc1sbStdBary] <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [fc1sbStdBary] at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩

  have hStdBarySum4 : ∀ u : R3, ∑ r : Fin 4, fc1sbStdBary u r = 1 := by
    intro u
    rw [Fin.sum_univ_four]
    simp [fc1sbStdBary]
    ring

  have hStdBaryCorner : ∀ r s : Fin 4,
      fc1sbStdBary (fc1sbStdCorner r) s = if s = r then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [fc1sbStdBary, fc1sbStdCorner, BraidClosure.mkR3]

  have hStdBaryAff2 : ∀ (a b : ℝ) (x y : R3) (s : Fin 4), a + b = 1 →
      fc1sbStdBary (a • x + b • y) s = a * fc1sbStdBary x s + b * fc1sbStdBary y s := by
    intro a b x y s hab
    have hb : b = 1 - a := by linarith
    subst hb
    fin_cases s <;> simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hStdBaryAff3 : ∀ (a b c : ℝ) (x y z : R3) (s : Fin 4), a + b + c = 1 →
      fc1sbStdBary (a • x + b • y + c • z) s =
        a * fc1sbStdBary x s + b * fc1sbStdBary y s + c * fc1sbStdBary z s := by
    intro a b c x y z s habc
    have hc : c = 1 - a - b := by linarith
    subst hc
    fin_cases s <;> simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hEqOfStdBary : ∀ x y : R3,
      (∀ s : Fin 4, fc1sbStdBary x s = fc1sbStdBary y s) → x = y := by
    intro x y h
    have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [fc1sbStdBary, Fin.isValue] at h1 h2 h3
    ext i; fin_cases i <;> assumption

  have hEmbedCorner : ∀ t ∈ K₁.tets, ∀ r : Fin 4,
      zhStdTetEmbed K₁.n t (fc1sbStdCorner r) = Pi.single (fc1sbTetSlot t r) 1 := by
    intro t ht r
    ext j
    by_cases hj : j ∈ zhTetFinset t
    · obtain ⟨s, rfl⟩ := (hMemTetIffSlot t j).mp hj
      rw [hEmbedSlot t ht _ s, hStdBaryCorner r s]
      by_cases hsr : s = r
      · subst hsr; simp
      · have hne : fc1sbTetSlot t s ≠ fc1sbTetSlot t r := by
          obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hSlotDist t ht
          fin_cases s <;> fin_cases r <;>
            simp [fc1sbTetSlot, h12, h13, h14, h23, h24, h34,
              Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34] at hsr ⊢
        simp [hsr, Pi.single_eq_of_ne hne]
    · have hne : j ≠ fc1sbTetSlot t r := fun h => hj (h ▸ (hMemTetIffSlot t _).mpr ⟨r, rfl⟩)
      rw [hEmbedOut t _ j hj, Pi.single_eq_of_ne hne]

  have hEmitSurj : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        ∃ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
          w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') := by
    intro t ht w hw
    obtain ⟨hu_std, hu_emb⟩ := hEmbedInv t ht w hw
    let u := fc1sbTetCoordProj t w
    have hu_bary_nn : ∀ s : Fin 4, 0 ≤ fc1sbStdBary u s := (hStdBaryNonnegIff u).mp hu_std
    let planes_t := zhRefTetPlanes M_grid ℒ t
    obtain ⟨_, _, _, _, _, _, _, _, _, hC10, hC11, _, _, _, hC15, _, hC17, _, _, hC20, hC21⟩ :=
      hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
    unfold fc1sbEmitTet
    dsimp only
    split
    · 
      rename_i hB
      let ch_t := zhRefTetChambers M_grid ℒ t
      let K_t := zhRefTetComb M_grid ℒ t
      let emb_t := fc1sbEmbIntTet K₁ M_grid ℒ t ht hB
      obtain ⟨hch_ne, hch_sub, hch_cov, _⟩ := hG12 t ht hB
      have hComb := hC21 ch_t hch_ne (fun τ hτ => ⟨(hch_sub τ hτ).1, (hch_sub τ hτ).2.1⟩)
      have hu_img : u ∈ K_t.geomMap '' K_t.carrier := by
        change u ∈ (arrBuildCombMan3 planes_t 2 ch_t).geomMap ''
          (arrBuildCombMan3 planes_t 2 ch_t).carrier
        rw [hComb.2.2.2.2.2.2.2.2.2.1, hch_cov]
        exact hu_std
      rcases hu_img with ⟨z_loc, ⟨s_loc, hs_loc, hz_loc⟩, hu_geom⟩
      let t' := zhRefMapTet4 emb_t s_loc
      refine ⟨t', List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩, ?_⟩
      obtain ⟨z', hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') emb_t z_loc
        (fun k => by
          by_cases hk : k ∈ tetFinset s_loc
          · right
            simp only [t', zhRefMapTet4, zhTetFinset, tetFinset, Finset.mem_insert,
              Finset.mem_singleton] at hk ⊢
            rcases hk with rfl | rfl | rfl | rfl <;> simp
          · left; exact hz_loc.2.2 k hk)
        hz_loc.1 hz_loc.2.1
      refine ⟨z', hz'_mem, ?_⟩
      rw [hz'_iota]
      have hTerm : ∀ k : Fin K_t.n,
          fc1sbVertPt K₁ M_grid ℒ (emb_t k) = zhStdTetEmbed K₁.n t (K_t.pos k) := by
        intro k
        have hw_cand : zhStdTetEmbed K₁.n t (K_t.pos k) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
        exact hG9 _ hw_cand _
      simp_rw [hTerm]
      rw [hEmbedAffSum t z_loc K_t.pos hz_loc.2.1]
      change zhStdTetEmbed K₁.n t (K_t.geomMap z_loc) = w
      rw [hu_geom, hu_emb]
    · 
      rename_i r₀ hB
      obtain ⟨hCh2_ne, hF2_cov, _, _⟩ := hG13 t ht r₀ hB
      have hr₀_bdry : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀_bdry
      have hb₀_pt : fc1sbVertPt K₁ M_grid ℒ b₀ = Pi.single (fc1sbTetSlot t r₀) 1 :=
        hVertEmbBdry _ hr₀_bdry
      let lam₀ : ℝ := fc1sbStdBary u r₀
      have hlam₀_nn : 0 ≤ lam₀ := hu_bary_nn r₀
      have hlam₀_le1 : lam₀ ≤ 1 := by
        have hle := Finset.single_le_sum (fun s _ => hu_bary_nn s) (Finset.mem_univ r₀)
        linarith [hStdBarySum4 u]
      rcases eq_or_lt_of_le hlam₀_le1 with hlam_eq1 | hlam_lt1
      · 
        have hu_eq_cor : u = fc1sbStdCorner r₀ := by
          refine hEqOfStdBary u (fc1sbStdCorner r₀) fun s => ?_
          rw [hStdBaryCorner r₀ s]
          by_cases hsr : s = r₀
          · subst hsr; simpa [lam₀] using hlam_eq1
          · simp only [hsr, ↓reduceIte]
            have hsum_all := hStdBarySum4 u
            have hpair : lam₀ + fc1sbStdBary u s ≤ ∑ r : Fin 4, fc1sbStdBary u r := by
              rw [← Finset.sum_pair (Ne.symm hsr)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun r _ _ => hu_bary_nn r)
            linarith [hu_bary_nn s]
        obtain ⟨τ₂, hτ₂⟩ := hCh2_ne
        have hτ₂_real : τ₂ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₂).1
        have hτ₂_rk : arrRank planes_t τ₂ = 2 := ((Finset.mem_filter.mp hτ₂).2).1
        obtain ⟨τ₁, hτ₁_real, hlt₁₂, hrk₁_eq⟩ := hC15 τ₂ hτ₂_real (by omega)
        have hτ₁_rk : arrRank planes_t τ₁ = 1 := by omega
        obtain ⟨τ₀, hτ₀_real, hlt₀₁, hrk₀_eq⟩ := hC15 τ₁ hτ₁_real (by omega)
        have hτ₀_rk : arrRank planes_t τ₀ = 0 := by omega
        let fl := (τ₀, τ₁, τ₂)
        have hfl : fl ∈ fc1sbFlags3 K₁ M_grid ℒ t := by
          rw [fc1sbFlags3, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂, hτ₀_rk, hτ₁_rk, hlt₀₁.1, hlt₁₂.1⟩
        have hfl_mem : (⟨fl, hfl⟩ : {x // x ∈ fc1sbFlags3 K₁ M_grid ℒ t}) ∈
            (fc1sbFlags3 K₁ M_grid ℒ t).attach.toList :=
          Finset.mem_toList.mpr (Finset.mem_attach _ _)
        have hw_cand : ∀ τ ∈ [fl.1, fl.2.1, fl.2.2],
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.1 (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.2.1 (by simp), rfl⟩))
        let v₂ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.2.2 (by simp), rfl⟩))
        let t' := fc1sbOrientInStd (fc1sbStdCorner r₀) (arrBary planes_t 2 fl.1)
          (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2) (b₀, v₀, v₁, v₂)
        have hSet_ori := hOrientSet (fc1sbStdCorner r₀) (arrBary planes_t 2 fl.1)
          (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2) (b₀, v₀, v₁, v₂)
        let qs : Fin 1 → Fin (fc1sbVertCard K₁ M_grid ℒ) := ![b₀]
        let cs : Fin 1 → ℝ := ![1]
        obtain ⟨z', hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') qs cs
          (fun k => Or.inr (by rw [hSet_ori]; fin_cases k; simp [qs, zhTetFinset]))
          (fun k => by fin_cases k; dsimp [cs]; norm_num)
          (by simp [cs])
        refine ⟨t', List.mem_map.mpr ⟨⟨fl, hfl⟩, hfl_mem, rfl⟩, z', hz'_mem, ?_⟩
        rw [hz'_iota, Fin.sum_univ_one]
        dsimp [qs, cs]
        rw [one_smul, hb₀_pt, ← hEmbedCorner t ht r₀, ← hu_eq_cor, hu_emb]
      · 
        have h1ml_pos : 0 < 1 - lam₀ := by linarith
        have h1ml_ne : 1 - lam₀ ≠ 0 := ne_of_gt h1ml_pos
        let q : R3 := (1 - lam₀)⁻¹ • u + (-(lam₀ * (1 - lam₀)⁻¹)) • fc1sbStdCorner r₀
        have hcoeff_sum : (1 - lam₀)⁻¹ + (-(lam₀ * (1 - lam₀)⁻¹)) = 1 := by
          calc (1 - lam₀)⁻¹ + (-(lam₀ * (1 - lam₀)⁻¹))
              = (1 - lam₀) * (1 - lam₀)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ h1ml_ne
        have hq_bary : ∀ s : Fin 4,
            fc1sbStdBary q s =
              (1 - lam₀)⁻¹ * fc1sbStdBary u s + (-(lam₀ * (1 - lam₀)⁻¹)) * fc1sbStdBary (fc1sbStdCorner r₀) s :=
          fun s => hStdBaryAff2 _ _ u (fc1sbStdCorner r₀) s hcoeff_sum
        have hq_F2 : q ∈ {x ∈ stdTetSet3 | fc1sbStdBary x r₀ = 0} := by
          refine ⟨(hStdBaryNonnegIff q).mpr fun s => ?_, ?_⟩
          · rw [hq_bary s, hStdBaryCorner r₀ s]
            by_cases hsr : s = r₀
            · subst hsr; dsimp [lam₀]; ring_nf; norm_num
            · simp only [hsr, ↓reduceIte, mul_zero, add_zero]
              exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1ml_pos)) (hu_bary_nn s)
          · rw [hq_bary r₀, hStdBaryCorner r₀ r₀]
            simp [lam₀]; ring
        have hu_decomp : lam₀ • fc1sbStdCorner r₀ + (1 - lam₀) • q = u := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ h1ml_ne, one_smul]
          have hmul : (1 - lam₀) * -(lam₀ * (1 - lam₀)⁻¹) = -lam₀ := by
            calc (1 - lam₀) * -(lam₀ * (1 - lam₀)⁻¹)
                = -lam₀ * ((1 - lam₀) * (1 - lam₀)⁻¹) := by ring
              _ = -lam₀ := by rw [mul_inv_cancel₀ h1ml_ne, mul_one]
          rw [hmul, neg_smul, add_neg_cancel_comm_assoc]
        rw [← hF2_cov] at hq_F2
        rcases Set.mem_iUnion₂.mp hq_F2 with ⟨τ₂, hτ₂_ch2, hq_cl⟩
        have hτ₂_real : τ₂ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₂_ch2).1
        obtain ⟨hτ₂_rk, hτ₂_inInt⟩ := (Finset.mem_filter.mp hτ₂_ch2).2
        have hbary₂_open : arrBary planes_t 2 τ₂ ∈ openCube3 2 := by
          have hstd : arrBary planes_t 2 τ₂ ∈ stdTetSet3 := hτ₂_inInt.1
          rcases hstd with ⟨hb0, hb1, hb2, hb123⟩
          intro i
          rw [abs_lt]
          fin_cases i <;> (simp; constructor <;> linarith)
        have hCardCh3 := hC20 τ₂ hτ₂_real hτ₂_rk hbary₂_open
        obtain ⟨τ₃, hτ₃_filt⟩ := Finset.card_pos.mp (by omega : 0 < (@Finset.filter _
          (fun τ₃ => arrRank planes_t τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
          (Classical.decPred _) (arrRealizable planes_t 2)).card)
        obtain ⟨hτ₃_real, hτ₃_rk, hle₂₃⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₃_filt
        let K_c := arrBuildCombMan3 planes_t 2 {τ₃}
        have hComb1 := hC21 {τ₃} (Finset.singleton_nonempty τ₃)
          (fun τ hτ => by rw [Finset.mem_singleton] at hτ; subst hτ; exact ⟨hτ₃_real, hτ₃_rk⟩)
        have hτ₂_act : τ₂ ∈ arrActiveVerts planes_t 2 {τ₃} :=
          (hComb1.1 τ₂).mpr ⟨hτ₂_real, τ₃, Finset.mem_singleton_self τ₃, hle₂₃⟩
        have hFaceEq := hComb1.2.2.2.2.2.2.2.2.2.2.2.2.2 τ₂ hτ₂_act hτ₂_rk
        rw [hFaceEq] at hq_cl
        rcases hq_cl with ⟨f, hf_card, ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hτ₀_rk, hτ₁_rk,
          hle₀₁, hle₁₂, hf_img⟩, z_f, hz_f, hq_geom⟩
        have hτ₀_real : τ₀ ∈ arrRealizable planes_t 2 := ((hComb1.1 τ₀).mp hτ₀_act).1
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := ((hComb1.1 τ₁).mp hτ₁_act).1
        have hfl : (τ₀, τ₁, τ₂) ∈ fc1sbFlags3 K₁ M_grid ℒ t := by
          rw [fc1sbFlags3, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_ch2, hτ₀_rk, hτ₁_rk, hle₀₁, hle₁₂⟩
        have h0_in : τ₀ ∈ f.image (arrVertOf planes_t 2 {τ₃}) := by rw [hf_img]; simp
        have h1_in : τ₁ ∈ f.image (arrVertOf planes_t 2 {τ₃}) := by rw [hf_img]; simp
        have h2_in : τ₂ ∈ f.image (arrVertOf planes_t 2 {τ₃}) := by rw [hf_img]; simp
        rcases Finset.mem_image.mp h0_in with ⟨i₀, hi₀_f, hi₀_eq⟩
        rcases Finset.mem_image.mp h1_in with ⟨i₁, hi₁_f, hi₁_eq⟩
        rcases Finset.mem_image.mp h2_in with ⟨i₂, hi₂_f, hi₂_eq⟩
        have hi01 : i₀ ≠ i₁ := by
          intro h; have hr := congrArg (arrRank planes_t ∘ arrVertOf planes_t 2 {τ₃}) h
          dsimp at hr; rw [hi₀_eq, hi₁_eq, hτ₀_rk, hτ₁_rk] at hr; omega
        have hi02 : i₀ ≠ i₂ := by
          intro h; have hr := congrArg (arrRank planes_t ∘ arrVertOf planes_t 2 {τ₃}) h
          dsimp at hr; rw [hi₀_eq, hi₂_eq, hτ₀_rk, hτ₂_rk] at hr; omega
        have hi12 : i₁ ≠ i₂ := by
          intro h; have hr := congrArg (arrRank planes_t ∘ arrVertOf planes_t 2 {τ₃}) h
          dsimp at hr; rw [hi₁_eq, hi₂_eq, hτ₁_rk, hτ₂_rk] at hr; omega
        have hf_eq : f = {i₀, i₁, i₂} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [hf_card]
            simp [hi01, hi02, hi12]
        have hzf_sum : z_f i₀ + z_f i₁ + z_f i₂ = 1 := by
          have hEq : ∑ i ∈ f, z_f i = ∑ i : Fin K_c.n, z_f i :=
            Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hz_f.2.2 i hi)
          rw [hz_f.2.1, hf_eq] at hEq
          simp only [Finset.mem_insert, Finset.mem_singleton, hi01, hi02, hi12, or_self,
            not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hEq
          linarith
        have hq_comb : q = z_f i₀ • arrBary planes_t 2 τ₀ +
            z_f i₁ • arrBary planes_t 2 τ₁ + z_f i₂ • arrBary planes_t 2 τ₂ := by
          rw [← hq_geom]
          change (∑ i : Fin K_c.n, z_f i • K_c.pos i) = _
          rw [← Finset.sum_subset (Finset.subset_univ f)
            (fun i _ hi => by rw [hz_f.2.2 i hi, zero_smul]), hf_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton, hi01, hi02, hi12, or_self,
            not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
          have hp0 : K_c.pos i₀ = arrBary planes_t 2 τ₀ := by
            rw [(hComb1.2.2.2.1 i₀).2, hi₀_eq]
          have hp1 : K_c.pos i₁ = arrBary planes_t 2 τ₁ := by
            rw [(hComb1.2.2.2.1 i₁).2, hi₁_eq]
          have hp2 : K_c.pos i₂ = arrBary planes_t 2 τ₂ := by
            rw [(hComb1.2.2.2.1 i₂).2, hi₂_eq]
          rw [hp0, hp1, hp2, add_assoc]
        have hw_cand : ∀ τ ∈ [τ₀, τ₁, τ₂],
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨(τ₀, τ₁, τ₂), Finset.mem_toList.mpr hfl,
            List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ₀)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand τ₀ (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ₁)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand τ₁ (by simp), rfl⟩))
        let v₂ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ₂)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand τ₂ (by simp), rfl⟩))
        let t' := fc1sbOrientInStd (fc1sbStdCorner r₀) (arrBary planes_t 2 τ₀)
          (arrBary planes_t 2 τ₁) (arrBary planes_t 2 τ₂) (b₀, v₀, v₁, v₂)
        have hSet_ori := hOrientSet (fc1sbStdCorner r₀) (arrBary planes_t 2 τ₀)
          (arrBary planes_t 2 τ₁) (arrBary planes_t 2 τ₂) (b₀, v₀, v₁, v₂)
        let qs : Fin 4 → Fin (fc1sbVertCard K₁ M_grid ℒ) := ![b₀, v₀, v₁, v₂]
        let cs : Fin 4 → ℝ := ![lam₀, (1 - lam₀) * z_f i₀, (1 - lam₀) * z_f i₁, (1 - lam₀) * z_f i₂]
        have hcs_sum : ∑ k : Fin 4, cs k = 1 := by
          rw [Fin.sum_univ_four]
          dsimp [cs]
          calc lam₀ + (1 - lam₀) * z_f i₀ + (1 - lam₀) * z_f i₁ + (1 - lam₀) * z_f i₂
              = lam₀ + (1 - lam₀) * (z_f i₀ + z_f i₁ + z_f i₂) := by ring
            _ = 1 := by rw [hzf_sum]; ring
        obtain ⟨z', hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') qs cs
          (fun k => Or.inr (by rw [hSet_ori]; fin_cases k <;> simp [qs, zhTetFinset]))
          (fun k => by
            fin_cases k <;> dsimp [cs]
            · exact hlam₀_nn
            · exact mul_nonneg (le_of_lt h1ml_pos) (hz_f.1 i₀)
            · exact mul_nonneg (le_of_lt h1ml_pos) (hz_f.1 i₁)
            · exact mul_nonneg (le_of_lt h1ml_pos) (hz_f.1 i₂))
          hcs_sum
        refine ⟨t', List.mem_map.mpr ⟨⟨(τ₀, τ₁, τ₂), hfl⟩,
          Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, z', hz'_mem, ?_⟩
        rw [hz'_iota]
        let ps : Fin 4 → R3 := ![fc1sbStdCorner r₀, arrBary planes_t 2 τ₀,
          arrBary planes_t 2 τ₁, arrBary planes_t 2 τ₂]
        have hVertPs : ∀ k : Fin 4,
            fc1sbVertPt K₁ M_grid ℒ (qs k) = zhStdTetEmbed K₁.n t (ps k) := by
          intro k
          fin_cases k <;> dsimp [qs, ps]
          · rw [hb₀_pt, hEmbedCorner t ht r₀]
          · exact hG9 _ (hw_cand τ₀ (by simp)) _
          · exact hG9 _ (hw_cand τ₁ (by simp)) _
          · exact hG9 _ (hw_cand τ₂ (by simp)) _
        simp_rw [hVertPs]
        rw [hEmbedAffSum t cs ps hcs_sum]
        have hSumPs : ∑ k : Fin 4, cs k • ps k = u := by
          rw [Fin.sum_univ_four]
          dsimp [cs, ps]
          rw [← hu_decomp, hq_comb]
          simp only [smul_add, smul_smul]
          abel
        rw [hSumPs, hu_emb]
    · 
      rename_i r₀ r₁ hB
      have hr₀₁_ne : r₀ ≠ r₁ := by
        have hnd : (fc1sbBSlots K₁ t).Nodup := (List.nodup_finRange 4).filter _
        rw [hB] at hnd
        exact (List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr
      obtain ⟨hCh1_ne, hE1_cov, _, _⟩ := hG14 t ht r₀ r₁ hB
      have hr₀_bdry : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁_bdry : fc1sbTetSlot t r₁ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₁ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀_bdry
      let b₁ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₁) hr₁_bdry
      have hb₀_pt : fc1sbVertPt K₁ M_grid ℒ b₀ = Pi.single (fc1sbTetSlot t r₀) 1 :=
        hVertEmbBdry _ hr₀_bdry
      have hb₁_pt : fc1sbVertPt K₁ M_grid ℒ b₁ = Pi.single (fc1sbTetSlot t r₁) 1 :=
        hVertEmbBdry _ hr₁_bdry
      let lam₀ : ℝ := fc1sbStdBary u r₀
      let lam₁ : ℝ := fc1sbStdBary u r₁
      let lamB : ℝ := lam₀ + lam₁
      have hlam₀_nn : 0 ≤ lam₀ := hu_bary_nn r₀
      have hlam₁_nn : 0 ≤ lam₁ := hu_bary_nn r₁
      have hlamB_le1 : lamB ≤ 1 := by
        have hpair : lam₀ + lam₁ ≤ ∑ r : Fin 4, fc1sbStdBary u r := by
          rw [← Finset.sum_pair hr₀₁_ne]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun r _ _ => hu_bary_nn r)
        linarith [hStdBarySum4 u]
      rcases eq_or_lt_of_le hlamB_le1 with hlamB_eq1 | hlamB_lt1
      · 
        have hu_eq_seg : u = lam₀ • fc1sbStdCorner r₀ + lam₁ • fc1sbStdCorner r₁ := by
          refine hEqOfStdBary u _ fun s => ?_
          rw [hStdBaryAff2 lam₀ lam₁ _ _ s hlamB_eq1, hStdBaryCorner r₀ s, hStdBaryCorner r₁ s]
          by_cases hs0 : s = r₀
          · subst hs0
            have hs1 : s ≠ r₁ := hr₀₁_ne
            simp [hs1, lam₀]
          · by_cases hs1 : s = r₁
            · subst hs1
              simp [hs0, lam₁]
            · simp only [hs0, hs1, ↓reduceIte, mul_zero, add_zero]
              have htriple : lam₀ + lam₁ + fc1sbStdBary u s ≤ ∑ r : Fin 4, fc1sbStdBary u r := by
                have h3 : ∑ r ∈ ({s, r₀, r₁} : Finset (Fin 4)), fc1sbStdBary u r =
                    fc1sbStdBary u s + lam₀ + lam₁ := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, hs0, hs1, hr₀₁_ne, or_self,
                    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
                  dsimp [lam₀, lam₁]; ring
                linarith [Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ ({s, r₀, r₁} : Finset (Fin 4)))
                  (fun r _ _ => hu_bary_nn r)]
              linarith [hStdBarySum4 u, hu_bary_nn s]
        obtain ⟨τ₁, hτ₁⟩ := hCh1_ne
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₁).1
        obtain ⟨τ₀, hτ₀_v0⟩ := (hC10 τ₁ hτ₁_real).1
        obtain ⟨hτ₀_real, hτ₀_rk, hle₀₁⟩ := hMemVerts0 _ _ _ _ hτ₀_v0
        let fl := (τ₀, τ₁)
        have hfl : fl ∈ fc1sbFlags2 K₁ M_grid ℒ t := by
          rw [fc1sbFlags2, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hτ₀_real, hτ₁, hτ₀_rk, hle₀₁⟩
        have hfl_mem : (⟨fl, hfl⟩ : {x // x ∈ fc1sbFlags2 K₁ M_grid ℒ t}) ∈
            (fc1sbFlags2 K₁ M_grid ℒ t).attach.toList :=
          Finset.mem_toList.mpr (Finset.mem_attach _ _)
        have hw_cand : ∀ τ ∈ [fl.1, fl.2],
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.1 (by simp), rfl⟩))
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)))
          (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand fl.2 (by simp), rfl⟩))
        let t' := fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
          (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁)
        have hSet_ori := hOrientSet (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
          (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁)
        let qs : Fin 2 → Fin (fc1sbVertCard K₁ M_grid ℒ) := ![b₀, b₁]
        let cs : Fin 2 → ℝ := ![lam₀, lam₁]
        have hcs_sum : ∑ k : Fin 2, cs k = 1 := by
          rw [Fin.sum_univ_two]; exact hlamB_eq1
        obtain ⟨z', hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') qs cs
          (fun k => Or.inr (by rw [hSet_ori]; fin_cases k <;> simp [qs, zhTetFinset]))
          (fun k => by fin_cases k <;> dsimp [cs] <;> assumption)
          hcs_sum
        refine ⟨t', List.mem_map.mpr ⟨⟨fl, hfl⟩, hfl_mem, rfl⟩, z', hz'_mem, ?_⟩
        rw [hz'_iota]
        let ps : Fin 2 → R3 := ![fc1sbStdCorner r₀, fc1sbStdCorner r₁]
        have hVertPs : ∀ k : Fin 2,
            fc1sbVertPt K₁ M_grid ℒ (qs k) = zhStdTetEmbed K₁.n t (ps k) := by
          intro k
          fin_cases k <;> dsimp [qs, ps]
          · rw [hb₀_pt, hEmbedCorner t ht r₀]
          · rw [hb₁_pt, hEmbedCorner t ht r₁]
        simp_rw [hVertPs]
        rw [hEmbedAffSum t cs ps hcs_sum, Fin.sum_univ_two]
        dsimp [cs, ps]
        rw [← hu_eq_seg, hu_emb]
      · 
        have h1mB_pos : 0 < 1 - lamB := by linarith
        have h1mB_ne : 1 - lamB ≠ 0 := ne_of_gt h1mB_pos
        let q : R3 := (1 - lamB)⁻¹ • u +
          (-(lam₀ * (1 - lamB)⁻¹)) • fc1sbStdCorner r₀ +
          (-(lam₁ * (1 - lamB)⁻¹)) • fc1sbStdCorner r₁
        have hcoeff_sum :
            (1 - lamB)⁻¹ + (-(lam₀ * (1 - lamB)⁻¹)) + (-(lam₁ * (1 - lamB)⁻¹)) = 1 := by
          calc (1 - lamB)⁻¹ + (-(lam₀ * (1 - lamB)⁻¹)) + (-(lam₁ * (1 - lamB)⁻¹))
              = (1 - lamB) * (1 - lamB)⁻¹ := by dsimp [lamB]; ring
            _ = 1 := mul_inv_cancel₀ h1mB_ne
        have hq_bary : ∀ s : Fin 4,
            fc1sbStdBary q s =
              (1 - lamB)⁻¹ * fc1sbStdBary u s +
              (-(lam₀ * (1 - lamB)⁻¹)) * fc1sbStdBary (fc1sbStdCorner r₀) s +
              (-(lam₁ * (1 - lamB)⁻¹)) * fc1sbStdBary (fc1sbStdCorner r₁) s :=
          fun s => hStdBaryAff3 _ _ _ u _ _ s hcoeff_sum
        have hq_E1 : q ∈ {x ∈ stdTetSet3 | fc1sbStdBary x r₀ = 0 ∧ fc1sbStdBary x r₁ = 0} := by
          have hqr₀ : fc1sbStdBary q r₀ = 0 := by
            rw [hq_bary r₀, hStdBaryCorner r₀ r₀, hStdBaryCorner r₁ r₀]
            simp [hr₀₁_ne, lam₀]; ring
          have hqr₁ : fc1sbStdBary q r₁ = 0 := by
            rw [hq_bary r₁, hStdBaryCorner r₀ r₁, hStdBaryCorner r₁ r₁]
            simp [Ne.symm hr₀₁_ne, lam₁]; ring
          refine ⟨(hStdBaryNonnegIff q).mpr fun s => ?_, hqr₀, hqr₁⟩
          by_cases hs0 : s = r₀
          · subst hs0; linarith
          · by_cases hs1 : s = r₁
            · subst hs1; linarith
            · rw [hq_bary s, hStdBaryCorner r₀ s, hStdBaryCorner r₁ s]
              simp only [hs0, hs1, ↓reduceIte, mul_zero, add_zero]
              exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mB_pos)) (hu_bary_nn s)
        have hu_decomp : lam₀ • fc1sbStdCorner r₀ + lam₁ • fc1sbStdCorner r₁ + (1 - lamB) • q = u := by
          dsimp [q]
          simp only [smul_add, smul_smul, mul_inv_cancel₀ h1mB_ne, one_smul]
          have hm0 : (1 - lamB) * -(lam₀ * (1 - lamB)⁻¹) = -lam₀ := by
            calc (1 - lamB) * -(lam₀ * (1 - lamB)⁻¹)
                = -lam₀ * ((1 - lamB) * (1 - lamB)⁻¹) := by ring
              _ = -lam₀ := by rw [mul_inv_cancel₀ h1mB_ne, mul_one]
          have hm1 : (1 - lamB) * -(lam₁ * (1 - lamB)⁻¹) = -lam₁ := by
            calc (1 - lamB) * -(lam₁ * (1 - lamB)⁻¹)
                = -lam₁ * ((1 - lamB) * (1 - lamB)⁻¹) := by ring
              _ = -lam₁ := by rw [mul_inv_cancel₀ h1mB_ne, mul_one]
          rw [hm0, hm1, neg_smul, neg_smul]
          abel
        rw [← hE1_cov] at hq_E1
        rcases Set.mem_iUnion₂.mp hq_E1 with ⟨τ₁, hτ₁_ch1, hq_cl⟩
        have hτ₁_real : τ₁ ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hτ₁_ch1).1
        have hτ₁_rk : arrRank planes_t τ₁ = 1 := ((Finset.mem_filter.mp hτ₁_ch1).2).1
        obtain ⟨ν_a, ν_b, hν_ne, hV0_eq⟩ := Finset.card_eq_two.mp (hC17 τ₁ hτ₁_real hτ₁_rk)
        have hRepEq : ∀ ν ∈ arrVerts0 planes_t 2 τ₁,
            arrRepPt planes_t 2 ν = arrBary planes_t 2 ν := by
          intro ν hν
          obtain ⟨hν_real, hν_rk, _⟩ := hMemVerts0 _ _ _ _ hν
          have hne_rel : (arrRelInt planes_t 2 ν).Nonempty :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_real).2
          have hmem_rel : arrRepPt planes_t 2 ν ∈ arrRelInt planes_t 2 ν := by
            unfold arrRepPt
            rw [@dite_eq_left_of_eq_true _ (arrRelInt planes_t 2 ν).Nonempty
              (Classical.propDecidable _) _ _ (eq_true hne_rel)]
            exact Classical.choose_spec hne_rel
          rw [(hC11 ν hν_real hν_rk).1, Set.mem_singleton_iff] at hmem_rel
          exact hmem_rel
        have hνa_v0 : ν_a ∈ arrVerts0 planes_t 2 τ₁ := by rw [hV0_eq]; simp
        have hνb_v0 : ν_b ∈ arrVerts0 planes_t 2 τ₁ := by rw [hV0_eq]; simp
        let x_a := arrBary planes_t 2 ν_a
        let x_b := arrBary planes_t 2 ν_b
        let u₁ := arrBary planes_t 2 τ₁
        have hu₁_mid : u₁ = (2 : ℝ)⁻¹ • (x_a + x_b) := by
          change ((arrVerts0 planes_t 2 τ₁).card : ℝ)⁻¹ •
              ∑ ν ∈ arrVerts0 planes_t 2 τ₁, arrRepPt planes_t 2 ν =
            (2 : ℝ)⁻¹ • (arrBary planes_t 2 ν_a + arrBary planes_t 2 ν_b)
          rw [hV0_eq, Finset.card_pair hν_ne, Finset.sum_pair hν_ne,
              hRepEq ν_a hνa_v0, hRepEq ν_b hνb_v0]
          push_cast
          rfl
        have hq_seg : q ∈ segment ℝ x_a x_b := by
          rw [(hC10 τ₁ hτ₁_real).2.1, hV0_eq] at hq_cl
          have hSetImg : (arrRepPt planes_t 2) '' (({ν_a, ν_b} : Finset _) : Set _) = {x_a, x_b} := by
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair,
              hRepEq ν_a hνa_v0, hRepEq ν_b hνb_v0]
            rfl
          rw [hSetImg, convexHull_pair] at hq_cl
          exact hq_cl
        rcases hq_seg with ⟨α_a, α_b, hαa_nn, hαb_nn, hα_sum, hq_ab⟩
        
        have hFinish2 : ∀ (ν₀ : ArrSign planes_t.length) (c₀ c₁ : ℝ),
            ν₀ ∈ arrVerts0 planes_t 2 τ₁ →
            0 ≤ c₀ → 0 ≤ c₁ → c₀ + c₁ = 1 →
            q = c₀ • arrBary planes_t 2 ν₀ + c₁ • u₁ →
            ∃ t' ∈ (fc1sbFlags2 K₁ M_grid ℒ t).attach.toList.map
              (fun ⟨fl, hfl⟩ =>
                let u₀_f := arrBary planes_t 2 fl.1
                let u₁_f := arrBary planes_t 2 fl.2
                let w₀_f := zhStdTetEmbed K₁.n t u₀_f
                let w₁_f := zhStdTetEmbed K₁.n t u₁_f
                have hw_mem : ∀ w ∈ [w₀_f, w₁_f], w ∈ fc1sbCandPts K₁ M_grid ℒ := by
                  intro w hw_in
                  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
                  simp only [hB]
                  exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
                let v₀_f := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀_f)
                  (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₀_f, hw_mem w₀_f (by simp), rfl⟩))
                let v₁_f := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁_f)
                  (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w₁_f, hw_mem w₁_f (by simp), rfl⟩))
                fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁) u₀_f u₁_f (b₀, b₁, v₀_f, v₁_f)),
              w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') := by
          intro ν₀ c₀ c₁ hν₀ hc₀_nn hc₁_nn hc_sum hq_c
          obtain ⟨hν₀_real, hν₀_rk, hle₀₁⟩ := hMemVerts0 _ _ _ _ hν₀
          have hfl : (ν₀, τ₁) ∈ fc1sbFlags2 K₁ M_grid ℒ t := by
            rw [fc1sbFlags2, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hν₀_real, hτ₁_ch1, hν₀_rk, hle₀₁⟩
          have hw_cand : ∀ τ ∈ [ν₀, τ₁],
              zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
            intro τ hτ
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
            simp only [hB]
            exact List.mem_flatMap.mpr ⟨(ν₀, τ₁), Finset.mem_toList.mpr hfl,
              List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
          let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 ν₀)))
            (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand ν₀ (by simp), rfl⟩))
          let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t u₁))
            (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand τ₁ (by simp), rfl⟩))
          let t' := fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
            (arrBary planes_t 2 ν₀) u₁ (b₀, b₁, v₀, v₁)
          have hSet_ori := hOrientSet (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
            (arrBary planes_t 2 ν₀) u₁ (b₀, b₁, v₀, v₁)
          let qs : Fin 4 → Fin (fc1sbVertCard K₁ M_grid ℒ) := ![b₀, b₁, v₀, v₁]
          let cs : Fin 4 → ℝ := ![lam₀, lam₁, (1 - lamB) * c₀, (1 - lamB) * c₁]
          have hcs_sum : ∑ k : Fin 4, cs k = 1 := by
            rw [Fin.sum_univ_four]
            dsimp [cs, lamB]
            calc lam₀ + lam₁ + (1 - (lam₀ + lam₁)) * c₀ + (1 - (lam₀ + lam₁)) * c₁
                = lam₀ + lam₁ + (1 - (lam₀ + lam₁)) * (c₀ + c₁) := by ring
              _ = 1 := by rw [hc_sum]; ring
          obtain ⟨z', hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') qs cs
            (fun k => Or.inr (by rw [hSet_ori]; fin_cases k <;> simp [qs, zhTetFinset]))
            (fun k => by
              fin_cases k <;> dsimp [cs]
              · exact hlam₀_nn
              · exact hlam₁_nn
              · exact mul_nonneg (le_of_lt h1mB_pos) hc₀_nn
              · exact mul_nonneg (le_of_lt h1mB_pos) hc₁_nn)
            hcs_sum
          refine ⟨t', List.mem_map.mpr ⟨⟨(ν₀, τ₁), hfl⟩,
            Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, z', hz'_mem, ?_⟩
          rw [hz'_iota]
          let ps : Fin 4 → R3 := ![fc1sbStdCorner r₀, fc1sbStdCorner r₁, arrBary planes_t 2 ν₀, u₁]
          have hVertPs : ∀ k : Fin 4,
              fc1sbVertPt K₁ M_grid ℒ (qs k) = zhStdTetEmbed K₁.n t (ps k) := by
            intro k
            fin_cases k <;> dsimp [qs, ps]
            · rw [hb₀_pt, hEmbedCorner t ht r₀]
            · rw [hb₁_pt, hEmbedCorner t ht r₁]
            · exact hG9 _ (hw_cand ν₀ (by simp)) _
            · exact hG9 _ (hw_cand τ₁ (by simp)) _
          simp_rw [hVertPs]
          rw [hEmbedAffSum t cs ps hcs_sum]
          have hSumPs : ∑ k : Fin 4, cs k • ps k = u := by
            rw [Fin.sum_univ_four]
            dsimp [cs, ps]
            rw [← hu_decomp, hq_c]
            simp only [smul_add, smul_smul]
            abel
          rw [hSumPs, hu_emb]
        by_cases hhalf : α_b ≤ 1 / 2
        · refine hFinish2 ν_a (1 - 2 * α_b) (2 * α_b) hνa_v0 (by linarith) (by linarith) (by ring) ?_
          rw [← hq_ab, hu₁_mid]
          have hαa : α_a = 1 - α_b := by linarith
          subst hαa
          ext i; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x_a, x_b]; ring
        · refine hFinish2 ν_b (2 * α_b - 1) (2 - 2 * α_b) hνb_v0 (by linarith) (by linarith) (by ring) ?_
          rw [← hq_ab, hu₁_mid]
          have hαa : α_a = 1 - α_b := by linarith
          subst hαa
          ext i; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x_a, x_b]; ring
    · 
      let mOld := fc1sbMapOldVert K₁ M_grid ℒ
      let t' := zhRefMapTet4 mOld t
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hSlotDist t ht
      let qs : Fin 4 → Fin (fc1sbVertCard K₁ M_grid ℒ) := ![mOld t.1, mOld t.2.1, mOld t.2.2.1, mOld t.2.2.2]
      let cs : Fin 4 → ℝ := ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
      have hcs_sum : ∑ k : Fin 4, cs k = 1 := by
        rw [Fin.sum_univ_four]
        dsimp [cs]
        have hEq : ∑ i ∈ zhTetFinset t, w i = ∑ i : Fin K₁.n, w i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        rw [hw.2.1] at hEq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
          h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, Finset.sum_insert,
          Finset.sum_singleton] at hEq
        linarith
      obtain ⟨z', hz'_mem, hz'_iota⟩ := hLiftComb (zhTetFinset t') qs cs
        (fun k => Or.inr (by fin_cases k <;> simp [qs, t', zhRefMapTet4, zhTetFinset]))
        (fun k => by fin_cases k <;> dsimp [cs] <;> exact hw.1 _)
        hcs_sum
      refine ⟨t', List.mem_singleton_self t', z', hz'_mem, ?_⟩
      rw [hz'_iota, Fin.sum_univ_four]
      dsimp [qs, cs]
      rw [hVertMapOld, hVertMapOld, hVertMapOld, hVertMapOld]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ zhTetFinset t
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl <;>
          simp [h12, h13, h14, h23, h24, h34,
            Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]
      · have hj' : j ≠ t.1 ∧ j ≠ t.2.1 ∧ j ≠ t.2.2.1 ∧ j ≠ t.2.2.2 := by
          simpa [zhTetFinset] using hj
        rcases hj' with ⟨hn1, hn2, hn3, hn4⟩
        simp [hn1, hn2, hn3, hn4, hw.2.2 j hj]

  have hCarrEq : ι_ref '' K'.carrier = K₁.carrier := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z', ⟨t', ht', hz'⟩, rfl⟩
      obtain ⟨t, ht, hsub⟩ := hParentSub t' ht'
      exact ⟨t, ht, hsub ⟨z', hz', rfl⟩⟩
    · rintro w ⟨t, ht, hw⟩
      obtain ⟨t', ht'_emit, z', hz', rfl⟩ := hEmitSurj t ht w hw
      refine ⟨z', ⟨t', ?_, hz'⟩, rfl⟩
      exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'_emit⟩

  have hNonIsoOld : ∀ (v' : Fin K'.n) (v : Fin K₁.n),
      fc1sbVertPt K₁ M_grid ℒ v' = Pi.single v 1 →
      ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := by
    intro v' v hv'
    obtain ⟨t, ht, hvt⟩ := hHasTet_K₁ v
    have hv_carr : Pi.single v (1 : ℝ) ∈ K₁.carrier := ⟨t, ht, hSingleCarrier _ v hvt⟩
    rw [← hCarrEq] at hv_carr
    rcases hv_carr with ⟨z', ⟨t', ht', hz'⟩, hz'_img⟩
    have hsum_ne : ∑ q ∈ zhTetFinset t', z' q ≠ 0 := by
      have hEq : ∑ q ∈ zhTetFinset t', z' q = ∑ q : Fin K'.n, z' q :=
        Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz'.2.2 q hq)
      rw [hEq, hz'.2.1]
      exact one_ne_zero
    obtain ⟨q, hq_mem, hzq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hzq_pos : 0 < z' q := lt_of_le_of_ne (hz'.1 q) (Ne.symm hzq_ne)
    have hq_out : ∀ j : Fin K₁.n, j ≠ v → fc1sbVertPt K₁ M_grid ℒ q j = 0 := by
      intro j hjv
      have hj_zero : (fc1sbIotaRef K₁ M_grid ℒ z') j = 0 := by
        change (ι_ref z') j = 0
        rw [hz'_img, Pi.single_eq_of_ne hjv]
      dsimp only [K', fc1sbBuildCombMan] at z' hz' q
      change (∑ r : Fin (fc1sbVertCard K₁ M_grid ℒ), z' r • fc1sbVertPt K₁ M_grid ℒ r) j = 0 at hj_zero
      rw [Finset.sum_apply] at hj_zero
      have hAllZero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (hz'.1 r) ((hVertSimp r).1 j)).mp hj_zero q (Finset.mem_univ q)
      rcases mul_eq_zero.mp hAllZero with hzq0 | hpt0
      · exfalso; linarith
      · exact hpt0
    have hq_pt : fc1sbVertPt K₁ M_grid ℒ q = Pi.single v 1 := by
      have hqv : fc1sbVertPt K₁ M_grid ℒ q v = 1 := by
        have hsum1 := (hVertSimp q).2
        rw [Finset.sum_eq_single v (fun j _ hjv => hq_out j hjv)
          (fun hv_not => absurd (Finset.mem_univ v) hv_not)] at hsum1
        exact hsum1
      ext j
      by_cases hjv : j = v
      · subst hjv; simp [hqv]
      · simp [Pi.single_eq_of_ne hjv, hq_out j hjv]
    have hv'q : v' = q := hG11 (hv'.trans hq_pt.symm)
    subst hv'q
    exact ⟨t', ht', hq_mem⟩

  have hHasTet_K' : ∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t' := by
    intro v'
    refine Fin.addCases (fun i => ?_) (fun idx => ?_) v'
    · refine hNonIsoOld (Fin.castAdd _ i) (((fc1sbBdryVerts K₁).equivFin.symm i).1) ?_
      unfold fc1sbVertPt
      rw [Fin.addCases_left]
    · obtain ⟨hw_cand, hw_sgn⟩ := hOmegaCand idx
      let w := fc1sbOmegaPt K₁ M_grid ℒ idx
      let v_idx : Fin (fc1sbVertCard K₁ M_grid ℒ) := Fin.natAdd (fc1sbBdryVerts K₁).card idx
      have hEmbEq : ∀ (ω : ArrSign ℒ.length) (hω : ω ∈ fc1sbActiveOmega K₁ M_grid ℒ),
          ω = zhRefGlobSign ℒ w →
          fc1sbEmbOmega K₁ M_grid ℒ ω hω = v_idx := by
        intro ω hω h_eq
        dsimp [fc1sbEmbOmega, v_idx]
        have hsub : (⟨ω, hω⟩ : ↥(fc1sbActiveOmega K₁ M_grid ℒ)) =
            (fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx :=
          Subtype.ext (h_eq.trans hw_sgn)
        rw [hsub, Equiv.apply_symm_apply]
      unfold fc1sbCandPts at hw_cand
      rcases List.mem_append.mp hw_cand with hwL | hwR
      · rcases List.mem_map.mp hwL with ⟨v, _, hw_eq⟩
        refine hNonIsoOld (Fin.natAdd _ idx) v ?_
        unfold fc1sbVertPt
        rw [Fin.addCases_right]
        exact hw_eq.symm
      · rcases List.mem_flatMap.mp hwR with ⟨t, ht, hw_t⟩
        dsimp only at hw_t
        have hExEmit : ∃ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
            v_idx ∈ zhTetFinset t' := by
          let planes_t := zhRefTetPlanes M_grid ℒ t
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hC21⟩ :=
            hArr planes_t 2 (2 * M_grid) (hG5 t ht (hCard4_K₁ t ht))
          unfold fc1sbEmitTet
          dsimp only
          split
          · rename_i hB
            rw [hB] at hw_t
            rcases List.mem_map.mp hw_t with ⟨u, _, hw_eq⟩
            obtain ⟨hch_ne, hch_sub, _, _⟩ := hG12 t ht hB
            have hComb := hC21 (zhRefTetChambers M_grid ℒ t) hch_ne
              (fun τ hτ => ⟨(hch_sub τ hτ).1, (hch_sub τ hτ).2.1⟩)
            obtain ⟨s_loc, hs_loc, hu_mem⟩ := hComb.2.2.2.2.2.2.1 u
            refine ⟨zhRefMapTet4 (fc1sbEmbIntTet K₁ M_grid ℒ t ht hB) s_loc,
              List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩, ?_⟩
            have hu_emb : fc1sbEmbIntTet K₁ M_grid ℒ t ht hB u = v_idx :=
              hEmbEq _ _ (congrArg (zhRefGlobSign ℒ) hw_eq)
            rw [← hu_emb, hMemZhTet]
            dsimp only [zhRefMapTet4]
            have hu_or : u = s_loc.1 ∨ u = s_loc.2.1 ∨ u = s_loc.2.2.1 ∨ u = s_loc.2.2.2 :=
              (hMemTet s_loc u).mp hu_mem
            rcases hu_or with h | h | h | h <;> simp [h]
          · rename_i r₀ hB
            rw [hB] at hw_t
            rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
            have hfl : fl ∈ fc1sbFlags3 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
            have hr₀_bdry : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
              have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
              exact of_decide_eq_true (List.mem_filter.mp hm).2
            let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀_bdry
            have hw_cand3 : ∀ τ ∈ [fl.1, fl.2.1, fl.2.2],
                zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
              intro τ hτ
              refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
              simp only [hB]
              exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl,
                List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
            let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)))
              (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand3 fl.1 (by simp), rfl⟩))
            let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.1)))
              (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand3 fl.2.1 (by simp), rfl⟩))
            let v₂ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2.2)))
              (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand3 fl.2.2 (by simp), rfl⟩))
            let t' := fc1sbOrientInStd (fc1sbStdCorner r₀) (arrBary planes_t 2 fl.1)
              (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2) (b₀, v₀, v₁, v₂)
            have hSet_ori := hOrientSet (fc1sbStdCorner r₀) (arrBary planes_t 2 fl.1)
              (arrBary planes_t 2 fl.2.1) (arrBary planes_t 2 fl.2.2) (b₀, v₀, v₁, v₂)
            refine ⟨t', List.mem_map.mpr ⟨⟨fl, hfl⟩,
              Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
            rw [hSet_ori, hMemZhTet]
            rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, hw_eq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
            rcases hτ_in with rfl | rfl | rfl
            · have hv : v₀ = v_idx := hEmbEq _ _ (congrArg (zhRefGlobSign ℒ) hw_eq)
              rw [← hv]; simp
            · have hv : v₁ = v_idx := hEmbEq _ _ (congrArg (zhRefGlobSign ℒ) hw_eq)
              rw [← hv]; simp
            · have hv : v₂ = v_idx := hEmbEq _ _ (congrArg (zhRefGlobSign ℒ) hw_eq)
              rw [← hv]; simp
          · rename_i r₀ r₁ hB
            rw [hB] at hw_t
            rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
            have hfl : fl ∈ fc1sbFlags2 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
            have hr₀_bdry : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
              have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
              exact of_decide_eq_true (List.mem_filter.mp hm).2
            have hr₁_bdry : fc1sbTetSlot t r₁ ∈ fc1sbBdryVerts K₁ := by
              have hm : r₁ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
              exact of_decide_eq_true (List.mem_filter.mp hm).2
            let b₀ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀_bdry
            let b₁ := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₁) hr₁_bdry
            have hw_cand2 : ∀ τ ∈ [fl.1, fl.2],
                zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
              intro τ hτ
              refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
              simp only [hB]
              exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl,
                List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
            let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.1)))
              (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand2 fl.1 (by simp), rfl⟩))
            let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 fl.2)))
              (show zhRefGlobSign ℒ _ ∈ fc1sbActiveOmega K₁ M_grid ℒ from
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hw_cand2 fl.2 (by simp), rfl⟩))
            let t' := fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
              (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁)
            have hSet_ori := hOrientSet (fc1sbStdCorner r₀) (fc1sbStdCorner r₁)
              (arrBary planes_t 2 fl.1) (arrBary planes_t 2 fl.2) (b₀, b₁, v₀, v₁)
            refine ⟨t', List.mem_map.mpr ⟨⟨fl, hfl⟩,
              Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
            rw [hSet_ori, hMemZhTet]
            rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, hw_eq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
            rcases hτ_in with rfl | rfl
            · have hv : v₀ = v_idx := hEmbEq _ _ (congrArg (zhRefGlobSign ℒ) hw_eq)
              rw [← hv]; simp
            · have hv : v₁ = v_idx := hEmbEq _ _ (congrArg (zhRefGlobSign ℒ) hw_eq)
              rw [← hv]; simp
          · rename_i hn0 hn1 hn2
            rcases hB : fc1sbBSlots K₁ t with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
            · exact False.elim (hn0 hB)
            · exact False.elim (hn1 a hB)
            · exact False.elim (hn2 a b hB)
            · rw [hB] at hw_t
              exact False.elim (List.not_mem_nil hw_t)
        obtain ⟨t', ht'_emit, hv'_mem⟩ := hExEmit
        exact ⟨t', List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'_emit⟩, hv'_mem⟩

  exact ⟨hTetsNe, hNodup_K', hCard4_K', hHasTet_K', hCarrEq, hParentSub,
    hVertSimp, hBdryReadout, fun t ht => ⟨hEmitSurj t ht, hEmitGeom t ht⟩⟩


theorem fc1sb_rel_join_weight_peeling_inj : ∀ (K₁ : ZHCombMan3) (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      Set.InjOn (fc1sbIotaRef K₁ M_grid ℒ) K'.carrier :=
by
  classical
  intro K₁ δ_mesh M_grid ℒ hArr hCard4 hGlue K'
  obtain ⟨_hδ, _hM, _hMesh, _hCoord, hGridPlanes, hLocGlobLe, hBaryClosed,
    _hCrossTet, _hVertCand, _hMapOld, _hInjVertPt, hGlueInt, hGlueB1, hGlueB2, _hDist⟩ := hGlue
  let B : Finset (Fin K₁.n) := fc1sbBdryVerts K₁
  let Ω : Finset (ArrSign ℒ.length) := fc1sbActiveOmega K₁ M_grid ℒ
  let N : ℕ := fc1sbVertCard K₁ M_grid ℒ
  have hN_eq : N = B.card + Ω.card := rfl
  let vertPt : Fin N → (Fin K₁.n → ℝ) := fc1sbVertPt K₁ M_grid ℒ
  let Φ : Fin N → ArrSign ℒ.length := fun q => zhRefGlobSign ℒ (vertPt q)

  have hSignRefl : ∀ {L : ℕ} (τ : ArrSign L), arrSignLe τ τ :=
    fun _ _ => Or.inl rfl

  have hSignTrans : ∀ {L : ℕ} {τ₁ τ₂ τ₃ : ArrSign L},
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃ := by
    intro L τ₁ τ₂ τ₃ h12 h23 i
    rcases h12 i with hEq | h1
    · rw [hEq]; exact h23 i
    · exact Or.inr h1

  have hCard3_le : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K₁.n)).card
        ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hEmbedSum : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3),
      (∑ j : Fin K₁.n, zhStdTetEmbed K₁.n t u j) = 1 := by
    intro t u
    change ∑ j : Fin K₁.n,
      ((1 - u 0 - u 1 - u 2) • (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) +
       u 0 • (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
       u 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
       u 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ)) j = 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Fintype.sum_pi_single' _ (1 : ℝ), mul_one]
    ring

  have hEmbedOut : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : R3) (b : Fin K₁.n),
      b ∉ zhTetFinset t → zhStdTetEmbed K₁.n t u b = 0 := by
    intro t u b hb
    have hb1 : b ≠ t.1 := fun h => hb (by simp [zhTetFinset, h])
    have hb2 : b ≠ t.2.1 := fun h => hb (by simp [zhTetFinset, h])
    have hb3 : b ≠ t.2.2.1 := fun h => hb (by simp [zhTetFinset, h])
    have hb4 : b ≠ t.2.2.2 := fun h => hb (by simp [zhTetFinset, h])
    change ((1 - u 0 - u 1 - u 2) • (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) +
      u 0 • (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
      u 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
      u 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ)) b = 0
    simp [Pi.single_eq_of_ne, hb1, hb2, hb3, hb4]

  have hEmbedSlot : ∀ t ∈ K₁.tets, ∀ (u : R3) (r : Fin 4),
      zhStdTetEmbed K₁.n t u (fc1sbTetSlot t r) = fc1sbStdBary u r := by
    intro t ht u r
    have h4 : (zhTetFinset t).card = 4 := hCard4 t ht
    have h12 : t.1 ≠ t.2.1 := fun h => by
      have hs : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, h]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2; rw [← hs, h4] at hle; omega
    have h13 : t.1 ≠ t.2.2.1 := fun h => by
      have hs : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, h]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2; rw [← hs, h4] at hle; omega
    have h14 : t.1 ≠ t.2.2.2 := fun h => by
      have hs : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, h]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2; rw [← hs, h4] at hle; omega
    have h23 : t.2.1 ≠ t.2.2.1 := fun h => by
      have hs : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, h]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2; rw [← hs, h4] at hle; omega
    have h24 : t.2.1 ≠ t.2.2.2 := fun h => by
      have hs : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, h]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2; rw [← hs, h4] at hle; omega
    have h34 : t.2.2.1 ≠ t.2.2.2 := fun h => by
      have hs : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by ext x; simp [zhTetFinset, h]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2; rw [← hs, h4] at hle; omega
    change ((1 - u 0 - u 1 - u 2) • (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) +
      u 0 • (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
      u 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) +
      u 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ)) (fc1sbTetSlot t r) = fc1sbStdBary u r
    fin_cases r <;>
      dsimp [fc1sbTetSlot, fc1sbStdBary] <;>
      simp [Pi.single_eq_same, Pi.single_eq_of_ne,
        h12, h12.symm, h13, h13.symm, h14, h14.symm,
        h23, h23.symm, h24, h24.symm, h34, h34.symm]

  have hMemTetSlot : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (b : Fin K₁.n),
      b ∈ zhTetFinset t → ∃ r : Fin 4, b = fc1sbTetSlot t r := by
    intro t b hb
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

  have hMemBSlots : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (r : Fin 4),
      fc1sbTetSlot t r ∈ B ↔ r ∈ fc1sbBSlots K₁ t := by
    intro t r
    simp only [fc1sbBSlots, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, B]

  have hCandProps : ∀ w ∈ fc1sbCandPts K₁ M_grid ℒ,
      (∑ j : Fin K₁.n, w j = 1) ∧ (∀ b ∈ B, w b = 0) := by
    intro w hw
    rw [fc1sbCandPts, List.mem_append] at hw
    rcases hw with hw_left | hw_right
    · rcases List.mem_map.mp hw_left with ⟨v, hv_filt, rfl⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hv_filt
      refine ⟨Fintype.sum_pi_single' v (1 : ℝ), fun b hb => ?_⟩
      have hbv : b ≠ v := fun hEq => hv_filt.2 (hEq ▸ hb)
      simp [Pi.single_eq_of_ne hbv]
    · rcases List.mem_flatMap.mp hw_right with ⟨t, ht, hw_t⟩
      dsimp only at hw_t
      rcases hB : fc1sbBSlots K₁ t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
      · simp only [hB] at hw_t
        rcases List.mem_map.mp hw_t with ⟨u, _, rfl⟩
        refine ⟨hEmbedSum t _, fun b hb => ?_⟩
        by_cases hbt : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := hMemTetSlot t b hbt
          have hr : r ∈ fc1sbBSlots K₁ t := (hMemBSlots t r).mp hb
          rw [hB] at hr; cases hr
        · exact hEmbedOut t _ b hbt
      · simp only [hB] at hw_t
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ fc1sbFlags3 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
        have hB1 := (hGlueB1 t ht r₀ hB).2.2.2 fl hfl
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hBary0 : fc1sbStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r₀ = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact hB1.1.2
          · exact hB1.2.1.2
          · exact hB1.2.2.1.2
        refine ⟨hEmbedSum t _, fun b hb => ?_⟩
        by_cases hbt : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := hMemTetSlot t b hbt
          have hr : r ∈ fc1sbBSlots K₁ t := (hMemBSlots t r).mp hb
          rw [hB, List.mem_singleton] at hr
          subst hr
          rw [hEmbedSlot t ht]
          exact hBary0
        · exact hEmbedOut t _ b hbt
      · simp only [hB] at hw_t
        rcases List.mem_flatMap.mp hw_t with ⟨fl, hfl_list, hw_fl⟩
        have hfl : fl ∈ fc1sbFlags2 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
        have hB2 := (hGlueB2 t ht r₀ r₁ hB).2.2.2 fl hfl
        rcases List.mem_map.mp hw_fl with ⟨τ, hτ_in, rfl⟩
        have hBary01 : fc1sbStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r₀ = 0 ∧
            fc1sbStdBary (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) r₁ = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl
          · exact hB2.1.2
          · exact hB2.2.1.2
        refine ⟨hEmbedSum t _, fun b hb => ?_⟩
        by_cases hbt : b ∈ zhTetFinset t
        · obtain ⟨r, rfl⟩ := hMemTetSlot t b hbt
          have hr : r ∈ fc1sbBSlots K₁ t := (hMemBSlots t r).mp hb
          simp only [hB, List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [hEmbedSlot t ht]
          rcases hr with rfl | rfl
          · exact hBary01.1
          · exact hBary01.2
        · exact hEmbedOut t _ b hbt
      · simp only [hB] at hw_t
        cases hw_t

  have hOmegaSpec : ∀ idx : Fin Ω.card,
      fc1sbOmegaPt K₁ M_grid ℒ idx ∈ fc1sbCandPts K₁ M_grid ℒ ∧
      zhRefGlobSign ℒ (fc1sbOmegaPt K₁ M_grid ℒ idx) = (Ω.equivFin.symm idx).1 := by
    intro idx
    let ω_sub := (fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm idx
    have hex : ∃ w ∈ fc1sbCandPts K₁ M_grid ℒ, zhRefGlobSign ℒ w = ω_sub.1 :=
      List.mem_map.mp (List.mem_toFinset.mp ω_sub.2)
    unfold fc1sbOmegaPt
    dsimp only
    exact Classical.choose_spec hex

  have hVertSum1 : ∀ q : Fin N, (∑ j : Fin K₁.n, vertPt q j) = 1 := by
    intro q
    rcases lt_or_ge q.val B.card with hlt | hge
    · have hq : q = Fin.castAdd Ω.card ⟨q.val, hlt⟩ := Fin.ext rfl
      change (∑ j : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ q j) = 1
      rw [hq]; unfold fc1sbVertPt; rw [Fin.addCases_left]
      exact Fintype.sum_pi_single' _ (1 : ℝ)
    · have hltΩ : q.val - B.card < Ω.card := by
        have hq_lt : q.val < B.card + Ω.card := hN_eq ▸ q.isLt
        omega
      have hq : q = Fin.natAdd B.card ⟨q.val - B.card, hltΩ⟩ :=
        Fin.ext (by simp; omega)
      change (∑ j : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ q j) = 1
      rw [hq]; unfold fc1sbVertPt; rw [Fin.addCases_right]
      exact (hCandProps _ (hOmegaSpec _).1).1

  have hEmbOmegaSign : ∀ (ω : ArrSign ℒ.length) (hω : ω ∈ Ω),
      Φ (fc1sbEmbOmega K₁ M_grid ℒ ω hω) = ω := by
    intro ω hω
    change zhRefGlobSign ℒ (fc1sbVertPt K₁ M_grid ℒ
      (Fin.natAdd B.card (Ω.equivFin ⟨ω, hω⟩))) = ω
    unfold fc1sbVertPt
    rw [Fin.addCases_right, (hOmegaSpec (Ω.equivFin ⟨ω, hω⟩)).2, Equiv.symm_apply_apply]

  have hReadout : ∀ (z : Fin N → ℝ) (i : Fin B.card),
      fc1sbIotaRef K₁ M_grid ℒ z ((B.equivFin.symm i).1) = z (Fin.castAdd Ω.card i) := by
    intro z i
    let b_i : Fin K₁.n := (B.equivFin.symm i).1
    have hb_i : b_i ∈ B := (B.equivFin.symm i).2
    change (∑ v : Fin (B.card + Ω.card), z v • fc1sbVertPt K₁ M_grid ℒ v) b_i =
      z (Fin.castAdd Ω.card i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add]
    have hRight0 : (∑ idx : Fin Ω.card,
        z (Fin.natAdd B.card idx) *
          fc1sbVertPt K₁ M_grid ℒ (Fin.natAdd B.card idx) b_i) = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      unfold fc1sbVertPt
      rw [Fin.addCases_right, (hCandProps _ (hOmegaSpec idx).1).2 b_i hb_i, mul_zero]
    rw [hRight0, add_zero]
    rw [Finset.sum_eq_single i]
    · unfold fc1sbVertPt
      rw [Fin.addCases_left]
      change z (Fin.castAdd Ω.card i) * (Pi.single b_i (1 : ℝ) : Fin K₁.n → ℝ) b_i =
        z (Fin.castAdd Ω.card i)
      rw [Pi.single_eq_same, mul_one]
    · intro j _ hji
      unfold fc1sbVertPt
      rw [Fin.addCases_left]
      have hne : b_i ≠ (B.equivFin.symm j).1 := by
        intro hEq
        apply hji
        exact B.equivFin.symm.injective (Subtype.ext hEq.symm)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hi_not
      exact absurd (Finset.mem_univ i) hi_not

  have hOmegaInj : ∀ q₁ q₂ : Fin N,
      B.card ≤ q₁.val → B.card ≤ q₂.val → Φ q₁ = Φ q₂ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hEqSign
    have hlt₁ : q₁.val - B.card < Ω.card := by
      have hq_lt : q₁.val < B.card + Ω.card := hN_eq ▸ q₁.isLt
      omega
    have hlt₂ : q₂.val - B.card < Ω.card := by
      have hq_lt : q₂.val < B.card + Ω.card := hN_eq ▸ q₂.isLt
      omega
    let idx₁ : Fin Ω.card := ⟨q₁.val - B.card, hlt₁⟩
    let idx₂ : Fin Ω.card := ⟨q₂.val - B.card, hlt₂⟩
    have hq₁_eq : q₁ = Fin.natAdd B.card idx₁ := Fin.ext (by simp [idx₁]; omega)
    have hq₂_eq : q₂ = Fin.natAdd B.card idx₂ := Fin.ext (by simp [idx₂]; omega)
    have hΦ₁ : Φ q₁ = (Ω.equivFin.symm idx₁).1 := by
      change zhRefGlobSign ℒ (fc1sbVertPt K₁ M_grid ℒ q₁) = _
      rw [hq₁_eq]; unfold fc1sbVertPt; rw [Fin.addCases_right]
      exact (hOmegaSpec idx₁).2
    have hΦ₂ : Φ q₂ = (Ω.equivFin.symm idx₂).1 := by
      change zhRefGlobSign ℒ (fc1sbVertPt K₁ M_grid ℒ q₂) = _
      rw [hq₂_eq]; unfold fc1sbVertPt; rw [Fin.addCases_right]
      exact (hOmegaSpec idx₂).2
    rw [hΦ₁, hΦ₂] at hEqSign
    have hidx : idx₁ = idx₂ := Ω.equivFin.symm.injective (Subtype.ext hEqSign)
    rw [hq₁_eq, hq₂_eq, hidx]

  have hOrientFinset : ∀ (p₀ p₁ p₂ p₃ : R3) (q : Fin N × Fin N × Fin N × Fin N),
      zhTetFinset (fc1sbOrientInStd p₀ p₁ p₂ p₃ q) = zhTetFinset q := by
    intro p₀ p₁ p₂ p₃ q
    unfold fc1sbOrientInStd
    split_ifs
    · rfl
    · ext x; simp [zhTetFinset]; tauto

  have hEmbBdryLt : ∀ (b : Fin K₁.n) (hb : b ∈ B),
      (fc1sbEmbBdry K₁ M_grid ℒ b hb).val < B.card := by
    intro b hb
    unfold fc1sbEmbBdry
    rw [Fin.val_castAdd]
    exact (B.equivFin ⟨b, hb⟩).isLt

  have hEmitChain : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      ∀ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
      ∀ a ∈ zhTetFinset t', ∀ b ∈ zhTetFinset t',
        B.card ≤ a.val → B.card ≤ b.val →
        arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a) := by
    intro t ht t' ht' a ha b hb ha_ge hb_ge
    let planes_t := zhRefTetPlanes M_grid ℒ t
    obtain ⟨_c1, _c2, _c3, _c4, _c5, hFaceSubIff, _c7, _c8, _c9, hBarySpec,
      _c11, _c12, _c13, _c14, _c15, _c16, _c17, _c18, _c19, _c20, hCombSpec⟩ :=
      hArr planes_t 2 (2 * M_grid) (hGridPlanes t ht (hCard4 t ht))
    have hTransfer : ∀ τ_a ∈ arrRealizable planes_t 2, ∀ τ_b ∈ arrRealizable planes_t 2,
        arrBary planes_t 2 τ_a ∈ stdTetSet3 →
        arrBary planes_t 2 τ_b ∈ stdTetSet3 →
        arrSignLe τ_a τ_b →
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_a)))
                  (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_b))) := by
      intro τ_a hτ_a τ_b hτ_b hu_a hu_b hle
      have hpt_a : arrPtSign planes_t (arrBary planes_t 2 τ_a) = τ_a :=
        (hBarySpec τ_a hτ_a).2.2.1.2
      have hpt_b : arrPtSign planes_t (arrBary planes_t 2 τ_b) = τ_b :=
        (hBarySpec τ_b hτ_b).2.2.1.2
      rw [← hLocGlobLe t ht _ hu_a _ hu_b, hpt_a, hpt_b]
      exact hle
    have hEmbTransfer : ∀ τ_x ∈ arrRealizable planes_t 2, ∀ τ_y ∈ arrRealizable planes_t 2,
        ∀ {hω_x : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_x)) ∈ Ω}
          {hω_y : zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_y)) ∈ Ω},
        arrBary planes_t 2 τ_x ∈ stdTetSet3 →
        arrBary planes_t 2 τ_y ∈ stdTetSet3 →
        arrSignLe τ_x τ_y →
        arrSignLe (Φ (fc1sbEmbOmega K₁ M_grid ℒ
                    (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_x))) hω_x))
                  (Φ (fc1sbEmbOmega K₁ M_grid ℒ
                    (zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_y))) hω_y)) := by
      intro τ_x hτ_x τ_y hτ_y hω_x hω_y hu_x hu_y hle
      rw [hEmbOmegaSign, hEmbOmegaSign]
      exact hTransfer τ_x hτ_x τ_y hτ_y hu_x hu_y hle
    unfold fc1sbEmitTet at ht'
    dsimp only at ht'
    split at ht'
    · rename_i hB
      rcases List.mem_map.mp ht' with ⟨s_loc, hs_loc, rfl⟩
      let K_t := zhRefTetComb M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      let emb_t := fc1sbEmbIntTet K₁ M_grid ℒ t ht hB
      have ha_loc : ∃ u_a ∈ tetFinset s_loc, a = emb_t u_a := by
        simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨s_loc.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.2.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.2.2, by simp [tetFinset], rfl⟩
      have hb_loc : ∃ u_b ∈ tetFinset s_loc, b = emb_t u_b := by
        simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨s_loc.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.2.1, by simp [tetFinset], rfl⟩
        · exact ⟨s_loc.2.2.2, by simp [tetFinset], rfl⟩
      obtain ⟨u_a, hu_a_mem, rfl⟩ := ha_loc
      obtain ⟨u_b, hu_b_mem, rfl⟩ := hb_loc
      obtain ⟨hCh_ne, hCh_mem, _hUnion, _hInjEmb⟩ := hGlueInt t ht hB
      obtain ⟨_c_act, _c_inj, _c_img, hPosEq, _c_ne, _c_nd, _c_has, _c_det,
        _c_ginj, _c_gimg, _c_nb, _c_ob, hTetFlags, _c_f2⟩ :=
        hCombSpec ch_t hCh_ne (fun τ hτ => ⟨(hCh_mem τ hτ).1, (hCh_mem τ hτ).2.1⟩)
      obtain ⟨_, F, hF_mem, hImgEq⟩ :=
        (hTetFlags (tetFinset s_loc)).mp (List.mem_map.mpr ⟨s_loc, hs_loc, rfl⟩)
      have hFlag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_mem).2
      obtain ⟨hF0_r, hF1_r, hF2_r, hF3_ch, _, _, _, _, h01, h12, h23⟩ := hFlag
      have hF3_r : F.2.2.2 ∈ arrRealizable planes_t 2 := (hCh_mem F.2.2.2 hF3_ch).1
      have hF3_sub : arrClosedFace planes_t 2 F.2.2.2 ⊆ stdTetSet3 :=
        (hCh_mem F.2.2.2 hF3_ch).2.2.2
      have hInF_props : ∀ τ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)),
          τ ∈ arrRealizable planes_t 2 ∧ arrBary planes_t 2 τ ∈ stdTetSet3 := by
        intro τ hτ
        have hτ_le : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ F.2.2.2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
          rcases hτ with rfl | rfl | rfl | rfl
          · exact ⟨hF0_r, hSignTrans h01 (hSignTrans h12 h23)⟩
          · exact ⟨hF1_r, hSignTrans h12 h23⟩
          · exact ⟨hF2_r, h23⟩
          · exact ⟨hF3_r, hSignRefl _⟩
        refine ⟨hτ_le.1, (hBaryClosed t ht τ hτ_le.1).1.mpr ?_⟩
        exact Set.Subset.trans ((hFaceSubIff τ hτ_le.1 F.2.2.2 hF3_r).mpr hτ_le.2) hF3_sub
      let τ_a := arrVertOf planes_t 2 ch_t u_a
      let τ_b := arrVertOf planes_t 2 ch_t u_b
      have hτ_a_in : τ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
        rw [← hImgEq]
        exact Finset.mem_image_of_mem _ hu_a_mem
      have hτ_b_in : τ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
        rw [← hImgEq]
        exact Finset.mem_image_of_mem _ hu_b_mem
      have hΦ_a : Φ (emb_t u_a) =
          zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_a)) := by
        have h1 : Φ (emb_t u_a) = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (K_t.pos u_a)) := by
          dsimp only [emb_t]; unfold fc1sbEmbIntTet; exact hEmbOmegaSign _ _
        have hPos_a : K_t.pos u_a = arrBary planes_t 2 τ_a := (hPosEq u_a).2
        rw [h1, hPos_a]
      have hΦ_b : Φ (emb_t u_b) =
          zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ_b)) := by
        have h1 : Φ (emb_t u_b) = zhRefGlobSign ℒ (zhStdTetEmbed K₁.n t (K_t.pos u_b)) := by
          dsimp only [emb_t]; unfold fc1sbEmbIntTet; exact hEmbOmegaSign _ _
        have hPos_b : K_t.pos u_b = arrBary planes_t 2 τ_b := (hPosEq u_b).2
        rw [h1, hPos_b]
      have hComp : arrSignLe τ_a τ_b ∨ arrSignLe τ_b τ_a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_a_in hτ_b_in
        rcases hτ_a_in with ha_eq | ha_eq | ha_eq | ha_eq <;>
          rcases hτ_b_in with hb_eq | hb_eq | hb_eq | hb_eq <;>
          rw [ha_eq, hb_eq]
        · exact Or.inl (hSignRefl _)
        · exact Or.inl h01
        · exact Or.inl (hSignTrans h01 h12)
        · exact Or.inl (hSignTrans h01 (hSignTrans h12 h23))
        · exact Or.inr h01
        · exact Or.inl (hSignRefl _)
        · exact Or.inl h12
        · exact Or.inl (hSignTrans h12 h23)
        · exact Or.inr (hSignTrans h01 h12)
        · exact Or.inr h12
        · exact Or.inl (hSignRefl _)
        · exact Or.inl h23
        · exact Or.inr (hSignTrans h01 (hSignTrans h12 h23))
        · exact Or.inr (hSignTrans h12 h23)
        · exact Or.inr h23
        · exact Or.inl (hSignRefl _)
      obtain ⟨hτ_a_r, hu_a_std⟩ := hInF_props τ_a hτ_a_in
      obtain ⟨hτ_b_r, hu_b_std⟩ := hInF_props τ_b hτ_b_in
      rw [hΦ_a, hΦ_b]
      rcases hComp with hle | hle
      · exact Or.inl (hTransfer τ_a hτ_a_r τ_b hτ_b_r hu_a_std hu_b_std hle)
      · exact Or.inr (hTransfer τ_b hτ_b_r τ_a hτ_a_r hu_b_std hu_a_std hle)
    · rename_i r₀ hB
      rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
      rw [hOrientFinset] at ha hb
      have hr₀B : fc1sbTetSlot t r₀ ∈ B := (hMemBSlots t r₀).mpr (by rw [hB]; simp)
      have hfl_f := (Finset.mem_filter.mp hfl).2
      obtain ⟨hfl0_r, hfl1_r, hfl2_ch, _, _, hle01, hle12⟩ := hfl_f
      have hfl2_r : fl.2.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl2_ch).1
      have hB1 := (hGlueB1 t ht r₀ hB).2.2.2 fl hfl
      have hu0_std : arrBary planes_t 2 fl.1 ∈ stdTetSet3 := hB1.1.1
      have hu1_std : arrBary planes_t 2 fl.2.1 ∈ stdTetSet3 := hB1.2.1.1
      have hu2_std : arrBary planes_t 2 fl.2.2 ∈ stdTetSet3 := hB1.2.2.1.1
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | ha_v
      · exact absurd ha_ge (not_le_of_gt (hEmbBdryLt _ hr₀B))
      rcases hb with rfl | hb_v
      · exact absurd hb_ge (not_le_of_gt (hEmbBdryLt _ hr₀B))
      rcases ha_v with rfl | rfl | rfl <;> rcases hb_v with rfl | rfl | rfl
      · exact Or.inl (hSignRefl _)
      · exact Or.inl (hEmbTransfer fl.1 hfl0_r fl.2.1 hfl1_r hu0_std hu1_std hle01)
      · exact Or.inl (hEmbTransfer fl.1 hfl0_r fl.2.2 hfl2_r hu0_std hu2_std (hSignTrans hle01 hle12))
      · exact Or.inr (hEmbTransfer fl.1 hfl0_r fl.2.1 hfl1_r hu0_std hu1_std hle01)
      · exact Or.inl (hSignRefl _)
      · exact Or.inl (hEmbTransfer fl.2.1 hfl1_r fl.2.2 hfl2_r hu1_std hu2_std hle12)
      · exact Or.inr (hEmbTransfer fl.1 hfl0_r fl.2.2 hfl2_r hu0_std hu2_std (hSignTrans hle01 hle12))
      · exact Or.inr (hEmbTransfer fl.2.1 hfl1_r fl.2.2 hfl2_r hu1_std hu2_std hle12)
      · exact Or.inl (hSignRefl _)
    · rename_i r₀ r₁ hB
      rcases List.mem_map.mp ht' with ⟨⟨fl, hfl⟩, _, rfl⟩
      rw [hOrientFinset] at ha hb
      have hr₀B : fc1sbTetSlot t r₀ ∈ B := (hMemBSlots t r₀).mpr (by rw [hB]; simp)
      have hr₁B : fc1sbTetSlot t r₁ ∈ B := (hMemBSlots t r₁).mpr (by rw [hB]; simp)
      have hfl_f := (Finset.mem_filter.mp hfl).2
      obtain ⟨hfl0_r, hfl1_ch, _, hle01⟩ := hfl_f
      have hfl1_r : fl.2 ∈ arrRealizable planes_t 2 := (Finset.mem_filter.mp hfl1_ch).1
      have hB2 := (hGlueB2 t ht r₀ r₁ hB).2.2.2 fl hfl
      have hu0_std : arrBary planes_t 2 fl.1 ∈ stdTetSet3 := hB2.1.1
      have hu1_std : arrBary planes_t 2 fl.2 ∈ stdTetSet3 := hB2.2.1.1
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | ha_v
      · exact absurd ha_ge (not_le_of_gt (hEmbBdryLt _ hr₀B))
      · exact absurd ha_ge (not_le_of_gt (hEmbBdryLt _ hr₁B))
      rcases hb with rfl | rfl | hb_v
      · exact absurd hb_ge (not_le_of_gt (hEmbBdryLt _ hr₀B))
      · exact absurd hb_ge (not_le_of_gt (hEmbBdryLt _ hr₁B))
      rcases ha_v with rfl | rfl <;> rcases hb_v with rfl | rfl
      · exact Or.inl (hSignRefl _)
      · exact Or.inl (hEmbTransfer fl.1 hfl0_r fl.2 hfl1_r hu0_std hu1_std hle01)
      · exact Or.inr (hEmbTransfer fl.1 hfl0_r fl.2 hfl1_r hu0_std hu1_std hle01)
      · exact Or.inl (hSignRefl _)
    · rename_i hne0 hne1 hne2
      rw [List.mem_singleton] at ht'
      subst ht'
      rcases hBS : fc1sbBSlots K₁ t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
      · exact False.elim (hne0 hBS)
      · exact False.elim (hne1 r₀ hBS)
      · exact False.elim (hne2 r₀ r₁ hBS)
      · let mOld := fc1sbMapOldVert K₁ M_grid ℒ
        have hNd : (fc1sbBSlots K₁ t).Nodup := (List.nodup_finRange 4).filter _
        rw [hBS] at hNd
        have hr01 : r₀ ≠ r₁ := fun h => (List.nodup_cons.mp hNd).1 (by simp [h])
        have hr02 : r₀ ≠ r₂ := fun h => (List.nodup_cons.mp hNd).1 (by simp [h])
        have hr12 : r₁ ≠ r₂ := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1 (by simp [h])
        have hr0B : fc1sbTetSlot t r₀ ∈ B := (hMemBSlots t r₀).mpr (by rw [hBS]; simp)
        have hr1B : fc1sbTetSlot t r₁ ∈ B := (hMemBSlots t r₁).mpr (by rw [hBS]; simp)
        have hr2B : fc1sbTetSlot t r₂ ∈ B := (hMemBSlots t r₂).mpr (by rw [hBS]; simp)
        have hSlotOf : ∀ q ∈ zhTetFinset (zhRefMapTet4 mOld t), B.card ≤ q.val →
            ∃ r : Fin 4, q = mOld (fc1sbTetSlot t r) ∧ fc1sbTetSlot t r ∉ B := by
          intro q hq hq_ge
          have hq_ex : ∃ r : Fin 4, q = mOld (fc1sbTetSlot t r) := by
            simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          obtain ⟨r, rfl⟩ := hq_ex
          refine ⟨r, rfl, fun hrB => ?_⟩
          have hlt : (mOld (fc1sbTetSlot t r)).val < B.card := by
            dsimp only [mOld, fc1sbMapOldVert]
            split_ifs with h_in
            · exact hEmbBdryLt _ h_in
            · exact absurd hrB h_in
          omega
        obtain ⟨r_a, rfl, hra_notB⟩ := hSlotOf a ha ha_ge
        obtain ⟨r_b, rfl, hrb_notB⟩ := hSlotOf b hb hb_ge
        have ha0 : r_a.val ≠ r₀.val := fun h => hra_notB ((Fin.ext h : r_a = r₀) ▸ hr0B)
        have ha1 : r_a.val ≠ r₁.val := fun h => hra_notB ((Fin.ext h : r_a = r₁) ▸ hr1B)
        have ha2 : r_a.val ≠ r₂.val := fun h => hra_notB ((Fin.ext h : r_a = r₂) ▸ hr2B)
        have hb0 : r_b.val ≠ r₀.val := fun h => hrb_notB ((Fin.ext h : r_b = r₀) ▸ hr0B)
        have hb1 : r_b.val ≠ r₁.val := fun h => hrb_notB ((Fin.ext h : r_b = r₁) ▸ hr1B)
        have hb2 : r_b.val ≠ r₂.val := fun h => hrb_notB ((Fin.ext h : r_b = r₂) ▸ hr2B)
        have h01v : r₀.val ≠ r₁.val := fun h => hr01 (Fin.ext h)
        have h02v : r₀.val ≠ r₂.val := fun h => hr02 (Fin.ext h)
        have h12v : r₁.val ≠ r₂.val := fun h => hr12 (Fin.ext h)
        have hra_lt := r_a.isLt; have hrb_lt := r_b.isLt
        have hr0_lt := r₀.isLt; have hr1_lt := r₁.isLt; have hr2_lt := r₂.isLt
        have hr_eq : r_a = r_b := Fin.ext (by omega)
        rw [hr_eq]
        exact Or.inl (hSignRefl _)

  have hChainMax : ∀ (U : Finset (Fin N)),
      U.Nonempty →
      (∀ a ∈ U, ∀ b ∈ U, arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a)) →
      ∃ v_max ∈ U, ∀ q ∈ U, arrSignLe (Φ q) (Φ v_max) := by
    intro U
    refine Finset.induction_on U ?_ ?_
    · rintro ⟨x, hx⟩; simp at hx
    · intro a s _ha ih _hne hCh
      by_cases hs : s.Nonempty
      · obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := ih hs
          (fun x hx y hy => hCh x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        rcases hCh a (Finset.mem_insert_self a s) m₀ (Finset.mem_insert_of_mem hm₀_mem) with
          ha_le | hm₀_le
        · refine ⟨m₀, Finset.mem_insert_of_mem hm₀_mem, fun q hq => ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact ha_le
          · exact hm₀_max q hqs
        · refine ⟨a, Finset.mem_insert_self a s, fun q hq => ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact hSignRefl _
          · exact hSignTrans (hm₀_max q hqs) hm₀_le
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_singleton_self a, fun q hq => ?_⟩
        rw [Finset.mem_singleton.mp hq]
        exact hSignRefl _

  have hHomogTopSign : ∀ (y : Fin N → ℝ),
      (∀ q : Fin N, 0 ≤ y q) →
      ∀ v_max ∈ Finset.univ.filter (fun q : Fin N => 0 < y q),
        (∀ q ∈ Finset.univ.filter (fun q : Fin N => 0 < y q), arrSignLe (Φ q) (Φ v_max)) →
        zhRefGlobSign ℒ (∑ q : Fin N, y q • vertPt q) = Φ v_max := by
    intro y hy v_max hv_max hv_le
    let U : Finset (Fin N) := Finset.univ.filter (fun q : Fin N => 0 < y q)
    have hy_vmax : 0 < y v_max := (Finset.mem_filter.mp hv_max).2
    funext idx
    let α : Fin K₁.n → ℝ := ℒ[idx.val]'idx.isLt
    have hEvalComb : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) =
        y v_max * zhRefEvalLin α (vertPt v_max) +
        ∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q) := by
      have hLin : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) =
          ∑ q : Fin N, y q * zhRefEvalLin α (vertPt q) := by
        unfold zhRefEvalLin
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      have hSub : (∑ q : Fin N, y q * zhRefEvalLin α (vertPt q)) =
          ∑ q ∈ U, y q * zhRefEvalLin α (vertPt q) := by
        refine (Finset.sum_subset (Finset.subset_univ U) ?_).symm
        intro q _ hq_not
        have hnot_pos : ¬ (0 < y q) := fun hp => hq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩)
        have hy0 : y q = 0 := le_antisymm (not_lt.mp hnot_pos) (hy q)
        rw [hy0, zero_mul]
      rw [hLin, hSub, ← Finset.add_sum_erase U (fun q => y q * zhRefEvalLin α (vertPt q)) hv_max]
    have hSignChar : ∀ w : Fin K₁.n → ℝ,
        (zhRefEvalLin α w < 0 → zhRefGlobSign ℒ w idx = 0) ∧
        (zhRefEvalLin α w = 0 → zhRefGlobSign ℒ w idx = 1) ∧
        (0 < zhRefEvalLin α w → zhRefGlobSign ℒ w idx = 2) := by
      intro w
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        dsimp only [α] at h <;>
        unfold zhRefGlobSign <;>
        dsimp only <;>
        split_ifs <;>
        first | rfl | linarith
    rcases lt_trichotomy (zhRefEvalLin α (vertPt v_max)) 0 with hneg | hzero | hpos
    · have hΦ_max : Φ v_max idx = 0 := (hSignChar (vertPt v_max)).1 hneg
      have hRest_le : (∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q)) ≤ 0 := by
        refine Finset.sum_nonpos fun q hq_er => ?_
        have hqU : q ∈ U := Finset.mem_of_mem_erase hq_er
        have hq_sign := hv_le q hqU idx
        rw [hΦ_max] at hq_sign
        have hq_nonpos : zhRefEvalLin α (vertPt q) ≤ 0 := by
          by_contra hgt
          have hgt' : 0 < zhRefEvalLin α (vertPt q) := not_le.mp hgt
          have h2 : Φ q idx = 2 := (hSignChar (vertPt q)).2.2 hgt'
          rw [h2] at hq_sign
          rcases hq_sign with h | h <;> exact absurd h (by decide)
        exact mul_nonpos_of_nonneg_of_nonpos (hy q) hq_nonpos
      have hLead_neg : y v_max * zhRefEvalLin α (vertPt v_max) < 0 :=
        mul_neg_of_pos_of_neg hy_vmax hneg
      have hTot_neg : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) < 0 := by linarith
      rw [(hSignChar _).1 hTot_neg, hΦ_max]
    · have hΦ_max : Φ v_max idx = 1 := (hSignChar (vertPt v_max)).2.1 hzero
      have hRest_zero : (∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q)) = 0 := by
        refine Finset.sum_eq_zero fun q hq_er => ?_
        have hqU : q ∈ U := Finset.mem_of_mem_erase hq_er
        have hq_sign := hv_le q hqU idx
        rw [hΦ_max, or_self] at hq_sign
        have hq_eq0 : zhRefEvalLin α (vertPt q) = 0 := by
          rcases lt_trichotomy (zhRefEvalLin α (vertPt q)) 0 with hn | hz | hp
          · have h0 : Φ q idx = 0 := (hSignChar (vertPt q)).1 hn
            rw [h0] at hq_sign; exact absurd hq_sign (by decide)
          · exact hz
          · have h2 : Φ q idx = 2 := (hSignChar (vertPt q)).2.2 hp
            rw [h2] at hq_sign; exact absurd hq_sign (by decide)
        rw [hq_eq0, mul_zero]
      have hTot_zero : zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) = 0 := by
        rw [hEvalComb, hzero, mul_zero, hRest_zero, add_zero]
      rw [(hSignChar _).2.1 hTot_zero, hΦ_max]
    · have hΦ_max : Φ v_max idx = 2 := (hSignChar (vertPt v_max)).2.2 hpos
      have hRest_ge : 0 ≤ ∑ q ∈ U.erase v_max, y q * zhRefEvalLin α (vertPt q) := by
        refine Finset.sum_nonneg fun q hq_er => ?_
        have hqU : q ∈ U := Finset.mem_of_mem_erase hq_er
        have hq_sign := hv_le q hqU idx
        rw [hΦ_max] at hq_sign
        have hq_nonneg : 0 ≤ zhRefEvalLin α (vertPt q) := by
          by_contra hlt
          have hlt' : zhRefEvalLin α (vertPt q) < 0 := not_le.mp hlt
          have h0 : Φ q idx = 0 := (hSignChar (vertPt q)).1 hlt'
          rw [h0] at hq_sign
          rcases hq_sign with h | h <;> exact absurd h (by decide)
        exact mul_nonneg (hy q) hq_nonneg
      have hLead_pos : 0 < y v_max * zhRefEvalLin α (vertPt v_max) := mul_pos hy_vmax hpos
      have hTot_pos : 0 < zhRefEvalLin α (∑ q : Fin N, y q • vertPt q) := by linarith
      rw [(hSignChar _).2.2 hTot_pos, hΦ_max]

  have hSumConservation : ∀ y : Fin N → ℝ,
      (∑ j : Fin K₁.n, (∑ q : Fin N, y q • vertPt q) j) = ∑ q : Fin N, y q := by
    intro y
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, hVertSum1 q, mul_one]

  have hWeightPeel : ∀ (S₁ S₂ : Finset (Fin N)),
      (∀ q₁ ∈ S₁, ∀ q₂ ∈ S₂, Φ q₁ = Φ q₂ → q₁ = q₂) →
      (∀ a ∈ S₁, ∀ b ∈ S₁, arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a)) →
      (∀ a ∈ S₂, ∀ b ∈ S₂, arrSignLe (Φ a) (Φ b) ∨ arrSignLe (Φ b) (Φ a)) →
      ∀ (m : ℕ) (y₁ y₂ : Fin N → ℝ),
        (∀ q : Fin N, 0 ≤ y₁ q) →
        (∀ q : Fin N, 0 ≤ y₂ q) →
        (∀ q : Fin N, q ∉ S₁ → y₁ q = 0) →
        (∀ q : Fin N, q ∉ S₂ → y₂ q = 0) →
        (∑ q : Fin N, y₁ q • vertPt q) = (∑ q : Fin N, y₂ q • vertPt q) →
        (Finset.univ.filter (fun q : Fin N => 0 < y₁ q)).card +
          (Finset.univ.filter (fun q : Fin N => 0 < y₂ q)).card = m →
        y₁ = y₂ := by
    intro S₁ S₂ hCrossInj hCh₁ hCh₂ m
    refine Nat.strongRecOn m fun m ih y₁ y₂ hy₁ hy₂ hsupp₁ hsupp₂ hCombEq hm_eq => ?_
    let U₁ : Finset (Fin N) := Finset.univ.filter (fun q : Fin N => 0 < y₁ q)
    let U₂ : Finset (Fin N) := Finset.univ.filter (fun q : Fin N => 0 < y₂ q)
    change U₁.card + U₂.card = m at hm_eq
    have hU₁_sub : U₁ ⊆ S₁ := by
      intro q hq
      have hpos : 0 < y₁ q := (Finset.mem_filter.mp hq).2
      by_contra hnot
      linarith [hsupp₁ q hnot]
    have hU₂_sub : U₂ ⊆ S₂ := by
      intro q hq
      have hpos : 0 < y₂ q := (Finset.mem_filter.mp hq).2
      by_contra hnot
      linarith [hsupp₂ q hnot]
    have hTotSumEq : (∑ q : Fin N, y₁ q) = ∑ q : Fin N, y₂ q := by
      rw [← hSumConservation y₁, ← hSumConservation y₂, hCombEq]
    by_cases hU₁_ne : U₁.Nonempty
    · obtain ⟨q₀, hq₀_U₁⟩ := hU₁_ne
      have hq₀_pos : 0 < y₁ q₀ := (Finset.mem_filter.mp hq₀_U₁).2
      have hSum₁_pos : 0 < ∑ q : Fin N, y₁ q :=
        lt_of_lt_of_le hq₀_pos (Finset.single_le_sum (fun q _ => hy₁ q) (Finset.mem_univ q₀))
      have hU₂_ne : U₂.Nonempty := by
        by_contra hU₂_empty
        have hy₂_zero : ∀ q : Fin N, y₂ q = 0 := by
          intro q
          have hnot : ¬ (0 < y₂ q) := fun hp =>
            hU₂_empty ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩⟩
          exact le_antisymm (not_lt.mp hnot) (hy₂ q)
        have hSum₂_0 : (∑ q : Fin N, y₂ q) = 0 := Finset.sum_eq_zero fun q _ => hy₂_zero q
        linarith
      obtain ⟨v₁, hv₁_U₁, hv₁_max⟩ := hChainMax U₁ ⟨q₀, hq₀_U₁⟩
        (fun a ha b hb => hCh₁ a (hU₁_sub ha) b (hU₁_sub hb))
      obtain ⟨v₂, hv₂_U₂, hv₂_max⟩ := hChainMax U₂ hU₂_ne
        (fun a ha b hb => hCh₂ a (hU₂_sub ha) b (hU₂_sub hb))
      have hTop₁ : zhRefGlobSign ℒ (∑ q : Fin N, y₁ q • vertPt q) = Φ v₁ :=
        hHomogTopSign y₁ hy₁ v₁ hv₁_U₁ hv₁_max
      have hTop₂ : zhRefGlobSign ℒ (∑ q : Fin N, y₂ q • vertPt q) = Φ v₂ :=
        hHomogTopSign y₂ hy₂ v₂ hv₂_U₂ hv₂_max
      have hΦ_eq : Φ v₁ = Φ v₂ := by rw [← hTop₁, ← hTop₂, hCombEq]
      have hv_eq : v₁ = v₂ := hCrossInj v₁ (hU₁_sub hv₁_U₁) v₂ (hU₂_sub hv₂_U₂) hΦ_eq
      subst hv_eq
      have hy₁_v : 0 < y₁ v₁ := (Finset.mem_filter.mp hv₁_U₁).2
      have hy₂_v : 0 < y₂ v₁ := (Finset.mem_filter.mp hv₂_U₂).2
      let c : ℝ := min (y₁ v₁) (y₂ v₁)
      have hc_pos : 0 < c := lt_min hy₁_v hy₂_v
      let y₁' : Fin N → ℝ := fun q => y₁ q - if q = v₁ then c else 0
      let y₂' : Fin N → ℝ := fun q => y₂ q - if q = v₁ then c else 0
      have hy₁'_nn : ∀ q : Fin N, 0 ≤ y₁' q := by
        intro q; dsimp [y₁']; split_ifs with h
        · subst h; linarith [min_le_left (y₁ q) (y₂ q)]
        · linarith [hy₁ q]
      have hy₂'_nn : ∀ q : Fin N, 0 ≤ y₂' q := by
        intro q; dsimp [y₂']; split_ifs with h
        · subst h; linarith [min_le_right (y₁ q) (y₂ q)]
        · linarith [hy₂ q]
      have hsupp₁' : ∀ q : Fin N, q ∉ S₁ → y₁' q = 0 := by
        intro q hq
        have hne : q ≠ v₁ := fun h => hq (h ▸ hU₁_sub hv₁_U₁)
        simp only [y₁', hne, ↓reduceIte, hsupp₁ q hq, sub_zero]
      have hsupp₂' : ∀ q : Fin N, q ∉ S₂ → y₂' q = 0 := by
        intro q hq
        have hne : q ≠ v₁ := fun h => hq (h ▸ hU₂_sub hv₂_U₂)
        simp only [y₂', hne, ↓reduceIte, hsupp₂ q hq, sub_zero]
      have hCombEq' : (∑ q : Fin N, y₁' q • vertPt q) = ∑ q : Fin N, y₂' q • vertPt q := by
        simp only [y₁', y₂', sub_smul, Finset.sum_sub_distrib, hCombEq]
      let U₁' : Finset (Fin N) := Finset.univ.filter (fun q : Fin N => 0 < y₁' q)
      let U₂' : Finset (Fin N) := Finset.univ.filter (fun q : Fin N => 0 < y₂' q)
      have hSub₁' : U₁' ⊆ U₁ := by
        intro q hq
        have hp : 0 < y₁' q := (Finset.mem_filter.mp hq).2
        have hdel : 0 ≤ (if q = v₁ then c else 0) := by split_ifs <;> linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by dsimp [y₁'] at hp; linarith⟩
      have hSub₂' : U₂' ⊆ U₂ := by
        intro q hq
        have hp : 0 < y₂' q := (Finset.mem_filter.mp hq).2
        have hdel : 0 ≤ (if q = v₁ then c else 0) := by split_ifs <;> linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by dsimp [y₂'] at hp; linarith⟩
      have hCardLt : U₁'.card + U₂'.card < m := by
        have hle1 : U₁'.card ≤ U₁.card := Finset.card_le_card hSub₁'
        have hle2 : U₂'.card ≤ U₂.card := Finset.card_le_card hSub₂'
        rcases le_total (y₁ v₁) (y₂ v₁) with h12_le | h21_le
        · have hc_eq : c = y₁ v₁ := min_eq_left h12_le
          have hv_not : v₁ ∉ U₁' := by
            intro hmem
            have hp : 0 < y₁' v₁ := (Finset.mem_filter.mp hmem).2
            simp only [y₁', ↓reduceIte, hc_eq, sub_self] at hp; exact lt_irrefl 0 hp
          have hlt1 : U₁'.card < U₁.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hSub₁', fun hEq => hv_not (hEq ▸ hv₁_U₁)⟩)
          omega
        · have hc_eq : c = y₂ v₁ := min_eq_right h21_le
          have hv_not : v₁ ∉ U₂' := by
            intro hmem
            have hp : 0 < y₂' v₁ := (Finset.mem_filter.mp hmem).2
            simp only [y₂', ↓reduceIte, hc_eq, sub_self] at hp; exact lt_irrefl 0 hp
          have hlt2 : U₂'.card < U₂.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hSub₂', fun hEq => hv_not (hEq ▸ hv₂_U₂)⟩)
          omega
      have hy'_eq : y₁' = y₂' :=
        ih (U₁'.card + U₂'.card) hCardLt y₁' y₂' hy₁'_nn hy₂'_nn hsupp₁' hsupp₂' hCombEq' rfl
      funext q
      have hq_eq : y₁' q = y₂' q := congrFun hy'_eq q
      dsimp [y₁', y₂'] at hq_eq
      linarith
    · have hy₁_zero : ∀ q : Fin N, y₁ q = 0 := by
        intro q
        have hnot : ¬ (0 < y₁ q) := fun hp =>
          hU₁_ne ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩⟩
        exact le_antisymm (not_lt.mp hnot) (hy₁ q)
      have hSum₂_0 : (∑ q : Fin N, y₂ q) = 0 := by
        rw [← hTotSumEq]
        exact Finset.sum_eq_zero fun q _ => hy₁_zero q
      have hy₂_zero : ∀ q : Fin N, y₂ q = 0 := fun q =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy₂ i)).mp hSum₂_0 q (Finset.mem_univ q)
      funext q
      rw [hy₁_zero q, hy₂_zero q]

  intro z₁ hz₁ z₂ hz₂ hEq
  rcases hz₁ with ⟨t₁', ht₁'_mem, hz₁_simp⟩
  rcases hz₂ with ⟨t₂', ht₂'_mem, hz₂_simp⟩
  rcases List.mem_flatMap.mp ht₁'_mem with ⟨⟨t₁, ht₁⟩, _, ht₁'_emit⟩
  rcases List.mem_flatMap.mp ht₂'_mem with ⟨⟨t₂, ht₂⟩, _, ht₂'_emit⟩
  let zBdry : (Fin N → ℝ) → (Fin N → ℝ) := fun z q => if q.val < B.card then z q else 0
  let zOmega : (Fin N → ℝ) → (Fin N → ℝ) := fun z q => if B.card ≤ q.val then z q else 0
  have hSplit : ∀ z : Fin N → ℝ, z = zBdry z + zOmega z := by
    intro z
    ext q
    dsimp [zBdry, zOmega]
    rcases lt_or_ge q.val B.card with hlt | hge
    · have hnge : ¬ B.card ≤ q.val := not_le.mpr hlt
      simp only [hlt, hnge, ↓reduceIte, add_zero]
    · have hnlt : ¬ q.val < B.card := not_lt.mpr hge
      simp only [hnlt, hge, ↓reduceIte, zero_add]
  have hzBdry_eq : zBdry z₁ = zBdry z₂ := by
    ext q
    dsimp [zBdry]
    split_ifs with hlt
    · let i : Fin B.card := ⟨q.val, hlt⟩
      have hcast : Fin.castAdd Ω.card i = q := Fin.ext rfl
      calc z₁ q = z₁ (Fin.castAdd Ω.card i) := by rw [hcast]
        _ = fc1sbIotaRef K₁ M_grid ℒ z₁ ((B.equivFin.symm i).1) := (hReadout z₁ i).symm
        _ = fc1sbIotaRef K₁ M_grid ℒ z₂ ((B.equivFin.symm i).1) := by rw [hEq]
        _ = z₂ (Fin.castAdd Ω.card i) := hReadout z₂ i
        _ = z₂ q := by rw [hcast]
    · rfl
  have hOmegaCombEq :
      (∑ q : Fin N, (zOmega z₁) q • vertPt q) = ∑ q : Fin N, (zOmega z₂) q • vertPt q := by
    have hIotaEq : fc1sbIotaRef K₁ M_grid ℒ (zOmega z₁) = fc1sbIotaRef K₁ M_grid ℒ (zOmega z₂) := by
      have hLin : fc1sbIotaRef K₁ M_grid ℒ (zBdry z₁) + fc1sbIotaRef K₁ M_grid ℒ (zOmega z₁) =
          fc1sbIotaRef K₁ M_grid ℒ (zBdry z₂) + fc1sbIotaRef K₁ M_grid ℒ (zOmega z₂) := by
        rw [← map_add, ← map_add, ← hSplit z₁, ← hSplit z₂, hEq]
      rw [hzBdry_eq] at hLin
      exact add_left_cancel hLin
    exact hIotaEq
  let S₁ : Finset (Fin N) := (zhTetFinset t₁').filter (fun q : Fin N => B.card ≤ q.val)
  let S₂ : Finset (Fin N) := (zhTetFinset t₂').filter (fun q : Fin N => B.card ≤ q.val)
  have hzOmega_eq : zOmega z₁ = zOmega z₂ := by
    refine hWeightPeel S₁ S₂
      (fun q₁ hq₁ q₂ hq₂ hΦ =>
        hOmegaInj q₁ q₂ (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 hΦ)
      (fun a ha b hb =>
        hEmitChain t₁ ht₁ t₁' ht₁'_emit
          a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      (fun a ha b hb =>
        hEmitChain t₂ ht₂ t₂' ht₂'_emit
          a (Finset.mem_filter.mp hb |> fun _ => (Finset.mem_filter.mp ha).1)
          b (Finset.mem_filter.mp hb).1
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      ((Finset.univ.filter (fun q : Fin N => 0 < (zOmega z₁) q)).card +
        (Finset.univ.filter (fun q : Fin N => 0 < (zOmega z₂) q)).card)
      (zOmega z₁) (zOmega z₂)
      (fun q => by
        dsimp [zOmega]; split_ifs
        · exact hz₁_simp.1 q
        · exact le_rfl)
      (fun q => by
        dsimp [zOmega]; split_ifs
        · exact hz₂_simp.1 q
        · exact le_rfl)
      (fun q hq => by
        dsimp [zOmega]; split_ifs with hge
        · refine hz₁_simp.2.2 q fun hqt => hq (Finset.mem_filter.mpr ⟨hqt, hge⟩)
        · rfl)
      (fun q hq => by
        dsimp [zOmega]; split_ifs with hge
        · refine hz₂_simp.2.2 q fun hqt => hq (Finset.mem_filter.mpr ⟨hqt, hge⟩)
        · rfl)
      hOmegaCombEq rfl
  rw [hSplit z₁, hSplit z₂, hzBdry_eq, hzOmega_eq]


theorem fc1sb_cramer_facet_mult_and_bdry_bij : ∀ (K₁ : ZHCombMan3) (f_minus₁ : Finset (Fin K₁.n))
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ f : Finset (Fin K₁.n), f.card = 3 → (∃ t ∈ K₁.tets, f ⊆ zhTetFinset t) →
        (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      K₁.isBdryFace f_minus₁ →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1sbIotaRef K₁ M_grid ℒ
      let f_minus_K' := fc1sbFMinus K₁ f_minus₁ M_grid ℒ
      (K'.tets.map zhTetFinset).Nodup →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      (∀ v' : Fin K'.n,
        (∀ i : Fin K₁.n, 0 ≤ fc1sbVertPt K₁ M_grid ℒ v' i) ∧
        (∑ i : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ v' i = 1)) →
      (∀ (z : Fin K'.n → ℝ) (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁),
        ι_ref z b = z (fc1sbEmbBdry K₁ M_grid ℒ b hb)) →
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
          ∃ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
            w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) ∧
        (∀ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
          (zhTetFinset t').card = 4 ∧
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t) ∧
          det3Vec
            (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.1) -
              fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
            (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.1) -
              fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1))
            (fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.2.2.2) -
              fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ t'.1)) ≠ 0)) →
      (∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2) ∧
      ι_ref '' K'.bdryCarrier = K₁.bdryCarrier ∧
      K'.isBdryFace f_minus_K' ∧
      zhSimplexCarrier K'.n f_minus_K' ⊆ K'.bdryCarrier ∧
      ι_ref '' zhSimplexCarrier K'.n f_minus_K' = zhSimplexCarrier K₁.n f_minus₁ ∧
      (∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ↔
          ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
            ι_ref '' zhSimplexCarrier K'.n f' = zhSimplexCarrier K₁.n f) ∧
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ∃ b ∈ fc1sbBdryVerts K₁, ι_ref (Pi.single v' 1) = Pi.single b 1) :=
by
  intro K₁ f_minus₁ δ_mesh M_grid ℒ hNodup_K₁ hCard4_K₁ hMult_K₁ hf_minus₁ hGlue
    K' ι_ref f_minus_K' hNodup_K' hInj_ref hImg_ref hVertSimp hBdryReadout hLocalEmit

  have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i; fin_cases i <;> decide

  have hFin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
    intro r; fin_cases r <;> decide

  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    rcases hFin3 i with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    simp [BraidClosure.mkR3]

  have hCard3Le : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card ≤ 3 := by
    intro α _ a b c
    calc ({a, b, c} : Finset α).card
        ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hCard4Distinct : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c, d} : Finset α).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro α _ a b c d h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; subst h
      have heq : ({a, a, c, d} : Finset α) = {a, c, d} := by ext x; simp
      have hle := hCard3Le a c d; rw [← heq, h4] at hle; omega
    · intro h; subst h
      have heq : ({a, b, a, d} : Finset α) = {a, b, d} := by ext x; simp; tauto
      have hle := hCard3Le a b d; rw [← heq, h4] at hle; omega
    · intro h; subst h
      have heq : ({a, b, c, a} : Finset α) = {a, b, c} := by ext x; simp; tauto
      have hle := hCard3Le a b c; rw [← heq, h4] at hle; omega
    · intro h; subst h
      have heq : ({a, b, b, d} : Finset α) = {a, b, d} := by ext x; simp
      have hle := hCard3Le a b d; rw [← heq, h4] at hle; omega
    · intro h; subst h
      have heq : ({a, b, c, b} : Finset α) = {a, b, c} := by ext x; simp; tauto
      have hle := hCard3Le a b c; rw [← heq, h4] at hle; omega
    · intro h; subst h
      have heq : ({a, b, c, c} : Finset α) = {a, b, c} := by ext x; simp
      have hle := hCard3Le a b c; rw [← heq, h4] at hle; omega

  have hSum4 : ∀ {α : Type} [DecidableEq α] {M : Type} [AddCommMonoid M]
      (a b c d : α) (g : α → M),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
      (∑ x ∈ ({a, b, c, d} : Finset α), g x) = g a + g b + g c + g d := by
    rintro α _ M _ a b c d g ⟨hab, hac, had, hbc, hbd, hcd⟩
    have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
    have hb : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
    have hc : c ∉ ({d} : Finset α) := by simp [hcd]
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
    abel

  
  
  
  have hSlotMem : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (r : Fin 4),
      fc1sbTetSlot t r ∈ zhTetFinset t := by
    intro n t r
    rcases hFin4 r with rfl | rfl | rfl | rfl <;> simp [fc1sbTetSlot, zhTetFinset]

  have hSlotSurj : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (j : Fin n),
      j ∈ zhTetFinset t → ∃ r : Fin 4, fc1sbTetSlot t r = j := by
    intro n t j hj
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

  have hStdBaryReadout : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      ∀ w ∈ zhSimplexCarrier n (zhTetFinset t), ∀ r : Fin 4,
        fc1sbStdBary (fc1sbTetCoordProj t w) r = w (fc1sbTetSlot t r) := by
    intro n t h4 w hw r
    have h4' : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 4 := h4
    have hdist := hCard4Distinct t.1 t.2.1 t.2.2.1 t.2.2.2 h4'
    have hsum_sub : ∑ i ∈ zhTetFinset t, w i = 1 := by
      calc ∑ i ∈ zhTetFinset t, w i
          = ∑ i : Fin n, w i :=
            Finset.sum_subset (Finset.subset_univ (zhTetFinset t)) (fun i _ hi => hw.2.2 i hi)
        _ = 1 := hw.2.1
    change ∑ i ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)), w i = 1 at hsum_sub
    rw [hSum4 t.1 t.2.1 t.2.2.1 t.2.2.2 w hdist] at hsum_sub
    have hproj : fc1sbTetCoordProj t w = BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2) := rfl
    have hc := hMkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
    rcases hFin4 r with rfl | rfl | rfl | rfl
    · change 1 - (fc1sbTetCoordProj t w) 0 - (fc1sbTetCoordProj t w) 1 -
          (fc1sbTetCoordProj t w) 2 = w t.1
      rw [hproj, hc.1, hc.2.1, hc.2.2]
      linarith
    · change (fc1sbTetCoordProj t w) 0 = w t.2.1
      rw [hproj, hc.1]
    · change (fc1sbTetCoordProj t w) 1 = w t.2.2.1
      rw [hproj, hc.2.1]
    · change (fc1sbTetCoordProj t w) 2 = w t.2.2.2
      rw [hproj, hc.2.2]

  have hProjInjOn : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      Set.InjOn (fc1sbTetCoordProj t) (zhSimplexCarrier n (zhTetFinset t)) := by
    intro n t h4 w₁ hw₁ w₂ hw₂ hEq
    funext j
    by_cases hj : j ∈ zhTetFinset t
    · obtain ⟨r, rfl⟩ := hSlotSurj t j hj
      calc w₁ (fc1sbTetSlot t r)
          = fc1sbStdBary (fc1sbTetCoordProj t w₁) r := (hStdBaryReadout t h4 w₁ hw₁ r).symm
        _ = fc1sbStdBary (fc1sbTetCoordProj t w₂) r := by rw [hEq]
        _ = w₂ (fc1sbTetSlot t r) := hStdBaryReadout t h4 w₂ hw₂ r
    · rw [hw₁.2.2 j hj, hw₂.2.2 j hj]

  have hDetMul : ∀ (B₁ B₂ B₃ u₁ u₂ u₃ : R3),
      det3Vec (u₁ 0 • B₁ + u₁ 1 • B₂ + u₁ 2 • B₃)
              (u₂ 0 • B₁ + u₂ 1 • B₂ + u₂ 2 • B₃)
              (u₃ 0 • B₁ + u₃ 1 • B₂ + u₃ 2 • B₃) =
        det3Vec B₁ B₂ B₃ * det3Vec u₁ u₂ u₃ := by
    intro B₁ B₂ B₃ u₁ u₂ u₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetSubset4 : ∀ {α : Type} [DecidableEq α] (x : α → R3)
      (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : α),
      ({a₀, a₁, a₂, a₃} : Finset α) ⊆ {b₀, b₁, b₂, b₃} →
      det3Vec (x a₁ - x a₀) (x a₂ - x a₀) (x a₃ - x a₀) ≠ 0 →
      det3Vec (x b₁ - x b₀) (x b₂ - x b₀) (x b₃ - x b₀) ≠ 0 := by
    intro α _ x a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ hsub hne
    let B₁ : R3 := x b₁ - x b₀
    let B₂ : R3 := x b₂ - x b₀
    let B₃ : R3 := x b₃ - x b₀
    have hInSpan : ∀ q ∈ ({b₀, b₁, b₂, b₃} : Finset α),
        ∃ c : R3, x q - x b₀ = c 0 • B₁ + c 1 • B₂ + c 2 • B₃ := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine ⟨0, hR3_ext ?_ ?_ ?_⟩ <;>
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul] <;> ring
      · refine ⟨BraidClosure.mkR3 1 0 0, hR3_ext ?_ ?_ ?_⟩ <;>
          simp only [B₁, B₂, B₃, BraidClosure.mkR3, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul] <;> norm_num
      · refine ⟨BraidClosure.mkR3 0 1 0, hR3_ext ?_ ?_ ?_⟩ <;>
          simp only [B₁, B₂, B₃, BraidClosure.mkR3, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul] <;> norm_num
      · refine ⟨BraidClosure.mkR3 0 0 1, hR3_ext ?_ ?_ ?_⟩ <;>
          simp only [B₁, B₂, B₃, BraidClosure.mkR3, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul] <;> norm_num
    obtain ⟨c₀, hc₀⟩ := hInSpan a₀ (hsub (by simp))
    obtain ⟨c₁, hc₁⟩ := hInSpan a₁ (hsub (by simp))
    obtain ⟨c₂, hc₂⟩ := hInSpan a₂ (hsub (by simp))
    obtain ⟨c₃, hc₃⟩ := hInSpan a₃ (hsub (by simp))
    let u₁ : R3 := c₁ - c₀
    let u₂ : R3 := c₂ - c₀
    let u₃ : R3 := c₃ - c₀
    have hd₁ : x a₁ - x a₀ = u₁ 0 • B₁ + u₁ 1 • B₂ + u₁ 2 • B₃ := by
      have hsub_eq : x a₁ - x a₀ = (x a₁ - x b₀) - (x a₀ - x b₀) := by abel
      rw [hsub_eq, hc₁, hc₀]
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [u₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hd₂ : x a₂ - x a₀ = u₂ 0 • B₁ + u₂ 1 • B₂ + u₂ 2 • B₃ := by
      have hsub_eq : x a₂ - x a₀ = (x a₂ - x b₀) - (x a₀ - x b₀) := by abel
      rw [hsub_eq, hc₂, hc₀]
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [u₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hd₃ : x a₃ - x a₀ = u₃ 0 • B₁ + u₃ 1 • B₂ + u₃ 2 • B₃ := by
      have hsub_eq : x a₃ - x a₀ = (x a₃ - x b₀) - (x a₀ - x b₀) := by abel
      rw [hsub_eq, hc₃, hc₀]
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    intro hZero
    apply hne
    rw [hd₁, hd₂, hd₃, hDetMul, hZero, zero_mul]

  have hDetCollinear : ∀ (u w : R3) (s₁ s₂ : ℝ), det3Vec (s₁ • u) (s₂ • u) w = 0 := by
    intro u w s₁ s₂
    simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetLin3 : ∀ (e₁ e₂ v : R3) (c₁ c₂ c₃ : ℝ),
      det3Vec e₁ e₂ (c₁ • e₁ + c₂ • e₂ + c₃ • v) = c₃ * det3Vec e₁ e₂ v := by
    intro e₁ e₂ v c₁ c₂ c₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hCramerDecomp : ∀ (y₀ y₁ y₂ z₁ z₂ : R3),
      det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) ≠ 0 →
      ∃ (α₀ α₁ α₂ : ℝ),
        let γ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀) /
                 det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀)
        α₀ + α₁ + α₂ + γ = 1 ∧
        z₂ = α₀ • y₀ + α₁ • y₁ + α₂ • y₂ + γ • z₁ := by
    intro y₀ y₁ y₂ z₁ z₂ hD₁
    let e₁ : R3 := y₁ - y₀
    let e₂ : R3 := y₂ - y₀
    let v₁ : R3 := z₁ - y₀
    let v₂ : R3 := z₂ - y₀
    let D₁ : ℝ := det3Vec e₁ e₂ v₁
    let D₂ : ℝ := det3Vec e₁ e₂ v₂
    have hPoly : ∀ i : Fin 3,
        D₁ * v₂ i =
          det3Vec v₂ e₂ v₁ * e₁ i +
          det3Vec e₁ v₂ v₁ * e₂ i +
          D₂ * v₁ i := by
      intro i
      rcases hFin3 i with rfl | rfl | rfl <;> simp only [D₁, D₂, det3Vec] <;> ring
    let α₁ : ℝ := det3Vec v₂ e₂ v₁ / D₁
    let α₂ : ℝ := det3Vec e₁ v₂ v₁ / D₁
    let γ : ℝ := D₂ / D₁
    let α₀ : ℝ := 1 - α₁ - α₂ - γ
    refine ⟨α₀, α₁, α₂, ?_, ?_⟩
    · change α₀ + α₁ + α₂ + γ = 1
      dsimp [α₀]
      ring
    · change z₂ = α₀ • y₀ + α₁ • y₁ + α₂ • y₂ + γ • z₁
      have hMul1 : D₁ * α₁ = det3Vec v₂ e₂ v₁ := mul_div_cancel₀ _ hD₁
      have hMul2 : D₁ * α₂ = det3Vec e₁ v₂ v₁ := mul_div_cancel₀ _ hD₁
      have hMul3 : D₁ * γ = D₂ := mul_div_cancel₀ _ hD₁
      have hCoord : ∀ i : Fin 3, z₂ i = (α₀ • y₀ + α₁ • y₁ + α₂ • y₂ + γ • z₁) i := by
        intro i
        apply mul_left_cancel₀ hD₁
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have he₁ : e₁ i = y₁ i - y₀ i := rfl
        have he₂ : e₂ i = y₂ i - y₀ i := rfl
        have hv₁ : v₁ i = z₁ i - y₀ i := rfl
        have hv₂ : v₂ i = z₂ i - y₀ i := rfl
        have hp := hPoly i
        rw [he₁, he₂, hv₁, hv₂] at hp
        calc D₁ * z₂ i
            = D₁ * y₀ i + D₁ * (z₂ i - y₀ i) := by ring
          _ = D₁ * y₀ i +
              (det3Vec v₂ e₂ v₁ * (y₁ i - y₀ i) +
               det3Vec e₁ v₂ v₁ * (y₂ i - y₀ i) +
               D₂ * (z₁ i - y₀ i)) := by rw [hp]
          _ = D₁ * y₀ i +
              ((D₁ * α₁) * (y₁ i - y₀ i) +
               (D₁ * α₂) * (y₂ i - y₀ i) +
               (D₁ * γ) * (z₁ i - y₀ i)) := by rw [← hMul1, ← hMul2, ← hMul3]
          _ = D₁ * (α₀ * y₀ i + α₁ * y₁ i + α₂ * y₂ i + γ * z₁ i) := by
              dsimp [α₀]; ring
      exact hR3_ext (hCoord 0) (hCoord 1) (hCoord 2)

  have hSameSideWitness : ∀ (y₀ y₁ y₂ z₁ z₂ : R3),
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
    intro y₀ y₁ y₂ z₁ z₂ hPos
    let D₁ : ℝ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀)
    let D₂ : ℝ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀)
    have hD₁ : D₁ ≠ 0 := by
      intro h0
      have h0' : D₁ * D₂ = 0 := by rw [h0, zero_mul]
      linarith [show 0 < D₁ * D₂ from hPos]
    obtain ⟨α₀, α₁, α₂, hα_sum, hz₂⟩ := hCramerDecomp y₀ y₁ y₂ z₁ z₂ hD₁
    let γ : ℝ := D₂ / D₁
    have hD₁γ : D₁ * γ = D₂ := mul_div_cancel₀ D₂ hD₁
    have hSqPos : 0 < D₁ * D₁ := mul_self_pos.mpr hD₁
    have hγ_pos : 0 < γ := by
      have hprod : (D₁ * D₁) * γ = D₁ * D₂ := by
        calc (D₁ * D₁) * γ = D₁ * (D₁ * γ) := by ring
          _ = D₁ * D₂ := by rw [hD₁γ]
      have hpos' : 0 < (D₁ * D₁) * γ := by rw [hprod]; exact hPos
      nlinarith
    let M : ℝ := 1 + |α₀| + |α₁| + |α₂|
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]; linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
    have h6M_pos : 0 < 6 * M := by linarith
    let ε : ℝ := 1 / (6 * M)
    have hε_pos : 0 < ε := div_pos one_pos h6M_pos
    have hε_mul : ε * (6 * M) = 1 := div_mul_cancel₀ 1 (ne_of_gt h6M_pos)
    have hε_le : ε ≤ 1 / 6 := by nlinarith
    have hεM : ε * M = 1 / 6 := by linarith
    have hCoordNonneg : ∀ c : ℝ, |c| ≤ M → 0 ≤ (1 - ε) / 3 + ε * c := by
      intro c hc
      have hneg : -M ≤ c := neg_le_of_abs_le hc
      have hmul : ε * (-M) ≤ ε * c := mul_le_mul_of_nonneg_left hneg (le_of_lt hε_pos)
      linarith
    let lam₁ : Fin 4 → ℝ := fun j =>
      if j = 0 then (1 - ε) / 3 + ε * α₀
      else if j = 1 then (1 - ε) / 3 + ε * α₁
      else if j = 2 then (1 - ε) / 3 + ε * α₂
      else ε * γ
    let lam₂ : Fin 4 → ℝ := fun j =>
      if j = 3 then ε else (1 - ε) / 3
    refine ⟨lam₁, lam₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rcases hFin4 j with rfl | rfl | rfl | rfl
      · change 0 ≤ (1 - ε) / 3 + ε * α₀
        exact hCoordNonneg α₀ (by dsimp [M]; linarith [abs_nonneg α₁, abs_nonneg α₂])
      · change 0 ≤ (1 - ε) / 3 + ε * α₁
        exact hCoordNonneg α₁ (by dsimp [M]; linarith [abs_nonneg α₀, abs_nonneg α₂])
      · change 0 ≤ (1 - ε) / 3 + ε * α₂
        exact hCoordNonneg α₂ (by dsimp [M]; linarith [abs_nonneg α₀, abs_nonneg α₁])
      · change 0 ≤ ε * γ
        exact mul_nonneg (le_of_lt hε_pos) (le_of_lt hγ_pos)
    · rw [Fin.sum_univ_four]
      have h0 : lam₁ 0 = (1 - ε) / 3 + ε * α₀ := rfl
      have h1 : lam₁ 1 = (1 - ε) / 3 + ε * α₁ := rfl
      have h2 : lam₁ 2 = (1 - ε) / 3 + ε * α₂ := rfl
      have h3 : lam₁ 3 = ε * γ := rfl
      rw [h0, h1, h2, h3]
      have hsum' : α₀ + α₁ + α₂ + γ = 1 := hα_sum
      nlinarith
    · intro j
      rcases hFin4 j with rfl | rfl | rfl | rfl
      · change 0 ≤ (1 - ε) / 3; linarith
      · change 0 ≤ (1 - ε) / 3; linarith
      · change 0 ≤ (1 - ε) / 3; linarith
      · change 0 ≤ ε; linarith
    · rw [Fin.sum_univ_four]
      have h0 : lam₂ 0 = (1 - ε) / 3 := rfl
      have h1 : lam₂ 1 = (1 - ε) / 3 := rfl
      have h2 : lam₂ 2 = (1 - ε) / 3 := rfl
      have h3 : lam₂ 3 = ε := rfl
      rw [h0, h1, h2, h3]
      ring
    · exact hε_pos
    · have hl10 : lam₁ 0 = (1 - ε) / 3 + ε * α₀ := rfl
      have hl11 : lam₁ 1 = (1 - ε) / 3 + ε * α₁ := rfl
      have hl12 : lam₁ 2 = (1 - ε) / 3 + ε * α₂ := rfl
      have hl13 : lam₁ 3 = ε * γ := rfl
      have hl20 : lam₂ 0 = (1 - ε) / 3 := rfl
      have hl21 : lam₂ 1 = (1 - ε) / 3 := rfl
      have hl22 : lam₂ 2 = (1 - ε) / 3 := rfl
      have hl23 : lam₂ 3 = ε := rfl
      rw [hl10, hl11, hl12, hl13, hl20, hl21, hl22, hl23, hz₂]
      refine hR3_ext ?_ ?_ ?_ <;>
        simp only [γ, D₁, D₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hOppSlotSign : ∀ (r_opp : Fin 4) (y₀ y₁ y₂ z₁ z₂ : R3),
      fc1sbStdBary y₀ r_opp = 0 →
      fc1sbStdBary y₁ r_opp = 0 →
      fc1sbStdBary y₂ r_opp = 0 →
      0 ≤ fc1sbStdBary z₁ r_opp →
      0 ≤ fc1sbStdBary z₂ r_opp →
      det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) ≠ 0 →
      det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀) ≠ 0 →
      0 < det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀) *
          det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀) := by
    intro r_opp y₀ y₁ y₂ z₁ z₂ hy₀ hy₁ hy₂ hz₁_ge hz₂_ge hD₁ hD₂
    have hZeroDet : ∀ z : R3, fc1sbStdBary z r_opp = 0 →
        det3Vec (y₁ - y₀) (y₂ - y₀) (z - y₀) = 0 := by
      intro z hz
      rcases hFin4 r_opp with rfl | rfl | rfl | rfl
      · have hy₀' : 1 - y₀ 0 - y₀ 1 - y₀ 2 = 0 := hy₀
        have hy₁' : 1 - y₁ 0 - y₁ 1 - y₁ 2 = 0 := hy₁
        have hy₂' : 1 - y₂ 0 - y₂ 1 - y₂ 2 = 0 := hy₂
        have hz' : 1 - z 0 - z 1 - z 2 = 0 := hz
        have eq0 : y₀ 0 = 1 - y₀ 1 - y₀ 2 := by linarith
        have eq1 : y₁ 0 = 1 - y₁ 1 - y₁ 2 := by linarith
        have eq2 : y₂ 0 = 1 - y₂ 1 - y₂ 2 := by linarith
        have eqz : z 0 = 1 - z 1 - z 2 := by linarith
        simp only [det3Vec, PiLp.sub_apply]
        rw [eq0, eq1, eq2, eqz]
        ring
      · have hy₀' : y₀ 0 = 0 := hy₀
        have hy₁' : y₁ 0 = 0 := hy₁
        have hy₂' : y₂ 0 = 0 := hy₂
        have hz' : z 0 = 0 := hz
        simp only [det3Vec, PiLp.sub_apply, hy₀', hy₁', hy₂', hz']
        ring
      · have hy₀' : y₀ 1 = 0 := hy₀
        have hy₁' : y₁ 1 = 0 := hy₁
        have hy₂' : y₂ 1 = 0 := hy₂
        have hz' : z 1 = 0 := hz
        simp only [det3Vec, PiLp.sub_apply, hy₀', hy₁', hy₂', hz']
        ring
      · have hy₀' : y₀ 2 = 0 := hy₀
        have hy₁' : y₁ 2 = 0 := hy₁
        have hy₂' : y₂ 2 = 0 := hy₂
        have hz' : z 2 = 0 := hz
        simp only [det3Vec, PiLp.sub_apply, hy₀', hy₁', hy₂', hz']
        ring
    have hz₁_pos : 0 < fc1sbStdBary z₁ r_opp :=
      lt_of_le_of_ne hz₁_ge (fun h => hD₁ (hZeroDet z₁ h.symm))
    have hz₂_pos : 0 < fc1sbStdBary z₂ r_opp :=
      lt_of_le_of_ne hz₂_ge (fun h => hD₂ (hZeroDet z₂ h.symm))
    obtain ⟨α₀, α₁, α₂, hα_sum, hz₂_eq⟩ := hCramerDecomp y₀ y₁ y₂ z₁ z₂ hD₁
    let D₁ : ℝ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₁ - y₀)
    let D₂ : ℝ := det3Vec (y₁ - y₀) (y₂ - y₀) (z₂ - y₀)
    let γ : ℝ := D₂ / D₁
    have hAffBary : fc1sbStdBary z₂ r_opp =
        α₀ * fc1sbStdBary y₀ r_opp + α₁ * fc1sbStdBary y₁ r_opp +
        α₂ * fc1sbStdBary y₂ r_opp + γ * fc1sbStdBary z₁ r_opp := by
      rw [hz₂_eq]
      have hsum' : α₀ + α₁ + α₂ + γ = 1 := hα_sum
      rcases hFin4 r_opp with rfl | rfl | rfl | rfl
      · dsimp [fc1sbStdBary]
        simp only [γ, D₁, D₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      · dsimp [fc1sbStdBary]
        simp only [γ, D₁, D₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · dsimp [fc1sbStdBary]
        simp only [γ, D₁, D₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · dsimp [fc1sbStdBary]
        simp only [γ, D₁, D₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hy₀, hy₁, hy₂] at hAffBary
    have hγ_bary : fc1sbStdBary z₂ r_opp = γ * fc1sbStdBary z₁ r_opp := by linarith
    have hγ_pos : 0 < γ := by nlinarith
    have hD₁γ : D₁ * γ = D₂ := mul_div_cancel₀ D₂ hD₁
    have hSqPos : 0 < D₁ * D₁ := mul_self_pos.mpr hD₁
    have hprod : (D₁ * D₁) * γ = D₁ * D₂ := by
      calc (D₁ * D₁) * γ = D₁ * (D₁ * γ) := by ring
        _ = D₁ * D₂ := by rw [hD₁γ]
    nlinarith

  
  
  
  let pPt : Fin K'.n → (Fin K₁.n → ℝ) := fc1sbVertPt K₁ M_grid ℒ
  let emitTet : (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → t ∈ K₁.tets →
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    fun t ht => fc1sbEmitTet K₁ M_grid ℒ t ht

  have hLocalEmit' : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        ∃ t' ∈ emitTet t ht, w ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t')) ∧
      (∀ t' ∈ emitTet t ht,
        (zhTetFinset t').card = 4 ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t) ∧
        det3Vec
          (fc1sbTetCoordProj t (pPt t'.2.1) - fc1sbTetCoordProj t (pPt t'.1))
          (fc1sbTetCoordProj t (pPt t'.2.2.1) - fc1sbTetCoordProj t (pPt t'.1))
          (fc1sbTetCoordProj t (pPt t'.2.2.2) - fc1sbTetCoordProj t (pPt t'.1)) ≠ 0) :=
    hLocalEmit

  have hSingleSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {q : Fin n},
      q ∈ s → (Pi.single q (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s q hq
    refine ⟨?_, Fintype.sum_pi_single' q (1 : ℝ), ?_⟩
    · intro i
      by_cases h : i = q
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · intro i hi
      have hne : i ≠ q := fun h => hi (h ▸ hq)
      rw [Pi.single_eq_of_ne hne]

  have hRefSingle : ∀ q : Fin K'.n,
      ι_ref (Pi.single q 1) = fc1sbVertPt K₁ M_grid ℒ q := by
    intro q
    change (∑ v : Fin K'.n, ((Pi.single q (1 : ℝ) : Fin K'.n → ℝ) v) • fc1sbVertPt K₁ M_grid ℒ v) = _
    rw [Finset.sum_eq_single q]
    · simp
    · intro v _ hvq
      rw [Pi.single_eq_of_ne hvq, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ q) h

  have hCentroidVal : ∀ {n : ℕ} (g : Finset (Fin n)) (i : Fin n),
      ((1 / 3 : ℝ) • ∑ q ∈ g, (Pi.single q (1 : ℝ) : Fin n → ℝ)) i =
        if i ∈ g then (1 / 3 : ℝ) else 0 := by
    intro n g i
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases hi : i ∈ g
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro q _ hqi
        rw [Pi.single_eq_of_ne (Ne.symm hqi)]
      · intro h
        exact absurd hi h
    · rw [if_neg hi, Finset.sum_eq_zero, mul_zero]
      intro q hq
      have hne : i ≠ q := fun h => hi (h ▸ hq)
      rw [Pi.single_eq_of_ne hne]

  have hCentroidSimp : ∀ {n : ℕ} {g s : Finset (Fin n)},
      g.card = 3 → g ⊆ s →
      ((1 / 3 : ℝ) • ∑ q ∈ g, (Pi.single q (1 : ℝ) : Fin n → ℝ)) ∈ zhSimplexCarrier n s := by
    intro n g s hg3 hgs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hCentroidVal]
      split_ifs <;> norm_num
    · simp_rw [hCentroidVal g]
      have hsub :
          (∑ i ∈ g, (if i ∈ g then (1 / 3 : ℝ) else 0)) =
            ∑ i : Fin n, (if i ∈ g then (1 / 3 : ℝ) else 0) :=
        Finset.sum_subset (Finset.subset_univ g) (fun i _ hi => if_neg hi)
      rw [← hsub]
      have hconst : (∑ i ∈ g, (if i ∈ g then (1 / 3 : ℝ) else 0)) = ∑ _i ∈ g, (1 / 3 : ℝ) :=
        Finset.sum_congr rfl (fun i hi => if_pos hi)
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hg3]
      norm_num
    · intro i hi
      rw [hCentroidVal, if_neg (fun hig => hi (hgs hig))]

  have hEmitMemK' : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n} (ht : t ∈ K₁.tets)
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t' ∈ emitTet t ht → t' ∈ K'.tets := by
    intro t ht t' ht'
    change t' ∈ K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2)
    exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'⟩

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

  have hListSumSingle : ∀ {α : Type} (L : List α) (g : α → ℕ) (a : α),
      L.Nodup → a ∈ L → (∀ x ∈ L, x ≠ a → g x = 0) → (L.map g).sum = g a := by
    intro α L g a hnd ha hzero
    induction L with
    | nil => cases ha
    | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hays
      · have h0 : (ys.map g).sum = 0 := List.sum_eq_zero (by
          intro v hv
          rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
          exact hzero x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx)))
        omega
      · have hy0 : g y = 0 := hzero y List.mem_cons_self (fun h => hnd.1 (h ▸ hays))
        rw [hy0, zero_add]
        exact ih hnd.2 hays (fun x hx hxa => hzero x (List.mem_cons_of_mem _ hx) hxa)

  have hFilterLenEqSum : ∀ {α : Type} (L : List α) (p : α → Bool),
      (L.map (fun a => if p a then (1 : ℕ) else 0)).sum = (L.filter p).length := by
    intro α L p
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons]
      cases hpa : p a <;> simp [List.filter_cons, hpa, ih] <;> omega

  have hNodup_tets_K₁ : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K₁
  have hNodup_attach_K₁ : K₁.tets.attach.Nodup := List.nodup_attach.mpr hNodup_tets_K₁
  have hNodup_tets_K' : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K'
  have hEmitNodup : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      (emitTet t ht).Nodup := by
    intro t ht
    have hfl : (K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2)).Nodup :=
      hNodup_tets_K'
    exact (List.nodup_flatMap.mp hfl).1 ⟨t, ht⟩ (List.mem_attach _ _)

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
    intro f' hf'3 ⟨t'₀, ht'₀_K', hf'_sub0⟩
    dsimp only
    let c_f' : Fin K'.n → ℝ :=
      (1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)
    let w_star : Fin K₁.n → ℝ := ι_ref c_f'
    have hc_f'_mem0 : c_f' ∈ zhSimplexCarrier K'.n (zhTetFinset t'₀) :=
      hCentroidSimp hf'3 hf'_sub0
    have hc_f'_carr : c_f' ∈ K'.carrier := ⟨t'₀, ht'₀_K', hc_f'_mem0⟩

    
    have hSubIffWStar : ∀ t' ∈ K'.tets,
        f' ⊆ zhTetFinset t' ↔ w_star ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') := by
      intro t' ht'
      constructor
      · intro hsub
        exact ⟨c_f', hCentroidSimp hf'3 hsub, rfl⟩
      · rintro ⟨z', hz', hz'_eq⟩
        have hz'_carr : z' ∈ K'.carrier := ⟨t', ht', hz'⟩
        have hz'_eq_c : z' = c_f' := hInj_ref hz'_carr hc_f'_carr hz'_eq
        intro q hq
        by_contra hq_not
        have hzq0 : z' q = 0 := hz'.2.2 q hq_not
        have hcq : c_f' q = 1 / 3 := by
          change ((1 / 3 : ℝ) • ∑ r ∈ f', (Pi.single r (1 : ℝ) : Fin K'.n → ℝ)) q = 1 / 3
          rw [hCentroidVal, if_pos hq]
        rw [hz'_eq_c, hcq] at hzq0
        norm_num at hzq0

    
    have ht'₀_flat : t'₀ ∈ K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2) := ht'₀_K'
    rcases List.mem_flatMap.mp ht'₀_flat with ⟨⟨t₀, ht₀⟩, _, ht'₀_emit⟩
    dsimp only at ht'₀_emit
    have hw_star_t₀ : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
      ((hLocalEmit' t₀ ht₀).2 t'₀ ht'₀_emit).2.1 ⟨c_f', hc_f'_mem0, rfl⟩

    
    obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hf'_eq⟩ := Finset.card_eq_three.mp hf'3
    have hw_star_sum3 : w_star = (1 / 3 : ℝ) • (pPt q₀ + pPt q₁ + pPt q₂) := by
      have hsum3 : (∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)) =
          Pi.single q₀ 1 + Pi.single q₁ 1 + Pi.single q₂ 1 := by
        rw [hf'_eq]
        have h0 : q₀ ∉ ({q₁, q₂} : Finset (Fin K'.n)) := by simp [hq01, hq02]
        have h1 : q₁ ∉ ({q₂} : Finset (Fin K'.n)) := by simp [hq12]
        rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
        abel
      change ι_ref ((1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)) = _
      rw [hsum3, map_smul, map_add, map_add, hRefSingle, hRefSingle, hRefSingle]

    
    let σ : Finset (Fin K₁.n) :=
      @Finset.filter (Fin K₁.n) (fun j => 0 < w_star j) (Classical.decPred _) Finset.univ
    have hσ_mem : ∀ j : Fin K₁.n, j ∈ σ ↔ 0 < w_star j := by
      intro j
      exact ⟨fun h => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h |>.2,
             fun h => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ j, h⟩⟩
    have hσ_sub_t₀ : σ ⊆ zhTetFinset t₀ := by
      intro j hj
      have hpos : 0 < w_star j := (hσ_mem j).mp hj
      by_contra hj_not
      linarith [hw_star_t₀.2.2 j hj_not]
    have hσ_card_le4 : σ.card ≤ 4 := by
      calc σ.card ≤ (zhTetFinset t₀).card := Finset.card_le_card hσ_sub_t₀
        _ = 4 := hCard4_K₁ t₀ ht₀
    have hZeroOutσ : ∀ j : Fin K₁.n, j ∉ σ →
        w_star j = 0 ∧ pPt q₀ j = 0 ∧ pPt q₁ j = 0 ∧ pPt q₂ j = 0 := by
      intro j hj
      have hnot_pos : ¬ (0 < w_star j) := fun h => hj ((hσ_mem j).mpr h)
      have hge0 : 0 ≤ w_star j := hw_star_t₀.1 j
      have hw0 : w_star j = 0 := le_antisymm (not_lt.mp hnot_pos) hge0
      have hp0 := (hVertSimp q₀).1 j
      have hp1 := (hVertSimp q₁).1 j
      have hp2 := (hVertSimp q₂).1 j
      have hw_eval : w_star j = (1 / 3 : ℝ) * (pPt q₀ j + pPt q₁ j + pPt q₂ j) := by
        rw [hw_star_sum3]; simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact ⟨hw0, by linarith, by linarith, by linarith⟩

    
    let xPt : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K'.n → R3 :=
      fun t q => fc1sbTetCoordProj t (pPt q)
    let detAt : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K'.n → ℝ :=
      fun t d => det3Vec (xPt t q₁ - xPt t q₀) (xPt t q₂ - xPt t q₀) (xPt t d - xPt t q₀)

    have hFourthVert : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
        (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t' ∈ emitTet t ht →
        f' ⊆ zhTetFinset t' →
        ∃ d : Fin K'.n,
          d ∈ zhTetFinset t' ∧ d ∉ f' ∧
          zhTetFinset t' = {q₀, q₁, q₂, d} ∧
          detAt t d ≠ 0 := by
      intro t ht t' ht' hsub
      obtain ⟨hcard4', _, hdet_t'⟩ := (hLocalEmit' t ht).2 t' ht'
      have hsdiff1 : (zhTetFinset t' \ f').card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hcard4', hf'3]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff1
      have hd_mem_sdiff : d ∈ zhTetFinset t' \ f' := by rw [hd_eq]; simp
      obtain ⟨hd_in, hd_not⟩ := Finset.mem_sdiff.mp hd_mem_sdiff
      have htet_eq : zhTetFinset t' = {q₀, q₁, q₂, d} := by
        ext x
        constructor
        · intro hx
          by_cases hxf : x ∈ f'
          · rw [hf'_eq] at hxf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxf ⊢
            rcases hxf with rfl | rfl | rfl <;> tauto
          · have hxd : x = d := by
              have hxs : x ∈ zhTetFinset t' \ f' := Finset.mem_sdiff.mpr ⟨hx, hxf⟩
              rw [hd_eq, Finset.mem_singleton] at hxs
              exact hxs
            subst hxd; simp
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hsub (by rw [hf'_eq]; simp)
          · exact hsub (by rw [hf'_eq]; simp)
          · exact hsub (by rw [hf'_eq]; simp)
          · exact hd_in
      have hsub_4 : ({t'.1, t'.2.1, t'.2.2.1, t'.2.2.2} : Finset (Fin K'.n)) ⊆ {q₀, q₁, q₂, d} := by
        rw [← htet_eq]; exact Finset.Subset.rfl
      have hdet_ne : detAt t d ≠ 0 :=
        show det3Vec (xPt t q₁ - xPt t q₀) (xPt t q₂ - xPt t q₀) (xPt t d - xPt t q₀) ≠ 0 from
          hDetSubset4 (xPt t) t'.1 t'.2.1 t'.2.2.1 t'.2.2.2 q₀ q₁ q₂ d hsub_4 hdet_t'
      exact ⟨d, hd_in, hd_not, htet_eq, hdet_ne⟩

    
    obtain ⟨d₀, hd₀_in, hd₀_not, htet_t'₀_eq, hdet_d₀⟩ :=
      hFourthVert t₀ ht₀ t'₀ ht'₀_emit hf'_sub0
    have hσ_card_3_or_4 : σ.card = 3 ∨ σ.card = 4 := by
      have hnot_le2 : ¬ (σ.card ≤ 2) := by
        intro hle2
        have hσ_ne : σ.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall0 : ∀ j : Fin K₁.n, w_star j = 0 := fun j =>
            (hZeroOutσ j (by rw [hempty]; exact Finset.notMem_empty j)).1
          have hsum0 : ∑ j : Fin K₁.n, w_star j = 0 :=
            Finset.sum_eq_zero (fun j _ => hall0 j)
          linarith [hw_star_t₀.2.1]
        obtain ⟨a, ha_σ⟩ := hσ_ne
        have herase_le1 : (σ.erase a).card ≤ 1 := by
          have hc := Finset.card_erase_of_mem ha_σ
          omega
        have hex_ab : ∃ b : Fin K₁.n, σ ⊆ {a, b} := by
          by_cases hne_er : (σ.erase a).Nonempty
          · obtain ⟨b, hb_er⟩ := hne_er
            refine ⟨b, ?_⟩
            intro x hx
            by_cases hxa : x = a
            · subst hxa; simp
            · have hx_er : x ∈ σ.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
              by_cases hxb : x = b
              · subst hxb; simp
              · exfalso
                have hpair_sub : ({b, x} : Finset (Fin K₁.n)) ⊆ σ.erase a := by
                  intro u hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl <;> assumption
                have hp2 : ({b, x} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair (Ne.symm hxb)
                have hle := Finset.card_le_card hpair_sub
                omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_er
            refine ⟨a, ?_⟩
            intro x hx
            by_cases hxa : x = a
            · subst hxa; simp
            · exfalso
              have hx_er : x ∈ σ.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
              rw [hne_er] at hx_er
              exact Finset.notMem_empty x hx_er
        obtain ⟨b, hσ_ab⟩ := hex_ab
        have hp_out_ab : ∀ q ∈ ([q₀, q₁, q₂] : List (Fin K'.n)), ∀ j : Fin K₁.n,
            j ∉ ({a, b} : Finset (Fin K₁.n)) → pPt q j = 0 := by
          intro q hq j hj_ab
          have hj_σ : j ∉ σ := fun hj => hj_ab (hσ_ab hj)
          have hz := hZeroOutσ j hj_σ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact hz.2.1
          · exact hz.2.2.1
          · exact hz.2.2.2
        by_cases hab : a = b
        · subst hab
          have hp_eq : ∀ q ∈ ([q₀, q₁, q₂] : List (Fin K'.n)), pPt q = Pi.single a 1 := by
            intro q hq
            have hsum_q : pPt q a = 1 := by
              calc pPt q a
                  = ∑ j ∈ ({a} : Finset (Fin K₁.n)), pPt q j := (Finset.sum_singleton _ _).symm
                _ = ∑ j : Fin K₁.n, pPt q j :=
                    Finset.sum_subset (Finset.subset_univ {a}) (fun j _ hj =>
                      hp_out_ab q hq j (by simpa using hj))
                _ = 1 := (hVertSimp q).2
            ext j
            by_cases hja : j = a
            · subst hja; simp [hsum_q]
            · rw [Pi.single_eq_of_ne hja]
              exact hp_out_ab q hq j (by simp [hja])
          have hq0_eq := hp_eq q₀ (by simp)
          have hq1_eq := hp_eq q₁ (by simp)
          have hx_eq : xPt t₀ q₁ - xPt t₀ q₀ = (0 : ℝ) • (0 : R3) := by
            dsimp [xPt]
            rw [hq0_eq, hq1_eq, sub_self, zero_smul]
          have hdet0 : detAt t₀ d₀ = 0 := by
            dsimp [detAt]
            have hx2_eq : xPt t₀ q₂ - xPt t₀ q₀ = (0 : ℝ) • (0 : R3) := by
              dsimp [xPt]
              rw [hq0_eq, hp_eq q₂ (by simp), sub_self, zero_smul]
            rw [hx_eq, hx2_eq]
            exact hDetCollinear 0 _ 0 0
          exact hdet_d₀ hdet0
        · have hp_seg : ∀ q ∈ ([q₀, q₁, q₂] : List (Fin K'.n)),
              pPt q = Pi.single a (1 : ℝ) +
                (pPt q b) • (Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ)) := by
            intro q hq
            have hsum_ab : pPt q a + pPt q b = 1 := by
              calc pPt q a + pPt q b
                  = ∑ j ∈ ({a, b} : Finset (Fin K₁.n)), pPt q j :=
                    (Finset.sum_pair hab).symm
                _ = ∑ j : Fin K₁.n, pPt q j :=
                    Finset.sum_subset (Finset.subset_univ {a, b}) (fun j _ hj =>
                      hp_out_ab q hq j hj)
                _ = 1 := (hVertSimp q).2
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            by_cases hja : j = a
            · subst hja
              rw [Pi.single_eq_same, Pi.single_eq_of_ne hab]
              linarith
            · by_cases hjb : j = b
              · subst hjb
                rw [Pi.single_eq_of_ne (Ne.symm hab), Pi.single_eq_same]
                ring
              · rw [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb,
                    hp_out_ab q hq j (by simp [hja, hjb])]
                ring
          let u_ab : R3 := fc1sbTetCoordProj t₀ (Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ))
          have hdiff_u : ∀ q ∈ ([q₀, q₁, q₂] : List (Fin K'.n)),
              xPt t₀ q - xPt t₀ q₀ = (pPt q b - pPt q₀ b) • u_ab := by
            intro q hq
            have hsub_p : pPt q - pPt q₀ =
                (pPt q b - pPt q₀ b) • (Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ)) := by
              conv_lhs => rw [hp_seg q hq, hp_seg q₀ (by simp)]
              ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            calc xPt t₀ q - xPt t₀ q₀
                = fc1sbTetCoordProj t₀ (pPt q - pPt q₀) := (map_sub _ _ _).symm
              _ = (pPt q b - pPt q₀ b) • u_ab := by rw [hsub_p, map_smul]
          have hdet0 : detAt t₀ d₀ = 0 := by
            dsimp [detAt]
            rw [hdiff_u q₁ (by simp), hdiff_u q₂ (by simp)]
            exact hDetCollinear u_ab _ _ _
          exact hdet_d₀ hdet0
      omega

    
    have hSameSideUniq : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
        (t'₁ t'₂ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (d₁ d₂ : Fin K'.n),
        t'₁ ∈ emitTet t ht →
        t'₂ ∈ emitTet t ht →
        d₁ ∉ f' → d₂ ∉ f' →
        zhTetFinset t'₁ = {q₀, q₁, q₂, d₁} →
        zhTetFinset t'₂ = {q₀, q₁, q₂, d₂} →
        0 < detAt t d₁ * detAt t d₂ →
        t'₁ = t'₂ := by
      intro t ht t'₁ t'₂ d₁ d₂ ht'₁ ht'₂ hd₁_not hd₂_not htet₁ htet₂ hPosProd
      obtain ⟨lam₁, lam₂, hlam₁_ge, hlam₁_sum, hlam₂_ge, hlam₂_sum, hlam₂_3_pos, hCombEq⟩ :=
        hSameSideWitness (xPt t q₀) (xPt t q₁) (xPt t q₂) (xPt t d₁) (xPt t d₂) hPosProd
      let mkComb : (Fin 4 → ℝ) → Fin K'.n → (Fin K'.n → ℝ) := fun lam d =>
        lam 0 • (Pi.single q₀ (1 : ℝ) : Fin K'.n → ℝ) +
        lam 1 • (Pi.single q₁ (1 : ℝ) : Fin K'.n → ℝ) +
        lam 2 • (Pi.single q₂ (1 : ℝ) : Fin K'.n → ℝ) +
        lam 3 • (Pi.single d (1 : ℝ) : Fin K'.n → ℝ)
      have hCombSimp : ∀ (lam : Fin 4 → ℝ) (d : Fin K'.n),
          (∀ j : Fin 4, 0 ≤ lam j) → (∑ j : Fin 4, lam j = 1) →
          mkComb lam d ∈ zhSimplexCarrier K'.n {q₀, q₁, q₂, d} := by
        intro lam d hge hsum
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [mkComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hps : ∀ q : Fin K'.n, 0 ≤ (Pi.single q (1 : ℝ) : Fin K'.n → ℝ) i := by
            intro q
            by_cases h : i = q
            · subst h; simp
            · rw [Pi.single_eq_of_ne h]
          exact add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg (hge 0) (hps q₀)) (mul_nonneg (hge 1) (hps q₁)))
            (mul_nonneg (hge 2) (hps q₂))) (mul_nonneg (hge 3) (hps d))
        · change ∑ i : Fin K'.n, (mkComb lam d) i = 1
          simp only [mkComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
          rw [← Fin.sum_univ_four]
          exact hsum
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hi0, hi1, hi2, hid⟩
          simp only [mkComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
            Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hid, mul_zero, add_zero]
      let z'₁ := mkComb lam₁ d₁
      let z'₂ := mkComb lam₂ d₂
      have hz'₁_mem : z'₁ ∈ zhSimplexCarrier K'.n (zhTetFinset t'₁) := by
        rw [htet₁]; exact hCombSimp lam₁ d₁ hlam₁_ge hlam₁_sum
      have hz'₂_mem : z'₂ ∈ zhSimplexCarrier K'.n (zhTetFinset t'₂) := by
        rw [htet₂]; exact hCombSimp lam₂ d₂ hlam₂_ge hlam₂_sum
      have hw₁_mem : ι_ref z'₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ((hLocalEmit' t ht).2 t'₁ ht'₁).2.1 ⟨z'₁, hz'₁_mem, rfl⟩
      have hw₂_mem : ι_ref z'₂ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        ((hLocalEmit' t ht).2 t'₂ ht'₂).2.1 ⟨z'₂, hz'₂_mem, rfl⟩
      have hProjEq : fc1sbTetCoordProj t (ι_ref z'₁) = fc1sbTetCoordProj t (ι_ref z'₂) := by
        have hexp : ∀ (lam : Fin 4 → ℝ) (d : Fin K'.n),
            fc1sbTetCoordProj t (ι_ref (mkComb lam d)) =
              lam 0 • xPt t q₀ + lam 1 • xPt t q₁ + lam 2 • xPt t q₂ + lam 3 • xPt t d := by
          intro lam d
          simp only [mkComb, map_add, map_smul, hRefSingle, xPt, pPt]
        rw [hexp lam₁ d₁, hexp lam₂ d₂]
        exact hCombEq
      have hRefEq : ι_ref z'₁ = ι_ref z'₂ :=
        hProjInjOn t (hCard4_K₁ t ht) hw₁_mem hw₂_mem hProjEq
      have hzEq : z'₁ = z'₂ :=
        hInj_ref ⟨t'₁, hEmitMemK' ht ht'₁, hz'₁_mem⟩
                 ⟨t'₂, hEmitMemK' ht ht'₂, hz'₂_mem⟩ hRefEq
      have hd₂_ne : d₂ ≠ q₀ ∧ d₂ ≠ q₁ ∧ d₂ ≠ q₂ := by
        rw [hf'_eq] at hd₂_not
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hd₂_not
      have hd_eq : d₁ = d₂ := by
        by_contra hne_d
        have hval := congrFun hzEq d₂
        simp only [z'₁, z'₂, mkComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hd₂_ne.1, Pi.single_eq_of_ne hd₂_ne.2.1,
          Pi.single_eq_of_ne hd₂_ne.2.2, Pi.single_eq_of_ne (Ne.symm hne_d),
          Pi.single_eq_same, mul_zero, mul_one, add_zero, zero_add] at hval
        linarith
      subst hd_eq
      have hfin_eq : zhTetFinset t'₁ = zhTetFinset t'₂ := by rw [htet₁, htet₂]
      exact List.inj_on_of_nodup_map hNodup_K'
        (hEmitMemK' ht ht'₁) (hEmitMemK' ht ht'₂) hfin_eq

    
    let P_f' : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Bool :=
      fun t' => decide (f' ⊆ zhTetFinset t')
    have hK'FilterLen :
        (K'.tets.filter P_f').length =
          (K₁.tets.attach.map (fun x => ((emitTet x.1 x.2).filter P_f').length)).sum := by
      change ((K₁.tets.attach.flatMap (fun x => emitTet x.1 x.2)).filter P_f').length = _
      rw [List.filter_flatMap, List.length_flatMap]

    refine ⟨σ, hσ_mem, ?_⟩
    rcases hσ_card_3_or_4 with hσ3 | hσ4
    · 
      right
      refine ⟨hσ3, ⟨t₀, ht₀, hσ_sub_t₀⟩, ?_⟩
      have hPerParent : ∀ x ∈ K₁.tets.attach,
          ((emitTet x.1 x.2).filter P_f').length =
            if decide (σ ⊆ zhTetFinset x.1) then 1 else 0 := by
        rintro ⟨t, ht⟩ _
        by_cases hsub_t : σ ⊆ zhTetFinset t
        · rw [if_pos (decide_eq_true hsub_t)]
          
          have hw_in_t : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
            refine ⟨hw_star_t₀.1, hw_star_t₀.2.1, ?_⟩
            intro j hj_not_t
            exact (hZeroOutσ j (fun hj_σ => hj_not_t (hsub_t hj_σ))).1
          obtain ⟨t'₁, ht'₁_emit, hw_in_t'₁⟩ := (hLocalEmit' t ht).1 w_star hw_in_t
          have hf'_sub_t'₁ : f' ⊆ zhTetFinset t'₁ :=
            (hSubIffWStar t'₁ (hEmitMemK' ht ht'₁_emit)).mpr hw_in_t'₁
          obtain ⟨d₁, _, hd₁_not, htet₁, hdet₁⟩ :=
            hFourthVert t ht t'₁ ht'₁_emit hf'_sub_t'₁
          
          have hsdiff_t : (zhTetFinset t \ σ).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub_t, hCard4_K₁ t ht, hσ3]
          obtain ⟨v_opp, hv_opp_eq⟩ := Finset.card_eq_one.mp hsdiff_t
          have hv_opp_mem : v_opp ∈ zhTetFinset t \ σ := by rw [hv_opp_eq]; simp
          obtain ⟨hv_opp_in, hv_opp_not_σ⟩ := Finset.mem_sdiff.mp hv_opp_mem
          obtain ⟨r_opp, hr_opp⟩ := hSlotSurj t v_opp hv_opp_in
          have hp_q_in_t : ∀ q ∈ f', pPt q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
            intro q hq
            have hq_t'₁ : q ∈ zhTetFinset t'₁ := hf'_sub_t'₁ hq
            have hsingle : pPt q ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'₁) :=
              ⟨Pi.single q 1, hSingleSimp hq_t'₁, hRefSingle q⟩
            exact ((hLocalEmit' t ht).2 t'₁ ht'₁_emit).2.1 hsingle
          have hz_opp := hZeroOutσ v_opp hv_opp_not_σ
          have hy₀_bary : fc1sbStdBary (xPt t q₀) r_opp = 0 := by
            rw [hStdBaryReadout t (hCard4_K₁ t ht) (pPt q₀)
              (hp_q_in_t q₀ (by rw [hf'_eq]; simp)) r_opp, hr_opp, hz_opp.2.1]
          have hy₁_bary : fc1sbStdBary (xPt t q₁) r_opp = 0 := by
            rw [hStdBaryReadout t (hCard4_K₁ t ht) (pPt q₁)
              (hp_q_in_t q₁ (by rw [hf'_eq]; simp)) r_opp, hr_opp, hz_opp.2.2.1]
          have hy₂_bary : fc1sbStdBary (xPt t q₂) r_opp = 0 := by
            rw [hStdBaryReadout t (hCard4_K₁ t ht) (pPt q₂)
              (hp_q_in_t q₂ (by rw [hf'_eq]; simp)) r_opp, hr_opp, hz_opp.2.2.2]
          have hd_bary_nonneg : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
              (ht' : t' ∈ emitTet t ht) (d : Fin K'.n),
              d ∈ zhTetFinset t' → 0 ≤ fc1sbStdBary (xPt t d) r_opp := by
            intro t' ht' d hd_in'
            have hpd_in_t : pPt d ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
              ((hLocalEmit' t ht).2 t' ht').2.1 ⟨Pi.single d 1, hSingleSimp hd_in', hRefSingle d⟩
            rw [hStdBaryReadout t (hCard4_K₁ t ht) (pPt d) hpd_in_t r_opp, hr_opp]
            exact (hVertSimp d).1 v_opp
          have hnd_filt : ((emitTet t ht).filter P_f').Nodup :=
            (hEmitNodup t ht).filter P_f'
          rw [← List.toFinset_card_of_nodup hnd_filt]
          have hFinEq : ((emitTet t ht).filter P_f').toFinset = {t'₁} := by
            ext t'
            simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨ht'_emit, ht'_P⟩
              have hf'_sub' : f' ⊆ zhTetFinset t' := of_decide_eq_true ht'_P
              obtain ⟨d, hd_in, hd_not, htet', hdet'⟩ :=
                hFourthVert t ht t' ht'_emit hf'_sub'
              have hd₁_in : d₁ ∈ zhTetFinset t'₁ := by rw [htet₁]; simp
              have hpos_prod : 0 < detAt t d₁ * detAt t d :=
                hOppSlotSign r_opp (xPt t q₀) (xPt t q₁) (xPt t q₂) (xPt t d₁) (xPt t d)
                  hy₀_bary hy₁_bary hy₂_bary
                  (hd_bary_nonneg t'₁ ht'₁_emit d₁ hd₁_in)
                  (hd_bary_nonneg t' ht'_emit d hd_in)
                  hdet₁ hdet'
              exact (hSameSideUniq t ht t'₁ t' d₁ d ht'₁_emit ht'_emit
                hd₁_not hd_not htet₁ htet' hpos_prod).symm
            · rintro rfl
              exact ⟨ht'₁_emit, decide_eq_true hf'_sub_t'₁⟩
          rw [hFinEq, Finset.card_singleton]
        · rw [if_neg (by simpa using hsub_t)]
          obtain ⟨j₀, hj₀_σ, hj₀_not_t⟩ := Finset.not_subset.mp hsub_t
          have hNil : (emitTet t ht).filter P_f' = [] := by
            refine List.eq_nil_iff_forall_not_mem.mpr (fun t' ht'_mem => ?_)
            obtain ⟨ht'_emit, ht'_P⟩ := List.mem_filter.mp ht'_mem
            have hf'_sub' : f' ⊆ zhTetFinset t' := of_decide_eq_true ht'_P
            have hw_in_t' : w_star ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') :=
              (hSubIffWStar t' (hEmitMemK' ht ht'_emit)).mp hf'_sub'
            have hw_in_t : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
              ((hLocalEmit' t ht).2 t' ht'_emit).2.1 hw_in_t'
            have hw_j₀_0 : w_star j₀ = 0 := hw_in_t.2.2 j₀ hj₀_not_t
            have hw_j₀_pos : 0 < w_star j₀ := (hσ_mem j₀).mp hj₀_σ
            linarith
          rw [hNil]; rfl
      rw [hK'FilterLen, List.map_congr_left hPerParent]
      have hMapAttach :
          K₁.tets.attach.map (fun x => if decide (σ ⊆ zhTetFinset x.1) then (1 : ℕ) else 0) =
            K₁.tets.map (fun t => if decide (σ ⊆ zhTetFinset t) then (1 : ℕ) else 0) := by
        conv_rhs => rw [← List.attach_map_subtype_val K₁.tets, List.map_map]
        rfl
      rw [hMapAttach, hFilterLenEqSum]
    · 
      left
      refine ⟨hσ4, ?_⟩
      have hσ_eq_t₀ : σ = zhTetFinset t₀ :=
        Finset.eq_of_subset_of_card_le hσ_sub_t₀ (by rw [hCard4_K₁ t₀ ht₀, hσ4])
      have hOtherZero : ∀ x ∈ K₁.tets.attach, x ≠ ⟨t₀, ht₀⟩ →
          ((emitTet x.1 x.2).filter P_f').length = 0 := by
        rintro ⟨t, ht⟩ _ hne_x
        have hne_t : t ≠ t₀ := fun h => hne_x (Subtype.ext h)
        have hNil : (emitTet t ht).filter P_f' = [] := by
          refine List.eq_nil_iff_forall_not_mem.mpr (fun t' ht'_mem => ?_)
          obtain ⟨ht'_emit, ht'_P⟩ := List.mem_filter.mp ht'_mem
          have hf'_sub' : f' ⊆ zhTetFinset t' := of_decide_eq_true ht'_P
          have hw_in_t : w_star ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
            ((hLocalEmit' t ht).2 t' ht'_emit).2.1
              ((hSubIffWStar t' (hEmitMemK' ht ht'_emit)).mp hf'_sub')
          have ht₀_sub_t : zhTetFinset t₀ ⊆ zhTetFinset t := by
            intro j hj
            rw [← hσ_eq_t₀] at hj
            have hpos : 0 < w_star j := (hσ_mem j).mp hj
            by_contra hj_not
            linarith [hw_in_t.2.2 j hj_not]
          have hfin_eq : zhTetFinset t = zhTetFinset t₀ :=
            (Finset.eq_of_subset_of_card_le ht₀_sub_t
              (by rw [hCard4_K₁ t ht, hCard4_K₁ t₀ ht₀])).symm
          exact hne_t (List.inj_on_of_nodup_map hNodup_K₁ ht ht₀ hfin_eq)
        rw [hNil]; rfl

      
      let emit₀ : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) := emitTet t₀ ht₀
      have hCont_ref : Continuous ⇑ι_ref := ι_ref.continuous_of_finiteDimensional
      let S_miss : Set (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
        {t'' | t'' ∈ emit₀ ∧ w_star ∉ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'')}
      have hFin_Smiss : S_miss.Finite :=
        emit₀.finite_toSet.subset (fun _ h => h.1)
      let B_miss : Set (Fin K₁.n → ℝ) :=
        ⋃ t'' ∈ S_miss, ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'')
      have hClosed_Bmiss : IsClosed B_miss :=
        hFin_Smiss.isClosed_biUnion (fun t'' _ =>
          ((hSimpCompact (zhTetFinset t'')).image hCont_ref).isClosed)
      have hw_not_Bmiss : w_star ∉ B_miss := by
        simp only [B_miss, S_miss, Set.mem_iUnion]
        rintro ⟨t'', ⟨_, hnot⟩, hin⟩
        exact hnot hin
      obtain ⟨r_open, hr_open, hBall_sub⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_Bmiss) w_star hw_not_Bmiss

      
      have hpd₀_t₀ : pPt d₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) :=
        ((hLocalEmit' t₀ ht₀).2 t'₀ ht'₀_emit).2.1
          ⟨Pi.single d₀ 1, hSingleSimp hd₀_in, hRefSingle d₀⟩
      have hw_t₀_pos : ∀ j ∈ zhTetFinset t₀, 0 < w_star j := by
        intro j hj; rw [← hσ_eq_t₀] at hj; exact (hσ_mem j).mp hj
      let μ : ℝ :=
        min (min (w_star t₀.1) (w_star t₀.2.1)) (min (w_star t₀.2.2.1) (w_star t₀.2.2.2))
      have hμ_pos : 0 < μ :=
        lt_min (lt_min (hw_t₀_pos t₀.1 (by simp [zhTetFinset]))
                       (hw_t₀_pos t₀.2.1 (by simp [zhTetFinset])))
               (lt_min (hw_t₀_pos t₀.2.2.1 (by simp [zhTetFinset]))
                       (hw_t₀_pos t₀.2.2.2 (by simp [zhTetFinset])))
      have hμ_le : ∀ j ∈ zhTetFinset t₀, μ ≤ w_star j := by
        intro j hj
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      let ε : ℝ := min μ (r_open / 2)
      have hε_pos : 0 < ε := lt_min hμ_pos (half_pos hr_open)
      have hε_le_μ : ε ≤ μ := min_le_left _ _
      have hε_lt_r : ε < r_open := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_open)
      let w_ε : Fin K₁.n → ℝ := (1 + ε) • w_star - ε • pPt d₀

      have hw_ε_t₀ : w_ε ∈ zhSimplexCarrier K₁.n (zhTetFinset t₀) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          simp only [w_ε, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hj : j ∈ zhTetFinset t₀
          · have hε_le_wj : ε ≤ w_star j := le_trans hε_le_μ (hμ_le j hj)
            have hpd_le1 : pPt d₀ j ≤ 1 := by
              have hle := Finset.single_le_sum (fun i _ => (hVertSimp d₀).1 i) (Finset.mem_univ j)
              linarith [(hVertSimp d₀).2]
            nlinarith [hw_star_t₀.1 j]
          · rw [hw_star_t₀.2.2 j hj, hpd₀_t₀.2.2 j hj]; norm_num
        · change ∑ j : Fin K₁.n, ((1 + ε) * w_star j - ε * pPt d₀ j) = 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hw_star_t₀.2.1, (hVertSimp d₀).2]
          ring
        · intro j hj
          simp only [w_ε, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hw_star_t₀.2.2 j hj, hpd₀_t₀.2.2 j hj, mul_zero, sub_zero]

      have hw_ε_not_Bmiss : w_ε ∉ B_miss := by
        have hdist_lt : dist w_ε w_star < r_open := by
          refine (dist_pi_lt_iff hr_open).mpr (fun j => ?_)
          rw [Real.dist_eq]
          have hw_le1 : w_star j ≤ 1 := by
            have hle := Finset.single_le_sum (fun i _ => hw_star_t₀.1 i) (Finset.mem_univ j)
            linarith [hw_star_t₀.2.1]
          have hp_le1 : pPt d₀ j ≤ 1 := by
            have hle := Finset.single_le_sum (fun i _ => (hVertSimp d₀).1 i) (Finset.mem_univ j)
            linarith [(hVertSimp d₀).2]
          have hdiff_eq : w_ε j - w_star j = ε * (w_star j - pPt d₀ j) := by
            simp only [w_ε, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hdiff_eq]
          have habs_le : |ε * (w_star j - pPt d₀ j)| ≤ ε :=
            abs_le.mpr ⟨by nlinarith [hw_star_t₀.1 j], by nlinarith [(hVertSimp d₀).1 j]⟩
          exact lt_of_le_of_lt habs_le hε_lt_r
        exact hBall_sub (Metric.mem_ball.mpr hdist_lt)

      
      obtain ⟨t'₁, ht'₁_emit, hw_ε_in_t'₁⟩ := (hLocalEmit' t₀ ht₀).1 w_ε hw_ε_t₀
      have hw_star_in_t'₁ : w_star ∈ ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t'₁) := by
        by_contra hnot
        exact hw_ε_not_Bmiss (Set.mem_iUnion₂.mpr ⟨t'₁, ⟨ht'₁_emit, hnot⟩, hw_ε_in_t'₁⟩)
      have hf'_sub_t'₁ : f' ⊆ zhTetFinset t'₁ :=
        (hSubIffWStar t'₁ (hEmitMemK' ht₀ ht'₁_emit)).mpr hw_star_in_t'₁
      obtain ⟨d₁, _, hd₁_not, htet₁, hdet_d₁⟩ :=
        hFourthVert t₀ ht₀ t'₁ ht'₁_emit hf'_sub_t'₁

      rcases hw_ε_in_t'₁ with ⟨z'_ε, hz'_ε_mem, hz'_ε_eq⟩
      have hd₁_ne : d₁ ≠ q₀ ∧ d₁ ≠ q₁ ∧ d₁ ≠ q₂ := by
        rw [hf'_eq] at hd₁_not
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hd₁_not
      have hdist_qd₁ :
          q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₀ ≠ d₁ ∧ q₁ ≠ q₂ ∧ q₁ ≠ d₁ ∧ q₂ ≠ d₁ :=
        ⟨hq01, hq02, hd₁_ne.1.symm, hq12, hd₁_ne.2.1.symm, hd₁_ne.2.2.symm⟩
      let c₀ := z'_ε q₀
      let c₁ := z'_ε q₁
      let c₂ := z'_ε q₂
      let c₃ := z'_ε d₁
      have hc_sum1 : c₀ + c₁ + c₂ + c₃ = 1 := by
        have hsub_s : ∑ v ∈ zhTetFinset t'₁, z'_ε v = 1 := by
          calc ∑ v ∈ zhTetFinset t'₁, z'_ε v
              = ∑ v : Fin K'.n, z'_ε v :=
                Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz'_ε_mem.2.2 v hv)
            _ = 1 := hz'_ε_mem.2.1
        rw [htet₁, hSum4 q₀ q₁ q₂ d₁ z'_ε hdist_qd₁] at hsub_s
        exact hsub_s
      have hRef_zε : ι_ref z'_ε = c₀ • pPt q₀ + c₁ • pPt q₁ + c₂ • pPt q₂ + c₃ • pPt d₁ := by
        change (∑ v : Fin K'.n, z'_ε v • pPt v) = _
        have hsub_v :
            (∑ v ∈ zhTetFinset t'₁, z'_ε v • pPt v) = ∑ v : Fin K'.n, z'_ε v • pPt v :=
          Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
            rw [hz'_ε_mem.2.2 v hv, zero_smul])
        rw [← hsub_v, htet₁, hSum4 q₀ q₁ q₂ d₁ (fun v => z'_ε v • pPt v) hdist_qd₁]
      have hProjRayId :
          c₁ • (xPt t₀ q₁ - xPt t₀ q₀) + c₂ • (xPt t₀ q₂ - xPt t₀ q₀) +
            c₃ • (xPt t₀ d₁ - xPt t₀ q₀) =
          ((1 + ε) / 3) • (xPt t₀ q₁ - xPt t₀ q₀) +
            ((1 + ε) / 3) • (xPt t₀ q₂ - xPt t₀ q₀) +
            (-ε) • (xPt t₀ d₀ - xPt t₀ q₀) := by
        have hLHS : fc1sbTetCoordProj t₀ (ι_ref z'_ε) - xPt t₀ q₀ =
            c₁ • (xPt t₀ q₁ - xPt t₀ q₀) + c₂ • (xPt t₀ q₂ - xPt t₀ q₀) +
              c₃ • (xPt t₀ d₁ - xPt t₀ q₀) := by
          rw [hRef_zε]
          simp only [map_add, map_smul, xPt]
          have hc₀_eq : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
          refine hR3_ext ?_ ?_ ?_ <;>
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc₀_eq] <;>
            ring
        have hRHS : fc1sbTetCoordProj t₀ w_ε - xPt t₀ q₀ =
            ((1 + ε) / 3) • (xPt t₀ q₁ - xPt t₀ q₀) +
              ((1 + ε) / 3) • (xPt t₀ q₂ - xPt t₀ q₀) +
              (-ε) • (xPt t₀ d₀ - xPt t₀ q₀) := by
          simp only [w_ε, hw_star_sum3, map_sub, map_smul, map_add, xPt]
          refine hR3_ext ?_ ?_ ?_ <;>
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [← hLHS, hz'_ε_eq, hRHS]
      have hDetEq : c₃ * detAt t₀ d₁ = (-ε) * detAt t₀ d₀ := by
        have hApp := congrArg
          (det3Vec (xPt t₀ q₁ - xPt t₀ q₀) (xPt t₀ q₂ - xPt t₀ q₀)) hProjRayId
        rw [hDetLin3, hDetLin3] at hApp
        exact hApp
      have hc₃_ge : 0 ≤ c₃ := hz'_ε_mem.1 d₁
      have hSq_d₀ : 0 < detAt t₀ d₀ * detAt t₀ d₀ := mul_self_pos.mpr hdet_d₀
      have hProdNeg : detAt t₀ d₀ * detAt t₀ d₁ < 0 := by
        have hmul_eq : c₃ * (detAt t₀ d₀ * detAt t₀ d₁) = -ε * (detAt t₀ d₀ * detAt t₀ d₀) := by
          calc c₃ * (detAt t₀ d₀ * detAt t₀ d₁)
              = detAt t₀ d₀ * (c₃ * detAt t₀ d₁) := by ring
            _ = detAt t₀ d₀ * ((-ε) * detAt t₀ d₀) := by rw [hDetEq]
            _ = -ε * (detAt t₀ d₀ * detAt t₀ d₀) := by ring
        have hrhs_neg : -ε * (detAt t₀ d₀ * detAt t₀ d₀) < 0 := by nlinarith
        have hc₃_pos : 0 < c₃ := by
          rcases eq_or_lt_of_le hc₃_ge with hc0 | hcpos
          · exfalso; rw [← hc0, zero_mul] at hmul_eq; linarith
          · exact hcpos
        nlinarith
      have ht'₀_ne_t'₁ : t'₀ ≠ t'₁ := by
        intro hEq
        subst hEq
        have hd_same : d₀ = d₁ := by
          have hs0 : zhTetFinset t'₀ \ f' = {d₀} := by
            ext x
            rw [htet_t'₀_eq, hf'_eq]
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            have hd0_ne : d₀ ≠ q₀ ∧ d₀ ≠ q₁ ∧ d₀ ≠ q₂ := by
              rw [hf'_eq] at hd₀_not
              simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hd₀_not
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp at hnot ⊢
            · rintro rfl; exact ⟨by simp, by simp [hd0_ne.1, hd0_ne.2.1, hd0_ne.2.2]⟩
          have hs1 : zhTetFinset t'₀ \ f' = {d₁} := by
            ext x
            rw [htet₁, hf'_eq]
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp at hnot ⊢
            · rintro rfl; exact ⟨by simp, by simp [hd₁_ne.1, hd₁_ne.2.1, hd₁_ne.2.2]⟩
          rw [hs0] at hs1
          exact Finset.singleton_injective hs1
        rw [← hd_same] at hProdNeg
        linarith

      have hLen_t₀ : ((emitTet t₀ ht₀).filter P_f').length = 2 := by
        have hnd_filt : ((emitTet t₀ ht₀).filter P_f').Nodup :=
          (hEmitNodup t₀ ht₀).filter P_f'
        rw [← List.toFinset_card_of_nodup hnd_filt]
        have hFinEq : ((emitTet t₀ ht₀).filter P_f').toFinset = {t'₀, t'₁} := by
          ext t'
          simp only [List.mem_toFinset, List.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨ht'_emit, ht'_P⟩
            have hf'_sub' : f' ⊆ zhTetFinset t' := of_decide_eq_true ht'_P
            obtain ⟨d, _, hd_not, htet', hdet'⟩ :=
              hFourthVert t₀ ht₀ t' ht'_emit hf'_sub'
            have hprod_ne : detAt t₀ d₀ * detAt t₀ d ≠ 0 := mul_ne_zero hdet_d₀ hdet'
            rcases lt_trichotomy (detAt t₀ d₀ * detAt t₀ d) 0 with hneg | hzero | hpos
            · right
              have hpos1 : 0 < detAt t₀ d₁ * detAt t₀ d := by
                have hp : 0 < (detAt t₀ d₀ * detAt t₀ d₁) * (detAt t₀ d₀ * detAt t₀ d) :=
                  mul_pos_of_neg_of_neg hProdNeg hneg
                have heq : (detAt t₀ d₀ * detAt t₀ d₁) * (detAt t₀ d₀ * detAt t₀ d) =
                    (detAt t₀ d₀ * detAt t₀ d₀) * (detAt t₀ d₁ * detAt t₀ d) := by ring
                rw [heq] at hp
                nlinarith
              exact (hSameSideUniq t₀ ht₀ t'₁ t' d₁ d ht'₁_emit ht'_emit
                hd₁_not hd_not htet₁ htet' hpos1).symm
            · exact absurd hzero hprod_ne
            · left
              exact (hSameSideUniq t₀ ht₀ t'₀ t' d₀ d ht'₀_emit ht'_emit
                hd₀_not hd_not htet_t'₀_eq htet' hpos).symm
          · rintro (rfl | rfl)
            · exact ⟨ht'₀_emit, decide_eq_true hf'_sub0⟩
            · exact ⟨ht'₁_emit, decide_eq_true hf'_sub_t'₁⟩
        rw [hFinEq]
        exact Finset.card_pair ht'₀_ne_t'₁

      rw [hK'FilterLen]
      exact (hListSumSingle K₁.tets.attach
        (fun x : {t // t ∈ K₁.tets} => ((emitTet x.1 x.2).filter P_f').length)
        ⟨t₀, ht₀⟩ hNodup_attach_K₁ (List.mem_attach _ _) hOtherZero).trans hLen_t₀

  
  
  
  let mOld : Fin K₁.n → Fin K'.n := fc1sbMapOldVert K₁ M_grid ℒ
  have hMapOldSpec : ∀ v : Fin K₁.n, ι_ref (Pi.single (mOld v) 1) = Pi.single v 1 :=
    hGlue.2.2.2.2.2.2.2.2.2.1

  have hmOld_inj : Function.Injective mOld := by
    intro v₁ v₂ hEq
    have hImgEq : (Pi.single v₁ (1 : ℝ) : Fin K₁.n → ℝ) = Pi.single v₂ 1 := by
      rw [← hMapOldSpec v₁, hEq, hMapOldSpec v₂]
    by_contra hne
    have hval := congrFun hImgEq v₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval

  have hBdryReadoutOld : ∀ (z : Fin K'.n → ℝ) (b : Fin K₁.n),
      b ∈ fc1sbBdryVerts K₁ → ι_ref z b = z (mOld b) := by
    intro z b hb
    have hm_eq : mOld b = fc1sbEmbBdry K₁ M_grid ℒ b hb := by
      dsimp [mOld, fc1sbMapOldVert]
      exact dif_pos hb
    rw [hm_eq]
    exact hBdryReadout z b hb

  have hBdryFaceHasTet : ∀ (K : ZHCombMan3) (g : Finset (Fin K.n)),
      K.isBdryFace g → ∃ t ∈ K.tets, g ⊆ zhTetFinset t := by
    intro K g hg
    have hlen : (K.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 1 := hg.2
    cases hfl : K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) with
    | nil => rw [hfl] at hlen; simp at hlen
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) := by
        rw [hfl]; exact List.mem_cons_self
      obtain ⟨ht_in, ht_sub⟩ := List.mem_filter.mp ht_mem
      exact ⟨t, ht_in, of_decide_eq_true ht_sub⟩

  have hMemBdryVertsIff : ∀ b : Fin K₁.n,
      b ∈ fc1sbBdryVerts K₁ ↔ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ b ∈ f := by
    classical
    intro b
    simp [fc1sbBdryVerts]

  have hBdryFaceSubVerts : ∀ (f : Finset (Fin K₁.n)),
      K₁.isBdryFace f → ∀ b ∈ f, b ∈ fc1sbBdryVerts K₁ := by
    intro f hf b hb
    exact (hMemBdryVertsIff b).mpr ⟨f, hf, hb⟩

  
  have hBdrySuppVert : ∀ (S : Finset (Fin K₁.n)) (v' : Fin K'.n),
      (∀ b ∈ S, b ∈ fc1sbBdryVerts K₁) →
      (∀ j : Fin K₁.n, j ∉ S → fc1sbVertPt K₁ M_grid ℒ v' j = 0) →
      v' ∈ S.image mOld := by
    intro S v' hS_bdry hsupp
    have hsum_S : ∑ b ∈ S, fc1sbVertPt K₁ M_grid ℒ v' b = 1 := by
      calc ∑ b ∈ S, fc1sbVertPt K₁ M_grid ℒ v' b
          = ∑ j : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ v' j :=
            Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hsupp j hj)
        _ = 1 := (hVertSimp v').2
    have hex_b : ∃ b ∈ S, fc1sbVertPt K₁ M_grid ℒ v' b ≠ 0 := by
      by_contra hall
      push_neg at hall
      rw [Finset.sum_eq_zero hall] at hsum_S
      norm_num at hsum_S
    obtain ⟨b, hb_S, hb_ne⟩ := hex_b
    have hread : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) (mOld b) =
        fc1sbVertPt K₁ M_grid ℒ v' b := by
      calc (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) (mOld b)
          = ι_ref (Pi.single v' 1) b := (hBdryReadoutOld (Pi.single v' 1) b (hS_bdry b hb_S)).symm
        _ = fc1sbVertPt K₁ M_grid ℒ v' b := by rw [hRefSingle v']
    have hv'_eq : mOld b = v' := by
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at hread
      exact hb_ne hread.symm
    rw [← hv'_eq]
    exact Finset.mem_image_of_mem mOld hb_S

  
  have hImageSimpCarrier : ∀ (f : Finset (Fin K₁.n)),
      ι_ref '' zhSimplexCarrier K'.n (f.image mOld) = zhSimplexCarrier K₁.n f := by
    intro f
    ext w
    constructor
    · rintro ⟨z', hz', rfl⟩
      have hRefEq : ι_ref z' = ∑ b ∈ f, z' (mOld b) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) := by
        change (∑ q : Fin K'.n, z' q • fc1sbVertPt K₁ M_grid ℒ q) = _
        have hsub :
            (∑ q ∈ f.image mOld, z' q • fc1sbVertPt K₁ M_grid ℒ q) =
              ∑ q : Fin K'.n, z' q • fc1sbVertPt K₁ M_grid ℒ q :=
          Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => by
            rw [hz'.2.2 q hq, zero_smul])
        rw [← hsub, Finset.sum_image (fun x _ y _ h => hmOld_inj h)]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← hRefSingle (mOld b), hMapOldSpec b]
      rw [hRefEq]
      refine ⟨?_, ?_, ?_⟩
      · intro k
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg (fun b _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (hz'.1 (mOld b)) ?_
        by_cases hkb : k = b
        · subst hkb; simp
        · simp [Pi.single_eq_of_ne hkb]
      · have hSwap :
            (∑ k : Fin K₁.n, (∑ b ∈ f, z' (mOld b) • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ)) k) =
              ∑ b ∈ f, z' (mOld b) * (∑ k : Fin K₁.n, (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) k) := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← Finset.mul_sum]
        rw [hSwap]
        simp_rw [Fintype.sum_pi_single', mul_one]
        rw [← Finset.sum_image (fun x _ y _ h => hmOld_inj h)]
        calc ∑ q ∈ f.image mOld, z' q
            = ∑ q : Fin K'.n, z' q :=
              Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz'.2.2 q hq)
          _ = 1 := hz'.2.1
      · intro k hk
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hkb : k ≠ b := fun h => hk (h ▸ hb)
        simp [Pi.single_eq_of_ne hkb]
    · intro hw
      let z' : Fin K'.n → ℝ := ∑ b ∈ f, w b • (Pi.single (mOld b) (1 : ℝ) : Fin K'.n → ℝ)
      refine ⟨z', ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [z', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_nonneg (fun b _ => mul_nonneg (hw.1 b) ?_)
          by_cases h : i = mOld b
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        · have hSwap :
              (∑ i : Fin K'.n, z' i) =
                ∑ b ∈ f, w b * (∑ i : Fin K'.n, (Pi.single (mOld b) (1 : ℝ) : Fin K'.n → ℝ) i) := by
            simp_rw [z', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [← Finset.mul_sum]
          rw [hSwap]
          simp_rw [Fintype.sum_pi_single', mul_one]
          calc ∑ b ∈ f, w b
              = ∑ b : Fin K₁.n, w b :=
                Finset.sum_subset (Finset.subset_univ f) (fun b _ hb => hw.2.2 b hb)
            _ = 1 := hw.2.1
        · intro i hi
          simp only [z', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun b hb => ?_)
          have hne : i ≠ mOld b := fun h => hi (h ▸ Finset.mem_image_of_mem mOld hb)
          simp [Pi.single_eq_of_ne hne]
      · simp only [z', map_sum, map_smul, hMapOldSpec]
        ext k
        rw [Finset.sum_apply]
        by_cases hk : k ∈ f
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk
            simp [Pi.single_eq_of_ne (Ne.symm hbk)]
          · intro hnot
            exact absurd hk hnot
        · rw [Finset.sum_eq_zero]
          · exact (hw.2.2 k hk).symm
          · intro b hb
            have hkb : k ≠ b := fun h => hk (h ▸ hb)
            simp [Pi.single_eq_of_ne hkb]

  
  have hC5 : ∀ f' : Finset (Fin K'.n), f'.card = 3 → (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 ∨
      (K'.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 2 := by
    intro f' hf'3 hex_t'
    obtain ⟨σ, _, hdich⟩ := hDichot f' hf'3 hex_t'
    rcases hdich with ⟨_, hlen2⟩ | ⟨hσ3, hex_t, hlen_eq⟩
    · exact Or.inr hlen2
    · rw [hlen_eq]
      exact hMult_K₁ σ hσ3 hex_t

  
  have hBdryFaceFwdStrong : ∀ f' : Finset (Fin K'.n),
      K'.isBdryFace f' →
      ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ f' = f.image mOld := by
    intro f' hf'
    have hex_t' : ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := hBdryFaceHasTet K' f' hf'
    obtain ⟨σ, hσ_mem, hdich⟩ := hDichot f' hf'.1 hex_t'
    rcases hdich with ⟨_, hlen2⟩ | ⟨hσ3, _, hlen_eq⟩
    · exfalso; rw [hf'.2] at hlen2; omega
    · have hσ_bdry : K₁.isBdryFace σ := ⟨hσ3, hlen_eq.symm.trans hf'.2⟩
      have hf'_sub_img : f' ⊆ σ.image mOld := by
        intro q hq
        refine hBdrySuppVert σ q (hBdryFaceSubVerts σ hσ_bdry) (fun j hj => ?_)
        have hnot_pos : ¬ (0 < (ι_ref ((1 / 3 : ℝ) • ∑ r ∈ f',
            (Pi.single r (1 : ℝ) : Fin K'.n → ℝ))) j) := fun h => hj ((hσ_mem j).mpr h)
        have hRefSinglePt : ∀ r : Fin K'.n, ι_ref (Pi.single r 1) = pPt r := hRefSingle
        have hw_eval : (ι_ref ((1 / 3 : ℝ) • ∑ r ∈ f',
            (Pi.single r (1 : ℝ) : Fin K'.n → ℝ))) j =
            (1 / 3 : ℝ) * ∑ r ∈ f', fc1sbVertPt K₁ M_grid ℒ r j := by
          simp only [map_smul, map_sum, hRefSinglePt, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          rfl
        have hle_sum : fc1sbVertPt K₁ M_grid ℒ q j ≤ ∑ r ∈ f', fc1sbVertPt K₁ M_grid ℒ r j :=
          Finset.single_le_sum (fun r _ => (hVertSimp r).1 j) hq
        have hge0 : 0 ≤ fc1sbVertPt K₁ M_grid ℒ q j := (hVertSimp q).1 j
        linarith
      have hcard_img : (σ.image mOld).card = 3 := by
        rw [Finset.card_image_of_injective σ hmOld_inj, hσ3]
      have hf'_eq_img : f' = σ.image mOld :=
        Finset.eq_of_subset_of_card_le hf'_sub_img (by rw [hcard_img, hf'.1])
      exact ⟨σ, hσ_bdry, hf'_eq_img⟩

  
  have hC12 : ∀ f' : Finset (Fin K'.n),
      K'.isBdryFace f' ↔
        ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
          ι_ref '' zhSimplexCarrier K'.n f' = zhSimplexCarrier K₁.n f := by
    intro f'
    constructor
    · intro hf'
      obtain ⟨f, hf, rfl⟩ := hBdryFaceFwdStrong f' hf'
      exact ⟨f, hf, hImageSimpCarrier f⟩
    · rintro ⟨f, hf, hImg_f⟩
      have hf_bdryV : ∀ b ∈ f, b ∈ fc1sbBdryVerts K₁ := hBdryFaceSubVerts f hf
      have hf'_sub : f' ⊆ f.image mOld := by
        intro q hq
        have hpq_mem : fc1sbVertPt K₁ M_grid ℒ q ∈ zhSimplexCarrier K₁.n f := by
          rw [← hImg_f]
          exact ⟨Pi.single q 1, hSingleSimp hq, hRefSingle q⟩
        exact hBdrySuppVert f q hf_bdryV hpq_mem.2.2
      have himg_sub : f.image mOld ⊆ f' := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨b, hb_f, rfl⟩
        have hpb_mem : (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) ∈
            ι_ref '' zhSimplexCarrier K'.n f' := by
          rw [hImg_f]
          exact hSingleSimp hb_f
        rcases hpb_mem with ⟨z', hz', hz'_eq⟩
        have hzb : z' (mOld b) = 1 := by
          calc z' (mOld b)
              = ι_ref z' b := (hBdryReadoutOld z' b (hf_bdryV b hb_f)).symm
            _ = (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) b := by rw [hz'_eq]
            _ = 1 := Pi.single_eq_same b 1
        by_contra hnot
        have hz0 := hz'.2.2 (mOld b) hnot
        linarith
      have hf'_eq : f' = f.image mOld := Finset.Subset.antisymm hf'_sub himg_sub
      have hf'3 : f'.card = 3 := by
        rw [hf'_eq, Finset.card_image_of_injective f hmOld_inj, hf.1]
      obtain ⟨t₀, ht₀, hf_sub_t₀⟩ := hBdryFaceHasTet K₁ f hf
      let w_f : Fin K₁.n → ℝ := (1 / 3 : ℝ) • ∑ b ∈ f, (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ)
      have hw_f_carr : w_f ∈ K₁.carrier := ⟨t₀, ht₀, hCentroidSimp hf.1 hf_sub_t₀⟩
      rw [← hImg_ref] at hw_f_carr
      rcases hw_f_carr with ⟨z'₀, ⟨t'₀, ht'₀_K', hz'₀_mem⟩, hz'₀_eq⟩
      have hf'_sub_t'₀ : f' ⊆ zhTetFinset t'₀ := by
        rw [hf'_eq]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨b, hb_f, rfl⟩
        have hzb : z'₀ (mOld b) = 1 / 3 := by
          calc z'₀ (mOld b)
              = ι_ref z'₀ b := (hBdryReadoutOld z'₀ b (hf_bdryV b hb_f)).symm
            _ = w_f b := by rw [hz'₀_eq]
            _ = 1 / 3 := by
                change ((1 / 3 : ℝ) • ∑ u ∈ f, (Pi.single u (1 : ℝ) : Fin K₁.n → ℝ)) b = 1 / 3
                rw [hCentroidVal, if_pos hb_f]
        by_contra hnot
        linarith [hz'₀_mem.2.2 (mOld b) hnot]
      have hw_star_eq :
          ι_ref ((1 / 3 : ℝ) • ∑ q ∈ f', (Pi.single q (1 : ℝ) : Fin K'.n → ℝ)) = w_f := by
        rw [hf'_eq, Finset.sum_image (fun x _ y _ h => hmOld_inj h), map_smul, map_sum]
        simp_rw [hMapOldSpec]
        rfl
      obtain ⟨σ, hσ_mem, hdich⟩ := hDichot f' hf'3 ⟨t'₀, ht'₀_K', hf'_sub_t'₀⟩
      have hσ_eq_f : σ = f := by
        ext j
        rw [hσ_mem j, hw_star_eq]
        change 0 < ((1 / 3 : ℝ) • ∑ b ∈ f, (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ)) j ↔ j ∈ f
        rw [hCentroidVal]
        by_cases hj : j ∈ f
        · rw [if_pos hj]; simp [hj]
        · rw [if_neg hj]; simp [hj]
      subst hσ_eq_f
      rcases hdich with ⟨h4, _⟩ | ⟨_, _, hlen_eq⟩
      · exfalso; rw [hf.1] at h4; omega
      · exact ⟨hf'3, hlen_eq.trans hf.2⟩

  
  have hf_minus_eq : f_minus_K' = f_minus₁.image mOld := by
    ext x
    simp [f_minus_K', fc1sbFMinus, mOld]

  have hC11 : ι_ref '' zhSimplexCarrier K'.n f_minus_K' = zhSimplexCarrier K₁.n f_minus₁ := by
    rw [hf_minus_eq]
    exact hImageSimpCarrier f_minus₁

  have hC9 : K'.isBdryFace f_minus_K' :=
    (hC12 f_minus_K').mpr ⟨f_minus₁, hf_minus₁, hC11⟩

  have hC10 : zhSimplexCarrier K'.n f_minus_K' ⊆ K'.bdryCarrier :=
    fun z hz => ⟨f_minus_K', hC9, hz⟩

  have hC8 : ι_ref '' K'.bdryCarrier = K₁.bdryCarrier := by
    ext w
    constructor
    · rintro ⟨z', ⟨f', hf', hz'⟩, rfl⟩
      obtain ⟨f, hf, hImg_f⟩ := (hC12 f').mp hf'
      refine ⟨f, hf, ?_⟩
      rw [← hImg_f]
      exact ⟨z', hz', rfl⟩
    · rintro ⟨f, hf, hw⟩
      let f' := f.image mOld
      have hImg_f' : ι_ref '' zhSimplexCarrier K'.n f' = zhSimplexCarrier K₁.n f :=
        hImageSimpCarrier f
      have hf'_bdry : K'.isBdryFace f' := (hC12 f').mpr ⟨f, hf, hImg_f'⟩
      rw [← hImg_f'] at hw
      rcases hw with ⟨z', hz', rfl⟩
      exact ⟨z', ⟨f', hf'_bdry, hz'⟩, rfl⟩

  have hC13 : ∀ v' : Fin K'.n,
      (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
        ∃ b ∈ fc1sbBdryVerts K₁, ι_ref (Pi.single v' 1) = Pi.single b 1 := by
    intro v'
    constructor
    · rintro ⟨f', hf', hv'⟩
      obtain ⟨f, hf, rfl⟩ := hBdryFaceFwdStrong f' hf'
      rcases Finset.mem_image.mp hv' with ⟨b, hb_f, rfl⟩
      exact ⟨b, hBdryFaceSubVerts f hf b hb_f, hMapOldSpec b⟩
    · rintro ⟨b, hb_bdry, hEq⟩
      have hread : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) (mOld b) = 1 := by
        calc (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) (mOld b)
            = ι_ref (Pi.single v' 1) b := (hBdryReadoutOld (Pi.single v' 1) b hb_bdry).symm
          _ = (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) b := by rw [hEq]
          _ = 1 := Pi.single_eq_same b 1
      have hv'_eq : mOld b = v' := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hread
        norm_num at hread
      obtain ⟨f, hf, hb_f⟩ := (hMemBdryVertsIff b).mp hb_bdry
      let f' := f.image mOld
      have hf'_bdry : K'.isBdryFace f' :=
        (hC12 f').mpr ⟨f, hf, hImageSimpCarrier f⟩
      refine ⟨f', hf'_bdry, ?_⟩
      rw [← hv'_eq]
      exact Finset.mem_image_of_mem mOld hb_f

  exact ⟨hC5, hC8, hC9, hC10, hC11, hC12, hC13⟩


theorem fc1sb_int_tet_iso_and_edge_chains : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1sbIotaRef K₁ M_grid ℒ
      let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι₁.comp ι_ref
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      (∀ v' : Fin K'.n,
        (∀ i : Fin K₁.n, 0 ≤ fc1sbVertPt K₁ M_grid ℒ v' i) ∧
        (∑ i : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ v' i = 1)) →
      (∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
        ∀ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) →
      (∀ t ∈ fc1sbIntTets K₁,
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
            zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
            ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
            ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
              dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
          (∀ t' ∈ K'.tets,
            (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
              zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
            ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc)) ∧
      (∀ t' ∈ K'.tets,
        ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) →
        (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
        ∃ t ∈ fc1sbIntTets K₁, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∧
      (∀ (u_old v_old : Fin K₁.n),
        (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
        ∃ ch : List (Fin K'.n),
          1 ≤ ch.length ∧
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
                  θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ))) :=
by
  classical
  intro W₁₁ t₀ K₁ ι₁ δ_mesh M_grid ℒ
    hArr hNodup_K₁ hCard4 hIso₁ hGlue
    K' ι_ref ι_K'
    hHasTet_K' hInj_ref hSurj_ref hVertSimp hEmitSub
  rcases hGlue with
    ⟨_hG1, _hG2, _hG3, _hG4, hG5, _hG6, _hG7, _hG8,
     hG9, hG10, hG11, hG12, _hG13, _hG14, hG15⟩

  have hIotaSingle : ∀ q : Fin K'.n, ι_ref (Pi.single q 1) = fc1sbVertPt K₁ M_grid ℒ q := by
    intro q
    change ∑ v : Fin K'.n,
      ((Pi.single q (1 : ℝ) : Fin K'.n → ℝ) v) • fc1sbVertPt K₁ M_grid ℒ v =
        fc1sbVertPt K₁ M_grid ℒ q
    rw [Finset.sum_eq_single q]
    · simp [Pi.single_eq_same]
    · intro v _ hvq
      simp [Pi.single_eq_of_ne hvq]
    · intro h_abs
      exact absurd (Finset.mem_univ q) h_abs

  have hIotaApply : ∀ (z : Fin K'.n → ℝ) (j : Fin K₁.n),
      ι_ref z j = ∑ q : Fin K'.n, z q * fc1sbVertPt K₁ M_grid ℒ q j := by
    intro z j
    change (∑ q : Fin (fc1sbVertCard K₁ M_grid ℒ), z q • fc1sbVertPt K₁ M_grid ℒ q) j =
      ∑ q : Fin K'.n, z q * fc1sbVertPt K₁ M_grid ℒ q j
    rw [Finset.sum_apply]
    rfl

  have hCard3_le : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K₁.n)).card
        ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hMemInt : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t ∈ fc1sbIntTets K₁ →
      t ∈ K₁.tets ∧ Disjoint (zhTetFinset t) (fc1sbBdryVerts K₁) := by
    intro t ht_int
    rw [fc1sbIntTets, List.mem_filter] at ht_int
    exact ⟨ht_int.1, of_decide_eq_true ht_int.2⟩

  have hBSlotsNil : ∀ {t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t ∈ fc1sbIntTets K₁ → fc1sbBSlots K₁ t = [] := by
    intro t ht_int
    have hDisj := (hMemInt ht_int).2
    rw [fc1sbBSlots, List.filter_eq_nil_iff]
    intro r _
    have hr_mem : fc1sbTetSlot t r ∈ zhTetFinset t := by
      fin_cases r <;> simp [fc1sbTetSlot, zhTetFinset]
    have hr_not : fc1sbTetSlot t r ∉ fc1sbBdryVerts K₁ :=
      Finset.disjoint_left.mp hDisj hr_mem
    simpa using hr_not

  have hEmitInt : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht : t ∈ K₁.tets) (h0 : fc1sbBSlots K₁ t = []),
      fc1sbEmitTet K₁ M_grid ℒ t ht =
        (zhRefTetComb M_grid ℒ t).tets.map
          (zhRefMapTet4 (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0)) := by
    intro t ht h0
    unfold fc1sbEmitTet
    dsimp only
    split
    · next hB =>
      have hh : hB = h0 := Subsingleton.elim _ _
      rw [hh]
    · next r₀ hB =>
      rw [h0] at hB
      nomatch hB
    · next r₀ r₁ hB =>
      rw [h0] at hB
      nomatch hB
    · simp_all

  have hIntCore : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (ht : t ∈ K₁.tets) (h0 : fc1sbBSlots K₁ t = []),
      let emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n :=
        fc1sbEmbIntTet K₁ M_grid ℒ t ht h0
      Function.Injective emb_t ∧
      (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
      (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
        zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
        ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
        ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) := by
    intro t ht h0 emb_t
    obtain ⟨hChNe, hChProp, _hChUnion, hEmbInj⟩ := hG12 t ht h0
    have hEmbPos : ∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        ι_ref (Pi.single (emb_t v) 1) =
          zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v) := by
      intro v
      rw [hIotaSingle (emb_t v)]
      change fc1sbVertPt K₁ M_grid ℒ (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0 v) =
        zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)
      dsimp [fc1sbEmbIntTet]
      let w := zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)
      have hw : w ∈ fc1sbCandPts K₁ M_grid ℒ := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
        simp only [h0]
        exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
      exact hG9 w hw _
    refine ⟨hEmbInj, hEmbPos, ?_⟩
    intro s_loc hs_loc
    have hMemTets : zhRefMapTet4 emb_t s_loc ∈ K'.tets := by
      change zhRefMapTet4 (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0) s_loc ∈
        K₁.tets.attach.flatMap (fun ⟨t_p, ht_p⟩ => fc1sbEmitTet K₁ M_grid ℒ t_p ht_p)
      refine List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ?_⟩
      dsimp only
      rw [hEmitInt t ht h0]
      exact List.mem_map_of_mem hs_loc
    refine ⟨hMemTets, ?_⟩
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    have hGrid : HasCubeGridPlanes planes_t 2 (2 * M_grid) := hG5 t ht (hCard4 t ht)
    have hSpec := hArr planes_t 2 (2 * M_grid) hGrid
    rcases hSpec with
      ⟨hRefl, hTrans, _c3, _c4, _c5, hFaceSub, _c7, _c8, _c9, hBarySpec,
       _c11, _c12, _c13, _c14, _c15, _c16, _c17, _c18, _c19, _c20, hCombSpec⟩
    have hChReal : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
      fun τ hτ => ⟨(hChProp τ hτ).1, (hChProp τ hτ).2.1⟩
    have hComb := hCombSpec ch_t hChNe hChReal
    rcases hComb with
      ⟨_cb1, _cb2, _cb3, hPosEq, _cb5, _cb6, _cb7, _cb8, _cb9, _cb10,
       _cb11, _cb12, hTetsFlag, _cb14⟩
    have hs_map : tetFinset s_loc ∈ (zhRefTetComb M_grid ℒ t).tets.map tetFinset :=
      List.mem_map_of_mem hs_loc
    obtain ⟨_hCardS, F, hF_mem, hImgF⟩ := (hTetsFlag (tetFinset s_loc)).mp hs_map
    have hFlag4 : IsArrFlag4 planes_t 2 ch_t F := by
      simpa [arrFlags] using hF_mem
    rcases hFlag4 with
      ⟨hF0_real, hF1_real, hF2_real, hF3_ch,
       _hr0, _hr1, _hr2, _hr3, hLe01, hLe12, hLe23⟩
    have hF3_real : F.2.2.2 ∈ arrRealizable planes_t 2 := (hChProp F.2.2.2 hF3_ch).1
    have hF3_sub : arrClosedFace planes_t 2 F.2.2.2 ⊆ stdTetSet3 :=
      (hChProp F.2.2.2 hF3_ch).2.2.2
    have hLe02 : arrSignLe F.1 F.2.2.1 := hTrans F.1 F.2.1 F.2.2.1 hLe01 hLe12
    have hLe03 : arrSignLe F.1 F.2.2.2 := hTrans F.1 F.2.2.1 F.2.2.2 hLe02 hLe23
    have hLe13 : arrSignLe F.2.1 F.2.2.2 := hTrans F.2.1 F.2.2.1 F.2.2.2 hLe12 hLe23
    have hInFlag : ∀ τ : ArrSign planes_t.length,
        τ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) →
        τ ∈ arrRealizable planes_t 2 ∧ arrBary planes_t 2 τ ∈ stdTetSet3 := by
      intro τ hτ_in
      have hτ_pair : τ ∈ arrRealizable planes_t 2 ∧ arrSignLe τ F.2.2.2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_in
        rcases hτ_in with rfl | rfl | rfl | rfl
        · exact ⟨hF0_real, hLe03⟩
        · exact ⟨hF1_real, hLe13⟩
        · exact ⟨hF2_real, hLe23⟩
        · exact ⟨hF3_real, hRefl F.2.2.2⟩
      refine ⟨hτ_pair.1, ?_⟩
      have hBaryInRel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ :=
        (hBarySpec τ hτ_pair.1).2.2.1
      have hFaceCl : arrClosedFace planes_t 2 τ = closure (arrRelInt planes_t 2 τ) :=
        (hBarySpec τ hτ_pair.1).2.2.2
      have hBaryInFace : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 τ := by
        rw [hFaceCl]
        exact subset_closure hBaryInRel
      have hSubF3 : arrClosedFace planes_t 2 τ ⊆ arrClosedFace planes_t 2 F.2.2.2 :=
        (hFaceSub τ hτ_pair.1 F.2.2.2 hF3_real).mpr hτ_pair.2
      exact hF3_sub (hSubF3 hBaryInFace)
    have hFlagComp : ∀ τ_a τ_b : ArrSign planes_t.length,
        τ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) →
        τ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) →
        arrSignLe τ_a τ_b ∨ arrSignLe τ_b τ_a := by
      intro τ_a τ_b ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact Or.inl (hRefl _)
      · exact Or.inl hLe01
      · exact Or.inl hLe02
      · exact Or.inl hLe03
      · exact Or.inr hLe01
      · exact Or.inl (hRefl _)
      · exact Or.inl hLe12
      · exact Or.inl hLe13
      · exact Or.inr hLe02
      · exact Or.inr hLe12
      · exact Or.inl (hRefl _)
      · exact Or.inl hLe23
      · exact Or.inr hLe03
      · exact Or.inr hLe13
      · exact Or.inr hLe23
      · exact Or.inl (hRefl _)
    intro u hu v hv
    have hu_ex : ∃ a ∈ tetFinset s_loc, u = emb_t a := by
      simp only [zhTetFinset, zhRefMapTet4, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨s_loc.1, Or.inl rfl, rfl⟩
      · exact ⟨s_loc.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨s_loc.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨s_loc.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    have hv_ex : ∃ b ∈ tetFinset s_loc, v = emb_t b := by
      simp only [zhTetFinset, zhRefMapTet4, tetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨s_loc.1, Or.inl rfl, rfl⟩
      · exact ⟨s_loc.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨s_loc.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨s_loc.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    rcases hu_ex with ⟨a, ha_mem, rfl⟩
    rcases hv_ex with ⟨b, hb_mem, rfl⟩
    let τ_a := arrVertOf planes_t 2 ch_t a
    let τ_b := arrVertOf planes_t 2 ch_t b
    have hτa_in : τ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
      rw [← hImgF]
      exact Finset.mem_image_of_mem _ ha_mem
    have hτb_in : τ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
      rw [← hImgF]
      exact Finset.mem_image_of_mem _ hb_mem
    obtain ⟨hτa_real, hτa_std⟩ := hInFlag τ_a hτa_in
    obtain ⟨hτb_real, hτb_std⟩ := hInFlag τ_b hτb_in
    have hpa : (zhRefTetComb M_grid ℒ t).pos a = arrBary planes_t 2 τ_a := (hPosEq a).2
    have hpb : (zhRefTetComb M_grid ℒ t).pos b = arrBary planes_t 2 τ_b := (hPosEq b).2
    rw [hEmbPos a, hEmbPos b, hpa, hpb]
    rcases hFlagComp τ_a τ_b hτa_in hτb_in with hab | hba
    · exact hG15 t ht τ_a hτa_real τ_b hτb_real hab hτb_std
    · rw [dist_comm]
      exact hG15 t ht τ_b hτb_real τ_a hτa_real hba hτa_std

  have hC15 : ∀ t ∈ fc1sbIntTets K₁,
      ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
        Function.Injective emb_t ∧
        (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
          ι_ref (Pi.single (emb_t v) 1) =
            zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
        (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
          zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
          ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
          ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
            dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
        (∀ t' ∈ K'.tets,
          (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
            zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) := by
    intro t ht_int
    have ht : t ∈ K₁.tets := (hMemInt ht_int).1
    have h0 : fc1sbBSlots K₁ t = [] := hBSlotsNil ht_int
    let emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n :=
      fc1sbEmbIntTet K₁ M_grid ℒ t ht h0
    obtain ⟨hInj, hPos, hLoc⟩ := hIntCore t ht h0
    refine ⟨emb_t, hInj, hPos, hLoc, ?_⟩
    intro t' ht' hNonempty
    rcases hNonempty with ⟨w, ⟨z, hz, rfl⟩, ⟨x, hx, hw_eq⟩⟩
    rcases hx with ⟨hx0, hx1, hx2, hx_sum⟩
    have ht'_ex : ∃ (t_par : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (ht_par : t_par ∈ K₁.tets), t' ∈ fc1sbEmitTet K₁ M_grid ℒ t_par ht_par := by
      change t' ∈ K₁.tets.attach.flatMap
        (fun ⟨t_p, ht_p⟩ => fc1sbEmitTet K₁ M_grid ℒ t_p ht_p) at ht'
      rcases List.mem_flatMap.mp ht' with ⟨⟨t_par, ht_par⟩, _, ht'_emit⟩
      exact ⟨t_par, ht_par, ht'_emit⟩
    rcases ht'_ex with ⟨t_par, ht_par, ht'_emit⟩
    have hw_in_par : zhStdTetEmbed K₁.n t x ∈ zhSimplexCarrier K₁.n (zhTetFinset t_par) := by
      rw [hw_eq]
      exact hEmitSub t_par ht_par t' ht'_emit ⟨z, hz, rfl⟩
    have hCard_t : (zhTetFinset t).card = 4 := hCard4 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext j; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard_t] at hle; omega
    have h13 : t.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext j; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard_t] at hle; omega
    have h14 : t.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext j; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard_t] at hle; omega
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext j; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard_t] at hle; omega
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext j; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard_t] at hle; omega
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
        ext j; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, hCard_t] at hle; omega
    have hPos4 : ∀ j ∈ zhTetFinset t, 0 < zhStdTetEmbed K₁.n t x j := by
      intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · simp [zhStdTetEmbed, zhTetBaryComb,
          Pi.single_eq_same, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13,
          Pi.single_eq_of_ne h14]
        linarith
      · simp [zhStdTetEmbed, zhTetBaryComb,
          Pi.single_eq_same, Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23,
          Pi.single_eq_of_ne h24]
        linarith
      · simp [zhStdTetEmbed, zhTetBaryComb,
          Pi.single_eq_same, Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm,
          Pi.single_eq_of_ne h34]
        linarith
      · simp [zhStdTetEmbed, zhTetBaryComb,
          Pi.single_eq_same, Pi.single_eq_of_ne h14.symm, Pi.single_eq_of_ne h24.symm,
          Pi.single_eq_of_ne h34.symm]
        linarith
    have hSubTet : zhTetFinset t ⊆ zhTetFinset t_par := by
      intro j hj
      by_contra hj_not
      have hzero : zhStdTetEmbed K₁.n t x j = 0 := hw_in_par.2.2 j hj_not
      linarith [hPos4 j hj]
    have hSetEq : zhTetFinset t = zhTetFinset t_par := by
      refine Finset.eq_of_subset_of_card_le hSubTet ?_
      rw [hCard4 t ht, hCard4 t_par ht_par]
    have hNodup_raw : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K₁
    have ht_eq : t = t_par :=
      (List.nodup_map_iff_inj_on hNodup_raw).mp hNodup_K₁ t ht t_par ht_par hSetEq
    subst ht_eq
    rw [hEmitInt t ht h0] at ht'_emit
    rcases List.mem_map.mp ht'_emit with ⟨s_loc, hs_loc, hs_eq⟩
    exact ⟨s_loc, hs_loc, hs_eq.symm⟩

  have hC16 : ∀ t' ∈ K'.tets,
      ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) →
      (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
        dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
      ∃ t ∈ fc1sbIntTets K₁, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
        Function.Injective emb_t ∧
        (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
          ι_ref (Pi.single (emb_t v) 1) =
            zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
        ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc := by
    intro t' ht' hNotSub
    have ht'_ex : ∃ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (ht : t ∈ K₁.tets), t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht := by
      change t' ∈ K₁.tets.attach.flatMap
        (fun ⟨t_p, ht_p⟩ => fc1sbEmitTet K₁ M_grid ℒ t_p ht_p) at ht'
      rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
      exact ⟨t, ht, ht'_emit⟩
    rcases ht'_ex with ⟨t, ht, ht'_emit⟩
    have ht_int : t ∈ fc1sbIntTets K₁ := by
      by_contra ht_not_int
      have hNotDisj : ¬ Disjoint (zhTetFinset t) (fc1sbBdryVerts K₁) := by
        intro hDisj
        apply ht_not_int
        rw [fc1sbIntTets, List.mem_filter]
        exact ⟨ht, decide_eq_true hDisj⟩
      obtain ⟨v, hv_tet, hv_bdry⟩ := Finset.not_disjoint_iff.mp hNotDisj
      rw [fc1sbBdryVerts, Finset.mem_filter] at hv_bdry
      rcases hv_bdry.2 with ⟨f, hf_bdry, hvf⟩
      have hIsoSub := hIso₁ t ht ⟨v, hv_tet, f, hf_bdry, hvf⟩
      apply hNotSub
      rintro y ⟨z, hz, rfl⟩
      have hz_par : ι_ref z ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hEmitSub t ht t' ht'_emit ⟨z, hz, rfl⟩
      exact hIsoSub ⟨ι_ref z, hz_par, rfl⟩
    have h0 : fc1sbBSlots K₁ t = [] := hBSlotsNil ht_int
    let emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n :=
      fc1sbEmbIntTet K₁ M_grid ℒ t ht h0
    obtain ⟨hInj, hPos, hLoc⟩ := hIntCore t ht h0
    rw [hEmitInt t ht h0] at ht'_emit
    rcases List.mem_map.mp ht'_emit with ⟨s_loc, hs_loc, hs_eq⟩
    have ht'_eq : t' = zhRefMapTet4 emb_t s_loc := hs_eq.symm
    refine ⟨?_, t, ht_int, emb_t, hInj, hPos, s_loc, hs_loc, ht'_eq⟩
    rw [ht'_eq]
    exact (hLoc s_loc hs_loc).2

  have hC17 : ∀ (u_old v_old : Fin K₁.n),
      (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
      ∃ ch : List (Fin K'.n),
        1 ≤ ch.length ∧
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
                θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ)) := by
    intro u_old v_old ⟨t_old, ht_old, huv_sub⟩
    by_cases huv : u_old = v_old
    · subst huv
      let u' : Fin K'.n := fc1sbMapOldVert K₁ M_grid ℒ u_old
      refine ⟨[u'], Nat.le_refl 1, List.nodup_singleton u', ?_, ?_, ?_⟩
      · intro _
        exact hG10 u_old
      · intro _
        exact hG10 u_old
      · intro m hm
        change m + 1 < 1 at hm
        omega
    · let V_seg : Finset (Fin K'.n) :=
        Finset.univ.filter (fun q : Fin K'.n =>
          fc1sbVertPt K₁ M_grid ℒ q ∈ zhSimplexCarrier K₁.n {u_old, v_old})
      let θ : Fin K'.n → ℝ := fun q => fc1sbVertPt K₁ M_grid ℒ q v_old
      have hSingleSum : ∀ i : Fin K₁.n, ∑ j : Fin K₁.n, (Pi.single i (1 : ℝ) : Fin K₁.n → ℝ) j = 1 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_eq_same]
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro h_abs
          exact absurd (Finset.mem_univ i) h_abs
      have hAff : ∀ q ∈ V_seg,
          0 ≤ θ q ∧ θ q ≤ 1 ∧
          fc1sbVertPt K₁ M_grid ℒ q =
            (1 - θ q) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
              θ q • (Pi.single v_old 1 : Fin K₁.n → ℝ) := by
        intro q hq
        have hw : fc1sbVertPt K₁ M_grid ℒ q ∈ zhSimplexCarrier K₁.n {u_old, v_old} :=
          (Finset.mem_filter.mp hq).2
        rcases hw with ⟨hw_nn, hw_sum, hw_zero⟩
        have hsum_pair : fc1sbVertPt K₁ M_grid ℒ q u_old + fc1sbVertPt K₁ M_grid ℒ q v_old = 1 := by
          rw [← Finset.sum_pair huv]
          calc ∑ j ∈ ({u_old, v_old} : Finset (Fin K₁.n)), fc1sbVertPt K₁ M_grid ℒ q j
              = ∑ j : Fin K₁.n, fc1sbVertPt K₁ M_grid ℒ q j :=
                Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw_zero j hj)
            _ = 1 := hw_sum
        have hθ_nn : 0 ≤ θ q := hw_nn v_old
        have hu_nn : 0 ≤ fc1sbVertPt K₁ M_grid ℒ q u_old := hw_nn u_old
        have hθ_le : θ q ≤ 1 := by
          change fc1sbVertPt K₁ M_grid ℒ q v_old ≤ 1
          linarith
        refine ⟨hθ_nn, hθ_le, ?_⟩
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hju : j = u_old
        · rw [hju, Pi.single_eq_same, Pi.single_eq_of_ne huv]
          change fc1sbVertPt K₁ M_grid ℒ q u_old =
            (1 - fc1sbVertPt K₁ M_grid ℒ q v_old) * 1 + fc1sbVertPt K₁ M_grid ℒ q v_old * 0
          linarith
        · by_cases hjv : j = v_old
          · rw [hjv, Pi.single_eq_of_ne (Ne.symm huv), Pi.single_eq_same]
            change fc1sbVertPt K₁ M_grid ℒ q v_old =
              (1 - fc1sbVertPt K₁ M_grid ℒ q v_old) * 0 + fc1sbVertPt K₁ M_grid ℒ q v_old * 1
            ring
          · have hj_not : j ∉ ({u_old, v_old} : Finset (Fin K₁.n)) := by
              simp [hju, hjv]
            rw [hw_zero j hj_not, Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv]
            ring
      have hThetaInj : ∀ p ∈ V_seg, ∀ q ∈ V_seg, θ p = θ q → p = q := by
        intro p hp q hq hEq
        apply hG11
        rw [(hAff p hp).2.2, (hAff q hq).2.2, hEq]
      let q₀ : Fin K'.n := fc1sbMapOldVert K₁ M_grid ℒ u_old
      let q₁ : Fin K'.n := fc1sbMapOldVert K₁ M_grid ℒ v_old
      have hq₀_pt : fc1sbVertPt K₁ M_grid ℒ q₀ = Pi.single u_old 1 := by
        rw [← hIotaSingle q₀]
        exact hG10 u_old
      have hq₁_pt : fc1sbVertPt K₁ M_grid ℒ q₁ = Pi.single v_old 1 := by
        rw [← hIotaSingle q₁]
        exact hG10 v_old
      have hq₀_seg : q₀ ∈ V_seg := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ q₀, ?_⟩
        rw [hq₀_pt]
        refine ⟨fun j => by by_cases hj : j = u_old <;> simp [hj], hSingleSum u_old, ?_⟩
        intro j hj
        have hju : j ≠ u_old := fun h => hj (by simp [h])
        simp [Pi.single_eq_of_ne hju]
      have hq₁_seg : q₁ ∈ V_seg := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ q₁, ?_⟩
        rw [hq₁_pt]
        refine ⟨fun j => by by_cases hj : j = v_old <;> simp [hj], hSingleSum v_old, ?_⟩
        intro j hj
        have hjv : j ≠ v_old := fun h => hj (by simp [h])
        simp [Pi.single_eq_of_ne hjv]
      have hθ_q₀ : θ q₀ = 0 := by
        change fc1sbVertPt K₁ M_grid ℒ q₀ v_old = 0
        rw [hq₀_pt]
        simp [Pi.single_eq_of_ne (Ne.symm huv)]
      have hθ_q₁ : θ q₁ = 1 := by
        change fc1sbVertPt K₁ M_grid ℒ q₁ v_old = 1
        rw [hq₁_pt]
        simp [Pi.single_eq_same]
      let Θ_seg : Finset ℝ := V_seg.image θ
      have h0_in_Θ : (0 : ℝ) ∈ Θ_seg := by
        rw [← hθ_q₀]
        exact Finset.mem_image_of_mem θ hq₀_seg
      have h1_in_Θ : (1 : ℝ) ∈ Θ_seg := by
        rw [← hθ_q₁]
        exact Finset.mem_image_of_mem θ hq₁_seg
      let K_len : ℕ := Θ_seg.card
      have h2_le_K : 2 ≤ K_len := by
        have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ Θ_seg := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h0_in_Θ
          · exact h1_in_Θ
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)] at hle
        exact hle
      let iso : Fin K_len ≃o ↥Θ_seg := Θ_seg.orderIsoOfFin rfl
      let ch_fn : Fin K_len → Fin K'.n :=
        fun k => Classical.choose (Finset.mem_image.mp (iso k).2)
      have h_fn_spec : ∀ k : Fin K_len, ch_fn k ∈ V_seg ∧ θ (ch_fn k) = (iso k).1 :=
        fun k => Classical.choose_spec (Finset.mem_image.mp (iso k).2)
      let ch : List (Fin K'.n) := List.ofFn ch_fn
      have h_len : ch.length = K_len := List.length_ofFn
      refine ⟨ch, by omega, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_ofFn]
        intro k₁ k₂ hk_eq
        have hval_eq : (iso k₁).1 = (iso k₂).1 := by
          rw [← (h_fn_spec k₁).2, ← (h_fn_spec k₂).2, hk_eq]
        exact iso.injective (Subtype.ext hval_eq)
      · intro h0
        have h0K : 0 < K_len := by omega
        have hget : ch[0]'h0 = ch_fn ⟨0, h0K⟩ := by simp [ch]
        rw [hget]
        let k_zero : Fin K_len := iso.symm ⟨0, h0_in_Θ⟩
        have hk0_val : (iso k_zero).1 = 0 := by simp [k_zero]
        have hle_iso : iso k_zero ≤ iso ⟨0, h0K⟩ := by
          change (iso k_zero).1 ≤ (iso ⟨0, h0K⟩).1
          rw [hk0_val, ← (h_fn_spec ⟨0, h0K⟩).2]
          exact (hAff _ (h_fn_spec ⟨0, h0K⟩).1).1
        have hk0_idx : k_zero ≤ ⟨0, h0K⟩ := iso.le_iff_le.mp hle_iso
        have hk0_eq : (⟨0, h0K⟩ : Fin K_len) = k_zero := by
          apply Fin.ext
          change 0 = k_zero.val
          have hk0_le0 : k_zero.val ≤ 0 := hk0_idx
          omega
        have hθ_zero : θ (ch_fn ⟨0, h0K⟩) = 0 := by
          rw [(h_fn_spec ⟨0, h0K⟩).2, hk0_eq, hk0_val]
        have hfn_eq_q₀ : ch_fn ⟨0, h0K⟩ = q₀ :=
          hThetaInj _ (h_fn_spec ⟨0, h0K⟩).1 q₀ hq₀_seg (hθ_zero.trans hθ_q₀.symm)
        rw [hfn_eq_q₀]
        exact hG10 u_old
      · intro hL
        have hLK : ch.length - 1 < K_len := by omega
        have hget : ch[ch.length - 1]'hL = ch_fn ⟨ch.length - 1, hLK⟩ := by simp [ch]
        rw [hget]
        let k_one : Fin K_len := iso.symm ⟨1, h1_in_Θ⟩
        have hk1_val : (iso k_one).1 = 1 := by simp [k_one]
        have hle_iso : iso ⟨ch.length - 1, hLK⟩ ≤ iso k_one := by
          change (iso ⟨ch.length - 1, hLK⟩).1 ≤ (iso k_one).1
          rw [hk1_val, ← (h_fn_spec ⟨ch.length - 1, hLK⟩).2]
          exact (hAff _ (h_fn_spec ⟨ch.length - 1, hLK⟩).1).2.1
        have hk1_idx : (⟨ch.length - 1, hLK⟩ : Fin K_len) ≤ k_one := iso.le_iff_le.mp hle_iso
        have hk1_lt : k_one.val < K_len := k_one.isLt
        have hk1_eq : (⟨ch.length - 1, hLK⟩ : Fin K_len) = k_one := by
          apply Fin.ext
          have h_le_val : ch.length - 1 ≤ k_one.val := hk1_idx
          change ch.length - 1 = k_one.val
          omega
        have hθ_one : θ (ch_fn ⟨ch.length - 1, hLK⟩) = 1 := by
          rw [(h_fn_spec ⟨ch.length - 1, hLK⟩).2, hk1_eq, hk1_val]
        have hfn_eq_q₁ : ch_fn ⟨ch.length - 1, hLK⟩ = q₁ :=
          hThetaInj _ (h_fn_spec ⟨ch.length - 1, hLK⟩).1 q₁ hq₁_seg (hθ_one.trans hθ_q₁.symm)
        rw [hfn_eq_q₁]
        exact hG10 v_old
      · intro m hm
        have hm1_K : m + 1 < K_len := by omega
        have hm0_K : m < K_len := by omega
        let i₀ : Fin K_len := ⟨m, hm0_K⟩
        let i₁ : Fin K_len := ⟨m + 1, hm1_K⟩
        let a : Fin K'.n := ch[m]'(Nat.lt_of_succ_lt hm)
        let b : Fin K'.n := ch[m + 1]'hm
        have ha_eq : a = ch_fn i₀ := by simp [a, ch, i₀]
        have hb_eq : b = ch_fn i₁ := by simp [b, ch, i₁]
        have ha_seg : a ∈ V_seg := ha_eq ▸ (h_fn_spec i₀).1
        have hb_seg : b ∈ V_seg := hb_eq ▸ (h_fn_spec i₁).1
        let θ₀ : ℝ := θ a
        let θ₁ : ℝ := θ b
        have hθ₀_iso : θ₀ = (iso i₀).1 := by
          dsimp [θ₀]
          rw [ha_eq, (h_fn_spec i₀).2]
        have hθ₁_iso : θ₁ = (iso i₁).1 := by
          dsimp [θ₁]
          rw [hb_eq, (h_fn_spec i₁).2]
        have hi_lt : i₀ < i₁ := by
          change m < m + 1
          omega
        have hθ₀_lt_θ₁ : θ₀ < θ₁ := by
          rw [hθ₀_iso, hθ₁_iso]
          exact iso.strictMono hi_lt
        obtain ⟨hθ₀_nn, _, ha_aff⟩ := hAff a ha_seg
        obtain ⟨_, hθ₁_le, hb_aff⟩ := hAff b hb_seg
        have hGapLt : ∀ q ∈ V_seg, θ q < θ₁ → θ q ≤ θ₀ := by
          intro q hq hlt
          have hθq_in : θ q ∈ Θ_seg := Finset.mem_image_of_mem θ hq
          let k_q : Fin K_len := iso.symm ⟨θ q, hθq_in⟩
          have hkq_val : (iso k_q).1 = θ q := by simp [k_q]
          have hlt_iso : iso k_q < iso i₁ := by
            change (iso k_q).1 < (iso i₁).1
            rw [hkq_val, ← hθ₁_iso]
            exact hlt
          have hkq_lt : k_q < i₁ := iso.lt_iff_lt.mp hlt_iso
          have hkq_le : k_q ≤ i₀ := by
            change k_q.val ≤ m
            have h_lt_val : k_q.val < m + 1 := hkq_lt
            omega
          have hle_iso : iso k_q ≤ iso i₀ := iso.monotone hkq_le
          change (iso k_q).1 ≤ (iso i₀).1 at hle_iso
          rw [hkq_val, ← hθ₀_iso] at hle_iso
          exact hle_iso
        have hGapGt : ∀ q ∈ V_seg, θ₀ < θ q → θ₁ ≤ θ q := by
          intro q hq hgt
          by_contra hnot
          have hlt : θ q < θ₁ := lt_of_not_ge hnot
          linarith [hGapLt q hq hlt]
        let θ_mid : ℝ := (θ₀ + θ₁) / 2
        have hmid_gt0 : 0 < θ_mid := by dsimp [θ_mid]; linarith
        have hmid_lt1 : θ_mid < 1 := by dsimp [θ_mid]; linarith
        have hmid_gt_θ₀ : θ₀ < θ_mid := by dsimp [θ_mid]; linarith
        have hmid_lt_θ₁ : θ_mid < θ₁ := by dsimp [θ_mid]; linarith
        let w_mid : Fin K₁.n → ℝ :=
          (1 - θ_mid) • (Pi.single u_old 1 : Fin K₁.n → ℝ) +
            θ_mid • (Pi.single v_old 1 : Fin K₁.n → ℝ)
        have hw_mid_carr : w_mid ∈ K₁.carrier := by
          refine ⟨t_old, ht_old, ?_, ?_, ?_⟩
          · intro j
            simp only [w_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : 0 ≤ (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) j := by
              by_cases hj : j = u_old <;> simp [hj]
            have h2 : 0 ≤ (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) j := by
              by_cases hj : j = v_old <;> simp [hj]
            nlinarith
          · simp only [w_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingleSum]
            ring
          · intro j hj_not
            have hju : j ≠ u_old := fun h => hj_not (huv_sub (by simp [h]))
            have hjv : j ≠ v_old := fun h => hj_not (huv_sub (by simp [h]))
            simp [w_mid, Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv]
        rw [← hSurj_ref] at hw_mid_carr
        rcases hw_mid_carr with ⟨z', ⟨t', ht'_mem, hz'_nn, hz'_sum, hz'_supp⟩, hz'_eq⟩
        have hz'_in_seg : ∀ q : Fin K'.n, 0 < z' q → q ∈ zhTetFinset t' ∧ q ∈ V_seg := by
          intro q hzq_pos
          have hq_tet : q ∈ zhTetFinset t' := by
            by_contra hq_not
            linarith [hz'_supp q hq_not]
          refine ⟨hq_tet, ?_⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ q, (hVertSimp q).1, (hVertSimp q).2, ?_⟩
          intro j hj_not
          have hju : j ≠ u_old := fun h => hj_not (by simp [h])
          have hjv : j ≠ v_old := fun h => hj_not (by simp [h])
          have hw_mid_j : w_mid j = 0 := by
            simp [w_mid, Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv]
          have hsum_zero : ∑ r : Fin K'.n, z' r * fc1sbVertPt K₁ M_grid ℒ r j = 0 := by
            rw [← hIotaApply z' j, hz'_eq, hw_mid_j]
          have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin K'.n)),
              0 ≤ z' r * fc1sbVertPt K₁ M_grid ℒ r j :=
            fun r _ => mul_nonneg (hz'_nn r) ((hVertSimp r).1 j)
          have hq_zero : z' q * fc1sbVertPt K₁ M_grid ℒ q j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero q (Finset.mem_univ q)
          rcases mul_eq_zero.mp hq_zero with hzq0 | hpt0
          · linarith
          · exact hpt0
        have hSumTheta : ∑ r : Fin K'.n, z' r * θ r = θ_mid := by
          have hv_eq := congrFun hz'_eq v_old
          rw [hIotaApply z' v_old] at hv_eq
          have hw_mid_v : w_mid v_old = θ_mid := by
            simp [w_mid, Pi.single_eq_of_ne (Ne.symm huv), Pi.single_eq_same]
          rw [hw_mid_v] at hv_eq
          exact hv_eq
        have hex_lo : ∃ q_lo : Fin K'.n, 0 < z' q_lo ∧ θ q_lo ≤ θ₀ := by
          by_contra hNoLo
          push_neg at hNoLo
          have hterm_ge : ∀ r ∈ (Finset.univ : Finset (Fin K'.n)), z' r * θ₁ ≤ z' r * θ r := by
            intro r _
            rcases eq_or_lt_of_le (hz'_nn r) with hzr0 | hzr_pos
            · rw [← hzr0]; simp
            · have hr_seg : r ∈ V_seg := (hz'_in_seg r hzr_pos).2
              have hgt : θ₀ < θ r := hNoLo r hzr_pos
              exact mul_le_mul_of_nonneg_left (hGapGt r hr_seg hgt) (hz'_nn r)
          have hsum_ge : ∑ r : Fin K'.n, z' r * θ₁ ≤ ∑ r : Fin K'.n, z' r * θ r :=
            Finset.sum_le_sum hterm_ge
          rw [← Finset.sum_mul, hz'_sum, one_mul, hSumTheta] at hsum_ge
          linarith
        have hex_hi : ∃ q_hi : Fin K'.n, 0 < z' q_hi ∧ θ₁ ≤ θ q_hi := by
          by_contra hNoHi
          push_neg at hNoHi
          have hterm_le : ∀ r ∈ (Finset.univ : Finset (Fin K'.n)), z' r * θ r ≤ z' r * θ₀ := by
            intro r _
            rcases eq_or_lt_of_le (hz'_nn r) with hzr0 | hzr_pos
            · rw [← hzr0]; simp
            · have hr_seg : r ∈ V_seg := (hz'_in_seg r hzr_pos).2
              have hlt : θ r < θ₁ := hNoHi r hzr_pos
              exact mul_le_mul_of_nonneg_left (hGapLt r hr_seg hlt) (hz'_nn r)
          have hsum_le : ∑ r : Fin K'.n, z' r * θ r ≤ ∑ r : Fin K'.n, z' r * θ₀ :=
            Finset.sum_le_sum hterm_le
          rw [← Finset.sum_mul, hz'_sum, one_mul, hSumTheta] at hsum_le
          linarith
        rcases hex_lo with ⟨q_lo, hzlo_pos, hθ_lo⟩
        rcases hex_hi with ⟨q_hi, hzhi_pos, hθ_hi⟩
        obtain ⟨hqlo_tet, hqlo_seg⟩ := hz'_in_seg q_lo hzlo_pos
        obtain ⟨hqhi_tet, hqhi_seg⟩ := hz'_in_seg q_hi hzhi_pos
        have hθ_lo_lt_hi : θ q_lo < θ q_hi := by linarith
        have hq_lo_ne_hi : q_lo ≠ q_hi := fun h => by rw [h] at hθ_lo_lt_hi; linarith
        have hSinglePrimeSum : ∀ c : Fin K'.n,
            ∑ r : Fin K'.n, (Pi.single c (1 : ℝ) : Fin K'.n → ℝ) r = 1 := by
          intro c
          rw [Finset.sum_eq_single c]
          · simp [Pi.single_eq_same]
          · intro r _ hrc
            simp [Pi.single_eq_of_ne hrc]
          · intro h_abs
            exact absurd (Finset.mem_univ c) h_abs
        have hNoChord : ∀ c ∈ V_seg, ¬ (θ q_lo < θ c ∧ θ c < θ q_hi) := by
          intro c hc_seg ⟨hc_gt, hc_lt⟩
          let α : ℝ := (θ q_hi - θ c) / (θ q_hi - θ q_lo)
          have hden_pos : 0 < θ q_hi - θ q_lo := by linarith
          have hden_ne : θ q_hi - θ q_lo ≠ 0 := ne_of_gt hden_pos
          have hα_pos : 0 < α := div_pos (by linarith) hden_pos
          have hα_lt1 : α < 1 := (div_lt_one hden_pos).mpr (by linarith)
          let z_seg : Fin K'.n → ℝ :=
            α • (Pi.single q_lo 1 : Fin K'.n → ℝ) +
              (1 - α) • (Pi.single q_hi 1 : Fin K'.n → ℝ)
          have hz_seg_carr : z_seg ∈ K'.carrier := by
            refine ⟨t', ht'_mem, ?_, ?_, ?_⟩
            · intro r
              simp only [z_seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h1 : 0 ≤ (Pi.single q_lo (1 : ℝ) : Fin K'.n → ℝ) r := by
                by_cases hr : r = q_lo <;> simp [hr]
              have h2 : 0 ≤ (Pi.single q_hi (1 : ℝ) : Fin K'.n → ℝ) r := by
                by_cases hr : r = q_hi <;> simp [hr]
              nlinarith
            · simp only [z_seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hSinglePrimeSum]
              ring
            · intro r hr_not
              have hr_lo : r ≠ q_lo := fun h => hr_not (h ▸ hqlo_tet)
              have hr_hi : r ≠ q_hi := fun h => hr_not (h ▸ hqhi_tet)
              simp [z_seg, Pi.single_eq_of_ne hr_lo, Pi.single_eq_of_ne hr_hi]
          obtain ⟨t_c, ht_c, hc_tet⟩ := hHasTet_K' c
          have hc_carr : (Pi.single c 1 : Fin K'.n → ℝ) ∈ K'.carrier := by
            refine ⟨t_c, ht_c, ?_, hSinglePrimeSum c, ?_⟩
            · intro r
              by_cases hr : r = c <;> simp [hr]
            · intro r hr_not
              have hrc : r ≠ c := fun h => hr_not (h ▸ hc_tet)
              simp [Pi.single_eq_of_ne hrc]
          have hImgEq : ι_ref z_seg = ι_ref (Pi.single c 1) := by
            dsimp [z_seg]
            rw [map_add, map_smul, map_smul,
              hIotaSingle q_lo, hIotaSingle q_hi, hIotaSingle c,
              (hAff q_lo hqlo_seg).2.2, (hAff q_hi hqhi_seg).2.2, (hAff c hc_seg).2.2]
            have hθ_comb : α * θ q_lo + (1 - α) * θ q_hi = θ c := by
              dsimp [α]
              field_simp [hden_ne]
              ring
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            let eu : ℝ := (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) j
            let ev : ℝ := (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) j
            change α * ((1 - θ q_lo) * eu + θ q_lo * ev) +
                (1 - α) * ((1 - θ q_hi) * eu + θ q_hi * ev) =
              (1 - θ c) * eu + θ c * ev
            linear_combination (ev - eu) * hθ_comb
          have hz_eq_c : z_seg = Pi.single c 1 := hInj_ref hz_seg_carr hc_carr hImgEq
          have h_at_lo := congrFun hz_eq_c q_lo
          simp only [z_seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hq_lo_ne_hi, mul_one, mul_zero, add_zero] at h_at_lo
          by_cases hqc : q_lo = c
          · rw [hqc, Pi.single_eq_same] at h_at_lo
            linarith
          · rw [Pi.single_eq_of_ne hqc] at h_at_lo
            linarith
        have hθ_lo_eq : θ q_lo = θ₀ := by
          rcases lt_or_eq_of_le hθ_lo with hlt | heq
          · exfalso
            exact hNoChord a ha_seg ⟨hlt, lt_of_lt_of_le hθ₀_lt_θ₁ hθ_hi⟩
          · exact heq
        have hθ_hi_eq : θ q_hi = θ₁ := by
          rcases lt_or_eq_of_le hθ_hi with hlt | heq
          · exfalso
            exact hNoChord b hb_seg ⟨lt_of_le_of_lt hθ_lo hθ₀_lt_θ₁, hlt⟩
          · exact heq.symm
        have ha_eq_lo : a = q_lo := hThetaInj a ha_seg q_lo hqlo_seg hθ_lo_eq.symm
        have hb_eq_hi : b = q_hi := hThetaInj b hb_seg q_hi hqhi_seg hθ_hi_eq.symm
        refine ⟨⟨t', ht'_mem, ?_⟩, θ₀, θ₁, hθ₀_nn, hθ₀_lt_θ₁, hθ₁_le,
          by rw [hIotaSingle a]; exact ha_aff,
          by rw [hIotaSingle b]; exact hb_aff⟩
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · change a ∈ zhTetFinset t'
          rw [ha_eq_lo]
          exact hqlo_tet
        · change b ∈ zhTetFinset t'
          rw [hb_eq_hi]
          exact hqhi_tet

  exact ⟨hC15, hC16, hC17⟩


theorem fc1sb_rel_join_carrier_bij_and_facets : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (δ_mesh : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      IsFC1iManifoldShell W₁₁ t₀ K₁ ι₁ f_minus₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1sbIotaRef K₁ M_grid ℒ
      let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι₁.comp ι_ref
      let f_minus_K' := fc1sbFMinus K₁ f_minus₁ M_grid ℒ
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
      K'.isBdryFace f_minus_K' ∧
      zhSimplexCarrier K'.n f_minus_K' ⊆ K'.bdryCarrier ∧
      ι_ref '' zhSimplexCarrier K'.n f_minus_K' = zhSimplexCarrier K₁.n f_minus₁ ∧
      (∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ↔
          ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
            ι_ref '' zhSimplexCarrier K'.n f' = zhSimplexCarrier K₁.n f) ∧
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ∃ b ∈ fc1sbBdryVerts K₁, ι_ref (Pi.single v' 1) = Pi.single b 1) ∧
      (∀ t' ∈ K'.tets,
        ∃ t ∈ K₁.tets,
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (∀ t ∈ fc1sbIntTets K₁,
        ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          (∀ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets,
            zhRefMapTet4 emb_t s_loc ∈ K'.tets ∧
            ∀ u ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
            ∀ v ∈ zhTetFinset (zhRefMapTet4 emb_t s_loc),
              dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
          (∀ t' ∈ K'.tets,
            (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
              zhStdTetEmbed K₁.n t '' wtOpenTet3).Nonempty →
            ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc)) ∧
      (∀ t' ∈ K'.tets,
        ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)) →
        (∀ u ∈ zhTetFinset t', ∀ v ∈ zhTetFinset t',
          dist (ι_ref (Pi.single u 1)) (ι_ref (Pi.single v 1)) < δ_mesh) ∧
        ∃ t ∈ fc1sbIntTets K₁, ∃ emb_t : Fin (zhRefTetComb M_grid ℒ t).n → Fin K'.n,
          Function.Injective emb_t ∧
          (∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
            ι_ref (Pi.single (emb_t v) 1) =
              zhStdTetEmbed K₁.n t ((zhRefTetComb M_grid ℒ t).pos v)) ∧
          ∃ s_loc ∈ (zhRefTetComb M_grid ℒ t).tets, t' = zhRefMapTet4 emb_t s_loc) ∧
      (∀ (u_old v_old : Fin K₁.n),
        (∃ t ∈ K₁.tets, ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t) →
        ∃ ch : List (Fin K'.n),
          1 ≤ ch.length ∧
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
                  θ₁ • (Pi.single v_old 1 : Fin K₁.n → ℝ))) :=
by
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ δ_mesh M_grid ℒ hArr hShell₁ hIso₁ hGlue
    K' ι_ref ι_K' f_minus_K'
  have hFC1_K₁ : IsFC1CombMan3 K₁ := hShell₁.1
  have hf_minus₁ : K₁.isBdryFace f_minus₁ := hShell₁.2.2.2.2.2.1
  obtain ⟨hNe_K₁, hNodup_K₁, hCard4_K₁, hHasTet_K₁, hMult_K₁, _⟩ := hFC1_K₁
  obtain ⟨hC1, hC2, hC3, hC4, hC7, hC14, hVertSimp, hBdryReadout, hLocalEmit⟩ :=
    fc1sb_emit_skeleton_and_carrier_surj K₁ δ_mesh M_grid ℒ
      hArr hNe_K₁ hNodup_K₁ hCard4_K₁ hHasTet_K₁ hGlue
  have hC6 : Set.InjOn ι_ref K'.carrier :=
    fc1sb_rel_join_weight_peeling_inj K₁ δ_mesh M_grid ℒ hArr hCard4_K₁ hGlue
  obtain ⟨hC5, hC8, hC9, hC10, hC11, hC12, hC13⟩ :=
    fc1sb_cramer_facet_mult_and_bdry_bij K₁ f_minus₁ δ_mesh M_grid ℒ
      hNodup_K₁ hCard4_K₁ hMult_K₁ hf_minus₁ hGlue
      hC2 hC6 hC7 hVertSimp hBdryReadout hLocalEmit
  obtain ⟨hC15, hC16, hC17⟩ :=
    fc1sb_int_tet_iso_and_edge_chains W₁₁ t₀ K₁ ι₁ δ_mesh M_grid ℒ
      hArr hNodup_K₁ hCard4_K₁ hIso₁ hGlue
      hC4 hC6 hC7 hVertSimp (fun t ht t' ht' => ((hLocalEmit t ht).2 t' ht').2.1)
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13,
    hC14, hC15, hC16, hC17⟩

