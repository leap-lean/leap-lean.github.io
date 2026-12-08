import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part02
import Submission.ConwayDiagram.OneHandle.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem seam_glue_square_perim_cycle_and_dichotomy (h_tilde h_tilde_inv : R3 → R3) (p : ℝ × ℝ) (s_seam c_rad : ℝ)
    (B_rem : Set R3) (V_seam : List R3) (L' : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hc_rad_pos : 0 < c_rad)
    (hClosed_B : IsClosed B_rem)
    (hDisj : Disjoint
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) B_rem)
    (hNodup_V : V_seam.Nodup)
    (hSub_V : ∀ v ∈ V_seam,
      v ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad})
    (hCorners_V : ∀ j : Fin 4, h_tilde (sleeveCornerRing p s_seam c_rad j) ∈ V_seam)
    (hSep : IsBdrySeparatedSurf L')
    (hBdry : annBdryCarrier L' =
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪ B_rem)
    (hVerts : ∀ v : R3,
      (v ∈ annSurfVerts L' ∧
        v ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ↔
        v ∈ V_seam)
    (hAff : ∀ e ∈ annBdryEdges L',
      e.1 ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad} →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e) :
    let C := sgOrderSeamVerts h_tilde_inv p c_rad V_seam
    let S_seam := h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}
    let E_seam := (annBdryEdges L').filter (fun e =>
      @decide (e.1 ∈ S_seam) (Classical.propDecidable _))
    4 ≤ C.length ∧
    C.Nodup ∧
    (∀ v : R3, v ∈ C ↔ v ∈ V_seam) ∧
    (E_seam.Perm (sgCycleDirEdges C) ∨ E_seam.Perm ((sgCycleDirEdges C).map Prod.swap)) :=
by
  let C := sgOrderSeamVerts h_tilde_inv p c_rad V_seam
  let Q_seam : Set R3 := {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}
  let S_seam : Set R3 := h_tilde '' Q_seam
  let pred_S : R3 × R3 → Bool := fun e => @decide (e.1 ∈ S_seam) (Classical.propDecidable _)
  let E_seam := (annBdryEdges L').filter pred_S
  change 4 ≤ C.length ∧ C.Nodup ∧ (∀ v : R3, v ∈ C ↔ v ∈ V_seam) ∧
    (E_seam.Perm (sgCycleDirEdges C) ∨ E_seam.Perm ((sgCycleDirEdges C).map Prod.swap))

  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hGetCongr : ∀ (l : List R3) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    rintro l i _ hi hj rfl
    rfl

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hClosed_S : IsClosed S_seam := by
    have hCont_mp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
      ((hCont_coord 1).sub continuous_const).abs.max (((hCont_coord 2).sub continuous_const).abs)
    have hCl_dom : IsClosed Q_seam :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter (isClosed_eq hCont_mp continuous_const)
    let B_sr : ℝ := |s_seam| + |p.1| + |p.2| + |c_rad|
    have hB_nonneg : 0 ≤ B_sr := by
      dsimp [B_sr]
      linarith [abs_nonneg s_seam, abs_nonneg p.1, abs_nonneg p.2, abs_nonneg c_rad]
    have hComp_dom : IsCompact Q_seam := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B_sr)) hCl_dom ?_
      intro x ⟨hx0, hxm⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hr_le : c_rad ≤ |c_rad| := le_abs_self c_rad
      have h1 : |x 1 - p.1| ≤ |c_rad| := le_trans (by rw [← hxm]; exact le_max_left _ _) hr_le
      have h2 : |x 2 - p.2| ≤ |c_rad| := le_trans (by rw [← hxm]; exact le_max_right _ _) hr_le
      have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      have hc0 : |x 0| ≤ B_sr := by
        rw [hx0]; dsimp [B_sr]; linarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg c_rad]
      have hc1 : |x 1| ≤ B_sr := by
        dsimp [B_sr]; linarith [abs_nonneg s_seam, abs_nonneg p.2]
      have hc2 : |x 2| ≤ B_sr := by
        dsimp [B_sr]; linarith [abs_nonneg s_seam, abs_nonneg p.1]
      have hsq0 : |x 0| ^ 2 ≤ B_sr ^ 2 := by nlinarith [abs_nonneg (x 0)]
      have hsq1 : |x 1| ^ 2 ≤ B_sr ^ 2 := by nlinarith [abs_nonneg (x 1)]
      have hsq2 : |x 2| ^ 2 ≤ B_sr ^ 2 := by nlinarith [abs_nonneg (x 2)]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have hn0 : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have hn1 : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have hn2 : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x]
    exact (hComp_dom.image hCont_ht).isClosed

  have hSegLeftOfDisjClosed : ∀ {u w z₀ : R3},
      segment ℝ u w ⊆ S_seam ∪ B_rem →
      z₀ ∈ segment ℝ u w → z₀ ∈ S_seam →
      segment ℝ u w ⊆ S_seam := by
    intro u w z₀ hSub hz₀_seg hz₀_S y hy_seg
    by_contra hy_notS
    have hPre : IsPreconnected (segment ℝ u w) := (convex_segment u w).isPreconnected
    have hSubUV : segment ℝ u w ⊆ B_remᶜ ∪ S_seamᶜ := by
      intro q _
      by_cases hqS : q ∈ S_seam
      · exact Or.inl (Set.disjoint_left.mp hDisj hqS)
      · exact Or.inr hqS
    have hInterU : (segment ℝ u w ∩ B_remᶜ).Nonempty :=
      ⟨z₀, hz₀_seg, Set.disjoint_left.mp hDisj hz₀_S⟩
    have hInterV : (segment ℝ u w ∩ S_seamᶜ).Nonempty := ⟨y, hy_seg, hy_notS⟩
    obtain ⟨q, hq_seg, hq_notB, hq_notS⟩ :=
      hPre B_remᶜ S_seamᶜ hClosed_B.isOpen_compl hClosed_S.isOpen_compl hSubUV hInterU hInterV
    rcases hSub hq_seg with hqS | hqB
    · exact hq_notS hqS
    · exact hq_notB hqB

  
  
  
  obtain ⟨_, ⟨_, hNodup_dir, hNonColl, hConf, hFan⟩, hSepTri⟩ := hSep

  have hMemSurfVerts : ∀ v : R3, v ∈ annSurfVerts L' ↔
      ∃ t ∈ L', v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]

  have hTriNe : ∀ t ∈ L', t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hNonColl t ht
      refine (collinear_pair ℝ t.2.1 t.2.2).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hEq
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hEq
      apply hNonColl t ht
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hEq
      · exact Or.inr rfl
    · intro hEq
      apply hNonColl t ht
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hEq

  have hNodup_bdry : (annBdryEdges L').Nodup := hNodup_dir.filter _

  have hBdryEdgeTri : ∀ e ∈ annBdryEdges L',
      e.1 ≠ e.2 ∧ e.1 ∈ annSurfVerts L' ∧ e.2 ∈ annSurfVerts L' ∧
      (e.2, e.1) ∉ annBdryEdges L' ∧
      ∃ t₁ ∈ L', e = (t₁.2.1, t₁.2.2) := by
    intro e he
    have he_filt := List.mem_filter.mp he
    have he_dir : e ∈ annDirEdges L' := he_filt.1
    have hrev_not_dir : (e.2, e.1) ∉ annDirEdges L' :=
      @of_decide_eq_true _ (Classical.propDecidable _) he_filt.2
    have hrev_not_bdry : (e.2, e.1) ∉ annBdryEdges L' :=
      fun h => hrev_not_dir (List.mem_filter.mp h).1
    have he1_car : e.1 ∈ annBdryCarrier L' := ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
    have he2_car : e.2 ∈ annBdryCarrier L' := ⟨e, he, right_mem_segment ℝ e.1 e.2⟩
    rcases List.mem_flatMap.mp he_dir with ⟨t₁, ht₁, he_t1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t1
    have ht1_not_car : t₁.1 ∉ annBdryCarrier L' := (hSepTri t₁ ht₁).1
    have he_eq : e = (t₁.2.1, t₁.2.2) := by
      rcases he_t1 with hEq | hEq | hEq
      · exfalso; rw [hEq] at he1_car; exact ht1_not_car he1_car
      · exact hEq
      · exfalso; rw [hEq] at he2_car; exact ht1_not_car he2_car
    refine ⟨?_, ?_, ?_, hrev_not_bdry, t₁, ht₁, he_eq⟩
    · rw [he_eq]; exact (hTriNe t₁ ht₁).2.1
    · rw [he_eq, hMemSurfVerts]; exact ⟨t₁, ht₁, Or.inr (Or.inl rfl)⟩
    · rw [he_eq, hMemSurfVerts]; exact ⟨t₁, ht₁, Or.inr (Or.inr rfl)⟩

  have hAvoid_bdry : ∀ e ∈ annBdryEdges L', ∀ v ∈ annSurfVerts L',
      v ∈ annBdryCarrier L' → v ∉ openSegment ℝ e.1 e.2 := by
    intro e he v hv_vert hv_car hv_open
    obtain ⟨huw, _, _, _, t₁, ht₁, he_eq⟩ := hBdryEdgeTri e he
    let g₁ := t₁.1
    let u := t₁.2.1
    let w := t₁.2.2
    have hu_eq : e.1 = u := congrArg Prod.fst he_eq
    have hw_eq : e.2 = w := congrArg Prod.snd he_eq
    rw [hu_eq, hw_eq] at huw hv_open
    have hu_car : u ∈ annBdryCarrier L' := by
      rw [← hu_eq]; exact ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
    have hw_car : w ∈ annBdryCarrier L' := by
      rw [← hw_eq]; exact ⟨e, he, right_mem_segment ℝ e.1 e.2⟩
    have hv_seg : v ∈ segment ℝ u w := openSegment_subset_segment ℝ u w hv_open
    rcases hv_open with ⟨c, d, hc, hd, hcd, hv_eq⟩
    have hvu : v ≠ u := by
      intro hEq
      have h0 : d • (w - u) = 0 := by
        calc d • (w - u) = (c • u + d • w) - (c + d) • u := by rw [smul_sub, add_smul]; abel
          _ = u - (1 : ℝ) • u := by rw [hv_eq, hEq, hcd]
          _ = 0 := by rw [one_smul, sub_self]
      rcases smul_eq_zero.mp h0 with hd0 | hwu0
      · linarith
      · exact huw (sub_eq_zero.mp hwu0).symm
    have hvw : v ≠ w := by
      intro hEq
      have h0 : c • (u - w) = 0 := by
        calc c • (u - w) = (c • u + d • w) - (c + d) • w := by rw [smul_sub, add_smul]; abel
          _ = w - (1 : ℝ) • w := by rw [hv_eq, hEq, hcd]
          _ = 0 := by rw [one_smul, sub_self]
      rcases smul_eq_zero.mp h0 with hc0 | huw0
      · linarith
      · exact huw (sub_eq_zero.mp huw0)
    have hv_t1 : v ∈ annTriSet t₁ := by
      refine (convex_convexHull ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)).segment_subset
        (subset_convexHull ℝ _ (by simp [u])) (subset_convexHull ℝ _ (by simp [w])) hv_seg
    rcases (hMemSurfVerts v).mp hv_vert with ⟨t₂, ht₂, hv_V2_disj⟩
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    have hv_V2 : v ∈ V₂ := by
      simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hv_V2_disj
    have hv_t2 : v ∈ annTriSet t₂ := subset_convexHull ℝ V₂ hv_V2
    have hv_inter : v ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hv_t1, hv_t2⟩
    rw [hConf t₁ ht₁ t₂ ht₂] at hv_inter
    have hu_in_V2 : u ∈ V₂ := by
      by_contra hu_not
      have hSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ V₂ ⊆ {g₁, w} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hu_not hx2)
        · exact Or.inr rfl
      have hv_gw : v ∈ segment ℝ g₁ w := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub hv_inter
      rcases hv_gw with ⟨a, b, _, _, hab, hgw_eq⟩
      have hvec : c • (u - w) = a • (g₁ - w) := by
        calc c • (u - w) = (c • u + d • w) - (c + d) • w := by rw [smul_sub, add_smul]; abel
          _ = (a • g₁ + b • w) - (a + b) • w := by rw [hv_eq, hgw_eq, hcd, hab]
          _ = a • (g₁ - w) := by rw [smul_sub, add_smul]; abel
      have hu_sub : u - w = (c⁻¹ * a) • (g₁ - w) := by
        calc u - w = c⁻¹ • (c • (u - w)) := (inv_smul_smul₀ (ne_of_gt hc) (u - w)).symm
          _ = c⁻¹ • (a • (g₁ - w)) := by rw [hvec]
          _ = (c⁻¹ * a) • (g₁ - w) := smul_smul c⁻¹ a (g₁ - w)
      have hu_aff : u = (c⁻¹ * a) • (g₁ - w) + w := eq_add_of_sub_eq hu_sub
      apply hNonColl t₁ ht₁
      refine (collinear_iff_of_mem (show w ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) by simp [w])).mpr
        ⟨g₁ - w, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by simp [g₁, w]⟩
      · exact ⟨c⁻¹ * a, hu_aff⟩
      · exact ⟨0, by simp [w]⟩
    have hw_in_V2 : w ∈ V₂ := by
      by_contra hw_not
      have hSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ V₂ ⊆ {g₁, u} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hw_not hx2)
      have hv_gu : v ∈ segment ℝ g₁ u := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub hv_inter
      rcases hv_gu with ⟨a, b, _, _, hab, hgu_eq⟩
      have hvec : d • (w - u) = a • (g₁ - u) := by
        calc d • (w - u) = (c • u + d • w) - (c + d) • u := by rw [smul_sub, add_smul]; abel
          _ = (a • g₁ + b • u) - (a + b) • u := by rw [hv_eq, hgu_eq, hcd, hab]
          _ = a • (g₁ - u) := by rw [smul_sub, add_smul]; abel
      have hw_sub : w - u = (d⁻¹ * a) • (g₁ - u) := by
        calc w - u = d⁻¹ • (d • (w - u)) := (inv_smul_smul₀ (ne_of_gt hd) (w - u)).symm
          _ = d⁻¹ • (a • (g₁ - u)) := by rw [hvec]
          _ = (d⁻¹ * a) • (g₁ - u) := smul_smul d⁻¹ a (g₁ - u)
      have hw_aff : w = (d⁻¹ * a) • (g₁ - u) + u := eq_add_of_sub_eq hw_sub
      apply hNonColl t₁ ht₁
      refine (collinear_iff_of_mem (show u ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) by simp [u])).mpr
        ⟨g₁ - u, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by simp [g₁, u]⟩
      · exact ⟨0, by simp [u]⟩
      · exact ⟨d⁻¹ * a, hw_aff⟩
    have ht2_not_car : t₂.1 ∉ annBdryCarrier L' := (hSepTri t₂ ht₂).1
    have hu_23 : u = t₂.2.1 ∨ u = t₂.2.2 := by
      simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in_V2
      rcases hu_in_V2 with h1 | h23
      · exfalso; rw [h1] at hu_car; exact ht2_not_car hu_car
      · exact h23
    have hw_23 : w = t₂.2.1 ∨ w = t₂.2.2 := by
      simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hw_in_V2
      rcases hw_in_V2 with h1 | h23
      · exfalso; rw [h1] at hw_car; exact ht2_not_car hw_car
      · exact h23
    have hv_23 : v = t₂.2.1 ∨ v = t₂.2.2 := by
      rcases hv_V2_disj with h1 | h23
      · exfalso; rw [h1] at hv_car; exact ht2_not_car hv_car
      · exact h23
    rcases hu_23 with hu2 | hu3 <;> rcases hw_23 with hw2 | hw3 <;> rcases hv_23 with hv2 | hv3
    · exact huw (hu2.trans hw2.symm)
    · exact huw (hu2.trans hw2.symm)
    · exact hvu (hv2.trans hu2.symm)
    · exact hvw (hv3.trans hw3.symm)
    · exact hvw (hv2.trans hw2.symm)
    · exact hvu (hv3.trans hu3.symm)
    · exact huw (hu3.trans hw3.symm)
    · exact huw (hu3.trans hw3.symm)

  have hLinkOutIff : ∀ v w : R3,
      (v, w) ∈ annDirEdges L' ↔ ∃ z : R3, (w, z) ∈ annLinkArrows L' v := by
    intro v w
    simp only [annDirEdges, annLinkArrows, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      obtain ⟨hne12, hne23, hne31⟩ := hTriNe t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hEq | hEq | hEq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.2, t, ht, ?_⟩
        rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.1, t, ht, ?_⟩
        rw [@decide_eq_false _ (Classical.propDecidable _) hne12.symm,
            @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.1, t, ht, ?_⟩
        rw [@decide_eq_false _ (Classical.propDecidable _) hne31,
            @decide_eq_false _ (Classical.propDecidable _) hne23.symm,
            @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
    · rintro ⟨z, t, ht, hopt⟩
      by_cases hv1 : v = t.1
      · rw [@decide_eq_true _ (Classical.propDecidable _) hv1] at hopt
        injection hopt with hpair
        obtain ⟨hw, _⟩ := Prod.mk.inj hpair
        exact ⟨t, ht, by simp [hv1, hw]⟩
      · rw [@decide_eq_false _ (Classical.propDecidable _) hv1] at hopt
        by_cases hv2 : v = t.2.1
        · rw [@decide_eq_true _ (Classical.propDecidable _) hv2] at hopt
          injection hopt with hpair
          obtain ⟨hw, _⟩ := Prod.mk.inj hpair
          exact ⟨t, ht, by simp [hv2, hw]⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hv2] at hopt
          by_cases hv3 : v = t.2.2
          · rw [@decide_eq_true _ (Classical.propDecidable _) hv3] at hopt
            injection hopt with hpair
            obtain ⟨hw, _⟩ := Prod.mk.inj hpair
            exact ⟨t, ht, by simp [hv3, hw]⟩
          · rw [@decide_eq_false _ (Classical.propDecidable _) hv3] at hopt
            cases hopt

  have hLinkInIff : ∀ u v : R3,
      (u, v) ∈ annDirEdges L' ↔ ∃ z : R3, (z, u) ∈ annLinkArrows L' v := by
    intro u v
    simp only [annDirEdges, annLinkArrows, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      obtain ⟨hne12, hne23, hne31⟩ := hTriNe t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hEq | hEq | hEq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.2, t, ht, ?_⟩
        rw [@decide_eq_false _ (Classical.propDecidable _) hne12.symm,
            @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.1, t, ht, ?_⟩
        rw [@decide_eq_false _ (Classical.propDecidable _) hne31,
            @decide_eq_false _ (Classical.propDecidable _) hne23.symm,
            @decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        refine ⟨t.2.1, t, ht, ?_⟩
        rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; rfl
    · rintro ⟨z, t, ht, hopt⟩
      by_cases hv1 : v = t.1
      · rw [@decide_eq_true _ (Classical.propDecidable _) hv1] at hopt
        injection hopt with hpair
        obtain ⟨_, hu⟩ := Prod.mk.inj hpair
        exact ⟨t, ht, by simp [hv1, hu]⟩
      · rw [@decide_eq_false _ (Classical.propDecidable _) hv1] at hopt
        by_cases hv2 : v = t.2.1
        · rw [@decide_eq_true _ (Classical.propDecidable _) hv2] at hopt
          injection hopt with hpair
          obtain ⟨_, hu⟩ := Prod.mk.inj hpair
          exact ⟨t, ht, by simp [hv2, hu]⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hv2] at hopt
          by_cases hv3 : v = t.2.2
          · rw [@decide_eq_true _ (Classical.propDecidable _) hv3] at hopt
            injection hopt with hpair
            obtain ⟨_, hu⟩ := Prod.mk.inj hpair
            exact ⟨t, ht, by simp [hv3, hu]⟩
          · rw [@decide_eq_false _ (Classical.propDecidable _) hv3] at hopt
            cases hopt

  have hOutUniq_bdry : ∀ v w₁ w₂ : R3,
      (v, w₁) ∈ annBdryEdges L' → (v, w₂) ∈ annBdryEdges L' → w₁ = w₂ := by
    intro v w₁ w₂ hw1_b hw2_b
    have hv_vert : v ∈ annSurfVerts L' := (hBdryEdgeTri (v, w₁) hw1_b).2.1
    obtain ⟨us, _, _, hBranch⟩ := hFan v hv_vert
    rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
    · exfalso
      have hw1_dir : (v, w₁) ∈ annDirEdges L' := (List.mem_filter.mp hw1_b).1
      have hw1_nrev : (w₁, v) ∉ annDirEdges L' :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hw1_b).2
      rcases (hLinkOutIff v w₁).mp hw1_dir with ⟨z, hz⟩
      rw [hPerm_cyc.mem_iff, List.mem_map] at hz
      rcases hz with ⟨i, _, hEq⟩
      have hw1_eq : us[i.val]'i.isLt = w₁ := congrArg Prod.fst hEq
      let j_val : ℕ := if i.val = 0 then us.length - 1 else i.val - 1
      have hj_lt : j_val < us.length := by
        dsimp [j_val]; split_ifs <;> omega
      have hj_mod : (j_val + 1) % us.length = i.val := by
        dsimp [j_val]
        split_ifs with hi0
        · have h1 : us.length - 1 + 1 = us.length := by omega
          rw [h1, Nat.mod_self, hi0]
        · have h1 : i.val - 1 + 1 = i.val := by omega
          rw [h1, Nat.mod_eq_of_lt i.isLt]
      have hmem_in : (us[j_val]'hj_lt, w₁) ∈ annLinkArrows L' v := by
        rw [hPerm_cyc.mem_iff, List.mem_map]
        refine ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
        rw [← hw1_eq]
        exact hGetCongr us _ _ hj_mod
      exact hw1_nrev ((hLinkInIff w₁ v).mpr ⟨us[j_val]'hj_lt, hmem_in⟩)
    · have hForce0 : ∀ w : R3, (v, w) ∈ annBdryEdges L' → w = us[0]'(by omega) := by
        intro w hw_b
        have hw_dir : (v, w) ∈ annDirEdges L' := (List.mem_filter.mp hw_b).1
        have hw_nrev : (w, v) ∉ annDirEdges L' :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hw_b).2
        rcases (hLinkOutIff v w).mp hw_dir with ⟨z, hz⟩
        rw [hPerm_lin.mem_iff, List.mem_map] at hz
        rcases hz with ⟨i, _, hEq⟩
        have hw_eq : us[i.val]'(by omega) = w := congrArg Prod.fst hEq
        by_cases hi0 : i.val = 0
        · rw [← hw_eq]
          exact hGetCongr us _ _ hi0
        · exfalso
          have hj_lt : i.val - 1 < us.length - 1 := by omega
          have hmem_in : (us[i.val - 1]'(by omega), w) ∈ annLinkArrows L' v := by
            rw [hPerm_lin.mem_iff, List.mem_map]
            refine ⟨⟨i.val - 1, hj_lt⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
            rw [← hw_eq]
            exact hGetCongr us _ _ (by dsimp only; omega)
          exact hw_nrev ((hLinkInIff w v).mpr ⟨us[i.val - 1]'(by omega), hmem_in⟩)
      exact (hForce0 w₁ hw1_b).trans (hForce0 w₂ hw2_b).symm

  have hInUniq_bdry : ∀ v u₁ u₂ : R3,
      (u₁, v) ∈ annBdryEdges L' → (u₂, v) ∈ annBdryEdges L' → u₁ = u₂ := by
    intro v u₁ u₂ hu1_b hu2_b
    have hv_vert : v ∈ annSurfVerts L' := (hBdryEdgeTri (u₁, v) hu1_b).2.2.1
    obtain ⟨us, _, _, hBranch⟩ := hFan v hv_vert
    rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
    · exfalso
      have hu1_dir : (u₁, v) ∈ annDirEdges L' := (List.mem_filter.mp hu1_b).1
      have hu1_nrev : (v, u₁) ∉ annDirEdges L' :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hu1_b).2
      rcases (hLinkInIff u₁ v).mp hu1_dir with ⟨z, hz⟩
      rw [hPerm_cyc.mem_iff, List.mem_map] at hz
      rcases hz with ⟨i, _, hEq⟩
      let j_val : ℕ := (i.val + 1) % us.length
      have hj_lt : j_val < us.length := Nat.mod_lt _ (by omega)
      have hu1_eq : us[j_val]'hj_lt = u₁ := congrArg Prod.snd hEq
      have hmem_out : (u₁, us[(j_val + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
          annLinkArrows L' v := by
        rw [hPerm_cyc.mem_iff, List.mem_map]
        exact ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, Prod.ext hu1_eq rfl⟩
      exact hu1_nrev ((hLinkOutIff v u₁).mpr ⟨_, hmem_out⟩)
    · have hForceLast : ∀ u : R3, (u, v) ∈ annBdryEdges L' →
          u = us[us.length - 1]'(by omega) := by
        intro u hu_b
        have hu_dir : (u, v) ∈ annDirEdges L' := (List.mem_filter.mp hu_b).1
        have hu_nrev : (v, u) ∉ annDirEdges L' :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hu_b).2
        rcases (hLinkInIff u v).mp hu_dir with ⟨z, hz⟩
        rw [hPerm_lin.mem_iff, List.mem_map] at hz
        rcases hz with ⟨i, _, hEq⟩
        have hu_eq : us[i.val + 1]'(by omega) = u := congrArg Prod.snd hEq
        by_cases hi_last : i.val + 1 = us.length - 1
        · rw [← hu_eq]
          exact hGetCongr us _ _ hi_last
        · exfalso
          have hj_lt : i.val + 1 < us.length - 1 := by
            have := i.isLt; omega
          have hmem_out : (u, us[i.val + 2]'(by omega)) ∈ annLinkArrows L' v := by
            rw [hPerm_lin.mem_iff, List.mem_map]
            exact ⟨⟨i.val + 1, hj_lt⟩, List.mem_finRange _, Prod.ext hu_eq rfl⟩
          exact hu_nrev ((hLinkOutIff v u).mpr ⟨_, hmem_out⟩)
      exact (hForceLast u₁ hu1_b).trans (hForceLast u₂ hu2_b).symm

  
  
  
  let π : R3 → ℝ := sgPerimCoord p c_rad
  let π_S : R3 → ℝ := fun x => if π x = 0 then 8 * c_rad else π x
  let f : R3 → ℝ := fun z => π (h_tilde_inv z)
  let f_S : R3 → ℝ := fun z => π_S (h_tilde_inv z)

  let x_E : ℝ → R3 := fun t => BraidClosure.mkR3 s_seam (p.1 + c_rad) (p.2 - c_rad + t)
  let x_N : ℝ → R3 := fun t => BraidClosure.mkR3 s_seam (p.1 + 3 * c_rad - t) (p.2 + c_rad)
  let x_W : ℝ → R3 := fun t => BraidClosure.mkR3 s_seam (p.1 - c_rad) (p.2 + 5 * c_rad - t)
  let x_S : ℝ → R3 := fun t => BraidClosure.mkR3 s_seam (p.1 - 7 * c_rad + t) (p.2 - c_rad)

  have hS_inv : ∀ z ∈ S_seam, h_tilde_inv z ∈ Q_seam ∧ h_tilde (h_tilde_inv z) = z := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hLeft_ht x]
    exact ⟨hx, rfl⟩

  have hAff_xE : ∀ a b α : ℝ, (1 - α) • x_E a + α • x_E b = x_E ((1 - α) * a + α * b) := by
    intro a b α
    refine hR3_ext ?_ ?_ ?_ <;>
      simp only [x_E, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2] <;> ring
  have hAff_xN : ∀ a b α : ℝ, (1 - α) • x_N a + α • x_N b = x_N ((1 - α) * a + α * b) := by
    intro a b α
    refine hR3_ext ?_ ?_ ?_ <;>
      simp only [x_N, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2] <;> ring
  have hAff_xW : ∀ a b α : ℝ, (1 - α) • x_W a + α • x_W b = x_W ((1 - α) * a + α * b) := by
    intro a b α
    refine hR3_ext ?_ ?_ ?_ <;>
      simp only [x_W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2] <;> ring
  have hAff_xS : ∀ a b α : ℝ, (1 - α) • x_S a + α • x_S b = x_S ((1 - α) * a + α * b) := by
    intro a b α
    refine hR3_ext ?_ ?_ ?_ <;>
      simp only [x_S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2] <;> ring

  have hBranchQ : ∀ x ∈ Q_seam,
      (0 ≤ π x ∧ π x < 2 * c_rad ∧ x = x_E (π x)) ∨
      (2 * c_rad ≤ π x ∧ π x < 4 * c_rad ∧ x = x_N (π x)) ∨
      (4 * c_rad ≤ π x ∧ π x < 6 * c_rad ∧ x = x_W (π x)) ∨
      (6 * c_rad ≤ π x ∧ π x < 8 * c_rad ∧ x = x_S (π x)) := by
    intro x ⟨hx0, hxm⟩
    let u₁ := x 1 - p.1
    let u₂ := x 2 - p.2
    have hu1_abs : |u₁| ≤ c_rad := by rw [← hxm]; exact le_max_left _ _
    have hu2_abs : |u₂| ≤ c_rad := by rw [← hxm]; exact le_max_right _ _
    rcases abs_le.mp hu1_abs with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp hu2_abs with ⟨hu2_lo, hu2_hi⟩
    have h_or : (u₁ = c_rad ∨ u₁ = -c_rad) ∨ (u₂ = c_rad ∨ u₂ = -c_rad) := by
      rcases max_choice (|u₁|) (|u₂|) with hm | hm
      · rw [hm] at hxm
        exact Or.inl ((abs_eq (le_of_lt hc_rad_pos)).mp hxm)
      · rw [hm] at hxm
        exact Or.inr ((abs_eq (le_of_lt hc_rad_pos)).mp hxm)
    dsimp only [π]
    unfold sgPerimCoord
    dsimp only
    by_cases hB1 : u₁ = c_rad ∧ u₂ < c_rad
    · rw [if_pos hB1]
      left
      refine ⟨by dsimp [u₂] at hu2_lo ⊢; linarith,
        by dsimp [u₂] at hB1 ⊢; linarith,
        hR3_ext hx0 (by dsimp [u₁] at hB1; simp only [x_E, hMk1]; linarith)
          (by dsimp [u₂]; simp only [x_E, hMk2]; ring)⟩
    · rw [if_neg hB1]
      by_cases hB2 : u₂ = c_rad ∧ -c_rad < u₁
      · rw [if_pos hB2]
        right; left
        refine ⟨by dsimp [u₁] at hu1_hi ⊢; linarith,
          by dsimp [u₁] at hB2 ⊢; linarith,
          hR3_ext hx0 (by dsimp [u₁]; simp only [x_N, hMk1]; ring)
            (by dsimp [u₂] at hB2; simp only [x_N, hMk2]; linarith)⟩
      · rw [if_neg hB2]
        by_cases hB3 : u₁ = -c_rad ∧ -c_rad < u₂
        · rw [if_pos hB3]
          right; right; left
          refine ⟨by dsimp [u₂] at hu2_hi ⊢; linarith,
            by dsimp [u₂] at hB3 ⊢; linarith,
            hR3_ext hx0 (by dsimp [u₁] at hB3; simp only [x_W, hMk1]; linarith)
              (by dsimp [u₂]; simp only [x_W, hMk2]; ring)⟩
        · rw [if_neg hB3]
          right; right; right
          have hu1_lt : u₁ < c_rad := by
            rcases lt_or_eq_of_le hu1_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hu2_hi with hlt2 | heq2
              · exact hB1 ⟨heq, hlt2⟩
              · exact hB2 ⟨heq2, by linarith⟩
          have hu2_ne_pos : u₂ ≠ c_rad := by
            intro heq2
            rcases lt_or_eq_of_le hu1_lo with hgt1 | heq1
            · exact hB2 ⟨heq2, hgt1⟩
            · exact hB3 ⟨heq1.symm, by linarith⟩
          have hu2_eq_neg : u₂ = -c_rad := by
            rcases h_or with (h1p | h1m) | (h2p | h2m)
            · linarith
            · rcases lt_or_eq_of_le hu2_lo with hgt2 | heq2
              · exact False.elim (hB3 ⟨h1m, hgt2⟩)
              · exact heq2.symm
            · exact False.elim (hu2_ne_pos h2p)
            · exact h2m
          refine ⟨by dsimp [u₁] at hu1_lo ⊢; linarith,
            by dsimp [u₁] at hu1_lt ⊢; linarith,
            hR3_ext hx0 (by dsimp [u₁]; simp only [x_S, hMk1]; ring)
              (by dsimp [u₂] at hu2_eq_neg; simp only [x_S, hMk2]; linarith)⟩

  have hInj_pi : Set.InjOn π Q_seam := by
    intro x hx y hy hEq
    rcases hBranchQ x hx with ⟨hx0, hx2, hxE⟩ | ⟨hx2, hx4, hxN⟩ | ⟨hx4, hx6, hxW⟩ | ⟨hx6, hx8, hxS⟩ <;>
      rcases hBranchQ y hy with ⟨hy0, hy2, hyE⟩ | ⟨hy2, hy4, hyN⟩ | ⟨hy4, hy6, hyW⟩ | ⟨hy6, hy8, hyS⟩
    · rw [hxE, hyE, hEq]
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [hxN, hyN, hEq]
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [hxW, hyW, hEq]
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [hxS, hyS, hEq]

  have hInj_f : Set.InjOn f S_seam := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨hq₁, hid₁⟩ := hS_inv z₁ hz₁
    obtain ⟨hq₂, hid₂⟩ := hS_inv z₂ hz₂
    have hinv_eq : h_tilde_inv z₁ = h_tilde_inv z₂ := hInj_pi hq₁ hq₂ hEq
    rw [← hid₁, ← hid₂, hinv_eq]

  have hSideE_iff : ∀ x ∈ Q_seam,
      (x 1 - p.1 = c_rad ↔ (0 ≤ π x ∧ π x ≤ 2 * c_rad)) ∧
      ((0 ≤ π x ∧ π x ≤ 2 * c_rad) → x = x_E (π x)) := by
    intro x hx
    rcases hBranchQ x hx with ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩
    · refine ⟨⟨fun _ => ⟨hlo, le_of_lt hhi⟩, fun _ => ?_⟩, fun _ => hEq⟩
      have h1 : x 1 = p.1 + c_rad := congrArg (fun u : R3 => u 1) hEq
      linarith
    · have h1 : x 1 = p.1 + 3 * c_rad - π x := congrArg (fun u : R3 => u 1) hEq
      have h2 : x 2 = p.2 + c_rad := congrArg (fun u : R3 => u 2) hEq
      refine ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨_, hle⟩ => by linarith⟩, fun ⟨_, hle⟩ => ?_⟩
      exact hR3_ext hx.1 (by simp only [x_E, hMk1]; linarith)
        (by simp only [x_E, hMk2]; linarith)
    · have h1 : x 1 = p.1 - c_rad := congrArg (fun u : R3 => u 1) hEq
      exact ⟨⟨fun h => by linarith, fun ⟨_, hle⟩ => by linarith⟩, fun ⟨_, hle⟩ => by linarith⟩
    · have h1 : x 1 = p.1 - 7 * c_rad + π x := congrArg (fun u : R3 => u 1) hEq
      exact ⟨⟨fun h => by linarith, fun ⟨_, hle⟩ => by linarith⟩, fun ⟨_, hle⟩ => by linarith⟩

  have hSideN_iff : ∀ x ∈ Q_seam,
      (x 2 - p.2 = c_rad ↔ (2 * c_rad ≤ π x ∧ π x ≤ 4 * c_rad)) ∧
      ((2 * c_rad ≤ π x ∧ π x ≤ 4 * c_rad) → x = x_N (π x)) := by
    intro x hx
    rcases hBranchQ x hx with ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩
    · have h2 : x 2 = p.2 - c_rad + π x := congrArg (fun u : R3 => u 2) hEq
      exact ⟨⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩, fun ⟨hge, _⟩ => by linarith⟩
    · refine ⟨⟨fun _ => ⟨hlo, le_of_lt hhi⟩, fun _ => ?_⟩, fun _ => hEq⟩
      have h2 : x 2 = p.2 + c_rad := congrArg (fun u : R3 => u 2) hEq
      linarith
    · have h1 : x 1 = p.1 - c_rad := congrArg (fun u : R3 => u 1) hEq
      have h2 : x 2 = p.2 + 5 * c_rad - π x := congrArg (fun u : R3 => u 2) hEq
      refine ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨_, hle⟩ => by linarith⟩, fun ⟨_, hle⟩ => ?_⟩
      exact hR3_ext hx.1 (by simp only [x_N, hMk1]; linarith)
        (by simp only [x_N, hMk2]; linarith)
    · have h2 : x 2 = p.2 - c_rad := congrArg (fun u : R3 => u 2) hEq
      exact ⟨⟨fun h => by linarith, fun ⟨_, hle⟩ => by linarith⟩, fun ⟨_, hle⟩ => by linarith⟩

  have hSideW_iff : ∀ x ∈ Q_seam,
      (x 1 - p.1 = -c_rad ↔ (4 * c_rad ≤ π x ∧ π x ≤ 6 * c_rad)) ∧
      ((4 * c_rad ≤ π x ∧ π x ≤ 6 * c_rad) → x = x_W (π x)) := by
    intro x hx
    rcases hBranchQ x hx with ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩
    · have h1 : x 1 = p.1 + c_rad := congrArg (fun u : R3 => u 1) hEq
      exact ⟨⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩, fun ⟨hge, _⟩ => by linarith⟩
    · have h1 : x 1 = p.1 + 3 * c_rad - π x := congrArg (fun u : R3 => u 1) hEq
      exact ⟨⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩, fun ⟨hge, _⟩ => by linarith⟩
    · refine ⟨⟨fun _ => ⟨hlo, le_of_lt hhi⟩, fun _ => ?_⟩, fun _ => hEq⟩
      have h1 : x 1 = p.1 - c_rad := congrArg (fun u : R3 => u 1) hEq
      linarith
    · have h1 : x 1 = p.1 - 7 * c_rad + π x := congrArg (fun u : R3 => u 1) hEq
      have h2 : x 2 = p.2 - c_rad := congrArg (fun u : R3 => u 2) hEq
      refine ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨_, hle⟩ => by linarith⟩, fun ⟨_, hle⟩ => ?_⟩
      exact hR3_ext hx.1 (by simp only [x_W, hMk1]; linarith)
        (by simp only [x_W, hMk2]; linarith)

  have hSideS_iff : ∀ x ∈ Q_seam,
      (x 2 - p.2 = -c_rad ↔ (6 * c_rad ≤ π_S x ∧ π_S x ≤ 8 * c_rad)) ∧
      ((6 * c_rad ≤ π_S x ∧ π_S x ≤ 8 * c_rad) → x = x_S (π_S x)) := by
    intro x hx
    rcases hBranchQ x hx with ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩ | ⟨hlo, hhi, hEq⟩
    · have h1 : x 1 = p.1 + c_rad := congrArg (fun u : R3 => u 1) hEq
      have h2 : x 2 = p.2 - c_rad + π x := congrArg (fun u : R3 => u 2) hEq
      by_cases h0 : π x = 0
      · have hps : π_S x = 8 * c_rad := if_pos h0
        refine ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => by linarith⟩, fun _ => ?_⟩
        exact hR3_ext hx.1 (by simp only [x_S, hMk1]; linarith)
          (by simp only [x_S, hMk2]; linarith)
      · have hpos : 0 < π x := lt_of_le_of_ne hlo (Ne.symm h0)
        have hps : π_S x = π x := if_neg h0
        exact ⟨⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩, fun ⟨hge, _⟩ => by linarith⟩
    · have h2 : x 2 = p.2 + c_rad := congrArg (fun u : R3 => u 2) hEq
      have hps : π_S x = π x := if_neg (by linarith)
      exact ⟨⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩, fun ⟨hge, _⟩ => by linarith⟩
    · have h2 : x 2 = p.2 + 5 * c_rad - π x := congrArg (fun u : R3 => u 2) hEq
      have hps : π_S x = π x := if_neg (by linarith)
      exact ⟨⟨fun h => by linarith, fun ⟨hge, _⟩ => by linarith⟩, fun ⟨hge, _⟩ => by linarith⟩
    · have h2 : x 2 = p.2 - c_rad := congrArg (fun u : R3 => u 2) hEq
      have hps : π_S x = π x := if_neg (by linarith)
      refine ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => by linarith⟩, fun _ => ?_⟩
      rw [hps]; exact hEq

  have hxE_eval : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * c_rad → x_E t ∈ Q_seam ∧ π (x_E t) = t := by
    intro t ht0 ht2
    have hq : x_E t ∈ Q_seam := by
      refine ⟨rfl, ?_⟩
      have h1 : |(x_E t) 1 - p.1| = c_rad := by
        change |p.1 + c_rad - p.1| = c_rad
        rw [add_sub_cancel_left, abs_of_pos hc_rad_pos]
      have h2 : |(x_E t) 2 - p.2| ≤ c_rad := by
        change |p.2 - c_rad + t - p.2| ≤ c_rad
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1, max_eq_left h2]
    have he1 : (x_E t) 1 - p.1 = c_rad := by change p.1 + c_rad - p.1 = c_rad; ring
    have hb := ((hSideE_iff (x_E t) hq).1).mp he1
    have hEq := (hSideE_iff (x_E t) hq).2 hb
    have h2eq : (x_E t) 2 = (x_E (π (x_E t))) 2 := congrArg (fun u : R3 => u 2) hEq
    change p.2 - c_rad + t = p.2 - c_rad + π (x_E t) at h2eq
    exact ⟨hq, by linarith⟩

  have hxN_eval : ∀ t : ℝ, 2 * c_rad ≤ t → t ≤ 4 * c_rad → x_N t ∈ Q_seam ∧ π (x_N t) = t := by
    intro t ht2 ht4
    have hq : x_N t ∈ Q_seam := by
      refine ⟨rfl, ?_⟩
      have h1 : |(x_N t) 1 - p.1| ≤ c_rad := by
        change |p.1 + 3 * c_rad - t - p.1| ≤ c_rad
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |(x_N t) 2 - p.2| = c_rad := by
        change |p.2 + c_rad - p.2| = c_rad
        rw [add_sub_cancel_left, abs_of_pos hc_rad_pos]
      rw [h2, max_eq_right h1]
    have hn2 : (x_N t) 2 - p.2 = c_rad := by change p.2 + c_rad - p.2 = c_rad; ring
    have hb := ((hSideN_iff (x_N t) hq).1).mp hn2
    have hEq := (hSideN_iff (x_N t) hq).2 hb
    have h1eq : (x_N t) 1 = (x_N (π (x_N t))) 1 := congrArg (fun u : R3 => u 1) hEq
    change p.1 + 3 * c_rad - t = p.1 + 3 * c_rad - π (x_N t) at h1eq
    exact ⟨hq, by linarith⟩

  have hxW_eval : ∀ t : ℝ, 4 * c_rad ≤ t → t ≤ 6 * c_rad → x_W t ∈ Q_seam ∧ π (x_W t) = t := by
    intro t ht4 ht6
    have hq : x_W t ∈ Q_seam := by
      refine ⟨rfl, ?_⟩
      have h1 : |(x_W t) 1 - p.1| = c_rad := by
        change |p.1 - c_rad - p.1| = c_rad
        have : p.1 - c_rad - p.1 = -c_rad := by ring
        rw [this, abs_neg, abs_of_pos hc_rad_pos]
      have h2 : |(x_W t) 2 - p.2| ≤ c_rad := by
        change |p.2 + 5 * c_rad - t - p.2| ≤ c_rad
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h1, max_eq_left h2]
    have hw1 : (x_W t) 1 - p.1 = -c_rad := by change p.1 - c_rad - p.1 = -c_rad; ring
    have hb := ((hSideW_iff (x_W t) hq).1).mp hw1
    have hEq := (hSideW_iff (x_W t) hq).2 hb
    have h2eq : (x_W t) 2 = (x_W (π (x_W t))) 2 := congrArg (fun u : R3 => u 2) hEq
    change p.2 + 5 * c_rad - t = p.2 + 5 * c_rad - π (x_W t) at h2eq
    exact ⟨hq, by linarith⟩

  have hxS_eval : ∀ t : ℝ, 6 * c_rad ≤ t → t < 8 * c_rad → x_S t ∈ Q_seam ∧ π (x_S t) = t := by
    intro t ht6 ht8
    have hq : x_S t ∈ Q_seam := by
      refine ⟨rfl, ?_⟩
      have h1 : |(x_S t) 1 - p.1| ≤ c_rad := by
        change |p.1 - 7 * c_rad + t - p.1| ≤ c_rad
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |(x_S t) 2 - p.2| = c_rad := by
        change |p.2 - c_rad - p.2| = c_rad
        have : p.2 - c_rad - p.2 = -c_rad := by ring
        rw [this, abs_neg, abs_of_pos hc_rad_pos]
      rw [h2, max_eq_right h1]
    have hs2 : (x_S t) 2 - p.2 = -c_rad := by change p.2 - c_rad - p.2 = -c_rad; ring
    have hb := ((hSideS_iff (x_S t) hq).1).mp hs2
    have hEq := (hSideS_iff (x_S t) hq).2 hb
    have h1eq : (x_S t) 1 = (x_S (π_S (x_S t))) 1 := congrArg (fun u : R3 => u 1) hEq
    change p.1 - 7 * c_rad + t = p.1 - 7 * c_rad + π_S (x_S t) at h1eq
    have hps_eq : π_S (x_S t) = t := by linarith
    have hpi_ne0 : π (x_S t) ≠ 0 := by
      intro h0
      have : π_S (x_S t) = 8 * c_rad := if_pos h0
      linarith
    have hps_pi : π_S (x_S t) = π (x_S t) := if_neg hpi_ne0
    exact ⟨hq, hps_pi.symm.trans hps_eq⟩

  let K_c : Fin 4 → R3 := fun j => h_tilde (sleeveCornerRing p s_seam c_rad j)
  have hf_K0 : f (K_c 0) = 0 := by
    change π (h_tilde_inv (h_tilde (sleeveCornerRing p s_seam c_rad 0))) = 0
    rw [hLeft_ht]
    have hEq : sleeveCornerRing p s_seam c_rad 0 = x_E 0 :=
      hR3_ext rfl rfl (by change p.2 - c_rad = p.2 - c_rad + 0; ring)
    rw [hEq]; exact (hxE_eval 0 le_rfl (by linarith)).2
  have hf_K1 : f (K_c 1) = 2 * c_rad := by
    change π (h_tilde_inv (h_tilde (sleeveCornerRing p s_seam c_rad 1))) = 2 * c_rad
    rw [hLeft_ht]
    have hEq : sleeveCornerRing p s_seam c_rad 1 = x_E (2 * c_rad) :=
      hR3_ext rfl rfl (by change p.2 + c_rad = p.2 - c_rad + 2 * c_rad; ring)
    rw [hEq]; exact (hxE_eval (2 * c_rad) (by linarith) le_rfl).2
  have hf_K2 : f (K_c 2) = 4 * c_rad := by
    change π (h_tilde_inv (h_tilde (sleeveCornerRing p s_seam c_rad 2))) = 4 * c_rad
    rw [hLeft_ht]
    have hEq : sleeveCornerRing p s_seam c_rad 2 = x_N (4 * c_rad) :=
      hR3_ext rfl (by change p.1 - c_rad = p.1 + 3 * c_rad - 4 * c_rad; ring) rfl
    rw [hEq]; exact (hxN_eval (4 * c_rad) (by linarith) le_rfl).2
  have hf_K3 : f (K_c 3) = 6 * c_rad := by
    change π (h_tilde_inv (h_tilde (sleeveCornerRing p s_seam c_rad 3))) = 6 * c_rad
    rw [hLeft_ht]
    have hEq : sleeveCornerRing p s_seam c_rad 3 = x_W (6 * c_rad) :=
      hR3_ext rfl rfl (by change p.2 - c_rad = p.2 + 5 * c_rad - 6 * c_rad; ring)
    rw [hEq]; exact (hxW_eval (6 * c_rad) (by linarith) le_rfl).2

  
  let le_fn : R3 → R3 → Bool := fun v₁ v₂ =>
    @decide (f v₁ ≤ f v₂) (Classical.propDecidable _)
  have hPerm_C : C.Perm V_seam := List.mergeSort_perm V_seam le_fn
  have hNodup_C : C.Nodup := hPerm_C.nodup_iff.mpr hNodup_V
  have hMem_C : ∀ v : R3, v ∈ C ↔ v ∈ V_seam := fun v => hPerm_C.mem_iff
  have hSub_C : ∀ v ∈ C, v ∈ S_seam := fun v hv => hSub_V v ((hMem_C v).mp hv)

  have hLe_trans : ∀ a b c : R3, le_fn a b = true → le_fn b c = true → le_fn a c = true := by
    intro a b c hab hbc
    exact @decide_eq_true _ (Classical.propDecidable _)
      (le_trans (@of_decide_eq_true _ (Classical.propDecidable _) hab)
                (@of_decide_eq_true _ (Classical.propDecidable _) hbc))
  have hLe_total : ∀ a b : R3, (le_fn a b || le_fn b a) = true := by
    intro a b
    rw [Bool.or_eq_true]
    rcases le_total (f a) (f b) with h | h
    · exact Or.inl (@decide_eq_true _ (Classical.propDecidable _) h)
    · exact Or.inr (@decide_eq_true _ (Classical.propDecidable _) h)
  have hPair_C : List.Pairwise (fun a b => f a ≤ f b) C :=
    (List.pairwise_mergeSort hLe_trans hLe_total V_seam).imp
      (fun h => @of_decide_eq_true _ (Classical.propDecidable _) h)

  have hLen_C : 4 ≤ C.length := by
    let L4 : List R3 := [K_c 0, K_c 1, K_c 2, K_c 3]
    have hNodup_4 : L4.Nodup := by
      simp only [L4, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, and_true, List.nodup_nil]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        (intro hEq; have := congrArg f hEq; linarith [hf_K0, hf_K1, hf_K2, hf_K3])
    have hSub_4 : L4 ⊆ C := by
      intro v hv
      simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [hMem_C]
      rcases hv with rfl | rfl | rfl | rfl <;> exact hCorners_V _
    exact (hNodup_4.subperm hSub_4).length_le

  let M : ℕ := C.length
  have hM4 : 4 ≤ M := hLen_C

  have hf_strictMono : ∀ {i j : ℕ} (hi : i < M) (hj : j < M), i < j →
      f (C[i]'hi) < f (C[j]'hj) := by
    intro i j hi hj hij
    have hle : f (C[i]'hi) ≤ f (C[j]'hj) :=
      List.pairwise_iff_getElem.mp hPair_C i j hi hj hij
    have hne : f (C[i]'hi) ≠ f (C[j]'hj) := by
      intro hEq
      have hv_eq : C[i]'hi = C[j]'hj :=
        hInj_f (hSub_C _ (List.getElem_mem hi)) (hSub_C _ (List.getElem_mem hj)) hEq
      have hij_eq : i = j := (hNodup_C.getElem_inj_iff).mp hv_eq
      omega
    exact lt_of_le_of_ne hle hne

  have hf_mono : ∀ {i j : ℕ} (hi : i < M) (hj : j < M), i ≤ j →
      f (C[i]'hi) ≤ f (C[j]'hj) := by
    intro i j hi hj hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact le_of_lt (hf_strictMono hi hj hlt)
    · exact le_rfl

  have hf_bounds : ∀ (k : ℕ) (hk : k < M), 0 ≤ f (C[k]'hk) ∧ f (C[k]'hk) < 8 * c_rad := by
    intro k hk
    have hq := (hS_inv _ (hSub_C _ (List.getElem_mem hk))).1
    rcases hBranchQ _ hq with ⟨h0, h2, _⟩ | ⟨h2, h4, _⟩ | ⟨h4, h6, _⟩ | ⟨h6, h8, _⟩ <;>
      exact ⟨by linarith, by linarith⟩

  have hf_C0 : f (C[0]'(by omega)) = 0 := by
    have hK0_mem : K_c 0 ∈ C := (hMem_C _).mpr (hCorners_V 0)
    rcases List.mem_iff_getElem.mp hK0_mem with ⟨idx, hidx, hEq⟩
    have hle1 : (0 : ℝ) ≤ f (C[0]'(by omega)) := (hf_bounds 0 (by omega)).1
    have hle2 : f (C[0]'(by omega)) ≤ f (C[idx]'hidx) := hf_mono (by omega) hidx (Nat.zero_le idx)
    rw [hEq, hf_K0] at hle2
    linarith

  have hfS_C0 : f_S (C[0]'(by omega)) = 8 * c_rad := if_pos hf_C0

  have hfS_pos : ∀ (k : ℕ) (hk : k < M), 0 < k → f_S (C[k]'hk) = f (C[k]'hk) := by
    intro k hk hk_pos
    have hgt : 0 < f (C[k]'hk) := by
      rw [← hf_C0]
      exact hf_strictMono (by omega) hk hk_pos
    exact if_neg (ne_of_gt hgt)

  
  have hBetweenContra : ∀ {e : R3 × R3} {g : ℝ → R3} {t₁ t₂ t_v : ℝ} {v : R3},
      segment ℝ e.1 e.2 ⊆ S_seam →
      (∀ w ∈ C, w ∉ openSegment ℝ e.1 e.2) →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e →
      (∀ a b α : ℝ, (1 - α) • g a + α • g b = g ((1 - α) * a + α * b)) →
      v ∈ C →
      h_tilde_inv e.1 = g t₁ →
      h_tilde_inv e.2 = g t₂ →
      h_tilde_inv v = g t_v →
      ((t₁ < t_v ∧ t_v < t₂) ∨ (t₂ < t_v ∧ t_v < t₁)) →
      False := by
    intro e g t₁ t₂ t_v v hSeg_S hAvoid hAff_e hg_aff hv_C he1_g he2_g hv_g hBetw
    let α : ℝ := (t_v - t₁) / (t₂ - t₁)
    have hα_Ioo : 0 < α ∧ α < 1 ∧ t₂ - t₁ ≠ 0 := by
      rcases hBetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), by linarith⟩
      · refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith), by linarith⟩
    obtain ⟨hα0, hα1, hsub_ne⟩ := hα_Ioo
    have ht_comb : (1 - α) * t₁ + α * t₂ = t_v := by
      dsimp [α]; field_simp [hsub_ne]; ring
    let z : R3 := (1 - α) • e.1 + α • e.2
    have hz_open : z ∈ openSegment ℝ e.1 e.2 :=
      ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
    have hz_S : z ∈ S_seam := hSeg_S (openSegment_subset_segment ℝ e.1 e.2 hz_open)
    have hv_S : v ∈ S_seam := hSub_C v hv_C
    have hinv_z : h_tilde_inv z = h_tilde_inv v := by
      calc h_tilde_inv z
          = (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2 :=
            hAff_e.1 α ⟨le_of_lt hα0, le_of_lt hα1⟩
        _ = (1 - α) • g t₁ + α • g t₂ := by rw [he1_g, he2_g]
        _ = g ((1 - α) * t₁ + α * t₂) := hg_aff t₁ t₂ α
        _ = g t_v := by rw [ht_comb]
        _ = h_tilde_inv v := hv_g.symm
    have hv_eq_z : v = z := by
      rw [← (hS_inv v hv_S).2, ← (hS_inv z hz_S).2, hinv_z]
    rw [← hv_eq_z] at hz_open
    exact hAvoid v hv_C hz_open

  
  have hChord : ∀ e : R3 × R3,
      e.1 ≠ e.2 → e.1 ∈ C → e.2 ∈ C →
      segment ℝ e.1 e.2 ⊆ S_seam →
      (∀ v ∈ C, v ∉ openSegment ℝ e.1 e.2) →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e →
      e ∈ sgCycleDirEdges C ∨ (e.2, e.1) ∈ sgCycleDirEdges C := by
    intro e he_ne he1_C he2_C hSeg_S hAvoid hAff_e
    rcases List.mem_iff_getElem.mp he1_C with ⟨i, hi, hi_eq⟩
    rcases List.mem_iff_getElem.mp he2_C with ⟨j, hj, hj_eq⟩
    have hij_ne : i ≠ j := by
      intro hEq; apply he_ne; rw [← hi_eq, ← hj_eq]; exact hGetCongr C hi hj hEq
    have hqi : h_tilde_inv e.1 ∈ Q_seam := (hS_inv e.1 (hSub_C e.1 he1_C)).1
    have hqj : h_tilde_inv e.2 ∈ Q_seam := (hS_inv e.2 (hSub_C e.2 he2_C)).1
    have hAdj_to_cyc : (j = i + 1 ∨ i = j + 1) →
        e ∈ sgCycleDirEdges C ∨ (e.2, e.1) ∈ sgCycleDirEdges C := by
      rintro (hj_succ | hi_succ)
      · left
        rw [sgCycleDirEdges, List.mem_map]
        refine ⟨⟨i, hi⟩, List.mem_finRange _, Prod.ext hi_eq ?_⟩
        rw [← hj_eq]
        exact hGetCongr C _ hj (by rw [← hj_succ]; exact Nat.mod_eq_of_lt hj)
      · right
        rw [sgCycleDirEdges, List.mem_map]
        refine ⟨⟨j, hj⟩, List.mem_finRange _, Prod.ext hj_eq ?_⟩
        rw [← hi_eq]
        exact hGetCongr C _ hi (by rw [← hi_succ]; exact Nat.mod_eq_of_lt hi)
    have hNonWrapSide : ∀ (g : ℝ → R3) (A B : ℝ),
        (∀ a b α : ℝ, (1 - α) • g a + α • g b = g ((1 - α) * a + α * b)) →
        (∀ x ∈ Q_seam, A ≤ π x ∧ π x ≤ B → x = g (π x)) →
        (A ≤ f e.1 ∧ f e.1 ≤ B) →
        (A ≤ f e.2 ∧ f e.2 ≤ B) →
        e ∈ sgCycleDirEdges C ∨ (e.2, e.1) ∈ sgCycleDirEdges C := by
      intro g A B hg_aff hg_rec hfe1 hfe2
      apply hAdj_to_cyc
      by_contra hnot
      have hgap : i + 1 < j ∨ j + 1 < i := by omega
      rcases hgap with hij_gap | hji_gap
      · let m : ℕ := i + 1
        have hm : m < M := Nat.lt_trans hij_gap hj
        have hlt1 : f e.1 < f (C[m]'hm) := by
          rw [← hi_eq]; exact hf_strictMono hi hm (Nat.lt_succ_self i)
        have hlt2 : f (C[m]'hm) < f e.2 := by
          rw [← hj_eq]; exact hf_strictMono hm hj hij_gap
        have hqm : h_tilde_inv (C[m]'hm) ∈ Q_seam :=
          (hS_inv _ (hSub_C _ (List.getElem_mem hm))).1
        exact hBetweenContra hSeg_S hAvoid hAff_e hg_aff (List.getElem_mem hm)
          (hg_rec _ hqi hfe1) (hg_rec _ hqj hfe2)
          (hg_rec _ hqm ⟨by linarith [hfe1.1], by linarith [hfe2.2]⟩)
          (Or.inl ⟨hlt1, hlt2⟩)
      · let m : ℕ := j + 1
        have hm : m < M := Nat.lt_trans hji_gap hi
        have hlt1 : f e.2 < f (C[m]'hm) := by
          rw [← hj_eq]; exact hf_strictMono hj hm (Nat.lt_succ_self j)
        have hlt2 : f (C[m]'hm) < f e.1 := by
          rw [← hi_eq]; exact hf_strictMono hm hi hji_gap
        have hqm : h_tilde_inv (C[m]'hm) ∈ Q_seam :=
          (hS_inv _ (hSub_C _ (List.getElem_mem hm))).1
        exact hBetweenContra hSeg_S hAvoid hAff_e hg_aff (List.getElem_mem hm)
          (hg_rec _ hqi hfe1) (hg_rec _ hqj hfe2)
          (hg_rec _ hqm ⟨by linarith [hfe2.1], by linarith [hfe1.2]⟩)
          (Or.inr ⟨hlt1, hlt2⟩)
    rcases hAff_e.2 with hE | hW | hN | hS
    · exact hNonWrapSide x_E 0 (2 * c_rad) hAff_xE (fun x hx => (hSideE_iff x hx).2)
        (((hSideE_iff _ hqi).1).mp (hE e.1 (left_mem_segment ℝ e.1 e.2)))
        (((hSideE_iff _ hqj).1).mp (hE e.2 (right_mem_segment ℝ e.1 e.2)))
    · exact hNonWrapSide x_W (4 * c_rad) (6 * c_rad) hAff_xW (fun x hx => (hSideW_iff x hx).2)
        (((hSideW_iff _ hqi).1).mp (hW e.1 (left_mem_segment ℝ e.1 e.2)))
        (((hSideW_iff _ hqj).1).mp (hW e.2 (right_mem_segment ℝ e.1 e.2)))
    · exact hNonWrapSide x_N (2 * c_rad) (4 * c_rad) hAff_xN (fun x hx => (hSideN_iff x hx).2)
        (((hSideN_iff _ hqi).1).mp (hN e.1 (left_mem_segment ℝ e.1 e.2)))
        (((hSideN_iff _ hqj).1).mp (hN e.2 (right_mem_segment ℝ e.1 e.2)))
    · have hfS_e1 : 6 * c_rad ≤ f_S e.1 ∧ f_S e.1 ≤ 8 * c_rad :=
        ((hSideS_iff _ hqi).1).mp (hS e.1 (left_mem_segment ℝ e.1 e.2))
      have hfS_e2 : 6 * c_rad ≤ f_S e.2 ∧ f_S e.2 ≤ 8 * c_rad :=
        ((hSideS_iff _ hqj).1).mp (hS e.2 (right_mem_segment ℝ e.1 e.2))
      have he1_S_rec : h_tilde_inv e.1 = x_S (f_S e.1) := (hSideS_iff _ hqi).2 hfS_e1
      have he2_S_rec : h_tilde_inv e.2 = x_S (f_S e.2) := (hSideS_iff _ hqj).2 hfS_e2
      by_cases hi0 : i = 0
      · have hj_pos : 0 < j := by omega
        have hfS_j : f_S e.2 = f (C[j]'hj) := by
          rw [← hj_eq]; exact hfS_pos j hj hj_pos
        have hfS_i : f_S e.1 = 8 * c_rad := by
          rw [← hi_eq]
          have : C[i]'hi = C[0]'(by omega) := hGetCongr C hi _ hi0
          rw [this]; exact hfS_C0
        by_cases hj_last : j = M - 1
        · right
          rw [sgCycleDirEdges, List.mem_map]
          have hmod : (j + 1) % M = i := by
            have h1 : j + 1 = M := by omega
            rw [h1, Nat.mod_self, hi0]
          refine ⟨⟨j, hj⟩, List.mem_finRange _, Prod.ext hj_eq ?_⟩
          rw [← hi_eq]
          exact hGetCongr C _ hi hmod
        · exfalso
          let m : ℕ := M - 1
          have hm : m < M := by omega
          have hj_lt_m : j < m := by omega
          have hlt1 : f_S e.2 < f_S (C[m]'hm) := by
            rw [hfS_j, hfS_pos m hm (by omega)]
            exact hf_strictMono hj hm hj_lt_m
          have hlt2 : f_S (C[m]'hm) < f_S e.1 := by
            rw [hfS_i, hfS_pos m hm (by omega)]
            exact (hf_bounds m hm).2
          have hqm : h_tilde_inv (C[m]'hm) ∈ Q_seam :=
            (hS_inv _ (hSub_C _ (List.getElem_mem hm))).1
          exact hBetweenContra hSeg_S hAvoid hAff_e hAff_xS (List.getElem_mem hm)
            he1_S_rec he2_S_rec
            ((hSideS_iff _ hqm).2 ⟨by linarith [hfS_e2.1], by linarith [hfS_e1.2]⟩)
            (Or.inr ⟨hlt1, hlt2⟩)
      · by_cases hj0 : j = 0
        · have hi_pos : 0 < i := by omega
          have hfS_i : f_S e.1 = f (C[i]'hi) := by
            rw [← hi_eq]; exact hfS_pos i hi hi_pos
          have hfS_j : f_S e.2 = 8 * c_rad := by
            rw [← hj_eq]
            have : C[j]'hj = C[0]'(by omega) := hGetCongr C hj _ hj0
            rw [this]; exact hfS_C0
          by_cases hi_last : i = M - 1
          · left
            rw [sgCycleDirEdges, List.mem_map]
            have hmod : (i + 1) % M = j := by
              have h1 : i + 1 = M := by omega
              rw [h1, Nat.mod_self, hj0]
            refine ⟨⟨i, hi⟩, List.mem_finRange _, Prod.ext hi_eq ?_⟩
            rw [← hj_eq]
            exact hGetCongr C _ hj hmod
          · exfalso
            let m : ℕ := M - 1
            have hm : m < M := by omega
            have hi_lt_m : i < m := by omega
            have hlt1 : f_S e.1 < f_S (C[m]'hm) := by
              rw [hfS_i, hfS_pos m hm (by omega)]
              exact hf_strictMono hi hm hi_lt_m
            have hlt2 : f_S (C[m]'hm) < f_S e.2 := by
              rw [hfS_j, hfS_pos m hm (by omega)]
              exact (hf_bounds m hm).2
            have hqm : h_tilde_inv (C[m]'hm) ∈ Q_seam :=
              (hS_inv _ (hSub_C _ (List.getElem_mem hm))).1
            exact hBetweenContra hSeg_S hAvoid hAff_e hAff_xS (List.getElem_mem hm)
              he1_S_rec he2_S_rec
              ((hSideS_iff _ hqm).2 ⟨by linarith [hfS_e1.1], by linarith [hfS_e2.2]⟩)
              (Or.inl ⟨hlt1, hlt2⟩)
        · have hfS_i : f_S e.1 = f e.1 := by
            rw [← hi_eq]; exact hfS_pos i hi (by omega)
          have hfS_j : f_S e.2 = f e.2 := by
            rw [← hj_eq]; exact hfS_pos j hj (by omega)
          apply hAdj_to_cyc
          by_contra hnot
          have hgap : i + 1 < j ∨ j + 1 < i := by omega
          rcases hgap with hij_gap | hji_gap
          · let m : ℕ := i + 1
            have hm : m < M := Nat.lt_trans hij_gap hj
            have hfS_m : f_S (C[m]'hm) = f (C[m]'hm) := hfS_pos m hm (by omega)
            have hlt1 : f_S e.1 < f_S (C[m]'hm) := by
              rw [hfS_i, hfS_m, ← hi_eq]; exact hf_strictMono hi hm (Nat.lt_succ_self i)
            have hlt2 : f_S (C[m]'hm) < f_S e.2 := by
              rw [hfS_j, hfS_m, ← hj_eq]; exact hf_strictMono hm hj hij_gap
            have hqm : h_tilde_inv (C[m]'hm) ∈ Q_seam :=
              (hS_inv _ (hSub_C _ (List.getElem_mem hm))).1
            exact hBetweenContra hSeg_S hAvoid hAff_e hAff_xS (List.getElem_mem hm)
              he1_S_rec he2_S_rec
              ((hSideS_iff _ hqm).2 ⟨by linarith [hfS_e1.1], by linarith [hfS_e2.2]⟩)
              (Or.inl ⟨hlt1, hlt2⟩)
          · let m : ℕ := j + 1
            have hm : m < M := Nat.lt_trans hji_gap hi
            have hfS_m : f_S (C[m]'hm) = f (C[m]'hm) := hfS_pos m hm (by omega)
            have hlt1 : f_S e.2 < f_S (C[m]'hm) := by
              rw [hfS_j, hfS_m, ← hj_eq]; exact hf_strictMono hj hm (Nat.lt_succ_self j)
            have hlt2 : f_S (C[m]'hm) < f_S e.1 := by
              rw [hfS_i, hfS_m, ← hi_eq]; exact hf_strictMono hm hi hji_gap
            have hqm : h_tilde_inv (C[m]'hm) ∈ Q_seam :=
              (hS_inv _ (hSub_C _ (List.getElem_mem hm))).1
            exact hBetweenContra hSeg_S hAvoid hAff_e hAff_xS (List.getElem_mem hm)
              he1_S_rec he2_S_rec
              ((hSideS_iff _ hqm).2 ⟨by linarith [hfS_e2.1], by linarith [hfS_e1.2]⟩)
              (Or.inr ⟨hlt1, hlt2⟩)

  
  let lo_fn : ∀ k : ℕ, k < M → ℝ := fun k hk => f (C[k]'hk)
  let hi_fn : ℕ → ℝ := fun k =>
    if hk1 : k + 1 < M then f (C[k + 1]'hk1) else 8 * c_rad

  have hLo_lt_hi : ∀ (k : ℕ) (hk : k < M), lo_fn k hk < hi_fn k := by
    intro k hk
    dsimp [lo_fn, hi_fn]
    split_ifs with hk1
    · exact hf_strictMono hk hk1 (Nat.lt_succ_self k)
    · exact (hf_bounds k hk).2

  have hNoCornerInside : ∀ (k : ℕ) (hk : k < M) (j : Fin 4),
      lo_fn k hk < f (K_c j) → hi_fn k ≤ f (K_c j) := by
    intro k hk j hlt
    have hKj_C : K_c j ∈ C := (hMem_C _).mpr (hCorners_V j)
    rcases List.mem_iff_getElem.mp hKj_C with ⟨idx, hidx, hEq⟩
    rw [← hEq] at hlt ⊢
    have hk_lt_idx : k < idx := by
      by_contra hle
      have hge := hf_mono hidx hk (Nat.le_of_not_lt hle)
      dsimp [lo_fn] at hlt
      linarith
    have hk1_lt : k + 1 < M := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt_idx) hidx
    dsimp [hi_fn]
    rw [dif_pos hk1_lt]
    exact hf_mono hk1_lt hidx (Nat.succ_le_of_lt hk_lt_idx)

  have hConvPerimOnAdj : ∀ (k : ℕ) (hk : k < M) (α : ℝ),
      0 < α → α < 1 →
      let kp := (k + 1) % M
      let hkp : kp < M := Nat.mod_lt _ (by omega)
      let x_α := (1 - α) • h_tilde_inv (C[k]'hk) + α • h_tilde_inv (C[kp]'hkp)
      x_α ∈ Q_seam ∧ lo_fn k hk < π x_α ∧ π x_α < hi_fn k := by
    intro k hk α hα0 hα1
    dsimp only
    let kp := (k + 1) % M
    have hkp : kp < M := Nat.mod_lt _ (by omega)
    let lo := lo_fn k hk
    let hi := hi_fn k
    have hlo_lt_hi : lo < hi := hLo_lt_hi k hk
    let t : ℝ := (1 - α) * lo + α * hi
    have ht_lo : lo < t := by
      dsimp [t]; nlinarith
    have ht_hi : t < hi := by
      dsimp [t]; nlinarith
    have hqk : h_tilde_inv (C[k]'hk) ∈ Q_seam :=
      (hS_inv _ (hSub_C _ (List.getElem_mem hk))).1
    have hqkp : h_tilde_inv (C[kp]'hkp) ∈ Q_seam :=
      (hS_inv _ (hSub_C _ (List.getElem_mem hkp))).1
    have hlo_0 : 0 ≤ lo := (hf_bounds k hk).1
    have hhi_8 : hi ≤ 8 * c_rad := by
      dsimp [hi, hi_fn]
      split_ifs with hk1
      · exact le_of_lt (hf_bounds (k + 1) hk1).2
      · exact le_rfl
    have hNonWrap : ∀ (g : ℝ → R3) (A B : ℝ),
        B ≤ 6 * c_rad →
        (∀ a b β : ℝ, (1 - β) • g a + β • g b = g ((1 - β) * a + β * b)) →
        (∀ x ∈ Q_seam, A ≤ π x ∧ π x ≤ B → x = g (π x)) →
        (∀ s : ℝ, A ≤ s → s ≤ B → g s ∈ Q_seam ∧ π (g s) = s) →
        A ≤ lo → hi ≤ B →
        (1 - α) • h_tilde_inv (C[k]'hk) + α • h_tilde_inv (C[kp]'hkp) ∈ Q_seam ∧
        lo < π ((1 - α) • h_tilde_inv (C[k]'hk) + α • h_tilde_inv (C[kp]'hkp)) ∧
        π ((1 - α) • h_tilde_inv (C[k]'hk) + α • h_tilde_inv (C[kp]'hkp)) < hi := by
      intro g A B hB6 hg_aff hg_rec hg_eval hA_lo hhi_B
      have hk1 : k + 1 < M := by
        by_contra hnot
        have : hi = 8 * c_rad := by dsimp [hi, hi_fn]; exact dif_neg hnot
        linarith
      have hkp_eq : kp = k + 1 := Nat.mod_eq_of_lt hk1
      have hf_kp : π (h_tilde_inv (C[kp]'hkp)) = hi := by
        dsimp [hi, hi_fn]; rw [dif_pos hk1]
        exact congrArg f (hGetCongr C hkp hk1 hkp_eq)
      have hrec_k : h_tilde_inv (C[k]'hk) = g lo :=
        hg_rec _ hqk ⟨hA_lo, by linarith⟩
      have hrec_kp : h_tilde_inv (C[kp]'hkp) = g hi := by
        have h := hg_rec _ hqkp ⟨by rw [hf_kp]; linarith, by rw [hf_kp]; exact hhi_B⟩
        rwa [hf_kp] at h
      have hcomb : (1 - α) • h_tilde_inv (C[k]'hk) + α • h_tilde_inv (C[kp]'hkp) = g t := by
        rw [hrec_k, hrec_kp, hg_aff]
      rw [hcomb]
      obtain ⟨hq_gt, hpi_gt⟩ := hg_eval t (by linarith) (by linarith)
      rw [hpi_gt]
      exact ⟨hq_gt, ht_lo, ht_hi⟩
    by_cases hc1 : lo < 2 * c_rad
    · have hhi_2 : hi ≤ 2 * c_rad := by
        have h := hNoCornerInside k hk 1 (by rw [hf_K1]; exact hc1)
        rwa [hf_K1] at h
      exact hNonWrap x_E 0 (2 * c_rad) (by linarith) hAff_xE
        (fun x hx => (hSideE_iff x hx).2) hxE_eval hlo_0 hhi_2
    · by_cases hc2 : lo < 4 * c_rad
      · have hhi_4 : hi ≤ 4 * c_rad := by
          have h := hNoCornerInside k hk 2 (by rw [hf_K2]; exact hc2)
          rwa [hf_K2] at h
        exact hNonWrap x_N (2 * c_rad) (4 * c_rad) (by linarith) hAff_xN
          (fun x hx => (hSideN_iff x hx).2) hxN_eval (by linarith) hhi_4
      · by_cases hc3 : lo < 6 * c_rad
        · have hhi_6 : hi ≤ 6 * c_rad := by
            have h := hNoCornerInside k hk 3 (by rw [hf_K3]; exact hc3)
            rwa [hf_K3] at h
          exact hNonWrap x_W (4 * c_rad) (6 * c_rad) le_rfl hAff_xW
            (fun x hx => (hSideW_iff x hx).2) hxW_eval (by linarith) hhi_6
        · have hlo_6 : 6 * c_rad ≤ lo := not_lt.mp hc3
          have hfS_k : π_S (h_tilde_inv (C[k]'hk)) = lo :=
            if_neg (by dsimp [lo, lo_fn] at hlo_6 ⊢; linarith)
          have hfS_kp : π_S (h_tilde_inv (C[kp]'hkp)) = hi := by
            by_cases hk1 : k + 1 < M
            · have hkp_eq : kp = k + 1 := Nat.mod_eq_of_lt hk1
              have hhi_eq : hi = f (C[k + 1]'hk1) := by dsimp [hi, hi_fn]; exact dif_pos hk1
              have hckp : C[kp]'hkp = C[k + 1]'hk1 := hGetCongr C hkp hk1 hkp_eq
              rw [hckp, hhi_eq]
              exact hfS_pos (k + 1) hk1 (by omega)
            · have hkp_0 : kp = 0 := by
                have h1 : k + 1 = M := by omega
                dsimp [kp]; rw [h1, Nat.mod_self]
              have hhi_eq : hi = 8 * c_rad := by dsimp [hi, hi_fn]; exact dif_neg hk1
              have hckp : C[kp]'hkp = C[0]'(by omega) := hGetCongr C hkp _ hkp_0
              rw [hckp, hhi_eq]
              exact hfS_C0
          have hrec_k : h_tilde_inv (C[k]'hk) = x_S lo := by
            have h := (hSideS_iff _ hqk).2 ⟨by rw [hfS_k]; exact hlo_6, by rw [hfS_k]; linarith⟩
            rwa [hfS_k] at h
          have hrec_kp : h_tilde_inv (C[kp]'hkp) = x_S hi := by
            have h := (hSideS_iff _ hqkp).2 ⟨by rw [hfS_kp]; linarith, by rw [hfS_kp]; exact hhi_8⟩
            rwa [hfS_kp] at h
          have hcomb : (1 - α) • h_tilde_inv (C[k]'hk) + α • h_tilde_inv (C[kp]'hkp) = x_S t := by
            rw [hrec_k, hrec_kp, hAff_xS]
          rw [hcomb]
          obtain ⟨hq_st, hpi_st⟩ := hxS_eval t (by linarith) (by linarith)
          rw [hpi_st]
          exact ⟨hq_st, ht_lo, ht_hi⟩

  have hIntDisj : ∀ {r s : ℕ} (hr : r < M) (hs : s < M) {y : ℝ},
      lo_fn r hr < y → y < hi_fn r → lo_fn s hs < y → y < hi_fn s → r = s := by
    intro r s hr hs y hy_r1 hy_r2 hy_s1 hy_s2
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · exfalso
      have hr1 : r + 1 < M := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hrs) hs
      have hhi_le : hi_fn r ≤ lo_fn s hs := by
        dsimp [hi_fn, lo_fn]; rw [dif_pos hr1]
        exact hf_mono hr1 hs (Nat.succ_le_of_lt hrs)
      linarith
    · rfl
    · exfalso
      have hs1 : s + 1 < M := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hsr) hr
      have hhi_le : hi_fn s ≤ lo_fn r hr := by
        dsimp [hi_fn, lo_fn]; rw [dif_pos hs1]
        exact hf_mono hs1 hr (Nat.succ_le_of_lt hsr)
      linarith

  have hVertNotInInt : ∀ {r : ℕ} (hr : r < M) {v : R3}, v ∈ C →
      ¬ (lo_fn r hr < f v ∧ f v < hi_fn r) := by
    intro r hr v hv_C ⟨h1, h2⟩
    rcases List.mem_iff_getElem.mp hv_C with ⟨j, hj, rfl⟩
    by_cases hjr : j ≤ r
    · have hle := hf_mono hj hr hjr
      dsimp [lo_fn] at h1; linarith
    · have hr_lt_j : r < j := Nat.lt_of_not_ge hjr
      have hr1 : r + 1 < M := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hr_lt_j) hj
      have hge : hi_fn r ≤ f (C[j]'hj) := by
        dsimp [hi_fn]; rw [dif_pos hr1]
        exact hf_mono hr1 hj (Nat.succ_le_of_lt hr_lt_j)
      linarith

  have hMidCover : ∀ e₀ ∈ sgCycleDirEdges C,
      ∃ m ∈ S_seam, ∀ d : R3 × R3,
        (d ∈ sgCycleDirEdges C ∨ (d.2, d.1) ∈ sgCycleDirEdges C) →
        HasSquareEdgeAffSide h_tilde_inv p c_rad d →
        m ∈ segment ℝ d.1 d.2 →
        d = e₀ ∨ (d.2, d.1) = e₀ := by
    intro e₀ he₀
    rw [sgCycleDirEdges, List.mem_map] at he₀
    rcases he₀ with ⟨⟨r, hr⟩, _, rfl⟩
    let rp := (r + 1) % M
    have hrp : rp < M := Nat.mod_lt _ (by omega)
    let x_mid : R3 :=
      (1 - (1 / 2 : ℝ)) • h_tilde_inv (C[r]'hr) + (1 / 2 : ℝ) • h_tilde_inv (C[rp]'hrp)
    obtain ⟨hq_mid, hm_lo, hm_hi⟩ :=
      hConvPerimOnAdj r hr (1 / 2) (by norm_num) (by norm_num)
    let m : R3 := h_tilde x_mid
    have hm_S : m ∈ S_seam := ⟨x_mid, hq_mid, rfl⟩
    have hfm_lo : lo_fn r hr < f m := by dsimp [f, m]; rw [hLeft_ht]; exact hm_lo
    have hfm_hi : f m < hi_fn r := by dsimp [f, m]; rw [hLeft_ht]; exact hm_hi
    refine ⟨m, hm_S, ?_⟩
    intro d hd_cyc hd_aff hm_seg
    rw [segment_eq_image] at hm_seg
    rcases hm_seg with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
    have hinv_m : h_tilde_inv m = (1 - β) • h_tilde_inv d.1 + β • h_tilde_inv d.2 := by
      rw [← hβ_eq]; exact hd_aff.1 β ⟨hβ0, hβ1⟩
    have hd_in_C : d.1 ∈ C ∧ d.2 ∈ C := by
      rcases hd_cyc with hd_f | hd_b
      · rw [sgCycleDirEdges, List.mem_map] at hd_f
        rcases hd_f with ⟨i, _, hEq⟩
        rw [← hEq]; exact ⟨List.getElem_mem _, List.getElem_mem _⟩
      · rw [sgCycleDirEdges, List.mem_map] at hd_b
        rcases hd_b with ⟨i, _, hEq⟩
        have h1 : d.2 = C[i.val]'i.isLt := (congrArg Prod.fst hEq).symm
        have h2 : d.1 = C[(i.val + 1) % M]'(Nat.mod_lt _ (by omega)) := (congrArg Prod.snd hEq).symm
        rw [h1, h2]; exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    have hβ_pos : 0 < β := by
      rcases lt_or_eq_of_le hβ0 with hpos | rfl
      · exact hpos
      · exfalso
        have hfm_eq : f m = f d.1 := by
          dsimp [f]; rw [hinv_m]; simp
        exact hVertNotInInt hr hd_in_C.1 ⟨by linarith, by linarith⟩
    have hβ_lt1 : β < 1 := by
      rcases lt_or_eq_of_le hβ1 with hlt | rfl
      · exact hlt
      · exfalso
        have hfm_eq : f m = f d.2 := by
          dsimp [f]; rw [hinv_m]; simp
        exact hVertNotInInt hr hd_in_C.2 ⟨by linarith, by linarith⟩
    rcases hd_cyc with hd_f | hd_b
    · left
      rw [sgCycleDirEdges, List.mem_map] at hd_f
      rcases hd_f with ⟨⟨s, hs⟩, _, hd_eq⟩
      have hd1 : d.1 = C[s]'hs := (congrArg Prod.fst hd_eq).symm
      have hd2 : d.2 = C[(s + 1) % M]'(Nat.mod_lt _ (by omega)) := (congrArg Prod.snd hd_eq).symm
      obtain ⟨_, hs_lo, hs_hi⟩ := hConvPerimOnAdj s hs β hβ_pos hβ_lt1
      rw [← hd1, ← hd2, ← hinv_m] at hs_lo hs_hi
      have hrs : r = s := hIntDisj hr hs hfm_lo hfm_hi hs_lo hs_hi
      subst hrs
      exact hd_eq.symm
    · right
      rw [sgCycleDirEdges, List.mem_map] at hd_b
      rcases hd_b with ⟨⟨s, hs⟩, _, hd_eq⟩
      have hd2 : d.2 = C[s]'hs := (congrArg Prod.fst hd_eq).symm
      have hd1 : d.1 = C[(s + 1) % M]'(Nat.mod_lt _ (by omega)) := (congrArg Prod.snd hd_eq).symm
      have hinv_m' : h_tilde_inv m =
          (1 - (1 - β)) • h_tilde_inv (C[s]'hs) +
          (1 - β) • h_tilde_inv (C[(s + 1) % M]'(Nat.mod_lt _ (by omega))) := by
        rw [hinv_m, hd1, hd2, sub_sub_cancel, add_comm]
      obtain ⟨_, hs_lo, hs_hi⟩ := hConvPerimOnAdj s hs (1 - β) (by linarith) (by linarith)
      rw [← hinv_m'] at hs_lo hs_hi
      have hrs : r = s := hIntDisj hr hs hfm_lo hfm_hi hs_lo hs_hi
      subst hrs
      exact hd_eq.symm

  
  
  
  have hNodup_E : E_seam.Nodup := hNodup_bdry.filter pred_S

  have hAnti_E : ∀ x y : R3, (x, y) ∈ E_seam → (y, x) ∉ E_seam := by
    intro x y hxy hyx
    exact (hBdryEdgeTri (x, y) (List.mem_filter.mp hxy).1).2.2.2.1 (List.mem_filter.mp hyx).1

  have hOutUniq_E : ∀ v w₁ w₂ : R3, (v, w₁) ∈ E_seam → (v, w₂) ∈ E_seam → w₁ = w₂ :=
    fun v w₁ w₂ h1 h2 => hOutUniq_bdry v w₁ w₂ (List.mem_filter.mp h1).1 (List.mem_filter.mp h2).1

  have hInUniq_E : ∀ v u₁ u₂ : R3, (u₁, v) ∈ E_seam → (u₂, v) ∈ E_seam → u₁ = u₂ :=
    fun v u₁ u₂ h1 h2 => hInUniq_bdry v u₁ u₂ (List.mem_filter.mp h1).1 (List.mem_filter.mp h2).1

  have hSub_E : ∀ d ∈ E_seam, d ∈ sgCycleDirEdges C ∨ (d.2, d.1) ∈ sgCycleDirEdges C := by
    intro d hd
    have hd_bdry : d ∈ annBdryEdges L' := (List.mem_filter.mp hd).1
    have hd1_S : d.1 ∈ S_seam := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hd).2
    have hd_seg_union : segment ℝ d.1 d.2 ⊆ S_seam ∪ B_rem := by
      rw [← hBdry]
      exact fun z hz => ⟨d, hd_bdry, hz⟩
    have hd_seg_S : segment ℝ d.1 d.2 ⊆ S_seam :=
      hSegLeftOfDisjClosed hd_seg_union (left_mem_segment ℝ d.1 d.2) hd1_S
    have hd2_S : d.2 ∈ S_seam := hd_seg_S (right_mem_segment ℝ d.1 d.2)
    obtain ⟨hd_ne, hd1_v, hd2_v, _, _⟩ := hBdryEdgeTri d hd_bdry
    have hd1_C : d.1 ∈ C := (hMem_C d.1).mpr ((hVerts d.1).mp ⟨hd1_v, hd1_S⟩)
    have hd2_C : d.2 ∈ C := (hMem_C d.2).mpr ((hVerts d.2).mp ⟨hd2_v, hd2_S⟩)
    have hd_avoid : ∀ v ∈ C, v ∉ openSegment ℝ d.1 d.2 := by
      intro v hv_C
      obtain ⟨hv_v, hv_S⟩ := (hVerts v).mpr ((hMem_C v).mp hv_C)
      have hv_car : v ∈ annBdryCarrier L' := by rw [hBdry]; exact Or.inl hv_S
      exact hAvoid_bdry d hd_bdry v hv_v hv_car
    exact hChord d hd_ne hd1_C hd2_C hd_seg_S hd_avoid (hAff d hd_bdry hd1_S)

  have hCov_E : ∀ e₀ ∈ sgCycleDirEdges C, e₀ ∈ E_seam ∨ (e₀.2, e₀.1) ∈ E_seam := by
    intro e₀ he₀
    obtain ⟨m, hm_S, hm_uniq⟩ := hMidCover e₀ he₀
    have hm_car : m ∈ annBdryCarrier L' := by rw [hBdry]; exact Or.inl hm_S
    rcases hm_car with ⟨d, hd_bdry, hm_seg⟩
    have hd_seg_union : segment ℝ d.1 d.2 ⊆ S_seam ∪ B_rem := by
      rw [← hBdry]
      exact fun z hz => ⟨d, hd_bdry, hz⟩
    have hd1_S : d.1 ∈ S_seam :=
      hSegLeftOfDisjClosed hd_seg_union hm_seg hm_S (left_mem_segment ℝ d.1 d.2)
    have hd_E : d ∈ E_seam :=
      List.mem_filter.mpr ⟨hd_bdry, @decide_eq_true _ (Classical.propDecidable _) hd1_S⟩
    rcases hm_uniq d (hSub_E d hd_E) (hAff d hd_bdry hd1_S) hm_seg with rfl | hd_swap
    · exact Or.inl hd_E
    · right
      have hEq : (e₀.2, e₀.1) = d := by
        rw [← hd_swap]
      rwa [hEq]

  
  have hNodup_cyc : (sgCycleDirEdges C).Nodup := by
    refine (List.nodup_finRange M).map ?_
    intro i₁ i₂ hEq
    have h1 : C[i₁.val]'i₁.isLt = C[i₂.val]'i₂.isLt := congrArg Prod.fst hEq
    exact Fin.ext ((hNodup_C.getElem_inj_iff).mp h1)

  have hNodup_swap : ((sgCycleDirEdges C).map Prod.swap).Nodup :=
    hNodup_cyc.map Prod.swap_injective

  let e_cyc : ∀ r : ℕ, r < M → R3 × R3 := fun r hr =>
    (C[r]'hr, C[(r + 1) % M]'(Nat.mod_lt _ (by omega)))
  let FwdAt : ∀ r : ℕ, r < M → Prop := fun r hr => e_cyc r hr ∈ E_seam
  let BwdAt : ∀ r : ℕ, r < M → Prop := fun r hr => ((e_cyc r hr).2, (e_cyc r hr).1) ∈ E_seam

  have he_cyc_mem : ∀ (r : ℕ) (hr : r < M), e_cyc r hr ∈ sgCycleDirEdges C := by
    intro r hr
    rw [sgCycleDirEdges, List.mem_map]
    exact ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩

  have hFB_or : ∀ (r : ℕ) (hr : r < M), FwdAt r hr ∨ BwdAt r hr :=
    fun r hr => hCov_E (e_cyc r hr) (he_cyc_mem r hr)

  have hStep : ∀ (r : ℕ) (hr1 : r + 1 < M),
      FwdAt r (Nat.lt_of_succ_lt hr1) ↔ FwdAt (r + 1) hr1 := by
    intro r hr1
    let hr : r < M := Nat.lt_of_succ_lt hr1
    have hmod1 : (r + 1) % M = r + 1 := Nat.mod_eq_of_lt hr1
    have hv_mid : C[(r + 1) % M]'(Nat.mod_lt _ (by omega)) = C[r + 1]'hr1 :=
      hGetCongr C _ hr1 hmod1
    have hr_ne_r2 : r ≠ (r + 2) % M := by
      by_cases hr2 : r + 2 < M
      · have h := Nat.mod_eq_of_lt hr2; omega
      · have h1 : r + 2 = M := by omega
        rw [h1, Nat.mod_self]; omega
    have hCr_ne_Cr2 : C[r]'hr ≠ C[(r + 2) % M]'(Nat.mod_lt _ (by omega)) := by
      intro hEq
      exact hr_ne_r2 ((hNodup_C.getElem_inj_iff).mp hEq)
    constructor
    · intro hFr
      rcases hFB_or (r + 1) hr1 with hFr1 | hBr1
      · exact hFr1
      · exfalso
        have hin1 : (C[r]'hr, C[r + 1]'hr1) ∈ E_seam := by
          dsimp [FwdAt, e_cyc] at hFr; rwa [hv_mid] at hFr
        have hin2 : (C[(r + 2) % M]'(Nat.mod_lt _ (by omega)), C[r + 1]'hr1) ∈ E_seam := hBr1
        exact hCr_ne_Cr2 (hInUniq_E (C[r + 1]'hr1) _ _ hin1 hin2)
    · intro hFr1
      rcases hFB_or r hr with hFr | hBr
      · exact hFr
      · exfalso
        have hout1 : (C[r + 1]'hr1, C[r]'hr) ∈ E_seam := by
          dsimp [BwdAt, e_cyc] at hBr; rwa [hv_mid] at hBr
        have hout2 : (C[r + 1]'hr1, C[(r + 2) % M]'(Nat.mod_lt _ (by omega))) ∈ E_seam := hFr1
        exact hCr_ne_Cr2 (hOutUniq_E (C[r + 1]'hr1) _ _ hout1 hout2)

  have hAllEquiv : ∀ (r : ℕ) (hr : r < M), FwdAt r hr ↔ FwdAt 0 (by omega) := by
    intro r
    induction r with
    | zero => intro _; exact Iff.rfl
    | succ r ih =>
      intro hr1
      exact (hStep r hr1).symm.trans (ih (Nat.lt_of_succ_lt hr1))

  have hDich : E_seam.Perm (sgCycleDirEdges C) ∨ E_seam.Perm ((sgCycleDirEdges C).map Prod.swap) := by
    by_cases h0 : FwdAt 0 (by omega)
    · left
      rw [List.perm_ext_iff_of_nodup hNodup_E hNodup_cyc]
      intro e
      constructor
      · intro he
        rcases hSub_E e he with h | h
        · exact h
        · exfalso
          rw [sgCycleDirEdges, List.mem_map] at h
          rcases h with ⟨⟨r, hr⟩, _, hEq⟩
          have hFr : e_cyc r hr ∈ E_seam := (hAllEquiv r hr).mpr h0
          have he_eq : ((e_cyc r hr).2, (e_cyc r hr).1) = e := by
            dsimp [e_cyc]
            exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
          rw [← he_eq] at he
          exact hAnti_E _ _ hFr he
      · intro he
        rw [sgCycleDirEdges, List.mem_map] at he
        rcases he with ⟨⟨r, hr⟩, _, rfl⟩
        exact (hAllEquiv r hr).mpr h0
    · right
      rw [List.perm_ext_iff_of_nodup hNodup_E hNodup_swap]
      intro e
      constructor
      · intro he
        rcases hSub_E e he with h | h
        · exfalso
          rw [sgCycleDirEdges, List.mem_map] at h
          rcases h with ⟨⟨r, hr⟩, _, rfl⟩
          exact h0 ((hAllEquiv r hr).mp he)
        · exact List.mem_map.mpr ⟨(e.2, e.1), h, rfl⟩
      · intro he
        rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
        rw [sgCycleDirEdges, List.mem_map] at hd
        rcases hd with ⟨⟨r, hr⟩, _, rfl⟩
        rcases hFB_or r hr with hFr | hBr
        · exact False.elim (h0 ((hAllEquiv r hr).mp hFr))
        · exact hBr

  exact ⟨hLen_C, hNodup_C, hMem_C, hDich⟩


theorem seam_glue_matched_cycle_amalgamation (φ : R3 → ℝ) (S B₁ B₂ : Set R3) (C : List R3) (K₁ K₂ : List AnnTri3)
    (hClosed_S : IsClosed S)
    (hClosed_B1 : IsClosed B₁)
    (hClosed_B2 : IsClosed B₂)
    (hDisj_1 : Disjoint S B₁)
    (hDisj_2 : Disjoint S B₂)
    (hLen_C : 4 ≤ C.length)
    (hNodup_C : C.Nodup)
    (hSub_C : ∀ q ∈ C, q ∈ S)
    (hSep_1 : IsBdrySeparatedSurf K₁)
    (hConn_1 : IsPreconnected (annSurfCarrier K₁))
    (hBdry_1 : annBdryCarrier K₁ = S ∪ B₁)
    (hVerts_1 : ∀ v ∈ annSurfVerts K₁, v ∈ S → v ∈ C)
    (hSep_2 : IsBdrySeparatedSurf K₂)
    (hConn_2 : IsPreconnected (annSurfCarrier K₂))
    (hBdry_2 : annBdryCarrier K₂ = S ∪ B₂)
    (hVerts_2 : ∀ v ∈ annSurfVerts K₂, v ∈ S → v ∈ C)
    (hPhi_1 : ∀ z ∈ annSurfCarrier K₁, φ z ≤ 0 ∧ (φ z = 0 ↔ z ∈ S))
    (hPhi_2 : ∀ z ∈ annSurfCarrier K₂, 0 ≤ φ z ∧ (φ z = 0 ↔ z ∈ S))
    (hCyc_1 : ((annBdryEdges K₁).filter (fun e =>
      @decide (e.1 ∈ S) (Classical.propDecidable _))).Perm (sgCycleDirEdges C))
    (hCyc_2 : ((annBdryEdges K₂).filter (fun e =>
      @decide (e.1 ∈ S) (Classical.propDecidable _))).Perm ((sgCycleDirEdges C).map Prod.swap)) :
    let K_glue := K₁ ++ K₂
    IsBdrySeparatedSurf K_glue ∧
    IsPreconnected (annSurfCarrier K_glue) ∧
    annSurfCarrier K_glue = annSurfCarrier K₁ ∪ annSurfCarrier K₂ ∧
    annBdryCarrier K_glue = B₁ ∪ B₂ ∧
    (∀ e' ∈ annBdryEdges K_glue,
      (e' ∈ annBdryEdges K₁ ∧ e'.1 ∈ B₁) ∨ (e' ∈ annBdryEdges K₂ ∧ e'.1 ∈ B₂)) :=
by
  
  
  
  have hMemBdryEdges : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    simp only [annBdryEdges, List.mem_filter]
    exact ⟨fun ⟨he, hd⟩ => ⟨he, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩,
      fun ⟨he, hne⟩ => ⟨he, @decide_eq_true _ (Classical.propDecidable _) hne⟩⟩

  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro K v
    simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]

  have hVertInCarrier : ∀ (K : List AnnTri3) (t : AnnTri3), t ∈ K →
      t.1 ∈ annSurfCarrier K ∧ t.2.1 ∈ annSurfCarrier K ∧ t.2.2 ∈ annSurfCarrier K := by
    intro K t ht
    refine ⟨⟨t, ht, subset_convexHull ℝ _ (by simp)⟩,
      ⟨t, ht, subset_convexHull ℝ _ (by simp)⟩,
      ⟨t, ht, subset_convexHull ℝ _ (by simp)⟩⟩

  have hDirEdgeInCarrier : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K → e.1 ∈ annSurfCarrier K ∧ e.2 ∈ annSurfCarrier K := by
    intro K e he
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨t, ht, rfl | rfl | rfl⟩
    · exact ⟨(hVertInCarrier K t ht).1, (hVertInCarrier K t ht).2.1⟩
    · exact ⟨(hVertInCarrier K t ht).2.1, (hVertInCarrier K t ht).2.2⟩
    · exact ⟨(hVertInCarrier K t ht).2.2, (hVertInCarrier K t ht).1⟩

  have hBdrySubSurf : ∀ (K : List AnnTri3), annBdryCarrier K ⊆ annSurfCarrier K := by
    rintro K z ⟨e, he_bdry, hz_seg⟩
    have he_dir : e ∈ annDirEdges K := ((hMemBdryEdges K e).mp he_bdry).1
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he_dir
    rcases he_dir with ⟨t, ht, rfl | rfl | rfl⟩
    · exact ⟨t, ht, (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hz_seg⟩
    · exact ⟨t, ht, (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hz_seg⟩
    · exact ⟨t, ht, (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hz_seg⟩

  
  
  
  have hSegDichot : ∀ {X Y : Set R3} {u w z₀ : R3},
      IsClosed X → IsClosed Y → Disjoint X Y →
      segment ℝ u w ⊆ X ∪ Y →
      z₀ ∈ segment ℝ u w → z₀ ∈ X →
      segment ℝ u w ⊆ X := by
    intro X Y u w z₀ hClX hClY hDisj hSub hz₀_seg hz₀_X y hy_seg
    by_contra hy_notX
    have hPre : IsPreconnected (segment ℝ u w) := (convex_segment u w).isPreconnected
    have hSubUV : segment ℝ u w ⊆ Yᶜ ∪ Xᶜ := by
      intro q _
      by_cases hqX : q ∈ X
      · exact Or.inl (Set.disjoint_left.mp hDisj hqX)
      · exact Or.inr hqX
    have hInterU : (segment ℝ u w ∩ Yᶜ).Nonempty :=
      ⟨z₀, hz₀_seg, Set.disjoint_left.mp hDisj hz₀_X⟩
    have hInterV : (segment ℝ u w ∩ Xᶜ).Nonempty := ⟨y, hy_seg, hy_notX⟩
    obtain ⟨q, hq_seg, hq_notY, hq_notX⟩ :=
      hPre Yᶜ Xᶜ hClY.isOpen_compl hClX.isOpen_compl hSubUV hInterU hInterV
    rcases hSub hq_seg with hqX | hqY
    · exact hq_notX hqX
    · exact hq_notY hqY

  have hCompSep : ∀ {X Y : Set R3} {K : List AnnTri3},
      IsClosed X → IsClosed Y → Disjoint X Y →
      IsBdrySeparatedSurf K → annBdryCarrier K = X ∪ Y →
      (∀ e ∈ annBdryEdges K,
        (e.1 ∈ X ∧ e.2 ∈ X ∧ segment ℝ e.1 e.2 ⊆ X) ∨
        (e.1 ∈ Y ∧ e.2 ∈ Y ∧ segment ℝ e.1 e.2 ⊆ Y)) ∧
      (∀ τ ∈ K, τ.1 ∉ X ∧
        annTriSet τ ∩ X = convexHull ℝ (({τ.2.1, τ.2.2} : Set R3) ∩ X) ∧
        (((τ.2.1, τ.2.2) ∈ annBdryEdges K ∧ τ.2.1 ∈ X) ↔ (τ.2.1 ∈ X ∧ τ.2.2 ∈ X))) ∧
      (∀ e : R3 × R3, (e ∈ annDirEdges K ∧ e.1 ∈ X ∧ e.2 ∈ X) ↔ (e ∈ annBdryEdges K ∧ e.1 ∈ X)) := by
    intro X Y K hClX hClY hDisj hSep hBdry
    have hEdgeDichot : ∀ e ∈ annBdryEdges K,
        (e.1 ∈ X ∧ e.2 ∈ X ∧ segment ℝ e.1 e.2 ⊆ X) ∨
        (e.1 ∈ Y ∧ e.2 ∈ Y ∧ segment ℝ e.1 e.2 ⊆ Y) := by
      intro e he
      have hSub : segment ℝ e.1 e.2 ⊆ X ∪ Y := by
        rw [← hBdry]
        exact fun z hz => ⟨e, he, hz⟩
      have he1_seg : e.1 ∈ segment ℝ e.1 e.2 := left_mem_segment ℝ e.1 e.2
      have he2_seg : e.2 ∈ segment ℝ e.1 e.2 := right_mem_segment ℝ e.1 e.2
      rcases hSub he1_seg with he1X | he1Y
      · have hSegX := hSegDichot hClX hClY hDisj hSub he1_seg he1X
        exact Or.inl ⟨he1X, hSegX he2_seg, hSegX⟩
      · have hSub' : segment ℝ e.1 e.2 ⊆ Y ∪ X := by rwa [Set.union_comm]
        have hSegY := hSegDichot hClY hClX hDisj.symm hSub' he1_seg he1Y
        exact Or.inr ⟨he1Y, hSegY he2_seg, hSegY⟩
    have hTriProps : ∀ τ ∈ K, τ.1 ∉ X ∧
        annTriSet τ ∩ X = convexHull ℝ (({τ.2.1, τ.2.2} : Set R3) ∩ X) ∧
        (((τ.2.1, τ.2.2) ∈ annBdryEdges K ∧ τ.2.1 ∈ X) ↔ (τ.2.1 ∈ X ∧ τ.2.2 ∈ X)) := by
      intro τ hτ
      obtain ⟨hτ1_nb, hτ_inter, hτ_edge_iff⟩ := hSep.2.2 τ hτ
      have hτ1_notX : τ.1 ∉ X := fun hx => hτ1_nb (hBdry.symm ▸ Or.inl hx)
      let u := τ.2.1
      let w := τ.2.2
      have hBaseIff : ((u, w) ∈ annBdryEdges K ∧ u ∈ X) ↔ (u ∈ X ∧ w ∈ X) := by
        constructor
        · rintro ⟨he, huX⟩
          rcases hEdgeDichot (u, w) he with ⟨_, hwX, _⟩ | ⟨huY, _, _⟩
          · exact ⟨huX, hwX⟩
          · exact False.elim (Set.disjoint_left.mp hDisj huX huY)
        · rintro ⟨huX, hwX⟩
          refine ⟨hτ_edge_iff.mpr ⟨hBdry.symm ▸ Or.inl huX, hBdry.symm ▸ Or.inl hwX⟩, huX⟩
      have hNoStrad1 : u ∈ X → w ∉ Y := by
        intro huX hwY
        have he : (u, w) ∈ annBdryEdges K :=
          hτ_edge_iff.mpr ⟨hBdry.symm ▸ Or.inl huX, hBdry.symm ▸ Or.inr hwY⟩
        have hwX : w ∈ X := (hBaseIff.mp ⟨he, huX⟩).2
        exact Set.disjoint_left.mp hDisj hwX hwY
      have hNoStrad2 : w ∈ X → u ∉ Y := by
        intro hwX huY
        have he : (u, w) ∈ annBdryEdges K :=
          hτ_edge_iff.mpr ⟨hBdry.symm ▸ Or.inr huY, hBdry.symm ▸ Or.inl hwX⟩
        rcases hEdgeDichot (u, w) he with ⟨huX, _, _⟩ | ⟨_, hwY, _⟩
        · exact Set.disjoint_left.mp hDisj huX huY
        · exact Set.disjoint_left.mp hDisj hwX hwY
      have hHullEq : annTriSet τ ∩ X = convexHull ℝ (({u, w} : Set R3) ∩ X) := by
        have hRewrite : annTriSet τ ∩ X =
            convexHull ℝ (({u, w} : Set R3) ∩ (X ∪ Y)) ∩ X := by
          calc annTriSet τ ∩ X
              = (annTriSet τ ∩ annBdryCarrier K) ∩ X := by
                ext z
                simp only [Set.mem_inter_iff, hBdry, Set.mem_union]
                tauto
            _ = convexHull ℝ (({u, w} : Set R3) ∩ (X ∪ Y)) ∩ X := by
                rw [hτ_inter, hBdry]
        rw [hRewrite]
        by_cases huX : u ∈ X
        · by_cases hwX : w ∈ X
          · have hSet1 : ({u, w} : Set R3) ∩ (X ∪ Y) = {u, w} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_union]; constructor
              · exact And.left
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, Or.inl huX⟩
                · exact ⟨Or.inr rfl, Or.inl hwX⟩
            have hSet2 : ({u, w} : Set R3) ∩ X = {u, w} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · exact And.left
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, huX⟩
                · exact ⟨Or.inr rfl, hwX⟩
            rw [hSet1, hSet2, convexHull_pair]
            have he : (u, w) ∈ annBdryEdges K := (hBaseIff.mpr ⟨huX, hwX⟩).1
            rcases hEdgeDichot (u, w) he with ⟨_, _, hSegX⟩ | ⟨huY, _, _⟩
            · exact Set.inter_eq_left.mpr hSegX
            · exact False.elim (Set.disjoint_left.mp hDisj huX huY)
          · have hwY : w ∉ Y := hNoStrad1 huX
            have hSet1 : ({u, w} : Set R3) ∩ (X ∪ Y) = {u} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_union]
              constructor
              · rintro ⟨rfl | rfl, hXY⟩
                · rfl
                · exact False.elim (hXY.elim hwX hwY)
              · rintro rfl; exact ⟨Or.inl rfl, Or.inl huX⟩
            have hSet2 : ({u, w} : Set R3) ∩ X = {u} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl, hX⟩
                · rfl
                · exact False.elim (hwX hX)
              · rintro rfl; exact ⟨Or.inl rfl, huX⟩
            rw [hSet1, hSet2, convexHull_singleton]
            exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr huX)
        · by_cases hwX : w ∈ X
          · have huY : u ∉ Y := hNoStrad2 hwX
            have hSet1 : ({u, w} : Set R3) ∩ (X ∪ Y) = {w} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_union]
              constructor
              · rintro ⟨rfl | rfl, hXY⟩
                · exact False.elim (hXY.elim huX huY)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, Or.inl hwX⟩
            have hSet2 : ({u, w} : Set R3) ∩ X = {w} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl, hX⟩
                · exact False.elim (huX hX)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hwX⟩
            rw [hSet1, hSet2, convexHull_singleton]
            exact Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hwX)
          · have hSet2 : ({u, w} : Set R3) ∩ X = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨rfl | rfl, hX⟩
              · exact huX hX
              · exact hwX hX
            have hSet1 : ({u, w} : Set R3) ∩ (X ∪ Y) = ({u, w} : Set R3) ∩ Y := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_union]
              constructor
              · rintro ⟨hz_uw, hzX | hzY⟩
                · rcases hz_uw with rfl | rfl
                  · exact False.elim (huX hzX)
                  · exact False.elim (hwX hzX)
                · exact ⟨hz_uw, hzY⟩
              · rintro ⟨hz_uw, hzY⟩; exact ⟨hz_uw, Or.inr hzY⟩
            rw [hSet1, hSet2, convexHull_empty]
            have hSubY : convexHull ℝ (({u, w} : Set R3) ∩ Y) ⊆ Y := by
              by_cases huY : u ∈ Y
              · by_cases hwY : w ∈ Y
                · have hY2 : ({u, w} : Set R3) ∩ Y = {u, w} := by
                    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                    exact ⟨And.left, fun h => ⟨h, h.elim (fun e => e ▸ huY) (fun e => e ▸ hwY)⟩⟩
                  rw [hY2, convexHull_pair]
                  have he : (u, w) ∈ annBdryEdges K :=
                    hτ_edge_iff.mpr ⟨hBdry.symm ▸ Or.inr huY, hBdry.symm ▸ Or.inr hwY⟩
                  rcases hEdgeDichot (u, w) he with ⟨huX', _, _⟩ | ⟨_, _, hSegY⟩
                  · exact False.elim (huX huX')
                  · exact hSegY
                · have hY1 : ({u, w} : Set R3) ∩ Y = {u} := by
                    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                    constructor
                    · rintro ⟨rfl | rfl, hY⟩
                      · rfl
                      · exact False.elim (hwY hY)
                    · rintro rfl; exact ⟨Or.inl rfl, huY⟩
                  rw [hY1, convexHull_singleton]
                  exact Set.singleton_subset_iff.mpr huY
              · by_cases hwY : w ∈ Y
                · have hY1 : ({u, w} : Set R3) ∩ Y = {w} := by
                    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
                    constructor
                    · rintro ⟨rfl | rfl, hY⟩
                      · exact False.elim (huY hY)
                      · rfl
                    · rintro rfl; exact ⟨Or.inr rfl, hwY⟩
                  rw [hY1, convexHull_singleton]
                  exact Set.singleton_subset_iff.mpr hwY
                · have hY0 : ({u, w} : Set R3) ∩ Y = ∅ := by
                    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                      Set.mem_empty_iff_false, iff_false]
                    rintro ⟨rfl | rfl, hY⟩
                    · exact huY hY
                    · exact hwY hY
                  rw [hY0, convexHull_empty]
                  exact Set.empty_subset _
            ext z
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hz_hull, hzX⟩
            exact Set.disjoint_left.mp hDisj hzX (hSubY hz_hull)
      exact ⟨hτ1_notX, hHullEq, hBaseIff⟩
    have hDirFilter : ∀ e : R3 × R3,
        (e ∈ annDirEdges K ∧ e.1 ∈ X ∧ e.2 ∈ X) ↔ (e ∈ annBdryEdges K ∧ e.1 ∈ X) := by
      intro e
      constructor
      · rintro ⟨he_dir, he1X, he2X⟩
        simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at he_dir
        rcases he_dir with ⟨τ, hτ, rfl | rfl | rfl⟩
        · exact False.elim ((hTriProps τ hτ).1 he1X)
        · exact (hTriProps τ hτ).2.2.mpr ⟨he1X, he2X⟩
        · exact False.elim ((hTriProps τ hτ).1 he2X)
      · rintro ⟨he_bdry, he1X⟩
        have he_dir : e ∈ annDirEdges K := ((hMemBdryEdges K e).mp he_bdry).1
        rcases hEdgeDichot e he_bdry with ⟨_, he2X, _⟩ | ⟨he1Y, _, _⟩
        · exact ⟨he_dir, he1X, he2X⟩
        · exact False.elim (Set.disjoint_left.mp hDisj he1X he1Y)
    exact ⟨hEdgeDichot, hTriProps, hDirFilter⟩

  
  
  
  have hTriSubInter : ∀ {a b c : R3} {S₁ S₂ : Set R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      S₁ ⊆ ({a, b, c} : Set R3) →
      S₂ ⊆ ({a, b, c} : Set R3) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    intro a b c S₁ S₂ hNC hS₁ hS₂
    have : DecidableEq R3 := Classical.decEq R3
    let V : Finset R3 := {a, b, c}
    have hCoeV : (↑V : Set R3) = {a, b, c} := by
      ext x; simp [V]
    have hAff3 : AffineIndependent ℝ ![a, b, c] :=
      affineIndependent_iff_not_collinear_set.mpr hNC
    let idx : V → Fin 3 := fun x =>
      if @decide (x.1 = a) (Classical.propDecidable _) then 0
      else if @decide (x.1 = b) (Classical.propDecidable _) then 1
      else 2
    have hComp : (![a, b, c] ∘ idx) = (Subtype.val : V → R3) := by
      funext x
      rcases x with ⟨x, hx⟩
      dsimp only [Function.comp_apply, idx]
      by_cases hxa : x = a
      · rw [@decide_eq_true _ (Classical.propDecidable _) hxa]; exact hxa.symm
      · rw [@decide_eq_false _ (Classical.propDecidable _) hxa]
        by_cases hxb : x = b
        · rw [@decide_eq_true _ (Classical.propDecidable _) hxb]; exact hxb.symm
        · rw [@decide_eq_false _ (Classical.propDecidable _) hxb]
          have hx_set : x ∈ ({a, b, c} : Set R3) := hCoeV ▸ hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_set
          rcases hx_set with rfl | rfl | rfl
          · exact False.elim (hxa rfl)
          · exact False.elim (hxb rfl)
          · rfl
    have hInj : Function.Injective idx := by
      intro x y hEq
      have hVal : (![a, b, c] ∘ idx) x = (![a, b, c] ∘ idx) y := congrArg ![a, b, c] hEq
      rw [hComp] at hVal
      exact Subtype.ext hVal
    have hAffV : AffineIndependent ℝ (Subtype.val : V → R3) := by
      rw [← hComp]
      exact hAff3.comp_embedding ⟨idx, hInj⟩
    let F₁ : Finset R3 := V.filter (fun x => @decide (x ∈ S₁) (Classical.propDecidable _))
    let F₂ : Finset R3 := V.filter (fun x => @decide (x ∈ S₂) (Classical.propDecidable _))
    have hCoeF₁ : (↑F₁ : Set R3) = S₁ := by
      ext x
      simp only [F₁, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨_, hd⟩; exact @of_decide_eq_true _ (Classical.propDecidable _) hd
      · intro hxS
        exact ⟨Finset.mem_coe.mp (hCoeV.symm ▸ hS₁ hxS),
          @decide_eq_true _ (Classical.propDecidable _) hxS⟩
    have hCoeF₂ : (↑F₂ : Set R3) = S₂ := by
      ext x
      simp only [F₂, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨_, hd⟩; exact @of_decide_eq_true _ (Classical.propDecidable _) hd
      · intro hxS
        exact ⟨Finset.mem_coe.mp (hCoeV.symm ▸ hS₂ hxS),
          @decide_eq_true _ (Classical.propDecidable _) hxS⟩
    rw [← hCoeF₁, ← hCoeF₂]
    exact (hAffV.convexHull_inter (Finset.filter_subset _ V) (Finset.filter_subset _ V)).symm

  have hSubvertsInter : ∀ {K : List AnnTri3} {t₁ t₂ : AnnTri3} {A₁ A₂ : Set R3},
      IsOrientedTriSurf2 K → t₁ ∈ K → t₂ ∈ K →
      A₁ ⊆ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      A₂ ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
      convexHull ℝ A₁ ∩ convexHull ℝ A₂ = convexHull ℝ (A₁ ∩ A₂) := by
    intro K t₁ t₂ A₁ A₂ hOri ht₁ ht₂ hA₁ hA₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro z ⟨hz₁, hz₂⟩
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    have hz_V12 : z ∈ convexHull ℝ (V₁ ∩ V₂) := by
      rw [← hOri.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨convexHull_mono hA₁ hz₁, convexHull_mono hA₂ hz₂⟩
    have hz_A1V2 : z ∈ convexHull ℝ (A₁ ∩ V₂) := by
      have hEq1 : A₁ ∩ (V₁ ∩ V₂) = A₁ ∩ V₂ := by
        ext x; simp only [Set.mem_inter_iff]; exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, hA₁ h1, h2⟩⟩
      rw [← hEq1, ← hTriSubInter (hOri.2.2.1 t₁ ht₁) hA₁ Set.inter_subset_left]
      exact ⟨hz₁, hz_V12⟩
    have hEq2 : (A₁ ∩ V₂) ∩ A₂ = A₁ ∩ A₂ := by
      ext x; simp only [Set.mem_inter_iff]; exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1, hA₂ h2⟩, h2⟩⟩
    rw [← hEq2, ← hTriSubInter (hOri.2.2.1 t₂ ht₂) Set.inter_subset_right hA₂]
    exact ⟨hz_A1V2, hz₂⟩

  
  
  
  have hBdryVertLinFan : ∀ {K : List AnnTri3} {v a_in a_out : R3},
      IsBdrySeparatedSurf K →
      (a_in, v) ∈ annBdryEdges K →
      (v, a_out) ∈ annBdryEdges K →
      ∃ mid : List R3,
        mid ≠ [] ∧
        (∀ x ∈ mid, x ∈ annSurfCarrier K ∧ x ∉ annBdryCarrier K) ∧
        ([a_out] ++ mid ++ [a_in]).Nodup ∧
        v ∉ ([a_out] ++ mid ++ [a_in]) ∧
        (let us := [a_out] ++ mid ++ [a_in]
         (annLinkArrows K v).Perm ((List.finRange (us.length - 1)).map fun i =>
           (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
            us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))) := by
    intro K v a_in a_out hSep hIn hOut
    obtain ⟨_, ⟨_, _, hNonColl, _, hFan⟩, hSep_tri⟩ := hSep
    have hTriDist : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        apply hNonColl t ht
        refine (collinear_pair ℝ t.1 t.2.2).subset ?_
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl hEq.symm
        · exact Or.inr rfl
      · intro hEq
        apply hNonColl t ht
        refine (collinear_pair ℝ t.1 t.2.1).subset ?_
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hEq.symm
      · intro hEq
        apply hNonColl t ht
        refine (collinear_pair ℝ t.1 t.2.1).subset ?_
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hEq
    have hLinkMem : ∀ x y : R3, (x, y) ∈ annLinkArrows K v ↔
        ∃ t ∈ K, t = (v, x, y) ∨ t = (y, v, x) ∨ t = (x, y, v) := by
      intro x y
      unfold annLinkArrows
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hOpt⟩
        refine ⟨t, ht, ?_⟩
        by_cases hv1 : v = t.1
        · rw [@decide_eq_true _ (Classical.propDecidable _) hv1] at hOpt
          dsimp at hOpt
          injection hOpt with hPair
          injection hPair with hx hy
          exact Or.inl (Prod.ext hv1.symm (Prod.ext hx hy))
        · rw [@decide_eq_false _ (Classical.propDecidable _) hv1] at hOpt
          by_cases hv2 : v = t.2.1
          · rw [@decide_eq_true _ (Classical.propDecidable _) hv2] at hOpt
            dsimp at hOpt
            injection hOpt with hPair
            injection hPair with hx hy
            exact Or.inr (Or.inl (Prod.ext hy (Prod.ext hv2.symm hx)))
          · rw [@decide_eq_false _ (Classical.propDecidable _) hv2] at hOpt
            by_cases hv3 : v = t.2.2
            · rw [@decide_eq_true _ (Classical.propDecidable _) hv3] at hOpt
              dsimp at hOpt
              injection hOpt with hPair
              injection hPair with hx hy
              exact Or.inr (Or.inr (Prod.ext hx (Prod.ext hy hv3.symm)))
            · rw [@decide_eq_false _ (Classical.propDecidable _) hv3] at hOpt
              cases hOpt
      · rintro ⟨t, ht, hCases⟩
        obtain ⟨hne12, hne23, hne31⟩ := hTriDist t ht
        refine ⟨t, ht, ?_⟩
        rcases hCases with rfl | rfl | rfl
        · rw [@decide_eq_true _ (Classical.propDecidable _) (rfl : v = v)]
          rfl
        · have hv1 : v ≠ y := hne12.symm
          rw [@decide_eq_false _ (Classical.propDecidable _) hv1,
            @decide_eq_true _ (Classical.propDecidable _) (rfl : v = v)]
          rfl
        · have hv1 : v ≠ x := hne31
          have hv2 : v ≠ y := hne23.symm
          rw [@decide_eq_false _ (Classical.propDecidable _) hv1,
            @decide_eq_false _ (Classical.propDecidable _) hv2,
            @decide_eq_true _ (Classical.propDecidable _) (rfl : v = v)]
          rfl
    have hD1 : ∀ x y : R3, (x, y) ∈ annLinkArrows K v →
        ∃ t ∈ K, ({t.1, t.2.1, t.2.2} : Set R3) = {v, x, y} := by
      intro x y hxy
      rcases (hLinkMem x y).mp hxy with ⟨t, ht, rfl | rfl | rfl⟩
      · exact ⟨(v, x, y), ht, rfl⟩
      · refine ⟨(y, v, x), ht, ?_⟩
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · refine ⟨(x, y, v), ht, ?_⟩
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hD2 : ∀ x : R3, (v, x) ∈ annDirEdges K ↔ ∃ y : R3, (x, y) ∈ annLinkArrows K v := by
      intro x
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        hLinkMem]
      constructor
      · rintro ⟨t, ht, hEq | hEq | hEq⟩
        · injection hEq with h1 h2
          exact ⟨t.2.2, t, ht, Or.inl (Prod.ext h1.symm (Prod.ext h2.symm rfl))⟩
        · injection hEq with h1 h2
          exact ⟨t.1, t, ht, Or.inr (Or.inl (Prod.ext rfl (Prod.ext h1.symm h2.symm)))⟩
        · injection hEq with h1 h2
          exact ⟨t.2.1, t, ht, Or.inr (Or.inr (Prod.ext h2.symm (Prod.ext rfl h1.symm)))⟩
      · rintro ⟨y, t, ht, rfl | rfl | rfl⟩
        · exact ⟨(v, x, y), ht, Or.inl rfl⟩
        · exact ⟨(y, v, x), ht, Or.inr (Or.inl rfl)⟩
        · exact ⟨(x, y, v), ht, Or.inr (Or.inr rfl)⟩
    have hD3 : ∀ y : R3, (y, v) ∈ annDirEdges K ↔ ∃ x : R3, (x, y) ∈ annLinkArrows K v := by
      intro y
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        hLinkMem]
      constructor
      · rintro ⟨t, ht, hEq | hEq | hEq⟩
        · injection hEq with h1 h2
          exact ⟨t.2.2, t, ht, Or.inr (Or.inl (Prod.ext h1.symm (Prod.ext h2.symm rfl)))⟩
        · injection hEq with h1 h2
          exact ⟨t.1, t, ht, Or.inr (Or.inr (Prod.ext rfl (Prod.ext h1.symm h2.symm)))⟩
        · injection hEq with h1 h2
          exact ⟨t.2.1, t, ht, Or.inl (Prod.ext h2.symm (Prod.ext rfl h1.symm))⟩
      · rintro ⟨x, t, ht, rfl | rfl | rfl⟩
        · exact ⟨(v, x, y), ht, Or.inr (Or.inr rfl)⟩
        · exact ⟨(y, v, x), ht, Or.inl rfl⟩
        · exact ⟨(x, y, v), ht, Or.inr (Or.inl rfl)⟩
    obtain ⟨hIn_dir, hIn_ndir⟩ := (hMemBdryEdges K (a_in, v)).mp hIn
    obtain ⟨hOut_dir, hOut_ndir⟩ := (hMemBdryEdges K (v, a_out)).mp hOut
    have hv_bdry : v ∈ annBdryCarrier K := ⟨(a_in, v), hIn, right_mem_segment ℝ a_in v⟩
    have hain_bdry : a_in ∈ annBdryCarrier K := ⟨(a_in, v), hIn, left_mem_segment ℝ a_in v⟩
    have haout_bdry : a_out ∈ annBdryCarrier K := ⟨(v, a_out), hOut, right_mem_segment ℝ v a_out⟩
    have hv_verts : v ∈ annSurfVerts K := by
      rw [hMemVerts]
      simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hOut_dir
      rcases hOut_dir with ⟨t, ht, hEq | hEq | hEq⟩
      · injection hEq with h1 _; exact ⟨t, ht, Or.inl h1⟩
      · injection hEq with h1 _; exact ⟨t, ht, Or.inr (Or.inl h1)⟩
      · injection hEq with h1 _; exact ⟨t, ht, Or.inr (Or.inr h1)⟩
    obtain ⟨us, hus_nodup, hv_not_us, hBranch⟩ := hFan v hv_verts
    rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
    · 
      exfalso
      obtain ⟨y₀, hy₀⟩ := (hD2 a_out).mp hOut_dir
      have hy₀_map := hPerm_cyc.mem_iff.mp hy₀
      simp only [List.mem_map, List.mem_finRange, true_and] at hy₀_map
      rcases hy₀_map with ⟨i, hPair⟩
      have hi_eq : us[i.val]'i.isLt = a_out := congrArg Prod.fst hPair
      let M := us.length
      let i_prev : ℕ := if i.val = 0 then M - 1 else i.val - 1
      have hip_lt : i_prev < M := by dsimp only [i_prev, M]; split_ifs <;> omega
      have hip_mod : (i_prev + 1) % M = i.val := by
        by_cases hi0 : i.val = 0
        · simp only [i_prev, hi0, ↓reduceIte]
          have hM : M - 1 + 1 = M := by omega
          rw [hM, Nat.mod_self]
        · simp only [i_prev, hi0, ↓reduceIte]
          have h1 : i.val - 1 + 1 = i.val := by omega
          rw [h1, Nat.mod_eq_of_lt i.isLt]
      have hPrev_in_cyc : (us[i_prev]'hip_lt, a_out) ∈
          (List.finRange us.length).map (fun j =>
            (us[j.val]'j.isLt,
             us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        rw [List.mem_map]
        refine ⟨⟨i_prev, hip_lt⟩, List.mem_finRange _, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        calc us[(i_prev + 1) % M]'(Nat.mod_lt _ (by omega))
            = us[i.val]'i.isLt := by congr 1
          _ = a_out := hi_eq
      have hPrev_lk : (us[i_prev]'hip_lt, a_out) ∈ annLinkArrows K v :=
        hPerm_cyc.mem_iff.mpr hPrev_in_cyc
      exact hOut_ndir ((hD3 a_out).mpr ⟨us[i_prev]'hip_lt, hPrev_lk⟩)
    · 
      let k := us.length
      have hFirst : us[0]'(by omega) = a_out := by
        obtain ⟨y₀, hy₀⟩ := (hD2 a_out).mp hOut_dir
        have hy₀_map := hPerm_lin.mem_iff.mp hy₀
        simp only [List.mem_map, List.mem_finRange, true_and] at hy₀_map
        rcases hy₀_map with ⟨i, hPair⟩
        have hi_eq : us[i.val]'(by omega) = a_out := congrArg Prod.fst hPair
        by_cases hi0 : i.val = 0
        · simpa [hi0] using hi_eq
        · exfalso
          have him1_lt : i.val - 1 < k - 1 := by have := i.isLt; omega
          have hIn_lin : (us[i.val - 1]'(by omega), a_out) ∈
              (List.finRange (us.length - 1)).map (fun j =>
                (us[j.val]'(by omega), us[j.val + 1]'(by omega))) := by
            rw [List.mem_map]
            refine ⟨⟨i.val - 1, him1_lt⟩, List.mem_finRange _, ?_⟩
            simp only [Prod.mk.injEq, true_and]
            calc us[i.val - 1 + 1]'(by omega)
                = us[i.val]'(by omega) := by congr 1; omega
              _ = a_out := hi_eq
          exact hOut_ndir ((hD3 a_out).mpr ⟨us[i.val - 1]'(by omega),
            hPerm_lin.mem_iff.mpr hIn_lin⟩)
      have hLast : us[k - 1]'(by omega) = a_in := by
        obtain ⟨x₀, hx₀⟩ := (hD3 a_in).mp hIn_dir
        have hx₀_map := hPerm_lin.mem_iff.mp hx₀
        simp only [List.mem_map, List.mem_finRange, true_and] at hx₀_map
        rcases hx₀_map with ⟨j, hPair⟩
        have hj_eq : us[j.val + 1]'(by omega) = a_in := congrArg Prod.snd hPair
        by_cases hj_end : j.val + 1 = k - 1
        · calc us[k - 1]'(by omega)
              = us[j.val + 1]'(by omega) := by congr 1; omega
            _ = a_in := hj_eq
        · exfalso
          have hjp1_lt : j.val + 1 < k - 1 := by have := j.isLt; omega
          have hOut_lin : (a_in, us[j.val + 2]'(by omega)) ∈
              (List.finRange (us.length - 1)).map (fun r =>
                (us[r.val]'(by omega), us[r.val + 1]'(by omega))) := by
            rw [List.mem_map]
            refine ⟨⟨j.val + 1, hjp1_lt⟩, List.mem_finRange _, ?_⟩
            simp only [Prod.mk.injEq, and_true]
            exact hj_eq
          exact hIn_ndir ((hD2 a_in).mpr ⟨us[j.val + 2]'(by omega),
            hPerm_lin.mem_iff.mpr hOut_lin⟩)
      have hk3 : 3 ≤ k := by
        by_contra hk_lt3
        have hk2 : k = 2 := by omega
        have hArrow0 : (a_out, a_in) ∈
            (List.finRange (us.length - 1)).map (fun r =>
              (us[r.val]'(by omega), us[r.val + 1]'(by omega))) := by
          rw [List.mem_map]
          refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
          simp only [Prod.mk.injEq]
          refine ⟨hFirst, ?_⟩
          calc us[1]'(by omega)
              = us[k - 1]'(by omega) := by congr 1; omega
            _ = a_in := hLast
        obtain ⟨t, ht, ht_verts⟩ := hD1 a_out a_in (hPerm_lin.mem_iff.mpr hArrow0)
        have ht1_mem : t.1 ∈ ({v, a_out, a_in} : Set R3) := by
          rw [← ht_verts]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1_mem
        rcases ht1_mem with rfl | rfl | rfl
        · exact (hSep_tri t ht).1 hv_bdry
        · exact (hSep_tri t ht).1 haout_bdry
        · exact (hSep_tri t ht).1 hain_bdry
      let mid : List R3 := (us.drop 1).take (k - 2)
      have hmid_len : mid.length = k - 2 := by
        simp only [mid, List.length_take, List.length_drop]
        change min (k - 2) (k - 1) = k - 2
        omega
      have hmid_ne : mid ≠ [] := by
        intro hnil
        have : mid.length = 0 := by rw [hnil]; rfl
        omega
      have hmid_get : ∀ (r : ℕ) (hr : r < mid.length),
          mid[r]'hr = us[r + 1]'(by omega) := by
        intro r hr
        dsimp only [mid]
        rw [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hus_eq : us = [a_out] ++ mid ++ [a_in] := by
        apply List.ext_getElem
        · simp only [List.length_append, List.length_singleton, hmid_len]
          change k = 1 + (k - 2) + 1
          omega
        · intro m hm1 hm2
          by_cases hm0 : m = 0
          · subst hm0
            change us[0]'hm1 = (a_out :: (mid ++ [a_in]))[0]'hm2
            exact hFirst
          · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
            change us[r + 1]'hm1 = (a_out :: (mid ++ [a_in]))[r + 1]'hm2
            have hr_lt : r < (mid ++ [a_in]).length := by
              simp only [List.length_append, List.length_singleton, hmid_len] at hm2 ⊢
              omega
            change us[r + 1]'hm1 = (mid ++ [a_in])[r]'hr_lt
            by_cases hr_mid : r < mid.length
            · rw [List.getElem_append_left hr_mid, hmid_get r hr_mid]
            · have hr_eq : r = k - 2 := by omega
              rw [List.getElem_append_right (by omega)]
              have hsub0 : r - mid.length = 0 := by omega
              simp only [hsub0, List.getElem_cons_zero]
              calc us[r + 1]'hm1
                  = us[k - 1]'(by omega) := by congr 1; omega
                _ = a_in := hLast
      have hmid_int : ∀ x ∈ mid, x ∈ annSurfCarrier K ∧ x ∉ annBdryCarrier K := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
        have hget_r := hmid_get r hr
        have hr_k : r < k - 2 := by omega
        have hIn_r : (us[r]'(by omega), mid[r]'hr) ∈ annLinkArrows K v := by
          apply hPerm_lin.mem_iff.mpr
          rw [List.mem_map]
          refine ⟨⟨r, by omega⟩, List.mem_finRange _, ?_⟩
          simp only [Prod.mk.injEq, true_and]
          exact hget_r.symm
        have hOut_r : (mid[r]'hr, us[r + 2]'(by omega)) ∈ annLinkArrows K v := by
          apply hPerm_lin.mem_iff.mpr
          rw [List.mem_map]
          refine ⟨⟨r + 1, by omega⟩, List.mem_finRange _, ?_⟩
          simp only [Prod.mk.injEq, and_true]
          exact hget_r.symm
        have hxv_dir : (mid[r]'hr, v) ∈ annDirEdges K :=
          (hD3 (mid[r]'hr)).mpr ⟨us[r]'(by omega), hIn_r⟩
        have hvx_dir : (v, mid[r]'hr) ∈ annDirEdges K :=
          (hD2 (mid[r]'hr)).mpr ⟨us[r + 2]'(by omega), hOut_r⟩
        refine ⟨(hDirEdgeInCarrier K (v, mid[r]'hr) hvx_dir).2, ?_⟩
        intro hx_bdry
        simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hvx_dir
        rcases hvx_dir with ⟨t, ht, hEq | hEq | hEq⟩
        · injection hEq with h1 _
          exact (hSep_tri t ht).1 (h1 ▸ hv_bdry)
        · injection hEq with h1 h2
          have ht_bdry : (t.2.1, t.2.2) ∈ annBdryEdges K :=
            (hSep_tri t ht).2.2.mpr ⟨h1 ▸ hv_bdry, h2 ▸ hx_bdry⟩
          have hvx_bdry : (v, mid[r]'hr) ∈ annBdryEdges K := by rwa [h1, h2]
          exact ((hMemBdryEdges K (v, mid[r]'hr)).mp hvx_bdry).2 hxv_dir
        · injection hEq with _ h2
          exact (hSep_tri t ht).1 (h2 ▸ hx_bdry)
      refine ⟨mid, hmid_ne, hmid_int, ?_, ?_, ?_⟩
      · rwa [← hus_eq]
      · rwa [← hus_eq]
      · dsimp only
        rw [← hus_eq]
        exact hPerm_lin

  
  
  
  have hSpliceFans : ∀ {v q_prev q_next : R3} {mid₁ mid₂ : List R3}
      {arrows₁ arrows₂ : List (R3 × R3)},
      mid₁ ≠ [] → mid₂ ≠ [] →
      φ q_prev = 0 → φ q_next = 0 →
      (∀ x ∈ mid₁, φ x < 0) →
      (∀ y ∈ mid₂, 0 < φ y) →
      ([q_next] ++ mid₁ ++ [q_prev]).Nodup →
      ([q_prev] ++ mid₂ ++ [q_next]).Nodup →
      v ∉ ([q_next] ++ mid₁ ++ [q_prev]) →
      v ∉ ([q_prev] ++ mid₂ ++ [q_next]) →
      (let us₁ := [q_next] ++ mid₁ ++ [q_prev]
       arrows₁.Perm ((List.finRange (us₁.length - 1)).map fun i =>
         (us₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
          us₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))) →
      (let us₂ := [q_prev] ++ mid₂ ++ [q_next]
       arrows₂.Perm ((List.finRange (us₂.length - 1)).map fun i =>
         (us₂[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
          us₂[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))) →
      IsValidVertexFan (arrows₁ ++ arrows₂) v := by
    intro v q_prev q_next mid₁ mid₂ arrows₁ arrows₂
      hmid₁_ne hmid₂_ne hφ_prev hφ_next hφ_mid₁ hφ_mid₂
      hNodup₁ hNodup₂ hv₁ hv₂ hPerm₁ hPerm₂
    let L₁ : List R3 := q_next :: mid₁
    let L₂ : List R3 := q_prev :: mid₂
    let us₁ : List R3 := [q_next] ++ mid₁ ++ [q_prev]
    let us₂ : List R3 := [q_prev] ++ mid₂ ++ [q_next]
    let us_glue : List R3 := L₁ ++ L₂
    have hus₁_eq : us₁ = L₁ ++ [q_prev] := by simp [us₁, L₁]
    have hus₂_eq : us₂ = L₂ ++ [q_next] := by simp [us₂, L₂]
    have hglue_eq : us_glue = us₁ ++ mid₂ := by simp [us_glue, us₁, L₁, L₂]
    have hm1_pos : 0 < mid₁.length := List.length_pos_of_ne_nil hmid₁_ne
    have hm2_pos : 0 < mid₂.length := List.length_pos_of_ne_nil hmid₂_ne
    have hn1_ge2 : 2 ≤ L₁.length := by simp [L₁]; omega
    have hn2_ge2 : 2 ≤ L₂.length := by simp [L₂]; omega
    have hglue_len3 : 3 ≤ us_glue.length := by
      simp only [us_glue, List.length_append]
      omega
    have hv_not_glue : v ∉ us_glue := by
      rw [hglue_eq, List.mem_append]
      rintro (hv_in1 | hv_in_m2)
      · exact hv₁ hv_in1
      · exact hv₂ (List.mem_append_left _ (List.mem_cons_of_mem q_prev hv_in_m2))
    have hNodup_glue : us_glue.Nodup := by
      rw [hglue_eq, List.nodup_append]
      have hNodup_m2 : mid₂.Nodup := by
        have h1 : (q_prev :: (mid₂ ++ [q_next])).Nodup := hNodup₂
        exact (List.nodup_append.mp (List.nodup_cons.mp h1).2).1
      refine ⟨hNodup₁, hNodup_m2, ?_⟩
      intro z hz y hy hEq
      have hz_le : φ z ≤ 0 := by
        rcases List.mem_append.mp hz with hz_L1 | hz_prev
        · rcases List.mem_cons.mp hz_L1 with rfl | hz_m1
          · linarith
          · linarith [hφ_mid₁ z hz_m1]
        · rcases List.mem_singleton.mp hz_prev with rfl
          linarith
      have hy_pos : 0 < φ y := hφ_mid₂ y hy
      rw [hEq] at hz_le
      linarith
    refine ⟨us_glue, hNodup_glue, hv_not_glue, Or.inl ⟨hglue_len3, ?_⟩⟩
    refine (hPerm₁.append hPerm₂).trans ?_
    suffices hEqList :
        ((List.finRange (us₁.length - 1)).map fun i =>
          (us₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ++
        ((List.finRange (us₂.length - 1)).map fun i =>
          (us₂[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us₂[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) =
        (List.finRange us_glue.length).map fun i =>
          (us_glue[i.val]'i.isLt,
           us_glue[(i.val + 1) % us_glue.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) by
      rw [hEqList]
    let n₁ := L₁.length
    let n₂ := L₂.length
    have hus₁_sub : us₁.length - 1 = n₁ := by
      rw [hus₁_eq, List.length_append, List.length_singleton]; omega
    have hus₂_sub : us₂.length - 1 = n₂ := by
      rw [hus₂_eq, List.length_append, List.length_singleton]; omega
    have hglue_len : us_glue.length = n₁ + n₂ := List.length_append
    apply List.ext_getElem
    · simp only [List.length_append, List.length_map, List.length_finRange,
        hus₁_sub, hus₂_sub, hglue_len]
    · intro k hk_lhs hk_rhs
      have hk_tot : k < n₁ + n₂ := by
        simp only [List.length_map, List.length_finRange, hglue_len] at hk_rhs
        exact hk_rhs
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      by_cases hk1 : k < n₁
      · have hk_l1 : k < ((List.finRange (us₁.length - 1)).map fun i =>
            (us₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))).length := by
          simp only [List.length_map, List.length_finRange, hus₁_sub]; exact hk1
        rw [List.getElem_append_left hk_l1]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Prod.mk.injEq]
        have hmod : (k + 1) % us_glue.length = k + 1 := by
          rw [hglue_len]
          exact Nat.mod_eq_of_lt (by omega)
        constructor
        · simp only [hus₁_eq, us_glue]
          rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
        · have h_rhs2 : us_glue[(k + 1) % us_glue.length]'(Nat.mod_lt _ (by omega)) =
              (L₁ ++ L₂)[k + 1]'(by rw [List.length_append]; omega) := by
            dsimp only [us_glue]
            congr 1
          rw [h_rhs2]
          simp only [hus₁_eq]
          by_cases hk1_succ : k + 1 < n₁
          · rw [List.getElem_append_left hk1_succ, List.getElem_append_left hk1_succ]
          · have hk1_eq : k + 1 = n₁ := by omega
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hsub0 : k + 1 - L₁.length = 0 := by change k + 1 - n₁ = 0; omega
            simp only [hsub0, L₂, List.getElem_cons_zero]
      · have hk_ge : n₁ ≤ k := by omega
        have hk_l1_le : ((List.finRange (us₁.length - 1)).map fun i =>
            (us₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))).length ≤ k := by
          simp only [List.length_map, List.length_finRange, hus₁_sub]; exact hk_ge
        rw [List.getElem_append_right hk_l1_le]
        have hlen1_eq : ((List.finRange (us₁.length - 1)).map fun i =>
            (us₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))).length = n₁ := by
          simp only [List.length_map, List.length_finRange, hus₁_sub]
        let j := k - n₁
        have hj_lt : j < n₂ := by dsimp [j]; omega
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, hlen1_eq, Prod.mk.injEq]
        constructor
        · simp only [hus₂_eq, us_glue]
          rw [List.getElem_append_left hj_lt, List.getElem_append_right hk_ge]
        · by_cases hj1 : j + 1 < n₂
          · have hmod : (k + 1) % us_glue.length = k + 1 := by
              rw [hglue_len]
              exact Nat.mod_eq_of_lt (by omega)
            have h_rhs2 : us_glue[(k + 1) % us_glue.length]'(Nat.mod_lt _ (by omega)) =
                (L₁ ++ L₂)[k + 1]'(by rw [List.length_append]; omega) := by
              dsimp only [us_glue]
              congr 1
            rw [h_rhs2]
            simp only [hus₂_eq]
            rw [List.getElem_append_left hj1, List.getElem_append_right (by omega)]
            congr 1; omega
          · have hj_eq : j + 1 = n₂ := by omega
            have hk1_tot : k + 1 = us_glue.length := by rw [hglue_len]; omega
            have hmod0 : (k + 1) % us_glue.length = 0 := by rw [hk1_tot, Nat.mod_self]
            have h_rhs0 : us_glue[(k + 1) % us_glue.length]'(Nat.mod_lt _ (by omega)) =
                q_next := by
              calc us_glue[(k + 1) % us_glue.length]'(Nat.mod_lt _ (by omega))
                  = (L₁ ++ L₂)[0]'(by rw [List.length_append]; omega) := by
                    dsimp only [us_glue]
                    congr 1
                _ = q_next := rfl
            rw [h_rhs0]
            simp only [hus₂_eq]
            rw [List.getElem_append_right (by omega)]
            have hsub0 : k - n₁ + 1 - L₂.length = 0 := by change j + 1 - n₂ = 0; omega
            simp only [hsub0, List.getElem_cons_zero]

  
  
  
  obtain ⟨hDichot_1S, hTri_1S, hDir_1S⟩ :=
    hCompSep hClosed_S hClosed_B1 hDisj_1 hSep_1 hBdry_1
  obtain ⟨hDichot_1B, hTri_1B, _⟩ :=
    hCompSep hClosed_B1 hClosed_S hDisj_1.symm hSep_1 (hBdry_1.trans (Set.union_comm S B₁))
  obtain ⟨hDichot_2S, hTri_2S, hDir_2S⟩ :=
    hCompSep hClosed_S hClosed_B2 hDisj_2 hSep_2 hBdry_2
  obtain ⟨hDichot_2B, hTri_2B, _⟩ :=
    hCompSep hClosed_B2 hClosed_S hDisj_2.symm hSep_2 (hBdry_2.trans (Set.union_comm S B₂))

  have hS_sub_K1 : S ⊆ annSurfCarrier K₁ :=
    fun z hz => hBdrySubSurf K₁ (hBdry_1.symm ▸ Or.inl hz)
  have hB1_sub_K1 : B₁ ⊆ annSurfCarrier K₁ :=
    fun z hz => hBdrySubSurf K₁ (hBdry_1.symm ▸ Or.inr hz)
  have hS_sub_K2 : S ⊆ annSurfCarrier K₂ :=
    fun z hz => hBdrySubSurf K₂ (hBdry_2.symm ▸ Or.inl hz)
  have hB2_sub_K2 : B₂ ⊆ annSurfCarrier K₂ :=
    fun z hz => hBdrySubSurf K₂ (hBdry_2.symm ▸ Or.inr hz)

  have hPhi1_neg : ∀ z ∈ annSurfCarrier K₁, z ∉ S → φ z < 0 := by
    intro z hz hzS
    exact lt_of_le_of_ne (hPhi_1 z hz).1 (fun h0 => hzS ((hPhi_1 z hz).2.mp h0))
  have hPhi2_pos : ∀ z ∈ annSurfCarrier K₂, z ∉ S → 0 < φ z := by
    intro z hz hzS
    exact lt_of_le_of_ne (hPhi_2 z hz).1 (fun h0 => hzS ((hPhi_2 z hz).2.mp h0.symm))

  have hCar_inter : annSurfCarrier K₁ ∩ annSurfCarrier K₂ = S := by
    ext z
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hz1, hz2⟩
      exact (hPhi_1 z hz1).2.mp (le_antisymm (hPhi_1 z hz1).1 (hPhi_2 z hz2).1)
    · intro hzS
      exact ⟨hS_sub_K1 hzS, hS_sub_K2 hzS⟩

  have hDisj_B1_K2 : Disjoint B₁ (annSurfCarrier K₂) := by
    rw [Set.disjoint_left]
    intro z hzB1 hzK2
    have hzS : z ∈ S := by
      rw [← hCar_inter]
      exact ⟨hB1_sub_K1 hzB1, hzK2⟩
    exact Set.disjoint_left.mp hDisj_1 hzS hzB1

  have hDisj_B2_K1 : Disjoint B₂ (annSurfCarrier K₁) := by
    rw [Set.disjoint_left]
    intro z hzB2 hzK1
    have hzS : z ∈ S := by
      rw [← hCar_inter]
      exact ⟨hzK1, hB2_sub_K2 hzB2⟩
    exact Set.disjoint_left.mp hDisj_2 hzS hzB2

  have hCar_glue : annSurfCarrier (K₁ ++ K₂) = annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
    ext y
    simp only [annSurfCarrier, List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨t, ht, hy⟩ => ht.elim (fun h1 => Or.inl ⟨t, h1, hy⟩) (fun h2 => Or.inr ⟨t, h2, hy⟩),
      fun h => h.elim (fun ⟨t, h1, hy⟩ => ⟨t, Or.inl h1, hy⟩)
        (fun ⟨t, h2, hy⟩ => ⟨t, Or.inr h2, hy⟩)⟩

  have hConn_glue : IsPreconnected (annSurfCarrier (K₁ ++ K₂)) := by
    rw [hCar_glue]
    let q₀ : R3 := C[0]'(by omega)
    have hq₀_S : q₀ ∈ S := hSub_C q₀ (List.getElem_mem _)
    exact hConn_1.union q₀ (hS_sub_K1 hq₀_S) (hS_sub_K2 hq₀_S) hConn_2

  have hSeamEdge_1 : ∀ e : R3 × R3,
      (e ∈ annBdryEdges K₁ ∧ e.1 ∈ S) ↔ e ∈ sgCycleDirEdges C := by
    intro e
    constructor
    · rintro ⟨he, heS⟩
      exact hCyc_1.mem_iff.mp
        (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _) heS⟩)
    · intro heC
      obtain ⟨he, hd⟩ := List.mem_filter.mp (hCyc_1.mem_iff.mpr heC)
      exact ⟨he, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩

  have hSeamEdge_2 : ∀ e : R3 × R3,
      (e ∈ annBdryEdges K₂ ∧ e.1 ∈ S) ↔ (e.2, e.1) ∈ sgCycleDirEdges C := by
    intro e
    constructor
    · rintro ⟨he, heS⟩
      have hm := hCyc_2.mem_iff.mp
        (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _) heS⟩)
      rcases List.mem_map.mp hm with ⟨x, hx, hEq⟩
      have hx_eq : (e.2, e.1) = x := by
        calc (e.2, e.1) = e.swap := rfl
          _ = x.swap.swap := by rw [← hEq]
          _ = x := Prod.swap_swap x
      rwa [hx_eq]
    · intro heC
      have hm : e ∈ (sgCycleDirEdges C).map Prod.swap := List.mem_map.mpr ⟨(e.2, e.1), heC, rfl⟩
      obtain ⟨he, hd⟩ := List.mem_filter.mp (hCyc_2.mem_iff.mpr hm)
      exact ⟨he, @of_decide_eq_true _ (Classical.propDecidable _) hd⟩

  have hNo2Cyc : ∀ e ∈ sgCycleDirEdges C, (e.2, e.1) ∉ sgCycleDirEdges C := by
    intro e he1 he2
    simp only [sgCycleDirEdges, List.mem_map, List.mem_finRange, true_and] at he1 he2
    rcases he1 with ⟨i, hi_eq⟩
    rcases he2 with ⟨j, hj_eq⟩
    have h1 : C[i.val]'i.isLt = C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
      calc C[i.val]'i.isLt = e.1 := congrArg Prod.fst hi_eq
        _ = (e.2, e.1).2 := rfl
        _ = C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
            (congrArg Prod.snd hj_eq).symm
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[j.val]'j.isLt := by
      calc C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) = e.2 := congrArg Prod.snd hi_eq
        _ = (e.2, e.1).1 := rfl
        _ = C[j.val]'j.isLt := (congrArg Prod.fst hj_eq).symm
    have hi_idx : i.val = (j.val + 1) % C.length := (hNodup_C.getElem_inj_iff).mp h1
    have hj_idx : (i.val + 1) % C.length = j.val := (hNodup_C.getElem_inj_iff).mp h2
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hij1 : i.val + 1 < C.length <;> by_cases hji1 : j.val + 1 < C.length
    · rw [Nat.mod_eq_of_lt hij1] at hj_idx
      rw [Nat.mod_eq_of_lt hji1] at hi_idx
      omega
    · rw [Nat.mod_eq_of_lt hij1] at hj_idx
      have hmod0 : (j.val + 1) % C.length = 0 := by
        have hEq : j.val + 1 = C.length := by omega
        rw [hEq, Nat.mod_self]
      rw [hmod0] at hi_idx
      omega
    · rw [Nat.mod_eq_of_lt hji1] at hi_idx
      have hmod0 : (i.val + 1) % C.length = 0 := by
        have hEq : i.val + 1 = C.length := by omega
        rw [hEq, Nat.mod_self]
      rw [hmod0] at hj_idx
      omega
    · have hmod0 : (j.val + 1) % C.length = 0 := by
        have hEq : j.val + 1 = C.length := by omega
        rw [hEq, Nat.mod_self]
      rw [hmod0] at hi_idx
      omega

  have hCycNhd : ∀ v ∈ C, ∃ q_prev ∈ C, ∃ q_next ∈ C,
      (q_prev, v) ∈ sgCycleDirEdges C ∧ (v, q_next) ∈ sgCycleDirEdges C := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
    let M := C.length
    let r_next : ℕ := (r + 1) % M
    have hr_next : r_next < M := Nat.mod_lt _ (by omega)
    let r_prev : ℕ := if r = 0 then M - 1 else r - 1
    have hr_prev : r_prev < M := by dsimp only [r_prev, M]; split_ifs <;> omega
    have hr_prev_mod : (r_prev + 1) % M = r := by
      by_cases hr0 : r = 0
      · simp only [r_prev, hr0, ↓reduceIte]
        have hEq : M - 1 + 1 = M := by omega
        rw [hEq, Nat.mod_self]
      · simp only [r_prev, hr0, ↓reduceIte]
        have hEq : r - 1 + 1 = r := by omega
        rw [hEq, Nat.mod_eq_of_lt hr]
    refine ⟨C[r_prev]'hr_prev, List.getElem_mem _, C[r_next]'hr_next, List.getElem_mem _, ?_, ?_⟩
    · simp only [sgCycleDirEdges, List.mem_map, List.mem_finRange, true_and]
      refine ⟨⟨r_prev, hr_prev⟩, ?_⟩
      simp only [Prod.mk.injEq, true_and]
      congr 1
    · simp only [sgCycleDirEdges, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨r, hr⟩, rfl⟩

  
  have hNe_glue : K₁ ++ K₂ ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hSep_1.1 K₂

  have hNodup_glueTris : (K₁ ++ K₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨hSep_1.2.1.1, hSep_2.2.1.1, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hEq
    have h1 : φ t₁.1 < 0 := hPhi1_neg t₁.1 (hVertInCarrier K₁ t₁ ht₁).1 (hTri_1S t₁ ht₁).1
    have h2 : 0 < φ t₂.1 := hPhi2_pos t₂.1 (hVertInCarrier K₂ t₂ ht₂).1 (hTri_2S t₂ ht₂).1
    rw [hEq] at h1
    linarith

  have hDirEdges_append : annDirEdges (K₁ ++ K₂) = annDirEdges K₁ ++ annDirEdges K₂ :=
    List.flatMap_append

  have hNodup_glueDir : (annDirEdges (K₁ ++ K₂)).Nodup := by
    rw [hDirEdges_append, List.nodup_append]
    refine ⟨hSep_1.2.1.2.1, hSep_2.2.1.2.1, ?_⟩
    intro e he₁ e' he₂ hEq
    subst hEq
    obtain ⟨he1_K1, he2_K1⟩ := hDirEdgeInCarrier K₁ e he₁
    obtain ⟨he1_K2, he2_K2⟩ := hDirEdgeInCarrier K₂ e he₂
    have he1_S : e.1 ∈ S := by rw [← hCar_inter]; exact ⟨he1_K1, he1_K2⟩
    have he2_S : e.2 ∈ S := by rw [← hCar_inter]; exact ⟨he2_K1, he2_K2⟩
    have he_cyc : e ∈ sgCycleDirEdges C :=
      (hSeamEdge_1 e).mp ((hDir_1S e).mp ⟨he₁, he1_S, he2_S⟩)
    have hrev_cyc : (e.2, e.1) ∈ sgCycleDirEdges C :=
      (hSeamEdge_2 e).mp ((hDir_2S e).mp ⟨he₂, he1_S, he2_S⟩)
    exact hNo2Cyc e he_cyc hrev_cyc

  have hNonColl_glue : ∀ t ∈ K₁ ++ K₂, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact hSep_1.2.1.2.2.1 t ht1
    · exact hSep_2.2.1.2.2.1 t ht2

  
  have hCrossConf : ∀ τ₁ ∈ K₁, ∀ τ₂ ∈ K₂,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    let V₁ : Set R3 := {τ₁.1, τ₁.2.1, τ₁.2.2}
    let V₂ : Set R3 := {τ₂.1, τ₂.2.1, τ₂.2.2}
    let A₁ : Set R3 := ({τ₁.2.1, τ₁.2.2} : Set R3) ∩ S
    let A₂ : Set R3 := ({τ₂.2.1, τ₂.2.2} : Set R3) ∩ S
    have hVertInterEq : V₁ ∩ V₂ = A₁ ∩ A₂ := by
      ext x
      simp only [V₁, V₂, A₁, A₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx1, hx2⟩
        have hxK1 : x ∈ annSurfCarrier K₁ := by
          rcases hx1 with rfl | rfl | rfl
          · exact (hVertInCarrier K₁ τ₁ hτ₁).1
          · exact (hVertInCarrier K₁ τ₁ hτ₁).2.1
          · exact (hVertInCarrier K₁ τ₁ hτ₁).2.2
        have hxK2 : x ∈ annSurfCarrier K₂ := by
          rcases hx2 with rfl | rfl | rfl
          · exact (hVertInCarrier K₂ τ₂ hτ₂).1
          · exact (hVertInCarrier K₂ τ₂ hτ₂).2.1
          · exact (hVertInCarrier K₂ τ₂ hτ₂).2.2
        have hxS : x ∈ S := by rw [← hCar_inter]; exact ⟨hxK1, hxK2⟩
        have hx_a1 : x = τ₁.2.1 ∨ x = τ₁.2.2 := by
          rcases hx1 with rfl | h23
          · exact False.elim ((hTri_1S τ₁ hτ₁).1 hxS)
          · exact h23
        have hx_a2 : x = τ₂.2.1 ∨ x = τ₂.2.2 := by
          rcases hx2 with rfl | h23
          · exact False.elim ((hTri_2S τ₂ hτ₂).1 hxS)
          · exact h23
        exact ⟨⟨hx_a1, hxS⟩, ⟨hx_a2, hxS⟩⟩
      · rintro ⟨⟨hx1, hxS⟩, ⟨hx2, _⟩⟩
        exact ⟨Or.inr hx1, Or.inr hx2⟩
    have hTriInterEq : annTriSet τ₁ ∩ annTriSet τ₂ = convexHull ℝ A₁ ∩ convexHull ℝ A₂ := by
      calc annTriSet τ₁ ∩ annTriSet τ₂
          = (annTriSet τ₁ ∩ S) ∩ (annTriSet τ₂ ∩ S) := by
            ext z
            simp only [Set.mem_inter_iff]
            constructor
            · rintro ⟨hz1, hz2⟩
              have hzS : z ∈ S := by
                rw [← hCar_inter]
                exact ⟨⟨τ₁, hτ₁, hz1⟩, ⟨τ₂, hτ₂, hz2⟩⟩
              exact ⟨⟨hz1, hzS⟩, ⟨hz2, hzS⟩⟩
            · rintro ⟨⟨hz1, _⟩, ⟨hz2, _⟩⟩
              exact ⟨hz1, hz2⟩
        _ = convexHull ℝ A₁ ∩ convexHull ℝ A₂ := by
            rw [(hTri_1S τ₁ hτ₁).2.1, (hTri_2S τ₂ hτ₂).2.1]
    rw [hTriInterEq, hVertInterEq]
    by_cases hA2_ne : A₂.Nonempty
    · have hEmbedA2 : ∃ t₂' ∈ K₁, A₂ ⊆ ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3) := by
        by_cases hBoth : τ₂.2.1 ∈ S ∧ τ₂.2.2 ∈ S
        · have he2_bdry : (τ₂.2.1, τ₂.2.2) ∈ annBdryEdges K₂ ∧ τ₂.2.1 ∈ S :=
            (hTri_2S τ₂ hτ₂).2.2.mpr hBoth
          have hrev_cyc : (τ₂.2.2, τ₂.2.1) ∈ sgCycleDirEdges C :=
            (hSeamEdge_2 (τ₂.2.1, τ₂.2.2)).mp he2_bdry
          have he1_dir : (τ₂.2.2, τ₂.2.1) ∈ annDirEdges K₁ :=
            ((hMemBdryEdges K₁ _).mp ((hSeamEdge_1 (τ₂.2.2, τ₂.2.1)).mpr hrev_cyc).1).1
          simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
            or_false] at he1_dir
          rcases he1_dir with ⟨t₂', ht₂', hEq | hEq | hEq⟩
          · injection hEq with h1 h2
            refine ⟨t₂', ht₂', ?_⟩
            intro x hx; rcases hx.1 with rfl | rfl <;> simp [h1, h2]
          · injection hEq with h1 h2
            refine ⟨t₂', ht₂', ?_⟩
            intro x hx; rcases hx.1 with rfl | rfl <;> simp [h1, h2]
          · injection hEq with h1 h2
            refine ⟨t₂', ht₂', ?_⟩
            intro x hx; rcases hx.1 with rfl | rfl <;> simp [h1, h2]
        · obtain ⟨v, hv_pair, hvS⟩ := hA2_ne
          have hA2_sub_v : A₂ ⊆ {v} := by
            intro w ⟨hw_pair, hwS⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_pair hw_pair ⊢
            rcases hv_pair with rfl | rfl <;> rcases hw_pair with rfl | rfl
            · rfl
            · exact False.elim (hBoth ⟨hvS, hwS⟩)
            · exact False.elim (hBoth ⟨hwS, hvS⟩)
            · rfl
          have hv_verts2 : v ∈ annSurfVerts K₂ := by
            rw [hMemVerts]
            exact ⟨τ₂, hτ₂, Or.inr hv_pair⟩
          have hv_C : v ∈ C := hVerts_2 v hv_verts2 hvS
          obtain ⟨_, _, q_next, _, _, hv_next_cyc⟩ := hCycNhd v hv_C
          have hv_dir1 : (v, q_next) ∈ annDirEdges K₁ :=
            ((hMemBdryEdges K₁ _).mp ((hSeamEdge_1 (v, q_next)).mpr hv_next_cyc).1).1
          simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
            or_false] at hv_dir1
          rcases hv_dir1 with ⟨t₂', ht₂', hEq | hEq | hEq⟩
          · injection hEq with h1 _
            exact ⟨t₂', ht₂', hA2_sub_v.trans (by simp [h1])⟩
          · injection hEq with h1 _
            exact ⟨t₂', ht₂', hA2_sub_v.trans (by simp [h1])⟩
          · injection hEq with h1 _
            exact ⟨t₂', ht₂', hA2_sub_v.trans (by simp [h1])⟩
      obtain ⟨t₂', ht₂', hA2_sub⟩ := hEmbedA2
      have hA1_sub : A₁ ⊆ V₁ := fun x hx => Or.inr hx.1
      exact hSubvertsInter hSep_1.2.1 hτ₁ ht₂' hA1_sub hA2_sub
    · have hA2_emp : A₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hA2_ne
      rw [hA2_emp, Set.inter_empty, convexHull_empty, Set.inter_empty]

  have hConf_glue : ∀ t₁ ∈ K₁ ++ K₂, ∀ t₂ ∈ K₁ ++ K₂,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_append.mp ht₁ with ht₁_1 | ht₁_2 <;>
      rcases List.mem_append.mp ht₂ with ht₂_1 | ht₂_2
    · exact hSep_1.2.1.2.2.2.1 t₁ ht₁_1 t₂ ht₂_1
    · exact hCrossConf t₁ ht₁_1 t₂ ht₂_2
    · rw [Set.inter_comm (annTriSet t₁), Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
      exact hCrossConf t₂ ht₂_1 t₁ ht₁_2
    · exact hSep_2.2.1.2.2.2.1 t₁ ht₁_2 t₂ ht₂_2

  
  have hLinkNilOfNotVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∉ annSurfVerts K → annLinkArrows K v = [] := by
    intro K v hv_not
    unfold annLinkArrows
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    have hnot : ¬ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) :=
      fun h => hv_not ((hMemVerts K v).mpr ⟨t, ht, h⟩)
    have hv1 : v ≠ t.1 := fun h => hnot (Or.inl h)
    have hv2 : v ≠ t.2.1 := fun h => hnot (Or.inr (Or.inl h))
    have hv3 : v ≠ t.2.2 := fun h => hnot (Or.inr (Or.inr h))
    rw [@decide_eq_false _ (Classical.propDecidable _) hv1,
      @decide_eq_false _ (Classical.propDecidable _) hv2,
      @decide_eq_false _ (Classical.propDecidable _) hv3]
    rfl

  have hVertInSurfOfMem : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K → v ∈ annSurfCarrier K := by
    intro K v hv
    rcases (hMemVerts K v).mp hv with ⟨t, ht, rfl | rfl | rfl⟩
    · exact (hVertInCarrier K t ht).1
    · exact (hVertInCarrier K t ht).2.1
    · exact (hVertInCarrier K t ht).2.2

  have hFan_glue : ∀ v ∈ annSurfVerts (K₁ ++ K₂),
      IsValidVertexFan (annLinkArrows (K₁ ++ K₂) v) v := by
    intro v hv_glue
    have hv_or : v ∈ annSurfVerts K₁ ∨ v ∈ annSurfVerts K₂ := by
      rcases (hMemVerts (K₁ ++ K₂) v).mp hv_glue with ⟨t, ht, hv_t⟩
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact Or.inl ((hMemVerts K₁ v).mpr ⟨t, ht1, hv_t⟩)
      · exact Or.inr ((hMemVerts K₂ v).mpr ⟨t, ht2, hv_t⟩)
    have hLinkApp : annLinkArrows (K₁ ++ K₂) v = annLinkArrows K₁ v ++ annLinkArrows K₂ v :=
      List.filterMap_append
    rw [hLinkApp]
    by_cases hvS : v ∈ S
    · have hv_C : v ∈ C := by
        rcases hv_or with hv1 | hv2
        · exact hVerts_1 v hv1 hvS
        · exact hVerts_2 v hv2 hvS
      obtain ⟨q_prev, hqp_C, q_next, hqn_C, hprev_cyc, hnext_cyc⟩ := hCycNhd v hv_C
      have hqp_S : q_prev ∈ S := hSub_C q_prev hqp_C
      have hqn_S : q_next ∈ S := hSub_C q_next hqn_C
      have hφ_prev : φ q_prev = 0 := (hPhi_1 q_prev (hS_sub_K1 hqp_S)).2.mpr hqp_S
      have hφ_next : φ q_next = 0 := (hPhi_1 q_next (hS_sub_K1 hqn_S)).2.mpr hqn_S
      have hIn1 : (q_prev, v) ∈ annBdryEdges K₁ := ((hSeamEdge_1 (q_prev, v)).mpr hprev_cyc).1
      have hOut1 : (v, q_next) ∈ annBdryEdges K₁ := ((hSeamEdge_1 (v, q_next)).mpr hnext_cyc).1
      have hIn2 : (q_next, v) ∈ annBdryEdges K₂ := ((hSeamEdge_2 (q_next, v)).mpr hnext_cyc).1
      have hOut2 : (v, q_prev) ∈ annBdryEdges K₂ := ((hSeamEdge_2 (v, q_prev)).mpr hprev_cyc).1
      obtain ⟨mid₁, hmid₁_ne, hmid₁_int, hNodup₁, hv₁, hPerm₁⟩ :=
        hBdryVertLinFan hSep_1 hIn1 hOut1
      obtain ⟨mid₂, hmid₂_ne, hmid₂_int, hNodup₂, hv₂, hPerm₂⟩ :=
        hBdryVertLinFan hSep_2 hIn2 hOut2
      have hφ_mid₁ : ∀ x ∈ mid₁, φ x < 0 := by
        intro x hx
        obtain ⟨hx_car, hx_nb⟩ := hmid₁_int x hx
        exact hPhi1_neg x hx_car (fun hxS => hx_nb (hBdry_1.symm ▸ Or.inl hxS))
      have hφ_mid₂ : ∀ y ∈ mid₂, 0 < φ y := by
        intro y hy
        obtain ⟨hy_car, hy_nb⟩ := hmid₂_int y hy
        exact hPhi2_pos y hy_car (fun hyS => hy_nb (hBdry_2.symm ▸ Or.inl hyS))
      exact hSpliceFans hmid₁_ne hmid₂_ne hφ_prev hφ_next hφ_mid₁ hφ_mid₂
        hNodup₁ hNodup₂ hv₁ hv₂ hPerm₁ hPerm₂
    · rcases hv_or with hv1 | hv2
      · have hv_not2 : v ∉ annSurfVerts K₂ := by
          intro hv2
          apply hvS
          rw [← hCar_inter]
          exact ⟨hVertInSurfOfMem K₁ v hv1, hVertInSurfOfMem K₂ v hv2⟩
        rw [hLinkNilOfNotVerts K₂ v hv_not2, List.append_nil]
        exact hSep_1.2.1.2.2.2.2 v hv1
      · have hv_not1 : v ∉ annSurfVerts K₁ := by
          intro hv1
          apply hvS
          rw [← hCar_inter]
          exact ⟨hVertInSurfOfMem K₁ v hv1, hVertInSurfOfMem K₂ v hv2⟩
        rw [hLinkNilOfNotVerts K₁ v hv_not1, List.nil_append]
        exact hSep_2.2.1.2.2.2.2 v hv2

  have hOri_glue : IsOrientedTriSurf2 (K₁ ++ K₂) :=
    ⟨hNodup_glueTris, hNodup_glueDir, hNonColl_glue, hConf_glue, hFan_glue⟩

  
  have hBdryEdges_iff : ∀ e : R3 × R3,
      e ∈ annBdryEdges (K₁ ++ K₂) ↔
        (e ∈ annBdryEdges K₁ ∧ e.1 ∈ B₁) ∨ (e ∈ annBdryEdges K₂ ∧ e.1 ∈ B₂) := by
    intro e
    rw [hMemBdryEdges (K₁ ++ K₂) e, hDirEdges_append, List.mem_append, List.mem_append, not_or]
    constructor
    · rintro ⟨he1 | he2, hrev1, hrev2⟩
      · have he_b1 : e ∈ annBdryEdges K₁ := (hMemBdryEdges K₁ e).mpr ⟨he1, hrev1⟩
        rcases hDichot_1S e he_b1 with ⟨he1S, _, _⟩ | ⟨he1B, _, _⟩
        · exfalso
          have he_cyc : e ∈ sgCycleDirEdges C := (hSeamEdge_1 e).mp ⟨he_b1, he1S⟩
          have hrev_b2 : (e.2, e.1) ∈ annBdryEdges K₂ :=
            ((hSeamEdge_2 (e.2, e.1)).mpr he_cyc).1
          exact hrev2 (((hMemBdryEdges K₂ (e.2, e.1)).mp hrev_b2).1)
        · exact Or.inl ⟨he_b1, he1B⟩
      · have he_b2 : e ∈ annBdryEdges K₂ := (hMemBdryEdges K₂ e).mpr ⟨he2, hrev2⟩
        rcases hDichot_2S e he_b2 with ⟨he1S, _, _⟩ | ⟨he1B, _, _⟩
        · exfalso
          have hrev_cyc : (e.2, e.1) ∈ sgCycleDirEdges C := (hSeamEdge_2 e).mp ⟨he_b2, he1S⟩
          have hrev_b1 : (e.2, e.1) ∈ annBdryEdges K₁ :=
            ((hSeamEdge_1 (e.2, e.1)).mpr hrev_cyc).1
          exact hrev1 (((hMemBdryEdges K₁ (e.2, e.1)).mp hrev_b1).1)
        · exact Or.inr ⟨he_b2, he1B⟩
    · rintro (⟨he_b1, he1B⟩ | ⟨he_b2, he1B⟩)
      · obtain ⟨he1_dir, hrev1⟩ := (hMemBdryEdges K₁ e).mp he_b1
        refine ⟨Or.inl he1_dir, hrev1, ?_⟩
        intro hrev2
        exact Set.disjoint_left.mp hDisj_B1_K2 he1B (hDirEdgeInCarrier K₂ (e.2, e.1) hrev2).2
      · obtain ⟨he2_dir, hrev2⟩ := (hMemBdryEdges K₂ e).mp he_b2
        refine ⟨Or.inr he2_dir, ?_, hrev2⟩
        intro hrev1
        exact Set.disjoint_left.mp hDisj_B2_K1 he1B (hDirEdgeInCarrier K₁ (e.2, e.1) hrev1).2

  have hBdryCar_glue : annBdryCarrier (K₁ ++ K₂) = B₁ ∪ B₂ := by
    ext z
    simp only [annBdryCarrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨e, he_glue, hz_seg⟩
      rcases (hBdryEdges_iff e).mp he_glue with ⟨he_b1, he1B⟩ | ⟨he_b2, he1B⟩
      · rcases hDichot_1B e he_b1 with ⟨_, _, hSegB1⟩ | ⟨he1S, _, _⟩
        · exact Or.inl (hSegB1 hz_seg)
        · exact False.elim (Set.disjoint_left.mp hDisj_1 he1S he1B)
      · rcases hDichot_2B e he_b2 with ⟨_, _, hSegB2⟩ | ⟨he1S, _, _⟩
        · exact Or.inr (hSegB2 hz_seg)
        · exact False.elim (Set.disjoint_left.mp hDisj_2 he1S he1B)
    · rintro (hzB1 | hzB2)
      · have hz_b1 : z ∈ annBdryCarrier K₁ := hBdry_1.symm ▸ Or.inr hzB1
        rcases hz_b1 with ⟨e, he_b1, hz_seg⟩
        rcases hDichot_1S e he_b1 with ⟨_, _, hSegS⟩ | ⟨he1B, _, _⟩
        · exact False.elim (Set.disjoint_left.mp hDisj_1 (hSegS hz_seg) hzB1)
        · exact ⟨e, (hBdryEdges_iff e).mpr (Or.inl ⟨he_b1, he1B⟩), hz_seg⟩
      · have hz_b2 : z ∈ annBdryCarrier K₂ := hBdry_2.symm ▸ Or.inr hzB2
        rcases hz_b2 with ⟨e, he_b2, hz_seg⟩
        rcases hDichot_2S e he_b2 with ⟨_, _, hSegS⟩ | ⟨he1B, _, _⟩
        · exact False.elim (Set.disjoint_left.mp hDisj_2 (hSegS hz_seg) hzB2)
        · exact ⟨e, (hBdryEdges_iff e).mpr (Or.inr ⟨he_b2, he1B⟩), hz_seg⟩

  have hSep_glue : IsBdrySeparatedSurf (K₁ ++ K₂) := by
    refine ⟨hNe_glue, hOri_glue, ?_⟩
    intro τ hτ
    rw [hBdryCar_glue]
    rcases List.mem_append.mp hτ with hτ1 | hτ2
    · obtain ⟨hτ1_notB1, hτ_hull1, hτ_iff1⟩ := hTri_1B τ hτ1
      obtain ⟨hτ1_K1, hτ2_K1, hτ3_K1⟩ := hVertInCarrier K₁ τ hτ1
      have hτ1_notB2 : τ.1 ∉ B₂ := fun h => Set.disjoint_left.mp hDisj_B2_K1 h hτ1_K1
      have hτ2_notB2 : τ.2.1 ∉ B₂ := fun h => Set.disjoint_left.mp hDisj_B2_K1 h hτ2_K1
      have hτ3_notB2 : τ.2.2 ∉ B₂ := fun h => Set.disjoint_left.mp hDisj_B2_K1 h hτ3_K1
      refine ⟨fun h => h.elim hτ1_notB1 hτ1_notB2, ?_, ?_⟩
      · have hL : annTriSet τ ∩ (B₁ ∪ B₂) = annTriSet τ ∩ B₁ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_union]
          constructor
          · rintro ⟨hz_t, hzB1 | hzB2⟩
            · exact ⟨hz_t, hzB1⟩
            · exact False.elim (Set.disjoint_left.mp hDisj_B2_K1 hzB2 ⟨τ, hτ1, hz_t⟩)
          · rintro ⟨hz_t, hzB1⟩; exact ⟨hz_t, Or.inl hzB1⟩
        have hR : ({τ.2.1, τ.2.2} : Set R3) ∩ (B₁ ∪ B₂) = ({τ.2.1, τ.2.2} : Set R3) ∩ B₁ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_union]
          constructor
          · rintro ⟨hz_23, hzB1 | hzB2⟩
            · exact ⟨hz_23, hzB1⟩
            · rcases hz_23 with rfl | rfl
              · exact False.elim (hτ2_notB2 hzB2)
              · exact False.elim (hτ3_notB2 hzB2)
          · rintro ⟨hz_23, hzB1⟩; exact ⟨hz_23, Or.inl hzB1⟩
        rw [hL, hR]
        exact hτ_hull1
      · rw [hBdryEdges_iff (τ.2.1, τ.2.2)]
        constructor
        · rintro (h1 | ⟨_, h2⟩)
          · obtain ⟨huB1, hwB1⟩ := hτ_iff1.mp h1
            exact ⟨Or.inl huB1, Or.inl hwB1⟩
          · exact False.elim (hτ2_notB2 h2)
        · rintro ⟨hu | hu2, hw | hw2⟩
          · exact Or.inl (hτ_iff1.mpr ⟨hu, hw⟩)
          · exact False.elim (hτ3_notB2 hw2)
          · exact False.elim (hτ2_notB2 hu2)
          · exact False.elim (hτ2_notB2 hu2)
    · obtain ⟨hτ1_notB2, hτ_hull2, hτ_iff2⟩ := hTri_2B τ hτ2
      obtain ⟨hτ1_K2, hτ2_K2, hτ3_K2⟩ := hVertInCarrier K₂ τ hτ2
      have hτ1_notB1 : τ.1 ∉ B₁ := fun h => Set.disjoint_left.mp hDisj_B1_K2 h hτ1_K2
      have hτ2_notB1 : τ.2.1 ∉ B₁ := fun h => Set.disjoint_left.mp hDisj_B1_K2 h hτ2_K2
      have hτ3_notB1 : τ.2.2 ∉ B₁ := fun h => Set.disjoint_left.mp hDisj_B1_K2 h hτ3_K2
      refine ⟨fun h => h.elim hτ1_notB1 hτ1_notB2, ?_, ?_⟩
      · have hL : annTriSet τ ∩ (B₁ ∪ B₂) = annTriSet τ ∩ B₂ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_union]
          constructor
          · rintro ⟨hz_t, hzB1 | hzB2⟩
            · exact False.elim (Set.disjoint_left.mp hDisj_B1_K2 hzB1 ⟨τ, hτ2, hz_t⟩)
            · exact ⟨hz_t, hzB2⟩
          · rintro ⟨hz_t, hzB2⟩; exact ⟨hz_t, Or.inr hzB2⟩
        have hR : ({τ.2.1, τ.2.2} : Set R3) ∩ (B₁ ∪ B₂) = ({τ.2.1, τ.2.2} : Set R3) ∩ B₂ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_union]
          constructor
          · rintro ⟨hz_23, hzB1 | hzB2⟩
            · rcases hz_23 with rfl | rfl
              · exact False.elim (hτ2_notB1 hzB1)
              · exact False.elim (hτ3_notB1 hzB1)
            · exact ⟨hz_23, hzB2⟩
          · rintro ⟨hz_23, hzB2⟩; exact ⟨hz_23, Or.inr hzB2⟩
        rw [hL, hR]
        exact hτ_hull2
      · rw [hBdryEdges_iff (τ.2.1, τ.2.2)]
        constructor
        · rintro (⟨_, h1⟩ | h2)
          · exact False.elim (hτ2_notB1 h1)
          · obtain ⟨huB2, hwB2⟩ := hτ_iff2.mp h2
            exact ⟨Or.inr huB2, Or.inr hwB2⟩
        · rintro ⟨hu1 | hu, hw1 | hw⟩
          · exact False.elim (hτ2_notB1 hu1)
          · exact False.elim (hτ2_notB1 hu1)
          · exact False.elim (hτ3_notB1 hw1)
          · exact Or.inr (hτ_iff2.mpr ⟨hu, hw⟩)

  exact ⟨hSep_glue, hConn_glue, hCar_glue, hBdryCar_glue,
    fun e' he' => (hBdryEdges_iff e').mp he'⟩


theorem square_seam_common_refinement_gluing (h_tilde h_tilde_inv : R3 → R3) (p : ℝ × ℝ) (s_seam c_rad : ℝ)
    (B_lo B_hi : Set R3) (L_lo L_hi : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hc_rad_pos : 0 < c_rad)
    (hClosed_Blo : IsClosed B_lo)
    (hClosed_Bhi : IsClosed B_hi)
    (hDisj_lo : Disjoint
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) B_lo)
    (hDisj_hi : Disjoint
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) B_hi)
    (hSep_lo : IsBdrySeparatedSurf L_lo)
    (hConn_lo : IsPreconnected (annSurfCarrier L_lo))
    (hBdry_lo : annBdryCarrier L_lo =
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪ B_lo)
    (hSep_hi : IsBdrySeparatedSurf L_hi)
    (hConn_hi : IsPreconnected (annSurfCarrier L_hi))
    (hBdry_hi : annBdryCarrier L_hi =
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪ B_hi)
    (hSub_lo : annSurfCarrier L_lo ⊆ h_tilde '' {x : R3 | x 0 ≤ s_seam})
    (hSeam_lo : ∀ z ∈ annSurfCarrier L_lo,
      h_tilde_inv z 0 = s_seam ↔
        z ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad})
    (hSub_hi : annSurfCarrier L_hi ⊆ h_tilde '' {x : R3 | s_seam ≤ x 0})
    (hSeam_hi : ∀ z ∈ annSurfCarrier L_hi,
      h_tilde_inv z 0 = s_seam ↔
        z ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad})
    (hAff_lo : ∀ e ∈ annBdryEdges L_lo,
      e.1 ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad} →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e)
    (hAff_hi : ∀ e ∈ annBdryEdges L_hi,
      e.1 ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad} →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e) :
    ∃ L_glue : List AnnTri3,
      IsBdrySeparatedSurf L_glue ∧
      IsPreconnected (annSurfCarrier L_glue) ∧
      annSurfCarrier L_glue = annSurfCarrier L_lo ∪ annSurfCarrier L_hi ∧
      annBdryCarrier L_glue = B_lo ∪ B_hi ∧
      (∀ e' ∈ annBdryEdges L_glue,
        ((e' ∈ annBdryEdges L_lo ∨ (e'.2, e'.1) ∈ annBdryEdges L_lo) ∧ e'.1 ∈ B_lo) ∨
        ((e' ∈ annBdryEdges L_hi ∨ (e'.2, e'.1) ∈ annBdryEdges L_hi) ∧ e'.1 ∈ B_hi)) :=
by
  classical
  
  let Q_seam : Set R3 := {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}
  let S_seam : Set R3 := h_tilde '' Q_seam
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hClosed_S : IsClosed S_seam := by
    have hCont_mp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
      ((hCont_coord 1).sub continuous_const).abs.max (((hCont_coord 2).sub continuous_const).abs)
    have hCl_dom : IsClosed Q_seam :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter (isClosed_eq hCont_mp continuous_const)
    let B_sr : ℝ := |s_seam| + |p.1| + |p.2| + |c_rad|
    have hComp_dom : IsCompact Q_seam := by
      refine IsCompact.of_isClosed_subset (hCompactCube B_sr) hCl_dom ?_
      intro x ⟨hx0, hxm⟩ i
      have hr_le : c_rad ≤ |c_rad| := le_abs_self c_rad
      have h1 : |x 1 - p.1| ≤ |c_rad| := le_trans (by rw [← hxm]; exact le_max_left _ _) hr_le
      have h2 : |x 2 - p.2| ≤ |c_rad| := le_trans (by rw [← hxm]; exact le_max_right _ _) hr_le
      have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      fin_cases i
      · change |x 0| ≤ B_sr
        rw [hx0]; dsimp [B_sr]; linarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg c_rad]
      · change |x 1| ≤ B_sr
        dsimp [B_sr]; linarith [abs_nonneg s_seam, abs_nonneg p.2]
      · change |x 2| ≤ B_sr
        dsimp [B_sr]; linarith [abs_nonneg s_seam, abs_nonneg p.1]
    exact (hComp_dom.image hCont_ht).isClosed

  have hSegLeftOfDisjClosed : ∀ {A B : Set R3} {u w z₀ : R3},
      IsClosed A → IsClosed B → Disjoint A B →
      segment ℝ u w ⊆ A ∪ B →
      z₀ ∈ segment ℝ u w → z₀ ∈ A →
      segment ℝ u w ⊆ A := by
    intro A B u w z₀ hClA hClB hDisj hSub hz₀_seg hz₀_A y hy_seg
    by_contra hy_notA
    have hPre : IsPreconnected (segment ℝ u w) := (convex_segment u w).isPreconnected
    have hSubUV : segment ℝ u w ⊆ Bᶜ ∪ Aᶜ := by
      intro q _
      by_cases hqA : q ∈ A
      · exact Or.inl (Set.disjoint_left.mp hDisj hqA)
      · exact Or.inr hqA
    have hInterU : (segment ℝ u w ∩ Bᶜ).Nonempty :=
      ⟨z₀, hz₀_seg, Set.disjoint_left.mp hDisj hz₀_A⟩
    have hInterV : (segment ℝ u w ∩ Aᶜ).Nonempty := ⟨y, hy_seg, hy_notA⟩
    obtain ⟨q, hq_seg, hq_notB, hq_notA⟩ :=
      hPre Bᶜ Aᶜ hClB.isOpen_compl hClA.isOpen_compl hSubUV hInterU hInterV
    rcases hSub hq_seg with hqA | hqB
    · exact hq_notA hqA
    · exact hq_notB hqB

  have hAffSubseg : ∀ {e e' : R3 × R3} {α₁ α₂ : ℝ},
      HasSquareEdgeAffSide h_tilde_inv p c_rad e →
      α₁ ∈ Set.Icc (0 : ℝ) 1 → α₂ ∈ Set.Icc (0 : ℝ) 1 →
      e'.1 = (1 - α₁) • e.1 + α₁ • e.2 →
      e'.2 = (1 - α₂) • e.1 + α₂ • e.2 →
      segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e e' α₁ α₂ ⟨hAff, hSide⟩ hα₁ hα₂ he1 he2 hSeg
    refine ⟨?_, ?_⟩
    · intro β hβ
      let γ : ℝ := (1 - β) * α₁ + β * α₂
      have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · exact add_nonneg (mul_nonneg (by linarith [hβ.2]) hα₁.1) (mul_nonneg hβ.1 hα₂.1)
        · calc (1 - β) * α₁ + β * α₂
              ≤ (1 - β) * 1 + β * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hα₁.2 (by linarith [hβ.2]))
                  (mul_le_mul_of_nonneg_left hα₂.2 hβ.1)
            _ = 1 := by ring
      have hComb1 : (1 - β) • e'.1 + β • e'.2 = (1 - γ) • e.1 + γ • e.2 := by
        rw [he1, he2]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ]
        ring
      rw [hComb1, hAff γ hγ, he1, hAff α₁ hα₁, he2, hAff α₂ hα₂]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ]
      ring
    · rcases hSide with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE z (hSeg hz))
      · exact Or.inr (Or.inl (fun z hz => hW z (hSeg hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN z (hSeg hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS z (hSeg hz))))

  have hCorner_in_S : ∀ j : Fin 4, h_tilde (sleeveCornerRing p s_seam c_rad j) ∈ S_seam := by
    intro j
    refine ⟨sleeveCornerRing p s_seam c_rad j, ?_, rfl⟩
    fin_cases j <;>
    · simp only [Q_seam, Set.mem_ofPred_eq, sleeveCornerRing, BraidClosure.mkR3]
      refine ⟨by simp, ?_⟩
      simp [abs_of_pos hc_rad_pos]

  let V_corners : List R3 :=
    (List.finRange 4).map (fun j => h_tilde (sleeveCornerRing p s_seam c_rad j))
  let V_seam_raw : List R3 :=
    V_corners ++
    ((annSurfVerts L_lo ++ annSurfVerts L_hi).filter fun v =>
      @decide (v ∈ S_seam) (Classical.propDecidable _))
  let V_seam : List R3 := V_seam_raw.dedup
  have hNodup_V : V_seam.Nodup := List.nodup_dedup V_seam_raw
  have hSub_V : ∀ v ∈ V_seam, v ∈ S_seam := by
    intro v hv
    rcases List.mem_append.mp (List.mem_dedup.mp hv) with hvc | hvf
    · rcases List.mem_map.mp hvc with ⟨j, _, rfl⟩
      exact hCorner_in_S j
    · have hdec := (List.mem_filter.mp hvf).2
      exact of_decide_eq_true hdec
  have hCorners_V : ∀ j : Fin 4, h_tilde (sleeveCornerRing p s_seam c_rad j) ∈ V_seam := by
    intro j
    exact List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have hLo_in_V : ∀ v ∈ annSurfVerts L_lo, v ∈ S_seam → v ∈ V_seam := by
    intro v hv hS
    refine List.mem_dedup.mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩))
    · exact List.mem_append_left _ hv
    · exact decide_eq_true hS
  have hHi_in_V : ∀ v ∈ annSurfVerts L_hi, v ∈ S_seam → v ∈ V_seam := by
    intro v hv hS
    refine List.mem_dedup.mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩))
    · exact List.mem_append_right _ hv
    · exact decide_eq_true hS

  
  let ρ_tri : AnnTri3 → AnnTri3 := fun t => (t.1, t.2.2, t.2.1)
  let sgRevSurf : List AnnTri3 → List AnnTri3 := fun K => K.map ρ_tri
  have hρ_invol : Function.LeftInverse ρ_tri ρ_tri := fun t => rfl
  have hρ_inj : Function.Injective ρ_tri := hρ_invol.injective
  have hρ_vertSet : ∀ t : AnnTri3,
      ({(ρ_tri t).1, (ρ_tri t).2.1, (ρ_tri t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
    intro t
    dsimp only [ρ_tri]
    rw [Set.pair_comm t.2.2 t.2.1]
  have hρ_triSet : ∀ t : AnnTri3, annTriSet (ρ_tri t) = annTriSet t := by
    intro t
    unfold annTriSet
    rw [hρ_vertSet t]
  have hRev_dirPerm : ∀ K : List AnnTri3,
      (annDirEdges (sgRevSurf K)).Perm ((annDirEdges K).map Prod.swap) := by
    intro K
    induction K with
    | nil => simp [sgRevSurf, annDirEdges]
    | cons t ts ih =>
      simp only [sgRevSurf, List.map_cons, annDirEdges, List.flatMap_cons, List.map_append]
      refine List.Perm.append ?_ ih
      simpa [ρ_tri, Prod.swap] using List.reverse_perm [(t.2.1, t.1), (t.2.2, t.2.1), (t.1, t.2.2)]
  have hRev_linkMap : ∀ (K : List AnnTri3) (v : R3),
      (∀ t ∈ K, t.2.1 ≠ t.2.2) →
      annLinkArrows (sgRevSurf K) v = (annLinkArrows K v).map Prod.swap := by
    intro K v hNe
    let f_lk : AnnTri3 → Option (R3 × R3) := fun t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    change (K.map ρ_tri).filterMap f_lk = (K.filterMap f_lk).map Prod.swap
    induction K with
    | nil => rfl
    | cons t ts ih =>
      have ht_ne : t.2.1 ≠ t.2.2 := hNe t List.mem_cons_self
      have hts_ne : ∀ t' ∈ ts, t'.2.1 ≠ t'.2.2 :=
        fun t' ht' => hNe t' (List.mem_cons_of_mem t ht')
      have hHead : f_lk (ρ_tri t) = (f_lk t).map Prod.swap := by
        dsimp only [f_lk, ρ_tri]
        by_cases hv1 : v = t.1
        · have d1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hv1
          rw [d1]; rfl
        · have d1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hv1
          by_cases hv2 : v = t.2.1
          · have hv3 : v ≠ t.2.2 := by rw [hv2]; exact ht_ne
            have d2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) hv2
            have d3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) hv3
            rw [d1, d2, d3]; rfl
          · have d2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) hv2
            by_cases hv3 : v = t.2.2
            · have d3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) hv3
              rw [d1, d2, d3]; rfl
            · have d3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) hv3
              rw [d1, d2, d3]; rfl
      simp only [List.map_cons, List.filterMap_cons, hHead]
      cases f_lk t with
      | none => exact ih hts_ne
      | some e =>
        simp only [Option.map_some, List.map_cons]
        exact congrArg (e.swap :: ·) (ih hts_ne)
  have hRevSurf_invariants : ∀ K : List AnnTri3, IsBdrySeparatedSurf K →
      IsBdrySeparatedSurf (sgRevSurf K) ∧
      annSurfCarrier (sgRevSurf K) = annSurfCarrier K ∧
      annBdryCarrier (sgRevSurf K) = annBdryCarrier K ∧
      (∀ v : R3, v ∈ annSurfVerts (sgRevSurf K) ↔ v ∈ annSurfVerts K) ∧
      (annBdryEdges (sgRevSurf K)).Perm ((annBdryEdges K).map Prod.swap) := by
    intro K ⟨hK_ne, ⟨hK_nodup, hDir_nodup, hNonColl, hConf, hFan⟩, hSep_K⟩
    have hNe_rev : sgRevSurf K ≠ [] := by
      cases K with
      | nil => exact False.elim (hK_ne rfl)
      | cons _ _ => intro h; cases h
    have hNodup_rev : (sgRevSurf K).Nodup := hK_nodup.map hρ_inj
    have hCar_rev : annSurfCarrier (sgRevSurf K) = annSurfCarrier K := by
      ext y
      simp only [annSurfCarrier, sgRevSurf, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        exact ⟨t, ht, by rwa [hρ_triSet t] at hy⟩
      · rintro ⟨t, ht, hy⟩
        exact ⟨ρ_tri t, ⟨t, ht, rfl⟩, by rwa [hρ_triSet t]⟩
    have hVerts_rev : ∀ v : R3, v ∈ annSurfVerts (sgRevSurf K) ↔ v ∈ annSurfVerts K := by
      intro v
      simp only [annSurfVerts, sgRevSurf, ρ_tri, List.mem_dedup, List.mem_flatMap, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
        exact ⟨t, ht, by tauto⟩
      · rintro ⟨t, ht, hv⟩
        exact ⟨(t.1, t.2.2, t.2.1), ⟨t, ht, rfl⟩, by tauto⟩
    have hPerm_dir := hRev_dirPerm K
    have hDir_nodup_rev : (annDirEdges (sgRevSurf K)).Nodup :=
      hPerm_dir.nodup_iff.mpr (hDir_nodup.map Prod.swap_injective)
    have hDir_mem_rev : ∀ e : R3 × R3,
        e ∈ annDirEdges (sgRevSurf K) ↔ (e.2, e.1) ∈ annDirEdges K := by
      intro e
      rw [hPerm_dir.mem_iff, List.mem_map]
      constructor
      · rintro ⟨e₀, he₀, hEq⟩
        have hEq' : (e.2, e.1) = e₀ := by
          calc (e.2, e.1) = e.swap := rfl
            _ = e₀.swap.swap := by rw [← hEq]
            _ = e₀ := Prod.swap_swap e₀
        rwa [hEq']
      · intro he
        exact ⟨(e.2, e.1), he, rfl⟩
    have hPerm_bdry : (annBdryEdges (sgRevSurf K)).Perm ((annBdryEdges K).map Prod.swap) := by
      let p_rev : R3 × R3 → Bool := fun e =>
        @decide ((e.2, e.1) ∉ annDirEdges (sgRevSurf K)) (Classical.propDecidable _)
      let p_K : R3 × R3 → Bool := fun e =>
        @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)
      have h1 : (annBdryEdges (sgRevSurf K)).Perm
          (((annDirEdges K).map Prod.swap).filter p_rev) :=
        hPerm_dir.filter p_rev
      have h2 : ((annDirEdges K).map Prod.swap).filter p_rev =
          ((annDirEdges K).filter (p_rev ∘ Prod.swap)).map Prod.swap :=
        List.filter_map
      have h3 : (p_rev ∘ Prod.swap) = p_K := by
        funext e
        simp only [Function.comp_apply, p_rev, p_K, Prod.fst_swap, Prod.snd_swap, Prod.mk.eta,
          decide_eq_decide]
        exact not_congr (hDir_mem_rev e)
      rw [h2, h3] at h1
      exact h1
    have hBdry_mem_rev : ∀ e : R3 × R3,
        e ∈ annBdryEdges (sgRevSurf K) ↔ (e.2, e.1) ∈ annBdryEdges K := by
      intro e
      rw [hPerm_bdry.mem_iff, List.mem_map]
      constructor
      · rintro ⟨e₀, he₀, hEq⟩
        have hEq' : (e.2, e.1) = e₀ := by
          calc (e.2, e.1) = e.swap := rfl
            _ = e₀.swap.swap := by rw [← hEq]
            _ = e₀ := Prod.swap_swap e₀
        rwa [hEq']
      · intro he
        exact ⟨(e.2, e.1), he, rfl⟩
    have hBdryCar_rev : annBdryCarrier (sgRevSurf K) = annBdryCarrier K := by
      ext y
      simp only [annBdryCarrier]
      constructor
      · rintro ⟨e, he, hy⟩
        exact ⟨(e.2, e.1), (hBdry_mem_rev e).mp he, by rwa [segment_symm ℝ e.2 e.1]⟩
      · rintro ⟨e, he, hy⟩
        exact ⟨(e.2, e.1), (hBdry_mem_rev (e.2, e.1)).mpr he, by rwa [segment_symm ℝ e.2 e.1]⟩
    have hNe23 : ∀ t ∈ K, t.2.1 ≠ t.2.2 := by
      intro t ht hEq
      apply hNonColl t ht
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {t.1, t.2.1} := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hEq.symm
      exact (collinear_pair ℝ t.1 t.2.1).subset hSub
    have hNonColl_rev : ∀ t' ∈ sgRevSurf K, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      rw [hρ_vertSet t]
      exact hNonColl t ht
    have hConf_rev : ∀ t₁' ∈ sgRevSurf K, ∀ t₂' ∈ sgRevSurf K,
        annTriSet t₁' ∩ annTriSet t₂' =
          convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
            ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
      intro t₁' ht₁' t₂' ht₂'
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
      rw [hρ_triSet t₁, hρ_triSet t₂, hρ_vertSet t₁, hρ_vertSet t₂]
      exact hConf t₁ ht₁ t₂ ht₂
    have hFan_rev : ∀ v ∈ annSurfVerts (sgRevSurf K),
        IsValidVertexFan (annLinkArrows (sgRevSurf K) v) v := by
      intro v hv_rev
      have hv : v ∈ annSurfVerts K := (hVerts_rev v).mp hv_rev
      obtain ⟨us, hus_nodup, hv_not_us, hBranch⟩ := hFan v hv
      rw [hRev_linkMap K v hNe23]
      refine ⟨us.reverse, List.nodup_reverse.mpr hus_nodup,
        fun hmem => hv_not_us (List.mem_reverse.mp hmem), ?_⟩
      let n : ℕ := us.length
      have hlen_rev : us.reverse.length = n := List.length_reverse
      rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
      · left
        refine ⟨by rw [hlen_rev]; exact h3, ?_⟩
        have hSwapPerm := hPerm_cyc.map Prod.swap
        refine hSwapPerm.trans ?_
        rw [List.map_map]
        let C_lhs := (List.finRange n).map (fun i : Fin n =>
          (us[(i.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
           us[i.val]'i.isLt))
        let C_rhs := (List.finRange us.reverse.length).map (fun j : Fin us.reverse.length =>
          (us.reverse[j.val]'j.isLt,
           us.reverse[(j.val + 1) % us.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
        change C_lhs.Perm C_rhs
        have hNodup_lhs : C_lhs.Nodup := by
          refine (List.nodup_finRange n).map ?_
          intro i₁ i₂ hEq
          have h2eq : us[i₁.val]'i₁.isLt = us[i₂.val]'i₂.isLt := congrArg Prod.snd hEq
          exact Fin.ext ((hus_nodup.getElem_inj_iff).mp h2eq)
        have hNodup_rhs : C_rhs.Nodup := by
          refine (List.nodup_finRange us.reverse.length).map ?_
          intro j₁ j₂ hEq
          have h1eq : us.reverse[j₁.val]'j₁.isLt = us.reverse[j₂.val]'j₂.isLt :=
            congrArg Prod.fst hEq
          exact Fin.ext (((List.nodup_reverse.mpr hus_nodup).getElem_inj_iff).mp h1eq)
        rw [List.perm_ext_iff_of_nodup hNodup_lhs hNodup_rhs]
        intro a
        simp only [C_lhs, C_rhs, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hi : i.val < n := i.isLt
          by_cases hi1 : i.val + 1 < n
          · let j_val : ℕ := n - 2 - i.val
            have hj_lt : j_val < us.reverse.length := by rw [hlen_rev]; omega
            refine ⟨⟨j_val, hj_lt⟩, ?_⟩
            have hj1_lt : j_val + 1 < us.reverse.length := by rw [hlen_rev]; omega
            have hmod_i : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hi1
            have hmod_j : (j_val + 1) % us.reverse.length = j_val + 1 := Nat.mod_eq_of_lt hj1_lt
            simp only [Prod.mk.injEq]
            constructor
            · rw [List.getElem_reverse hj_lt]
              congr 1; omega
            · have hjp : (j_val + 1) % us.reverse.length < us.reverse.length :=
                Nat.mod_lt _ (by omega)
              rw [List.getElem_reverse hjp]
              congr 1; omega
          · have hi_eq : i.val = n - 1 := by omega
            have hj_lt : n - 1 < us.reverse.length := by rw [hlen_rev]; omega
            refine ⟨⟨n - 1, hj_lt⟩, ?_⟩
            have hmod_i : (i.val + 1) % n = 0 := by
              have h1 : i.val + 1 = n := by omega
              rw [h1, Nat.mod_self]
            have hmod_j : (n - 1 + 1) % us.reverse.length = 0 := by
              have h1 : n - 1 + 1 = us.reverse.length := by omega
              rw [h1, Nat.mod_self]
            simp only [Prod.mk.injEq]
            constructor
            · rw [List.getElem_reverse hj_lt]
              congr 1; omega
            · have hjp : (n - 1 + 1) % us.reverse.length < us.reverse.length :=
                Nat.mod_lt _ (by omega)
              rw [List.getElem_reverse hjp]
              congr 1; omega
        · rintro ⟨j, rfl⟩
          have hj : j.val < n := by have := j.isLt; omega
          by_cases hj1 : j.val + 1 < n
          · let i_val : ℕ := n - 2 - j.val
            have hi_lt : i_val < n := by omega
            refine ⟨⟨i_val, hi_lt⟩, ?_⟩
            have hi1_lt : i_val + 1 < n := by omega
            have hmod_i : (i_val + 1) % n = i_val + 1 := Nat.mod_eq_of_lt hi1_lt
            have hmod_j : (j.val + 1) % us.reverse.length = j.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            simp only [Prod.mk.injEq]
            constructor
            · rw [List.getElem_reverse j.isLt]
              congr 1; omega
            · have hjp : (j.val + 1) % us.reverse.length < us.reverse.length :=
                Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
              rw [List.getElem_reverse hjp]
              congr 1; omega
          · have hj_eq : j.val = n - 1 := by omega
            have hi_lt : n - 1 < n := by omega
            refine ⟨⟨n - 1, hi_lt⟩, ?_⟩
            have hmod_i : (n - 1 + 1) % n = 0 := by
              have h1 : n - 1 + 1 = n := by omega
              rw [h1, Nat.mod_self]
            have hmod_j : (j.val + 1) % us.reverse.length = 0 := by
              have h1 : j.val + 1 = us.reverse.length := by omega
              rw [h1, Nat.mod_self]
            simp only [Prod.mk.injEq]
            constructor
            · rw [List.getElem_reverse j.isLt]
              congr 1; omega
            · have hjp : (j.val + 1) % us.reverse.length < us.reverse.length :=
                Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
              rw [List.getElem_reverse hjp]
              congr 1; omega
      · right
        refine ⟨by rw [hlen_rev]; exact h2, ?_⟩
        have hSwapPerm := hPerm_lin.map Prod.swap
        refine hSwapPerm.trans ?_
        rw [List.map_map]
        let L_lhs := (List.finRange (n - 1)).map (fun i : Fin (n - 1) =>
          (us[i.val + 1]'(by omega), us[i.val]'(by omega)))
        let L_rhs := (List.finRange (us.reverse.length - 1)).map
          (fun j : Fin (us.reverse.length - 1) =>
            (us.reverse[j.val]'(by omega), us.reverse[j.val + 1]'(by omega)))
        change L_lhs.Perm L_rhs
        have hNodup_lhs : L_lhs.Nodup := by
          refine (List.nodup_finRange (n - 1)).map ?_
          intro i₁ i₂ hEq
          have h2eq : us[i₁.val]'(by omega) = us[i₂.val]'(by omega) := congrArg Prod.snd hEq
          exact Fin.ext ((hus_nodup.getElem_inj_iff).mp h2eq)
        have hNodup_rhs : L_rhs.Nodup := by
          refine (List.nodup_finRange (us.reverse.length - 1)).map ?_
          intro j₁ j₂ hEq
          have h1eq : us.reverse[j₁.val]'(by omega) = us.reverse[j₂.val]'(by omega) :=
            congrArg Prod.fst hEq
          exact Fin.ext (((List.nodup_reverse.mpr hus_nodup).getElem_inj_iff).mp h1eq)
        rw [List.perm_ext_iff_of_nodup hNodup_lhs hNodup_rhs]
        intro a
        simp only [L_lhs, L_rhs, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          let j_val : ℕ := n - 2 - i.val
          have hj_lt : j_val < us.reverse.length - 1 := by rw [hlen_rev]; omega
          refine ⟨⟨j_val, hj_lt⟩, ?_⟩
          have hj0 : j_val < us.reverse.length := by rw [hlen_rev]; omega
          have hj1 : j_val + 1 < us.reverse.length := by rw [hlen_rev]; omega
          simp only [Prod.mk.injEq]
          exact ⟨by rw [List.getElem_reverse hj0]; congr 1; omega,
                 by rw [List.getElem_reverse hj1]; congr 1; omega⟩
        · rintro ⟨j, rfl⟩
          let i_val : ℕ := n - 2 - j.val
          have hi_lt : i_val < n - 1 := by
            have := j.isLt; omega
          refine ⟨⟨i_val, hi_lt⟩, ?_⟩
          have hj0 : j.val < us.reverse.length := by have := j.isLt; omega
          have hj1 : j.val + 1 < us.reverse.length := by have := j.isLt; omega
          simp only [Prod.mk.injEq]
          exact ⟨by rw [List.getElem_reverse hj0]; congr 1; omega,
                 by rw [List.getElem_reverse hj1]; congr 1; omega⟩
    have hOri_rev : IsOrientedTriSurf2 (sgRevSurf K) :=
      ⟨hNodup_rev, hDir_nodup_rev, hNonColl_rev, hConf_rev, hFan_rev⟩
    have hSep_rev : IsBdrySeparatedSurf (sgRevSurf K) := by
      refine ⟨hNe_rev, hOri_rev, ?_⟩
      intro τ' hτ'
      rcases List.mem_map.mp hτ' with ⟨τ, hτ, rfl⟩
      obtain ⟨hτ1, hτ_inter, hτ_iff⟩ := hSep_K τ hτ
      dsimp only [ρ_tri]
      rw [hBdryCar_rev, hρ_triSet (τ.1, τ.2.1, τ.2.2), Set.pair_comm τ.2.2 τ.2.1,
          hBdry_mem_rev (τ.2.2, τ.2.1)]
      exact ⟨hτ1, hτ_inter, hτ_iff.trans and_comm⟩
    exact ⟨hSep_rev, hCar_rev, hBdryCar_rev, hVerts_rev, hPerm_bdry⟩

  
  let L_lo' := sgFanSeamByPts S_seam V_seam L_lo
  obtain ⟨hSep_lo', hCar_lo', hBdry_lo', hVerts_lo'_raw, hBEdges_lo', hSEdges_lo'⟩ :=
    seam_glue_insert_pts_bdry_sep_refinement S_seam B_lo V_seam L_lo
      hClosed_S hClosed_Blo hDisj_lo hSep_lo hBdry_lo hSub_V
  have hBdry_lo'_eq : annBdryCarrier L_lo' = S_seam ∪ B_lo := hBdry_lo'.trans hBdry_lo
  have hVerts_lo' : ∀ v : R3, (v ∈ annSurfVerts L_lo' ∧ v ∈ S_seam) ↔ v ∈ V_seam := by
    intro v
    rw [hVerts_lo'_raw v]
    exact ⟨fun h => h.elim id (fun ⟨hv, hS⟩ => hLo_in_V v hv hS), Or.inl⟩
  have hAff_lo' : ∀ e' ∈ annBdryEdges L_lo', e'.1 ∈ S_seam →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e' he' he'1
    obtain ⟨e, he, he1_S, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg⟩ := hSEdges_lo' e' he' he'1
    exact hAffSubseg (hAff_lo e he he1_S) hα₁ hα₂ he'1_eq he'2_eq hSeg

  let L_hi' := sgFanSeamByPts S_seam V_seam L_hi
  obtain ⟨hSep_hi', hCar_hi', hBdry_hi', hVerts_hi'_raw, hBEdges_hi', hSEdges_hi'⟩ :=
    seam_glue_insert_pts_bdry_sep_refinement S_seam B_hi V_seam L_hi
      hClosed_S hClosed_Bhi hDisj_hi hSep_hi hBdry_hi hSub_V
  have hBdry_hi'_eq : annBdryCarrier L_hi' = S_seam ∪ B_hi := hBdry_hi'.trans hBdry_hi
  have hVerts_hi' : ∀ v : R3, (v ∈ annSurfVerts L_hi' ∧ v ∈ S_seam) ↔ v ∈ V_seam := by
    intro v
    rw [hVerts_hi'_raw v]
    exact ⟨fun h => h.elim id (fun ⟨hv, hS⟩ => hHi_in_V v hv hS), Or.inl⟩
  have hAff_hi' : ∀ e' ∈ annBdryEdges L_hi', e'.1 ∈ S_seam →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e' he' he'1
    obtain ⟨e, he, he1_S, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg⟩ := hSEdges_hi' e' he' he'1
    exact hAffSubseg (hAff_hi e he he1_S) hα₁ hα₂ he'1_eq he'2_eq hSeg

  let C := sgOrderSeamVerts h_tilde_inv p c_rad V_seam
  let pred_S : R3 × R3 → Bool := fun e => @decide (e.1 ∈ S_seam) (Classical.propDecidable _)
  obtain ⟨hLen_C, hNodup_C, hMem_C, hDich_lo'⟩ :=
    seam_glue_square_perim_cycle_and_dichotomy h_tilde h_tilde_inv p s_seam c_rad
      B_lo V_seam L_lo' hCont_ht hLeft_ht hc_rad_pos hClosed_Blo hDisj_lo
      hNodup_V hSub_V hCorners_V hSep_lo' hBdry_lo'_eq hVerts_lo' hAff_lo'
  obtain ⟨_, _, _, hDich_hi'⟩ :=
    seam_glue_square_perim_cycle_and_dichotomy h_tilde h_tilde_inv p s_seam c_rad
      B_hi V_seam L_hi' hCont_ht hLeft_ht hc_rad_pos hClosed_Bhi hDisj_hi
      hNodup_V hSub_V hCorners_V hSep_hi' hBdry_hi'_eq hVerts_hi' hAff_hi'

  have hRev_seamFilter : ∀ (L' : List AnnTri3) (B_rem : Set R3),
      IsBdrySeparatedSurf L' → IsClosed B_rem → Disjoint S_seam B_rem →
      annBdryCarrier L' = S_seam ∪ B_rem →
      ((annBdryEdges (sgRevSurf L')).filter pred_S).Perm
        (((annBdryEdges L').filter pred_S).map Prod.swap) := by
    intro L' B_rem hSep_L' hCl_B hDisj_B hBdry_L'
    obtain ⟨_, _, _, _, hPerm_b⟩ := hRevSurf_invariants L' hSep_L'
    have h1 := hPerm_b.filter pred_S
    rw [List.filter_map] at h1
    have hCongr : (annBdryEdges L').filter (pred_S ∘ Prod.swap) =
        (annBdryEdges L').filter pred_S := by
      refine List.filter_congr fun e he => ?_
      have he_seg : segment ℝ e.1 e.2 ⊆ S_seam ∪ B_rem := by
        rw [← hBdry_L']
        exact fun z hz => ⟨e, he, hz⟩
      simp only [Function.comp_apply, pred_S, Prod.fst_swap, decide_eq_decide]
      constructor
      · intro he2
        exact hSegLeftOfDisjClosed hClosed_S hCl_B hDisj_B he_seg
          (right_mem_segment ℝ e.1 e.2) he2 (left_mem_segment ℝ e.1 e.2)
      · intro he1
        exact hSegLeftOfDisjClosed hClosed_S hCl_B hDisj_B he_seg
          (left_mem_segment ℝ e.1 e.2) he1 (right_mem_segment ℝ e.1 e.2)
    rwa [hCongr] at h1

  have hSwapMapInvol : ∀ l : List (R3 × R3), (l.map Prod.swap).map Prod.swap = l := by
    intro l
    rw [List.map_map]
    have hId : (Prod.swap ∘ Prod.swap : R3 × R3 → R3 × R3) = id := by
      funext x; exact Prod.swap_swap x
    rw [hId, List.map_id]

  have hAlign_K1 : ∃ K₁ : List AnnTri3,
      IsBdrySeparatedSurf K₁ ∧
      annSurfCarrier K₁ = annSurfCarrier L_lo ∧
      annBdryCarrier K₁ = S_seam ∪ B_lo ∧
      (∀ v ∈ annSurfVerts K₁, v ∈ S_seam → v ∈ C) ∧
      ((annBdryEdges K₁).filter pred_S).Perm (sgCycleDirEdges C) ∧
      (∀ e' ∈ annBdryEdges K₁, e'.1 ∈ B_lo →
        e' ∈ annBdryEdges L_lo ∨ (e'.2, e'.1) ∈ annBdryEdges L_lo) := by
    rcases hDich_lo' with hFwd | hBwd
    · refine ⟨L_lo', hSep_lo', hCar_lo', hBdry_lo'_eq, ?_, hFwd, ?_⟩
      · intro v hv hS
        exact (hMem_C v).mpr ((hVerts_lo' v).mp ⟨hv, hS⟩)
      · intro e' he' he'B
        exact Or.inl (((hBEdges_lo' e').mp ⟨he', he'B⟩).1)
    · obtain ⟨hSep_r, hCar_r, hBdry_r, hVerts_r, hPerm_r⟩ := hRevSurf_invariants L_lo' hSep_lo'
      refine ⟨sgRevSurf L_lo', hSep_r, hCar_r.trans hCar_lo', hBdry_r.trans hBdry_lo'_eq,
        ?_, ?_, ?_⟩
      · intro v hv hS
        exact (hMem_C v).mpr ((hVerts_lo' v).mp ⟨(hVerts_r v).mp hv, hS⟩)
      · have hPerm1 := hRev_seamFilter L_lo' B_lo hSep_lo' hClosed_Blo hDisj_lo hBdry_lo'_eq
        have hPerm2 := hBwd.map Prod.swap
        rw [hSwapMapInvol] at hPerm2
        exact hPerm1.trans hPerm2
      · intro e' he' he'B
        have he'_in_swap : e' ∈ (annBdryEdges L_lo').map Prod.swap := hPerm_r.mem_iff.mp he'
        rcases List.mem_map.mp he'_in_swap with ⟨e₀, he₀, hEq⟩
        have he₀_eq : e₀ = (e'.2, e'.1) := by
          calc e₀ = e₀.swap.swap := (Prod.swap_swap e₀).symm
            _ = e'.swap := by rw [hEq]
            _ = (e'.2, e'.1) := rfl
        rw [he₀_eq] at he₀
        have he_seg : segment ℝ e'.2 e'.1 ⊆ B_lo ∪ S_seam := by
          rw [Set.union_comm, ← hBdry_lo'_eq]
          exact fun z hz => ⟨(e'.2, e'.1), he₀, hz⟩
        have he'2_B : e'.2 ∈ B_lo :=
          hSegLeftOfDisjClosed hClosed_Blo hClosed_S hDisj_lo.symm he_seg
            (right_mem_segment ℝ e'.2 e'.1) he'B (left_mem_segment ℝ e'.2 e'.1)
        exact Or.inr (((hBEdges_lo' (e'.2, e'.1)).mp ⟨he₀, he'2_B⟩).1)

  have hAlign_K2 : ∃ K₂ : List AnnTri3,
      IsBdrySeparatedSurf K₂ ∧
      annSurfCarrier K₂ = annSurfCarrier L_hi ∧
      annBdryCarrier K₂ = S_seam ∪ B_hi ∧
      (∀ v ∈ annSurfVerts K₂, v ∈ S_seam → v ∈ C) ∧
      ((annBdryEdges K₂).filter pred_S).Perm ((sgCycleDirEdges C).map Prod.swap) ∧
      (∀ e' ∈ annBdryEdges K₂, e'.1 ∈ B_hi →
        e' ∈ annBdryEdges L_hi ∨ (e'.2, e'.1) ∈ annBdryEdges L_hi) := by
    rcases hDich_hi' with hFwd | hBwd
    · obtain ⟨hSep_r, hCar_r, hBdry_r, hVerts_r, hPerm_r⟩ := hRevSurf_invariants L_hi' hSep_hi'
      refine ⟨sgRevSurf L_hi', hSep_r, hCar_r.trans hCar_hi', hBdry_r.trans hBdry_hi'_eq,
        ?_, ?_, ?_⟩
      · intro v hv hS
        exact (hMem_C v).mpr ((hVerts_hi' v).mp ⟨(hVerts_r v).mp hv, hS⟩)
      · have hPerm1 := hRev_seamFilter L_hi' B_hi hSep_hi' hClosed_Bhi hDisj_hi hBdry_hi'_eq
        exact hPerm1.trans (hFwd.map Prod.swap)
      · intro e' he' he'B
        have he'_in_swap : e' ∈ (annBdryEdges L_hi').map Prod.swap := hPerm_r.mem_iff.mp he'
        rcases List.mem_map.mp he'_in_swap with ⟨e₀, he₀, hEq⟩
        have he₀_eq : e₀ = (e'.2, e'.1) := by
          calc e₀ = e₀.swap.swap := (Prod.swap_swap e₀).symm
            _ = e'.swap := by rw [hEq]
            _ = (e'.2, e'.1) := rfl
        rw [he₀_eq] at he₀
        have he_seg : segment ℝ e'.2 e'.1 ⊆ B_hi ∪ S_seam := by
          rw [Set.union_comm, ← hBdry_hi'_eq]
          exact fun z hz => ⟨(e'.2, e'.1), he₀, hz⟩
        have he'2_B : e'.2 ∈ B_hi :=
          hSegLeftOfDisjClosed hClosed_Bhi hClosed_S hDisj_hi.symm he_seg
            (right_mem_segment ℝ e'.2 e'.1) he'B (left_mem_segment ℝ e'.2 e'.1)
        exact Or.inr (((hBEdges_hi' (e'.2, e'.1)).mp ⟨he₀, he'2_B⟩).1)
    · refine ⟨L_hi', hSep_hi', hCar_hi', hBdry_hi'_eq, ?_, hBwd, ?_⟩
      · intro v hv hS
        exact (hMem_C v).mpr ((hVerts_hi' v).mp ⟨hv, hS⟩)
      · intro e' he' he'B
        exact Or.inl (((hBEdges_hi' e').mp ⟨he', he'B⟩).1)

  obtain ⟨K₁, hSep_K1, hCar_K1, hBdry_K1, hVerts_K1, hCyc_K1, hProv_K1⟩ := hAlign_K1
  obtain ⟨K₂, hSep_K2, hCar_K2, hBdry_K2, hVerts_K2, hCyc_K2, hProv_K2⟩ := hAlign_K2

  have hConn_K1 : IsPreconnected (annSurfCarrier K₁) := by rwa [hCar_K1]
  have hConn_K2 : IsPreconnected (annSurfCarrier K₂) := by rwa [hCar_K2]
  have hSub_C : ∀ q ∈ C, q ∈ S_seam := fun q hq => hSub_V q ((hMem_C q).mp hq)

  let φ : R3 → ℝ := fun z => h_tilde_inv z 0 - s_seam
  have hPhi_1 : ∀ z ∈ annSurfCarrier K₁, φ z ≤ 0 ∧ (φ z = 0 ↔ z ∈ S_seam) := by
    intro z hz
    rw [hCar_K1] at hz
    refine ⟨?_, ?_⟩
    · rcases hSub_lo hz with ⟨x, hx_le, rfl⟩
      change x 0 ≤ s_seam at hx_le
      dsimp [φ]
      rw [hLeft_ht]
      linarith
    · dsimp [φ]
      rw [sub_eq_zero]
      exact hSeam_lo z hz
  have hPhi_2 : ∀ z ∈ annSurfCarrier K₂, 0 ≤ φ z ∧ (φ z = 0 ↔ z ∈ S_seam) := by
    intro z hz
    rw [hCar_K2] at hz
    refine ⟨?_, ?_⟩
    · rcases hSub_hi hz with ⟨x, hx_ge, rfl⟩
      change s_seam ≤ x 0 at hx_ge
      dsimp [φ]
      rw [hLeft_ht]
      linarith
    · dsimp [φ]
      rw [sub_eq_zero]
      exact hSeam_hi z hz

  obtain ⟨hSep_glue, hConn_glue, hCar_glue, hBdry_glue, hEdges_glue⟩ :=
    seam_glue_matched_cycle_amalgamation φ S_seam B_lo B_hi C K₁ K₂
      hClosed_S hClosed_Blo hClosed_Bhi hDisj_lo hDisj_hi
      hLen_C hNodup_C hSub_C
      hSep_K1 hConn_K1 hBdry_K1 hVerts_K1
      hSep_K2 hConn_K2 hBdry_K2 hVerts_K2
      hPhi_1 hPhi_2 hCyc_K1 hCyc_K2

  refine ⟨K₁ ++ K₂, hSep_glue, hConn_glue, ?_, hBdry_glue, ?_⟩
  · rw [hCar_glue, hCar_K1, hCar_K2]
  · intro e' he'
    rcases hEdges_glue e' he' with ⟨he'1, he'B1⟩ | ⟨he'2, he'B2⟩
    · exact Or.inl ⟨hProv_K1 e' he'1 he'B1, he'B1⟩
    · exact Or.inr ⟨hProv_K2 e' he'2 he'B2, he'B2⟩


theorem slanted_collar_sleeves_and_seam_gluing (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (p : ℝ × ℝ) (r₀ δ_r c_rad : ℝ)
    (K_int_0 : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hc_rad : c_rad ∈ Set.Ioo (r₀ - (1 / 8 : ℝ) * δ_r) (r₀ + (1 / 8 : ℝ) * δ_r))
    (hK_ne : K_int_0 ≠ [])
    (hK_ori : IsOrientedTriSurf2 K_int_0)
    (hK_conn : IsPreconnected (annSurfCarrier K_int_0))
    (hK_sub :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
      annSurfCarrier K_int_0 ⊆ h_tilde '' {x : R3 | |x 0| ≤ c_slice ∧
        r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r})
    (hK_seam_iff :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
      ∀ z ∈ annSurfCarrier K_int_0, |h_tilde_inv z 0| = c_slice ↔ z ∈ annBdryCarrier K_int_0)
    (hK_bdry :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
      annBdryCarrier K_int_0 =
        (h_tilde '' {x : R3 | x 0 = c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}) ∪
        (h_tilde '' {x : R3 | x 0 = -c_slice ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad}))
    (hK_bdry_aff : ∀ e ∈ annBdryEdges K_int_0,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        h_tilde_inv ((1 - α) • e.1 + α • e.2) =
          (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2) ∧
      ((∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 1 - p.1 = c_rad) ∨
       (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 1 - p.1 = -c_rad) ∨
       (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 2 - p.2 = c_rad) ∨
       (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 2 - p.2 = -c_rad))) :
    ∃ K₀ : List AnnTri3,
      IsCollarSquareTubeSurf h_tilde h_tilde_inv (1 - (3 / 4 : ℝ) * η)
        (1 - (3 / 4 : ℝ) * η - (7 / 4 : ℝ) * (η / 16)) p r₀ δ_r K₀ :=
by
  classical
  have _ := hCont_inv
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
  let δ_col : ℝ := (1 / 4 : ℝ) * δ_x
  let c_col2 : ℝ := c_a - δ_col
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hδcol_pos : 0 < δ_col := by dsimp [δ_col, δ_x]; linarith
  have hδcol_le : δ_col ≤ (c₁ - c_a) / 7 := by dsimp [δ_col, c_a, δ_x]; linarith
  have hc_slice_gt_col : 1 - η < c_slice := by dsimp [c_slice, c₁, δ_x]; linarith
  have hc_slice_pos : 0 < c_slice := by linarith
  have hc_slice_lt_col2 : c_slice < c_col2 := by
    dsimp [c_slice, c_col2, c_a, δ_col, δ_x]; linarith
  have hc_col2_pos : 0 < c_col2 := by linarith
  have hc_col2_lt_c1 : c_col2 < c₁ := by dsimp [c_col2, c_a, δ_col, δ_x]; linarith
  have hc1_pos : 0 < c₁ := by linarith
  have hc1_lt_one : c₁ < 1 := by dsimp [c₁]; linarith
  have hr0_pos : 0 < r₀ := by linarith
  have hc_rad_lo : r₀ - (1 / 8 : ℝ) * δ_r < c_rad := hc_rad.1
  have hc_rad_hi : c_rad < r₀ + (1 / 8 : ℝ) * δ_r := hc_rad.2
  have hc_rad_pos : 0 < c_rad := by linarith
  have hc_rad_in_tube : r₀ - δ_r < c_rad ∧ c_rad < r₀ + δ_r := ⟨by linarith, by linarith⟩
  have hr0_in_tube : r₀ - δ_r < r₀ ∧ r₀ < r₀ + δ_r := ⟨by linarith, by linarith⟩

  have hRadConv : ∀ {t u v : ℝ}, 0 ≤ t → t ≤ 1 →
      r₀ - δ_r < u → u < r₀ + δ_r →
      r₀ - δ_r < v → v < r₀ + δ_r →
      r₀ - δ_r < (1 - t) * u + t * v ∧ (1 - t) * u + t * v < r₀ + δ_r := by
    intro t u v ht0 ht1 hu1 hu2 hv1 hv2
    have hId1 : (1 - t) * u + t * v - (r₀ - δ_r) =
        (1 - t) * (u - (r₀ - δ_r)) + t * (v - (r₀ - δ_r)) := by ring
    have hId2 : (r₀ + δ_r) - ((1 - t) * u + t * v) =
        (1 - t) * (r₀ + δ_r - u) + t * (r₀ + δ_r - v) := by ring
    rcases le_total t (1 / 2) with hth | hth
    · have hp1 : 0 < (1 - t) * (u - (r₀ - δ_r)) := mul_pos (by linarith) (by linarith)
      have hn1 : 0 ≤ t * (v - (r₀ - δ_r)) := mul_nonneg ht0 (by linarith)
      have hp2 : 0 < (1 - t) * (r₀ + δ_r - u) := mul_pos (by linarith) (by linarith)
      have hn2 : 0 ≤ t * (r₀ + δ_r - v) := mul_nonneg ht0 (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have hn1 : 0 ≤ (1 - t) * (u - (r₀ - δ_r)) := mul_nonneg (by linarith) (by linarith)
      have hp1 : 0 < t * (v - (r₀ - δ_r)) := mul_pos (by linarith) (by linarith)
      have hn2 : 0 ≤ (1 - t) * (r₀ + δ_r - u) := mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 < t * (r₀ + δ_r - v) := mul_pos (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩

  
  let B_col : ℝ := |p.1| + |p.2| + r₀ + δ_r
  have hBcol_nn : 0 ≤ B_col := by
    dsimp [B_col]; linarith [abs_nonneg p.1, abs_nonneg p.2]
  let N_col : ℕ := (Int.ceil B_col).toNat + 1
  have hNcol_ge1 : 1 ≤ N_col := by omega
  have hBcol_le_Ncol : B_col ≤ (N_col : ℝ) := by
    have hceil_nn : 0 ≤ Int.ceil B_col := Int.ceil_nonneg hBcol_nn
    have h1 : B_col ≤ (Int.ceil B_col : ℝ) := Int.le_ceil B_col
    have h2 : ((Int.ceil B_col).toNat : ℤ) = Int.ceil B_col := Int.toNat_of_nonneg hceil_nn
    have h3 : (N_col : ℝ) = (Int.ceil B_col : ℝ) + 1 := by
      dsimp [N_col]; exact_mod_cast congrArg (· + 1) h2
    linarith
  let D_ht : Set R3 :=
    {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
  have hPA_D : IsPiecewiseAffineMapOn D_ht h_tilde := hPA_ht N_col hNcol_ge1

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  let sqLoopDom : ℝ → ℝ → Set R3 :=
    fun s r => {x : R3 | x 0 = s ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r}
  have hClosedLoop : ∀ s r : ℝ, 0 ≤ r → IsClosed (h_tilde '' sqLoopDom s r) := by
    intro s r _hr
    have hCont_mp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
      ((hCont_coord 1).sub continuous_const).abs.max (((hCont_coord 2).sub continuous_const).abs)
    have hCl_dom : IsClosed (sqLoopDom s r) :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter (isClosed_eq hCont_mp continuous_const)
    let B_sr : ℝ := |s| + |p.1| + |p.2| + |r|
    have hComp_dom : IsCompact (sqLoopDom s r) := by
      refine IsCompact.of_isClosed_subset (hCompactCube B_sr) hCl_dom ?_
      intro x ⟨hx0, hxm⟩ i
      have hr_le : r ≤ |r| := le_abs_self r
      have h1 : |x 1 - p.1| ≤ |r| := le_trans (by rw [← hxm]; exact le_max_left _ _) hr_le
      have h2 : |x 2 - p.2| ≤ |r| := le_trans (by rw [← hxm]; exact le_max_right _ _) hr_le
      have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      fin_cases i
      · change |x 0| ≤ B_sr
        rw [hx0]; dsimp [B_sr]; linarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg r]
      · change |x 1| ≤ B_sr
        dsimp [B_sr]; linarith [abs_nonneg s, abs_nonneg p.2]
      · change |x 2| ≤ B_sr
        dsimp [B_sr]; linarith [abs_nonneg s, abs_nonneg p.1]
    exact (hComp_dom.image hCont_ht).isClosed

  have hDisjLoop : ∀ {s₁ s₂ : ℝ} (r₁ r₂ : ℝ), s₁ ≠ s₂ →
      Disjoint (h_tilde '' sqLoopDom s₁ r₁) (h_tilde '' sqLoopDom s₂ r₂) := by
    intro s₁ s₂ r₁ r₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨x₁, ⟨hx₁0, _⟩, rfl⟩ ⟨x₂, ⟨hx₂0, _⟩, hEq⟩
    have hx_eq : x₁ = x₂ := by
      calc x₁ = h_tilde_inv (h_tilde x₁) := (hLeft_ht x₁).symm
        _ = h_tilde_inv (h_tilde x₂) := by rw [hEq]
        _ = x₂ := hLeft_ht x₂
    apply hne
    rw [← hx₁0, ← hx₂0, hx_eq]

  let S_seam_pos : Set R3 := h_tilde '' sqLoopDom c_slice c_rad
  let S_seam_neg : Set R3 := h_tilde '' sqLoopDom (-c_slice) c_rad
  let C_end_pos : Set R3 := h_tilde '' sqLoopDom c₁ r₀
  let C_end_neg : Set R3 := h_tilde '' sqLoopDom (-c₁) r₀
  have hCl_seam_pos : IsClosed S_seam_pos := hClosedLoop c_slice c_rad (le_of_lt hc_rad_pos)
  have hCl_seam_neg : IsClosed S_seam_neg := hClosedLoop (-c_slice) c_rad (le_of_lt hc_rad_pos)
  have hCl_end_pos : IsClosed C_end_pos := hClosedLoop c₁ r₀ (le_of_lt hr0_pos)
  have hCl_end_neg : IsClosed C_end_neg := hClosedLoop (-c₁) r₀ (le_of_lt hr0_pos)
  have hDisj_sp_sn : Disjoint S_seam_pos S_seam_neg :=
    hDisjLoop c_rad c_rad (by linarith)
  have hDisj_sp_ep : Disjoint S_seam_pos C_end_pos :=
    hDisjLoop c_rad r₀ (by linarith)
  have hDisj_sn_en : Disjoint S_seam_neg C_end_neg :=
    hDisjLoop c_rad r₀ (by linarith)
  have hDisj_sn_ep : Disjoint S_seam_neg C_end_pos :=
    hDisjLoop c_rad r₀ (by linarith)

  
  have hSegLeftOfDisjClosed : ∀ {A B : Set R3} {u w z₀ : R3},
      IsClosed A → IsClosed B → Disjoint A B →
      segment ℝ u w ⊆ A ∪ B →
      z₀ ∈ segment ℝ u w → z₀ ∈ A →
      segment ℝ u w ⊆ A := by
    intro A B u w z₀ hClA hClB hDisj hSub hz₀_seg hz₀_A y hy_seg
    by_contra hy_notA
    have hPre : IsPreconnected (segment ℝ u w) := (convex_segment u w).isPreconnected
    have hSubUV : segment ℝ u w ⊆ Bᶜ ∪ Aᶜ := by
      intro q _
      by_cases hqA : q ∈ A
      · exact Or.inl (Set.disjoint_left.mp hDisj hqA)
      · exact Or.inr hqA
    have hInterU : (segment ℝ u w ∩ Bᶜ).Nonempty :=
      ⟨z₀, hz₀_seg, Set.disjoint_left.mp hDisj hz₀_A⟩
    have hInterV : (segment ℝ u w ∩ Aᶜ).Nonempty := ⟨y, hy_seg, hy_notA⟩
    obtain ⟨q, hq_seg, hq_notB, hq_notA⟩ :=
      hPre Bᶜ Aᶜ hClB.isOpen_compl hClA.isOpen_compl hSubUV hInterU hInterV
    rcases hSub hq_seg with hqA | hqB
    · exact hq_notA hqA
    · exact hq_notB hqB

  
  have hAffSubseg : ∀ {r : ℝ} {e e' : R3 × R3} {α₁ α₂ : ℝ},
      HasSquareEdgeAffSide h_tilde_inv p r e →
      α₁ ∈ Set.Icc (0 : ℝ) 1 → α₂ ∈ Set.Icc (0 : ℝ) 1 →
      e'.1 = (1 - α₁) • e.1 + α₁ • e.2 →
      e'.2 = (1 - α₂) • e.1 + α₂ • e.2 →
      segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 →
      HasSquareEdgeAffSide h_tilde_inv p r e' := by
    intro r e e' α₁ α₂ ⟨hAff, hSide⟩ hα₁ hα₂ he1 he2 hSeg
    refine ⟨?_, ?_⟩
    · intro β hβ
      let γ : ℝ := (1 - β) * α₁ + β * α₂
      have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · exact add_nonneg (mul_nonneg (by linarith [hβ.2]) hα₁.1) (mul_nonneg hβ.1 hα₂.1)
        · calc (1 - β) * α₁ + β * α₂
              ≤ (1 - β) * 1 + β * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hα₁.2 (by linarith [hβ.2]))
                  (mul_le_mul_of_nonneg_left hα₂.2 hβ.1)
            _ = 1 := by ring
      have hComb1 : (1 - β) • e'.1 + β • e'.2 = (1 - γ) • e.1 + γ • e.2 := by
        rw [he1, he2]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ]
        ring
      rw [hComb1, hAff γ hγ, he1, hAff α₁ hα₁, he2, hAff α₂ hα₂]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ]
      ring
    · rcases hSide with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE z (hSeg hz))
      · exact Or.inr (Or.inl (fun z hz => hW z (hSeg hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN z (hSeg hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS z (hSeg hz))))

  have hAffSwap : ∀ {r : ℝ} {e : R3 × R3},
      HasSquareEdgeAffSide h_tilde_inv p r (e.2, e.1) →
      HasSquareEdgeAffSide h_tilde_inv p r e := by
    intro r e ⟨hAff, hSide⟩
    refine ⟨?_, ?_⟩
    · intro α hα
      have hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hEq : (1 - α) • e.1 + α • e.2 = (1 - (1 - α)) • e.2 + (1 - α) • e.1 := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hEq, hAff (1 - α) hβ]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · have hSymm : segment ℝ e.1 e.2 = segment ℝ e.2 e.1 := segment_symm ℝ e.1 e.2
      rcases hSide with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE z (hSymm ▸ hz))
      · exact Or.inr (Or.inl (fun z hz => hW z (hSymm ▸ hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN z (hSymm ▸ hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS z (hSymm ▸ hz))))

  
  let T_dom_pos := buildSquareSleeve p c_slice c_rad c_col2 r₀ c₁ r₀
  obtain ⟨hNe_Tpos, hOri_Tpos, hConn_Tpos, hCar_Tpos, hBdry_Tpos, hEdges_Tpos⟩ :=
    domain_two_band_square_sleeve_surf p c_slice c_rad c_col2 r₀ c₁ r₀
      hc_slice_lt_col2 hc_col2_lt_c1 hc_rad_pos hr0_pos hr0_pos

  have hTpos_bounds : ∀ x ∈ annSurfCarrier T_dom_pos,
      c_slice ≤ x 0 ∧ x 0 ≤ c₁ ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r := by
    intro x hx
    rw [hCar_Tpos] at hx
    rcases hx with ⟨hx_lo, hx_hi, hxm⟩ | ⟨hx_lo, hx_hi, hxm⟩
    · have ht0 : 0 ≤ (x 0 - c_slice) / (c_col2 - c_slice) :=
        div_nonneg (by linarith) (by linarith)
      have ht1 : (x 0 - c_slice) / (c_col2 - c_slice) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hconv := hRadConv ht0 ht1 hc_rad_in_tube.1 hc_rad_in_tube.2 hr0_in_tube.1 hr0_in_tube.2
      rw [← hxm] at hconv
      exact ⟨hx_lo, by linarith, hconv.1, hconv.2⟩
    · have hxm_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ := by
        rw [hxm]; ring
      rw [hxm_eq]
      exact ⟨by linarith, hx_hi, hr0_in_tube.1, hr0_in_tube.2⟩

  have hTpos_in_D : annSurfCarrier T_dom_pos ⊆ D_ht := by
    intro x hx
    obtain ⟨hx_lo, hx_hi, _, hxm_hi⟩ := hTpos_bounds x hx
    have hx0_nn : 0 ≤ x 0 := by linarith
    have h1 : |x 1 - p.1| ≤ r₀ + δ_r := le_trans (le_max_left _ _) (le_of_lt hxm_hi)
    have h2 : |x 2 - p.2| ≤ r₀ + δ_r := le_trans (le_max_right _ _) (le_of_lt hxm_hi)
    have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
      calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
        _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
    have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
      calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
        _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
    refine ⟨by rw [abs_of_nonneg hx0_nn]; linarith,
      by rw [abs_of_nonneg hx0_nn]; linarith,
      by dsimp [B_col] at hBcol_le_Ncol; linarith [abs_nonneg p.2],
      by dsimp [B_col] at hBcol_le_Ncol; linarith [abs_nonneg p.1]⟩

  obtain ⟨S_col_pos, hNe_Spos, hOri_Spos, hConn_Spos, hCar_Spos, hBdry_Spos, hEdges_Spos⟩ :=
    pa_cut_and_injective_pushforward_sleeve hCutPlanes D_ht h_tilde h_tilde_inv T_dom_pos
      hCont_ht hLeft_ht hPA_D hNe_Tpos hOri_Tpos hConn_Tpos hTpos_in_D

  have hBdry_Spos_eq : annBdryCarrier S_col_pos = S_seam_pos ∪ C_end_pos := by
    rw [hBdry_Spos, hBdry_Tpos, Set.image_union]

  have hAff_Spos : ∀ e ∈ annBdryEdges S_col_pos, e.1 ∈ S_seam_pos →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e := by
    intro e he he1_seam
    obtain ⟨e₀, he₀, hAff_e, hSub_e⟩ := hEdges_Spos e he
    have he1_in : h_tilde_inv e.1 ∈ segment ℝ e₀.1 e₀.2 :=
      hSub_e e.1 (left_mem_segment ℝ e.1 e.2)
    rcases he1_seam with ⟨x₁, ⟨hx₁0, _⟩, hx₁_eq⟩
    have hinv_e1 : h_tilde_inv e.1 0 = c_slice := by
      rw [← hx₁_eq, hLeft_ht, hx₁0]
    rcases hEdges_Tpos e₀ he₀ with ⟨_, hSide_a⟩ | ⟨h0_c, _⟩
    · refine ⟨hAff_e, ?_⟩
      rcases hSide_a with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE _ (hSub_e z hz))
      · exact Or.inr (Or.inl (fun z hz => hW _ (hSub_e z hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN _ (hSub_e z hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS _ (hSub_e z hz))))
    · exfalso
      have hEq : h_tilde_inv e.1 0 = c₁ := h0_c _ he1_in
      linarith

  let S_col_1_pos := barySubdivSurf S_col_pos
  obtain ⟨hSep_S1pos, hCar_S1pos, hBdry_S1pos, hEdges_S1pos⟩ :=
    bary_subdiv_oriented_surf_and_bdry_sep S_col_pos hNe_Spos hOri_Spos

  have hAff_S1pos : ∀ e' ∈ annBdryEdges S_col_1_pos, e'.1 ∈ S_seam_pos →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e' he' he'1_seam
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg_sub⟩ := hEdges_S1pos e' he'
    have he_seg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_pos ∪ C_end_pos := by
      rw [← hBdry_Spos_eq]
      exact fun z hz => ⟨e, he, hz⟩
    have he'1_in_e : e'.1 ∈ segment ℝ e.1 e.2 := hSeg_sub (left_mem_segment ℝ e'.1 e'.2)
    have he_sub_seam : segment ℝ e.1 e.2 ⊆ S_seam_pos :=
      hSegLeftOfDisjClosed hCl_seam_pos hCl_end_pos hDisj_sp_ep he_seg_bdry he'1_in_e he'1_seam
    have he1_seam : e.1 ∈ S_seam_pos := he_sub_seam (left_mem_segment ℝ e.1 e.2)
    exact hAffSubseg (hAff_Spos e he he1_seam) hα₁ hα₂ he'1_eq he'2_eq hSeg_sub

  
  let T_dom_neg := buildSquareSleeve p (-c₁) r₀ (-c_col2) r₀ (-c_slice) c_rad
  obtain ⟨hNe_Tneg, hOri_Tneg, hConn_Tneg, hCar_Tneg, hBdry_Tneg, hEdges_Tneg⟩ :=
    domain_two_band_square_sleeve_surf p (-c₁) r₀ (-c_col2) r₀ (-c_slice) c_rad
      (by linarith) (by linarith) hr0_pos hr0_pos hc_rad_pos

  have hTneg_bounds : ∀ x ∈ annSurfCarrier T_dom_neg,
      -c₁ ≤ x 0 ∧ x 0 ≤ -c_slice ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r := by
    intro x hx
    rw [hCar_Tneg] at hx
    rcases hx with ⟨hx_lo, hx_hi, hxm⟩ | ⟨hx_lo, hx_hi, hxm⟩
    · have hxm_eq : max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ := by
        rw [hxm]; ring
      rw [hxm_eq]
      exact ⟨hx_lo, by linarith, hr0_in_tube.1, hr0_in_tube.2⟩
    · have ht0 : 0 ≤ (x 0 - -c_col2) / (-c_slice - -c_col2) :=
        div_nonneg (by linarith) (by linarith)
      have ht1 : (x 0 - -c_col2) / (-c_slice - -c_col2) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hconv := hRadConv ht0 ht1 hr0_in_tube.1 hr0_in_tube.2 hc_rad_in_tube.1 hc_rad_in_tube.2
      rw [← hxm] at hconv
      exact ⟨by linarith, hx_hi, hconv.1, hconv.2⟩

  have hTneg_in_D : annSurfCarrier T_dom_neg ⊆ D_ht := by
    intro x hx
    obtain ⟨hx_lo, hx_hi, _, hxm_hi⟩ := hTneg_bounds x hx
    have hx0_np : x 0 ≤ 0 := by linarith
    have h1 : |x 1 - p.1| ≤ r₀ + δ_r := le_trans (le_max_left _ _) (le_of_lt hxm_hi)
    have h2 : |x 2 - p.2| ≤ r₀ + δ_r := le_trans (le_max_right _ _) (le_of_lt hxm_hi)
    have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
      calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
        _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
    have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
      calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
        _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
    refine ⟨by rw [abs_of_nonpos hx0_np]; linarith,
      by rw [abs_of_nonpos hx0_np]; linarith,
      by dsimp [B_col] at hBcol_le_Ncol; linarith [abs_nonneg p.2],
      by dsimp [B_col] at hBcol_le_Ncol; linarith [abs_nonneg p.1]⟩

  obtain ⟨S_col_neg, hNe_Sneg, hOri_Sneg, hConn_Sneg, hCar_Sneg, hBdry_Sneg, hEdges_Sneg⟩ :=
    pa_cut_and_injective_pushforward_sleeve hCutPlanes D_ht h_tilde h_tilde_inv T_dom_neg
      hCont_ht hLeft_ht hPA_D hNe_Tneg hOri_Tneg hConn_Tneg hTneg_in_D

  have hBdry_Sneg_eq : annBdryCarrier S_col_neg = S_seam_neg ∪ C_end_neg := by
    rw [hBdry_Sneg, hBdry_Tneg, Set.image_union, Set.union_comm]

  have hAff_Sneg : ∀ e ∈ annBdryEdges S_col_neg, e.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e := by
    intro e he he1_seam
    obtain ⟨e₀, he₀, hAff_e, hSub_e⟩ := hEdges_Sneg e he
    have he1_in : h_tilde_inv e.1 ∈ segment ℝ e₀.1 e₀.2 :=
      hSub_e e.1 (left_mem_segment ℝ e.1 e.2)
    rcases he1_seam with ⟨x₁, ⟨hx₁0, _⟩, hx₁_eq⟩
    have hinv_e1 : h_tilde_inv e.1 0 = -c_slice := by
      rw [← hx₁_eq, hLeft_ht, hx₁0]
    rcases hEdges_Tneg e₀ he₀ with ⟨h0_a, _⟩ | ⟨_, hSide_c⟩
    · exfalso
      have hEq : h_tilde_inv e.1 0 = -c₁ := h0_a _ he1_in
      linarith
    · refine ⟨hAff_e, ?_⟩
      rcases hSide_c with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE _ (hSub_e z hz))
      · exact Or.inr (Or.inl (fun z hz => hW _ (hSub_e z hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN _ (hSub_e z hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS _ (hSub_e z hz))))

  let S_col_1_neg := barySubdivSurf S_col_neg
  obtain ⟨hSep_S1neg, hCar_S1neg, hBdry_S1neg, hEdges_S1neg⟩ :=
    bary_subdiv_oriented_surf_and_bdry_sep S_col_neg hNe_Sneg hOri_Sneg

  have hAff_S1neg : ∀ e' ∈ annBdryEdges S_col_1_neg, e'.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e' he' he'1_seam
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg_sub⟩ := hEdges_S1neg e' he'
    have he_seg_bdry : segment ℝ e.1 e.2 ⊆ S_seam_neg ∪ C_end_neg := by
      rw [← hBdry_Sneg_eq]
      exact fun z hz => ⟨e, he, hz⟩
    have he'1_in_e : e'.1 ∈ segment ℝ e.1 e.2 := hSeg_sub (left_mem_segment ℝ e'.1 e'.2)
    have he_sub_seam : segment ℝ e.1 e.2 ⊆ S_seam_neg :=
      hSegLeftOfDisjClosed hCl_seam_neg hCl_end_neg hDisj_sn_en he_seg_bdry he'1_in_e he'1_seam
    have he1_seam : e.1 ∈ S_seam_neg := he_sub_seam (left_mem_segment ℝ e.1 e.2)
    exact hAffSubseg (hAff_Sneg e he he1_seam) hα₁ hα₂ he'1_eq he'2_eq hSeg_sub

  
  let K_int_1 := barySubdivSurf K_int_0
  obtain ⟨hSep_K1, hCar_K1, hBdry_K1, hEdges_K1⟩ :=
    bary_subdiv_oriented_surf_and_bdry_sep K_int_0 hK_ne hK_ori

  have hAff_K1_all : ∀ e' ∈ annBdryEdges K_int_1,
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e' he'
    obtain ⟨e, he, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg_sub⟩ := hEdges_K1 e' he'
    exact hAffSubseg (hK_bdry_aff e he) hα₁ hα₂ he'1_eq he'2_eq hSeg_sub

  
  have hConn_K1 : IsPreconnected (annSurfCarrier K_int_1) := by
    rwa [hCar_K1]
  have hBdry_K1_eq : annBdryCarrier K_int_1 = S_seam_pos ∪ S_seam_neg := by
    rw [hBdry_K1]; exact hK_bdry
  have hConn_S1pos : IsPreconnected (annSurfCarrier S_col_1_pos) := by
    rwa [hCar_S1pos]
  have hBdry_S1pos_eq : annBdryCarrier S_col_1_pos = S_seam_pos ∪ C_end_pos := by
    rw [hBdry_S1pos, hBdry_Spos_eq]
  have hSub_K1_hi : annSurfCarrier K_int_1 ⊆ h_tilde '' {x : R3 | x 0 ≤ c_slice} := by
    rw [hCar_K1]
    intro z hz
    rcases hK_sub hz with ⟨x, ⟨hx0, _, _⟩, rfl⟩
    exact ⟨x, (abs_le.mp hx0).2, rfl⟩
  have hSeam_K1_pos : ∀ z ∈ annSurfCarrier K_int_1,
      h_tilde_inv z 0 = c_slice ↔ z ∈ S_seam_pos := by
    intro z hz
    rw [hCar_K1] at hz
    constructor
    · intro hz0
      have habs : |h_tilde_inv z 0| = c_slice := by
        rw [hz0, abs_of_pos hc_slice_pos]
      have hz_bdry : z ∈ annBdryCarrier K_int_0 := (hK_seam_iff z hz).mp habs
      rw [hK_bdry] at hz_bdry
      rcases hz_bdry with hpos | ⟨x, ⟨hx0, _⟩, rfl⟩
      · exact hpos
      · exfalso
        rw [hLeft_ht, hx0] at hz0
        linarith
    · rintro ⟨x, ⟨hx0, _⟩, rfl⟩
      rw [hLeft_ht, hx0]
  have hSub_S1pos_lo : annSurfCarrier S_col_1_pos ⊆ h_tilde '' {x : R3 | c_slice ≤ x 0} := by
    rw [hCar_S1pos, hCar_Spos]
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, (hTpos_bounds x hx).1, rfl⟩
  have hSeam_S1pos : ∀ z ∈ annSurfCarrier S_col_1_pos,
      h_tilde_inv z 0 = c_slice ↔ z ∈ S_seam_pos := by
    intro z hz
    rw [hCar_S1pos, hCar_Spos] at hz
    rcases hz with ⟨x, hx, rfl⟩
    constructor
    · intro hx0
      rw [hLeft_ht] at hx0
      rw [hCar_Tpos] at hx
      rcases hx with ⟨_, _, hxm⟩ | ⟨hx_lo, _, _⟩
      · refine ⟨x, ⟨hx0, ?_⟩, rfl⟩
        rw [hxm, hx0, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      · exfalso; linarith
    · rintro ⟨x', ⟨hx'0, _⟩, hEq⟩
      have hx_eq : x = x' := by
        calc x = h_tilde_inv (h_tilde x) := (hLeft_ht x).symm
          _ = h_tilde_inv (h_tilde x') := by rw [hEq]
          _ = x' := hLeft_ht x'
      rw [hLeft_ht, hx_eq, hx'0]

  obtain ⟨L_12, hSep_L12, hConn_L12, hCar_L12, hBdry_L12, hEdges_L12⟩ :=
    square_seam_common_refinement_gluing h_tilde h_tilde_inv p c_slice c_rad
      S_seam_neg C_end_pos K_int_1 S_col_1_pos
      hCont_ht hLeft_ht hc_rad_pos hCl_seam_neg hCl_end_pos hDisj_sp_sn hDisj_sp_ep
      hSep_K1 hConn_K1 hBdry_K1_eq
      hSep_S1pos hConn_S1pos hBdry_S1pos_eq
      hSub_K1_hi hSeam_K1_pos hSub_S1pos_lo hSeam_S1pos
      (fun e he _ => hAff_K1_all e he) hAff_S1pos

  
  have hConn_S1neg : IsPreconnected (annSurfCarrier S_col_1_neg) := by
    rwa [hCar_S1neg]
  have hBdry_S1neg_eq : annBdryCarrier S_col_1_neg = S_seam_neg ∪ C_end_neg := by
    rw [hBdry_S1neg, hBdry_Sneg_eq]
  have hSub_S1neg_hi : annSurfCarrier S_col_1_neg ⊆ h_tilde '' {x : R3 | x 0 ≤ -c_slice} := by
    rw [hCar_S1neg, hCar_Sneg]
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, (hTneg_bounds x hx).2.1, rfl⟩
  have hSeam_S1neg : ∀ z ∈ annSurfCarrier S_col_1_neg,
      h_tilde_inv z 0 = -c_slice ↔ z ∈ S_seam_neg := by
    intro z hz
    rw [hCar_S1neg, hCar_Sneg] at hz
    rcases hz with ⟨x, hx, rfl⟩
    constructor
    · intro hx0
      rw [hLeft_ht] at hx0
      rw [hCar_Tneg] at hx
      rcases hx with ⟨_, hx_hi, _⟩ | ⟨_, _, hxm⟩
      · exfalso; linarith
      · refine ⟨x, ⟨hx0, ?_⟩, rfl⟩
        have hdiv1 : (-c_slice - -c_col2) / (-c_slice - -c_col2) = 1 :=
          div_self (by linarith)
        rw [hxm, hx0, hdiv1]
        ring
    · rintro ⟨x', ⟨hx'0, _⟩, hEq⟩
      have hx_eq : x = x' := by
        calc x = h_tilde_inv (h_tilde x) := (hLeft_ht x).symm
          _ = h_tilde_inv (h_tilde x') := by rw [hEq]
          _ = x' := hLeft_ht x'
      rw [hLeft_ht, hx_eq, hx'0]
  have hSub_L12_lo : annSurfCarrier L_12 ⊆ h_tilde '' {x : R3 | -c_slice ≤ x 0} := by
    rw [hCar_L12]
    rintro z (hzK | hzP)
    · rw [hCar_K1] at hzK
      rcases hK_sub hzK with ⟨x, ⟨hx0, _, _⟩, rfl⟩
      exact ⟨x, (abs_le.mp hx0).1, rfl⟩
    · rw [hCar_S1pos, hCar_Spos] at hzP
      rcases hzP with ⟨x, hx, rfl⟩
      have hx_lo := (hTpos_bounds x hx).1
      exact ⟨x, show -c_slice ≤ x 0 by linarith, rfl⟩
  have hSeam_L12 : ∀ z ∈ annSurfCarrier L_12,
      h_tilde_inv z 0 = -c_slice ↔ z ∈ S_seam_neg := by
    intro z hz
    rw [hCar_L12] at hz
    constructor
    · intro hz0
      rcases hz with hzK | hzP
      · rw [hCar_K1] at hzK
        have habs : |h_tilde_inv z 0| = c_slice := by
          rw [hz0, abs_neg, abs_of_pos hc_slice_pos]
        have hz_bdry : z ∈ annBdryCarrier K_int_0 := (hK_seam_iff z hzK).mp habs
        rw [hK_bdry] at hz_bdry
        rcases hz_bdry with ⟨x, ⟨hx0, _⟩, rfl⟩ | hneg
        · exfalso
          rw [hLeft_ht, hx0] at hz0
          linarith
        · exact hneg
      · exfalso
        rw [hCar_S1pos, hCar_Spos] at hzP
        rcases hzP with ⟨x, hx, rfl⟩
        rw [hLeft_ht] at hz0
        linarith [(hTpos_bounds x hx).1]
    · rintro ⟨x, ⟨hx0, _⟩, rfl⟩
      rw [hLeft_ht, hx0]
  have hAff_L12 : ∀ e' ∈ annBdryEdges L_12, e'.1 ∈ S_seam_neg →
      HasSquareEdgeAffSide h_tilde_inv p c_rad e' := by
    intro e' he' he'1_seam
    rcases hEdges_L12 e' he' with ⟨heK, _⟩ | ⟨_, he'1_end⟩
    · rcases heK with he_fwd | he_rev
      · exact hAff_K1_all e' he_fwd
      · exact hAffSwap (hAff_K1_all (e'.2, e'.1) he_rev)
    · exfalso
      exact Set.disjoint_left.mp hDisj_sn_ep he'1_seam he'1_end

  obtain ⟨K₀, hSep_K0, hConn_K0, hCar_K0, hBdry_K0, _⟩ :=
    square_seam_common_refinement_gluing h_tilde h_tilde_inv p (-c_slice) c_rad
      C_end_neg C_end_pos S_col_1_neg L_12
      hCont_ht hLeft_ht hc_rad_pos hCl_end_neg hCl_end_pos hDisj_sn_en hDisj_sn_ep
      hSep_S1neg hConn_S1neg hBdry_S1neg_eq
      hSep_L12 hConn_L12 hBdry_L12
      hSub_S1neg_hi hSeam_S1neg hSub_L12_lo hSeam_L12
      hAff_S1neg hAff_L12

  
  refine ⟨K₀, hSep_K0.1, hSep_K0.2.1, hConn_K0, ?_, ?_, δ_col, hδcol_pos, hδcol_le, ?_⟩
  · 
    intro z hz
    rw [hCar_K0, hCar_L12] at hz
    rcases hz with hzN | (hzK | hzP)
    · rw [hCar_S1neg, hCar_Sneg] at hzN
      rcases hzN with ⟨x, hx, rfl⟩
      obtain ⟨hx_lo, hx_hi, hxm_lo, hxm_hi⟩ := hTneg_bounds x hx
      exact ⟨x, ⟨abs_le.mpr ⟨hx_lo, by linarith⟩, hxm_lo, hxm_hi⟩, rfl⟩
    · rw [hCar_K1] at hzK
      rcases hK_sub hzK with ⟨x, ⟨hx0, hxm_lo, hxm_hi⟩, rfl⟩
      exact ⟨x, ⟨le_trans hx0 (by linarith), hxm_lo, hxm_hi⟩, rfl⟩
    · rw [hCar_S1pos, hCar_Spos] at hzP
      rcases hzP with ⟨x, hx, rfl⟩
      obtain ⟨hx_lo, hx_hi, hxm_lo, hxm_hi⟩ := hTpos_bounds x hx
      exact ⟨x, ⟨abs_le.mpr ⟨by linarith, hx_hi⟩, hxm_lo, hxm_hi⟩, rfl⟩
  · 
    rw [hBdry_K0]
    ext z
    constructor
    · rintro (⟨x, ⟨hx0, hxm⟩, rfl⟩ | ⟨x, ⟨hx0, hxm⟩, rfl⟩)
      · refine ⟨x, ⟨?_, hxm⟩, rfl⟩
        rw [hx0, abs_neg, abs_of_pos hc1_pos]
      · refine ⟨x, ⟨?_, hxm⟩, rfl⟩
        rw [hx0, abs_of_pos hc1_pos]
    · rintro ⟨x, ⟨hx0, hxm⟩, rfl⟩
      rcases (abs_eq (le_of_lt hc1_pos)).mp hx0 with hp | hn
      · exact Or.inr ⟨x, ⟨hp, hxm⟩, rfl⟩
      · exact Or.inl ⟨x, ⟨hn, hxm⟩, rfl⟩
  · 
    change {z : R3 | z ∈ annSurfCarrier K₀ ∧ c_col2 ≤ |h_tilde_inv z 0|} =
      h_tilde '' {x : R3 | c_col2 ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    ext z
    constructor
    · rintro ⟨hz, hz_col⟩
      rw [hCar_K0, hCar_L12] at hz
      rcases hz with hzN | (hzK | hzP)
      · rw [hCar_S1neg, hCar_Sneg] at hzN
        rcases hzN with ⟨x, hx, rfl⟩
        rw [hLeft_ht] at hz_col
        obtain ⟨hx_lo, hx_hi, _, _⟩ := hTneg_bounds x hx
        have hx0_np : x 0 ≤ 0 := by linarith
        have hx0_le_col2 : x 0 ≤ -c_col2 := by
          rw [abs_of_nonpos hx0_np] at hz_col; linarith
        refine ⟨x, ⟨hz_col, abs_le.mpr ⟨hx_lo, by linarith⟩, ?_⟩, rfl⟩
        rw [hCar_Tneg] at hx
        rcases hx with ⟨_, _, hxm⟩ | ⟨hx_b1_lo, _, hxm⟩
        · rw [hxm]; ring
        · have hx_eq : x 0 = -c_col2 := le_antisymm hx0_le_col2 hx_b1_lo
          rw [hxm, hx_eq, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      · exfalso
        rw [hCar_K1] at hzK
        rcases hK_sub hzK with ⟨x, ⟨hx0, _, _⟩, rfl⟩
        rw [hLeft_ht] at hz_col
        change |x 0| ≤ c_slice at hx0
        linarith
      · rw [hCar_S1pos, hCar_Spos] at hzP
        rcases hzP with ⟨x, hx, rfl⟩
        rw [hLeft_ht] at hz_col
        obtain ⟨hx_lo, hx_hi, _, _⟩ := hTpos_bounds x hx
        have hx0_nn : 0 ≤ x 0 := by linarith
        have hx0_ge_col2 : c_col2 ≤ x 0 := by
          rwa [abs_of_nonneg hx0_nn] at hz_col
        refine ⟨x, ⟨hz_col, abs_le.mpr ⟨by linarith, hx_hi⟩, ?_⟩, rfl⟩
        rw [hCar_Tpos] at hx
        rcases hx with ⟨_, hx_b0_hi, hxm⟩ | ⟨_, _, hxm⟩
        · have hx_eq : x 0 = c_col2 := le_antisymm hx_b0_hi hx0_ge_col2
          have hdiv1 : (c_col2 - c_slice) / (c_col2 - c_slice) = 1 :=
            div_self (by linarith)
          rw [hxm, hx_eq, hdiv1]
          ring
        · rw [hxm]; ring
    · rintro ⟨x, ⟨hx_col, hx_hi, hxm⟩, rfl⟩
      refine ⟨?_, by rwa [hLeft_ht]⟩
      rw [hCar_K0, hCar_L12]
      rcases le_abs.mp hx_col with hx_pos | hx_neg
      · right; right
        rw [hCar_S1pos, hCar_Spos]
        refine ⟨x, ?_, rfl⟩
        rw [hCar_Tpos]
        right
        refine ⟨hx_pos, (abs_le.mp hx_hi).2, ?_⟩
        rw [hxm]; ring
      · left
        rw [hCar_S1neg, hCar_Sneg]
        refine ⟨x, ?_, rfl⟩
        rw [hCar_Tneg]
        left
        refine ⟨(abs_le.mp hx_hi).1, by linarith, ?_⟩
        rw [hxm]; ring


theorem initial_square_tube_collar_aligned_surface (_hTK : PAOrientedToolkitProp)
    (hStar : SlicePolygonStarProp)
    (hWind : WindingEngineSpec)
    (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_init : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hComp_Y : IsCompact Y_m)
    (hPart_Y : IsPolyCellPartition Y_m cells_Ym)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hRing_in_Y :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r} ⊆ interior Y_m)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_init z i))
    (hΦ_col :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      ∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_init (h_tilde x) = x)
    (hΦ_err :
      let δ_x : ℝ := η / 16
      ∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_init z i - h_tilde_inv z i| < min (δ_x / 64) (δ_r / 64)) :
    ∃ K₀ : List AnnTri3,
      IsCollarSquareTubeSurf h_tilde h_tilde_inv (1 - (3 / 4 : ℝ) * η)
        (1 - (3 / 4 : ℝ) * η - (7 / 4 : ℝ) * (η / 16)) p r₀ δ_r K₀ :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let c_slice : ℝ := c₁ - (9 / 4 : ℝ) * δ_x
  let ρ_init : R3 → ℝ := fun z => max (|Φ_init z 1 - p.1|) (|Φ_init z 2 - p.2|)
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc_slice_pos : 0 < c_slice := by dsimp [c_slice, c₁, δ_x]; linarith

  obtain ⟨hRestrPA, _⟩ := poly_cell_partition_restriction_and_pullback
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, _, _⟩ := global_pa_lattice_and_mcshane_approx

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b; ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hSingleBoxPart : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      IsPolyCellPartition (closedBox3 a b) [boxPolyCell a b] := by
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hBoxCellSet]
      have hSub : openBox3 a b ⊆ interior (closedBox3 a b) :=
        interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
      refine ⟨(1 / 2 : ℝ) • (a + b), hSub (fun i => ?_)⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
    · intro i j hij
      exfalso
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp [hBoxCellSet]

  
  let B_col : ℝ := |p.1| + |p.2| + r₀ + 2 * δ_r
  have hBcol_nonneg : 0 ≤ B_col := by
    dsimp [B_col]; linarith [abs_nonneg p.1, abs_nonneg p.2]
  let N_col : ℕ := (Int.ceil B_col).toNat + 1
  have hNcol_ge1 : 1 ≤ N_col := by omega
  let B_box : ℝ := (N_col : ℝ)
  have hBcol_lt_Bbox : B_col + 1 ≤ B_box := by
    have hceil_nn : 0 ≤ Int.ceil B_col := Int.ceil_nonneg hBcol_nonneg
    have h1 : B_col ≤ (Int.ceil B_col : ℝ) := Int.le_ceil B_col
    have h2 : ((Int.ceil B_col).toNat : ℤ) = Int.ceil B_col := Int.toNat_of_nonneg hceil_nn
    have h3 : B_box = (Int.ceil B_col : ℝ) + 1 := by
      dsimp [B_box, N_col]; exact_mod_cast congrArg (· + 1) h2
    linarith
  have hBbox_pos : 0 < B_box := by linarith

  let lo_pos : R3 := BraidClosure.mkR3 (1 - η) (-B_box) (-B_box)
  let hi_pos : R3 := BraidClosure.mkR3 1 B_box B_box
  let lo_neg : R3 := BraidClosure.mkR3 (-1) (-B_box) (-B_box)
  let hi_neg : R3 := BraidClosure.mkR3 (-(1 - η)) B_box B_box
  have hPart_pos : IsPolyCellPartition (closedBox3 lo_pos hi_pos) [boxPolyCell lo_pos hi_pos] := by
    refine hSingleBoxPart lo_pos hi_pos (fun i => ?_)
    fin_cases i <;> simp [lo_pos, hi_pos, BraidClosure.mkR3] <;> linarith
  have hPart_neg : IsPolyCellPartition (closedBox3 lo_neg hi_neg) [boxPolyCell lo_neg hi_neg] := by
    refine hSingleBoxPart lo_neg hi_neg (fun i => ?_)
    fin_cases i <;> simp [lo_neg, hi_neg, BraidClosure.mkR3] <;> linarith
  have hPA_pos : IsPiecewiseAffineMapOn (closedBox3 lo_pos hi_pos) h_tilde := by
    refine hRestrPA (closedBox3 lo_pos hi_pos)
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
      [boxPolyCell lo_pos hi_pos] h_tilde hPart_pos ?_ (hPA_ht N_col hNcol_ge1)
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [lo_pos, hi_pos, BraidClosure.mkR3] at h0 h1 h2
    have hx0_pos : 0 ≤ x 0 := by dsimp at h0; linarith
    refine ⟨by rw [abs_of_nonneg hx0_pos]; exact h0.1,
      by rw [abs_of_nonneg hx0_pos]; exact h0.2,
      abs_le.mpr h1, abs_le.mpr h2⟩
  have hPA_neg : IsPiecewiseAffineMapOn (closedBox3 lo_neg hi_neg) h_tilde := by
    refine hRestrPA (closedBox3 lo_neg hi_neg)
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
      [boxPolyCell lo_neg hi_neg] h_tilde hPart_neg ?_ (hPA_ht N_col hNcol_ge1)
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [lo_neg, hi_neg, BraidClosure.mkR3] at h0 h1 h2
    have hx0_nonpos : x 0 ≤ 0 := by dsimp at h0; linarith
    refine ⟨by rw [abs_of_nonpos hx0_nonpos]; dsimp at h0; linarith,
      by rw [abs_of_nonpos hx0_nonpos]; dsimp at h0; linarith,
      abs_le.mpr h1, abs_le.mpr h2⟩

  
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c; simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun z => f z - g z) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun z => max (f z) (g z)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun z => |f z|) := by
    intro f hf
    have hEq : (fun z : R3 => |f z|) = (fun z : R3 => max (f z) ((-1 : ℝ) * f z)) := by
      ext z
      rcases le_total 0 (f z) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left (by linarith)]
      · rw [abs_of_nonpos h0, max_eq_right (by linarith)]; ring
    rw [hEq]
    exact hGPA_max hf (hGPA_smul (-1) f hf)
  have hGPA_ρ : IsGlobalPA ρ_init :=
    hGPA_max (hGPA_abs (hGPA_sub (hGPA_Φ 1) (hGPA_const p.1)))
      (hGPA_abs (hGPA_sub (hGPA_Φ 2) (hGPA_const p.2)))

  
  obtain ⟨σ_pos, σ_neg, R_box, planes, sigs_amb, sigs_int, hArr⟩ :=
    square_tube_core_adapted_chamber_partition _hTK η hη h_tilde h_tilde_inv Φ_init
      Y_m cells_Ym p r₀ δ_r B_box
      hCont_ht hOpen_ht hCont_inv hLeft_ht
      hBcol_lt_Bbox hPA_pos hPA_neg
      hComp_Y hPart_Y hSub_Y hδ_pos hr₀_ge hRing_in_Y
      hGPA_Φ hGPA_ρ hΦ_col hΦ_err

  
  let badVals : List ℝ := (pullbackArrVerts R_box planes).map ρ_init
  have hInf_rad :
      (Set.Ioo (r₀ - (1 / 8 : ℝ) * δ_r) (r₀ + (1 / 8 : ℝ) * δ_r) \ {t | t ∈ badVals}).Infinite :=
    (Set.Ioo_infinite (by linarith)).sdiff (List.finite_toSet badVals)
  obtain ⟨c_rad, hc_rad, hc_not_bad⟩ := hInf_rad.nonempty
  have hAvoid_rad : ∀ v ∈ pullbackArrVerts R_box planes, ρ_init v ≠ c_rad :=
    fun v hv hEq => hc_not_bad (hEq ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hc_rad_pos : 0 < c_rad := by linarith [hc_rad.1]

  
  obtain ⟨K_int_all, hOri_all, hCar_all, hBdry_all, hSides_all⟩ :=
    core_tube_slice_oriented_surface_and_bdry hStar h_tilde h_tilde_inv Φ_init Y_m
      c₁ δ_x p r₀ δ_r σ_pos σ_neg R_box planes sigs_amb sigs_int c_rad
      hCont_ht hCont_inv hLeft_ht hSub_Y hGPA_Φ
      hδx_pos hc_slice_pos hδ_pos hr₀_ge hArr hc_rad hAvoid_rad

  have hSeam_exact : ∀ x : R3, |x 0| = c_slice →
      max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad → Φ_init (h_tilde x) = x := by
    intro x hx0 hxm
    apply hΦ_col x
    · rw [hx0]; dsimp [c_slice, c₁, δ_x]; linarith
    · rw [hx0]; dsimp [c_slice, c₁, δ_x]; linarith
    · rw [hxm]; linarith [hc_rad.1]
    · rw [hxm]; linarith [hc_rad.2]

  
  obtain ⟨K_int_0, hSubList_0, hNe_0, hOri_0, hConn_0, hSubCar_0, hBdry_0⟩ :=
    core_tube_winding_component_extraction hWind h_tilde h_tilde_inv Φ_init
      c_slice c_rad p K_int_all
      hCont_ht hLeft_ht hGPA_Φ hc_slice_pos hc_rad_pos hOri_all
      (fun z hz => by rw [hCar_all] at hz; exact ⟨hz.2.1, hz.2.2⟩)
      hSeam_exact hBdry_all
      (fun t ht => (hSides_all t ht).2)

  
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hArr_col_z, _, _⟩ := hArr

  have hK_sub : annSurfCarrier K_int_0 ⊆ h_tilde '' {x : R3 | |x 0| ≤ c_slice ∧
      r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r} := by
    intro z hz
    have hz_all : z ∈ annSurfCarrier K_int_all := hSubCar_0 hz
    rw [hCar_all] at hz_all
    rcases hz_all with ⟨hzY, hz0_le, hz_rad⟩
    change |Φ_init z 0| ≤ c_slice at hz0_le
    change ρ_init z = c_rad at hz_rad
    rcases hSub_Y hzY with ⟨x, _, rfl⟩
    have hx_inv : h_tilde_inv (h_tilde x) = x := hLeft_ht x
    have herr0 : |Φ_init (h_tilde x) 0 - x 0| < δ_x / 64 := by
      have h := lt_of_lt_of_le (hΦ_err (h_tilde x) hzY 0) (min_le_left _ _)
      rwa [hx_inv] at h
    have herr1 : |Φ_init (h_tilde x) 1 - x 1| < δ_r / 64 := by
      have h := lt_of_lt_of_le (hΦ_err (h_tilde x) hzY 1) (min_le_right _ _)
      rwa [hx_inv] at h
    have herr2 : |Φ_init (h_tilde x) 2 - x 2| < δ_r / 64 := by
      have h := lt_of_lt_of_le (hΦ_err (h_tilde x) hzY 2) (min_le_right _ _)
      rwa [hx_inv] at h
    have hx0_le : |x 0| ≤ c_slice := by
      by_cases hcol : c_slice - (1 / 4 : ℝ) * δ_x ≤ |Φ_init (h_tilde x) 0|
      · have hW : h_tilde x ∈ {w : R3 | w ∈ Y_m ∧
            |Φ_init w 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x ∧
            |ρ_init w - r₀| ≤ (3 / 4 : ℝ) * δ_r} := by
          refine ⟨hzY, by linarith, ?_⟩
          rw [hz_rad, abs_le]
          exact ⟨by linarith [hc_rad.1], by linarith [hc_rad.2]⟩
        have hEq : Φ_init (h_tilde x) = x := (hArr_col_z (h_tilde x) hW hcol).1.trans hx_inv
        rwa [← hEq]
      · have hlt : |Φ_init (h_tilde x) 0| < c_slice - (1 / 4 : ℝ) * δ_x := not_le.mp hcol
        have htri : |x 0| ≤ |Φ_init (h_tilde x) 0| + |Φ_init (h_tilde x) 0 - x 0| := by
          calc |x 0| = |Φ_init (h_tilde x) 0 - (Φ_init (h_tilde x) 0 - x 0)| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
    have hxm_hi : max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ + δ_r := by
      have h1 : |x 1 - p.1| < r₀ + δ_r := by
        have hφ1 : |Φ_init (h_tilde x) 1 - p.1| ≤ c_rad := by
          rw [← hz_rad]; exact le_max_left _ _
        have htri : |x 1 - p.1| ≤ |Φ_init (h_tilde x) 1 - p.1| + |Φ_init (h_tilde x) 1 - x 1| := by
          calc |x 1 - p.1| = |(Φ_init (h_tilde x) 1 - p.1) - (Φ_init (h_tilde x) 1 - x 1)| := by
                ring_nf
            _ ≤ _ := abs_sub _ _
        linarith [hc_rad.2]
      have h2 : |x 2 - p.2| < r₀ + δ_r := by
        have hφ2 : |Φ_init (h_tilde x) 2 - p.2| ≤ c_rad := by
          rw [← hz_rad]; exact le_max_right _ _
        have htri : |x 2 - p.2| ≤ |Φ_init (h_tilde x) 2 - p.2| + |Φ_init (h_tilde x) 2 - x 2| := by
          calc |x 2 - p.2| = |(Φ_init (h_tilde x) 2 - p.2) - (Φ_init (h_tilde x) 2 - x 2)| := by
                ring_nf
            _ ≤ _ := abs_sub _ _
        linarith [hc_rad.2]
      exact max_lt h1 h2
    have hxm_lo : r₀ - δ_r < max (|x 1 - p.1|) (|x 2 - p.2|) := by
      rcases max_choice (|Φ_init (h_tilde x) 1 - p.1|) (|Φ_init (h_tilde x) 2 - p.2|) with hm1 | hm2
      · have hφ1 : |Φ_init (h_tilde x) 1 - p.1| = c_rad := hm1.symm.trans hz_rad
        have htri : |Φ_init (h_tilde x) 1 - p.1| ≤ |x 1 - p.1| + |Φ_init (h_tilde x) 1 - x 1| := by
          calc |Φ_init (h_tilde x) 1 - p.1|
              = |(x 1 - p.1) + (Φ_init (h_tilde x) 1 - x 1)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        exact lt_of_lt_of_le (by linarith [hc_rad.1]) (le_max_left _ _)
      · have hφ2 : |Φ_init (h_tilde x) 2 - p.2| = c_rad := hm2.symm.trans hz_rad
        have htri : |Φ_init (h_tilde x) 2 - p.2| ≤ |x 2 - p.2| + |Φ_init (h_tilde x) 2 - x 2| := by
          calc |Φ_init (h_tilde x) 2 - p.2|
              = |(x 2 - p.2) + (Φ_init (h_tilde x) 2 - x 2)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        exact lt_of_lt_of_le (by linarith [hc_rad.1]) (le_max_right _ _)
    exact ⟨x, ⟨hx0_le, hxm_lo, hxm_hi⟩, rfl⟩

  have hK_seam_iff : ∀ z ∈ annSurfCarrier K_int_0,
      |h_tilde_inv z 0| = c_slice ↔ z ∈ annBdryCarrier K_int_0 := by
    intro z hz
    rw [hBdry_0]
    constructor
    · intro hz0_eq
      have hz_all : z ∈ annSurfCarrier K_int_all := hSubCar_0 hz
      rw [hCar_all] at hz_all
      rcases hz_all with ⟨hzY, hz0_le, hz_rad⟩
      change |Φ_init z 0| ≤ c_slice at hz0_le
      change ρ_init z = c_rad at hz_rad
      rcases hSub_Y hzY with ⟨x, _, rfl⟩
      rw [hLeft_ht] at hz0_eq
      have herr0 : |Φ_init (h_tilde x) 0 - x 0| < δ_x / 64 := by
        have h := lt_of_lt_of_le (hΦ_err (h_tilde x) hzY 0) (min_le_left _ _)
        rwa [hLeft_ht] at h
      have hcol : c_slice - (1 / 4 : ℝ) * δ_x ≤ |Φ_init (h_tilde x) 0| := by
        have htri : |x 0| ≤ |Φ_init (h_tilde x) 0| + |Φ_init (h_tilde x) 0 - x 0| := by
          calc |x 0| = |Φ_init (h_tilde x) 0 - (Φ_init (h_tilde x) 0 - x 0)| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
      have hW : h_tilde x ∈ {w : R3 | w ∈ Y_m ∧
          |Φ_init w 0| ≤ c_slice + (1 / 8 : ℝ) * δ_x ∧
          |ρ_init w - r₀| ≤ (3 / 4 : ℝ) * δ_r} := by
        refine ⟨hzY, by linarith, ?_⟩
        rw [hz_rad, abs_le]
        exact ⟨by linarith [hc_rad.1], by linarith [hc_rad.2]⟩
      have hΦx : Φ_init (h_tilde x) = x :=
        (hArr_col_z (h_tilde x) hW hcol).1.trans (hLeft_ht x)
      have hxm : max (|x 1 - p.1|) (|x 2 - p.2|) = c_rad := by
        dsimp only [ρ_init] at hz_rad
        rwa [hΦx] at hz_rad
      rcases abs_eq (le_of_lt hc_slice_pos) |>.mp hz0_eq with hp | hn
      · exact Or.inl ⟨x, ⟨hp, hxm⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hn, hxm⟩, rfl⟩
    · rintro (⟨x, ⟨hx0, _⟩, rfl⟩ | ⟨x, ⟨hx0, _⟩, rfl⟩)
      · rw [hLeft_ht, hx0, abs_of_pos hc_slice_pos]
      · rw [hLeft_ht, hx0, abs_neg, abs_of_pos hc_slice_pos]

  have hK_bdry_aff : ∀ e ∈ annBdryEdges K_int_0,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        h_tilde_inv ((1 - α) • e.1 + α • e.2) =
          (1 - α) • h_tilde_inv e.1 + α • h_tilde_inv e.2) ∧
      ((∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 1 - p.1 = c_rad) ∨
       (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 1 - p.1 = -c_rad) ∨
       (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 2 - p.2 = c_rad) ∨
       (∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z 2 - p.2 = -c_rad)) := by
    intro e he
    have he_dir : e ∈ annDirEdges K_int_0 := (List.mem_filter.mp he).1
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht0, he_in_t⟩
    have ht_all : t ∈ K_int_all := hSubList_0 t ht0
    have he1_mem : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in_t
      rcases he_in_t with rfl | rfl | rfl <;> simp
    have he2_mem : e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in_t
      rcases he_in_t with rfl | rfl | rfl <;> simp
    have hSeg_sub_tri : segment ℝ e.1 e.2 ⊆ annTriSet t :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ he1_mem) (subset_convexHull ℝ _ he2_mem)
    have hInv_eq_Φ : ∀ z ∈ segment ℝ e.1 e.2, h_tilde_inv z = Φ_init z := by
      intro z hz_seg
      have hz_bdry : z ∈ annBdryCarrier K_int_0 := ⟨e, he, hz_seg⟩
      rw [hBdry_0] at hz_bdry
      rcases hz_bdry with (⟨x, ⟨hx0, hxm⟩, rfl⟩ | ⟨x, ⟨hx0, hxm⟩, rfl⟩)
      · rw [hLeft_ht, hSeam_exact x (by rw [hx0, abs_of_pos hc_slice_pos]) hxm]
      · rw [hLeft_ht, hSeam_exact x (by rw [hx0, abs_neg, abs_of_pos hc_slice_pos]) hxm]
    obtain ⟨_, ⟨B_t, hBt⟩, hSide4⟩ := hSides_all t ht_all
    refine ⟨?_, ?_⟩
    · intro α hα
      have hz_seg : (1 - α) • e.1 + α • e.2 ∈ segment ℝ e.1 e.2 :=
        ⟨1 - α, α, by linarith [hα.2], hα.1, by ring, rfl⟩
      have he1_seg : e.1 ∈ segment ℝ e.1 e.2 := left_mem_segment ℝ e.1 e.2
      have he2_seg : e.2 ∈ segment ℝ e.1 e.2 := right_mem_segment ℝ e.1 e.2
      rw [hInv_eq_Φ _ hz_seg, hBt (hSeg_sub_tri hz_seg),
          hInv_eq_Φ _ he1_seg, hBt (hSeg_sub_tri he1_seg),
          hInv_eq_Φ _ he2_seg, hBt (hSeg_sub_tri he2_seg)]
      have hLine := AffineMap.apply_lineMap B_t e.1 e.2 α
      simpa [AffineMap.lineMap_apply_module] using hLine
    · rcases hSide4 with hE | hW | hN | hS
      · exact Or.inl (fun z hz => by rw [hInv_eq_Φ z hz]; exact hE z (hSeg_sub_tri hz))
      · exact Or.inr (Or.inl (fun z hz => by rw [hInv_eq_Φ z hz]; exact hW z (hSeg_sub_tri hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => by rw [hInv_eq_Φ z hz]; exact hN z (hSeg_sub_tri hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => by rw [hInv_eq_Φ z hz]; exact hS z (hSeg_sub_tri hz))))

  
  exact slanted_collar_sleeves_and_seam_gluing hCutPlanes η hη h_tilde h_tilde_inv
    p r₀ δ_r c_rad K_int_0
    hCont_ht hCont_inv hLeft_ht hPA_ht hδ_pos hr₀_ge hc_rad
    hNe_0 hOri_0 hConn_0 hK_sub hK_seam_iff hBdry_0 hK_bdry_aff


theorem collar_cylinder_to_planar_frame_bijection (ℓ_trim c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (hℓ : ℓ_trim < c₁)
    (hr₀ : 0 < r₀) :
    let C_cyl : Set R3 :=
      {x : R3 | ℓ_trim ≤ x 0 ∧ x 0 ≤ c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let C_bdry : Set R3 :=
      {x : R3 | (x 0 = ℓ_trim ∨ x 0 = c₁) ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    let Ψ_fr : R3 → R3 := sqCylToPlanarFrame ℓ_trim c₁ p r₀
    Set.InjOn Ψ_fr C_cyl ∧
    Ψ_fr '' C_cyl = planarFrame 0 1 2 ∧
    Ψ_fr '' C_bdry = planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 ∧
    (∀ T : Set R3,
      (∀ x ∈ T, ℓ_trim ≤ x 0) →
      (∀ q ∈ sqFlareCreasePlanes ℓ_trim c₁ p r₀,
        (∀ x ∈ T, inner ℝ q.1 x ≤ q.2) ∨ (∀ x ∈ T, q.2 ≤ inner ℝ q.1 x)) →
      ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_fr B T) :=
by
  intro C_cyl C_bdry Ψ_fr
  let d : ℝ := c₁ - ℓ_trim
  have hd : 0 < d := by dsimp [d]; linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hdr₀ : 0 < d * r₀ := mul_pos hd hr₀
  have hInner_mkR3 : ∀ (a₀ a₁ a₂ : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2 := by
    intro a₀ a₁ a₂ v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * a₀ + v 1 * a₁ + v 2 * a₂ = a₀ * v 0 + a₁ * v 1 + a₂ * v 2
    ring

  have hSqFlarePos_props : ∀ M Mp t : ℝ, 0 ≤ t →
      0 ≤ sqFlarePos M Mp t ∧
      (t = 0 → sqFlarePos M Mp t = 0) ∧
      sqFlarePos Mp M (sqFlarePos M Mp t) = t := by
    intro M Mp t ht
    unfold sqFlarePos
    refine ⟨le_trans (by linarith) (le_max_left _ _), ?_, ?_⟩
    · rintro rfl
      have hm : min ((2 : ℝ) * 0) (0 + Mp - M) ≤ (1 / 2 : ℝ) * 0 :=
        le_trans (min_le_left _ _) (by norm_num)
      rw [max_eq_left hm]
      ring
    · rcases le_total (Mp - M) (-(1 / 2 : ℝ) * t) with h1 | h1
      · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
        have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = (1 / 2 : ℝ) * t := by
          rw [hm1]; exact max_eq_left (by linarith)
        rw [hx1]
        have hm2 : min (2 * ((1 / 2 : ℝ) * t)) ((1 / 2 : ℝ) * t + M - Mp) = t := by
          have : 2 * ((1 / 2 : ℝ) * t) = t := by ring
          rw [this]; exact min_eq_left (by linarith)
        rw [hm2]; exact max_eq_right (by linarith)
      · rcases le_total (Mp - M) t with h2 | h2
        · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = t + Mp - M := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hsub : (t + Mp - M) + M - Mp = t := by ring
          rw [hsub]
          have hm2 : min (2 * (t + Mp - M)) t = t := min_eq_right (by linarith)
          rw [hm2]; exact max_eq_right (by linarith)
        · have hm1 : min (2 * t) (t + Mp - M) = 2 * t := min_eq_left (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = 2 * t := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hm2 : min (2 * (2 * t)) (2 * t + M - Mp) = 2 * t + M - Mp :=
            min_eq_right (by linarith)
          rw [hm2]
          have hhalf : (1 / 2 : ℝ) * (2 * t) = t := by ring
          rw [hhalf]; exact max_eq_left (by linarith)

  have hSqFlareCoord_props : ∀ M Mp t : ℝ,
      |sqFlareCoord M Mp t| = sqFlarePos M Mp (|t|) ∧
      sqFlareCoord Mp M (sqFlareCoord M Mp t) = t := by
    intro M Mp t
    have h0_fwd := (hSqFlarePos_props M Mp 0 le_rfl).2.1 rfl
    have h0_inv := (hSqFlarePos_props Mp M 0 le_rfl).2.1 rfl
    rcases le_total 0 t with ht | ht
    · obtain ⟨hnonneg, _, hinv⟩ := hSqFlarePos_props M Mp t ht
      have heq : sqFlareCoord M Mp t = sqFlarePos M Mp t := by
        unfold sqFlareCoord
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_fwd, sub_zero]
      rw [heq, abs_of_nonneg ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_⟩
      unfold sqFlareCoord
      rw [max_eq_right hnonneg, max_eq_left (by linarith : -sqFlarePos M Mp t ≤ 0),
        h0_inv, sub_zero, hinv]
    · obtain ⟨hnonneg, _, hinv⟩ := hSqFlarePos_props M Mp (-t) (by linarith)
      have heq : sqFlareCoord M Mp t = -sqFlarePos M Mp (-t) := by
        unfold sqFlareCoord
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_fwd, zero_sub]
      rw [heq, abs_neg, abs_of_nonpos ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_⟩
      unfold sqFlareCoord
      rw [max_eq_left (by linarith : -sqFlarePos M Mp (-t) ≤ 0),
        neg_neg, max_eq_right hnonneg, h0_inv, zero_sub, hinv, neg_neg]

  have hSqFlareMax : ∀ M Mp x₁ x₂ : ℝ,
      0 ≤ M → (1 / 2 : ℝ) * M ≤ Mp → Mp ≤ 2 * M →
      max (|x₁|) (|x₂|) = M →
      max (|sqFlareCoord M Mp x₁|) (|sqFlareCoord M Mp x₂|) = Mp := by
    intro M Mp x₁ x₂ hM0 hMp_lo hMp_hi hMax
    rw [(hSqFlareCoord_props M Mp x₁).1, (hSqFlareCoord_props M Mp x₂).1]
    have hMono : ∀ a b : ℝ, a ≤ b → sqFlarePos M Mp a ≤ sqFlarePos M Mp b := by
      intro a b hab
      unfold sqFlarePos
      exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))
    have hAtM : sqFlarePos M Mp M = Mp := by
      unfold sqFlarePos
      have hsub : M + Mp - M = Mp := by ring
      rw [hsub, min_eq_right hMp_hi, max_eq_right hMp_lo]
    rcases le_total (|x₁|) (|x₂|) with h12 | h21
    · have hM2 : |x₂| = M := by rw [← hMax, max_eq_right h12]
      rw [max_eq_right (hMono _ _ h12), hM2, hAtM]
    · have hM1 : |x₁| = M := by rw [← hMax, max_eq_left h21]
      rw [max_eq_left (hMono _ _ h21), hM1, hAtM]

  let Ψ_fr_inv : R3 → R3 := fun u =>
    let su : ℝ := max (|u 0 - 2|) (|u 2|)
    BraidClosure.mkR3
      (ℓ_trim + (su - 1) * d)
      (p.1 + r₀ * sqFlareCoord su 1 (u 0 - 2))
      (p.2 + r₀ * sqFlareCoord su 1 (u 2))

  have hFwd : ∀ x ∈ C_cyl,
      let s : ℝ := 1 + (x 0 - ℓ_trim) / d
      1 ≤ s ∧ s ≤ 2 ∧
      max (|(Ψ_fr x) 0 - 2|) (|(Ψ_fr x) 2|) = s ∧
      (Ψ_fr x) 1 = 0 ∧
      Ψ_fr x ∈ planarFrame 0 1 2 ∧
      Ψ_fr_inv (Ψ_fr x) = x := by
    rintro x ⟨hx0_lo, hx0_hi, hxm⟩
    dsimp only
    set s : ℝ := 1 + (x 0 - ℓ_trim) / d
    set q₁ : ℝ := (x 1 - p.1) / r₀
    set q₂ : ℝ := (x 2 - p.2) / r₀
    have hs_lo : 1 ≤ s := by
      have : 0 ≤ (x 0 - ℓ_trim) / d := div_nonneg (by linarith) (le_of_lt hd)
      linarith
    have hs_hi : s ≤ 2 := by
      have : (x 0 - ℓ_trim) / d ≤ 1 := (div_le_iff₀ hd).mpr (by dsimp [d]; linarith)
      linarith
    have hΨ0 : (Ψ_fr x) 0 = 2 + sqFlareCoord 1 s q₁ := rfl
    have hΨ1 : (Ψ_fr x) 1 = 0 := rfl
    have hΨ2 : (Ψ_fr x) 2 = sqFlareCoord 1 s q₂ := rfl
    have hq_max : max (|q₁|) (|q₂|) = 1 := by
      have h1 : |q₁| = r₀⁻¹ * |x 1 - p.1| := by
        dsimp [q₁]; rw [abs_div, abs_of_pos hr₀, div_eq_inv_mul]
      have h2 : |q₂| = r₀⁻¹ * |x 2 - p.2| := by
        dsimp [q₂]; rw [abs_div, abs_of_pos hr₀, div_eq_inv_mul]
      rw [h1, h2, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr₀)), hxm,
        inv_mul_cancel₀ hr₀_ne]
    have hsu : max (|(Ψ_fr x) 0 - 2|) (|(Ψ_fr x) 2|) = s := by
      rw [hΨ0, hΨ2, add_sub_cancel_left]
      exact hSqFlareMax 1 s q₁ q₂ zero_le_one (by linarith) (by linarith) hq_max
    refine ⟨hs_lo, hs_hi, hsu, hΨ1, ⟨by rw [hsu]; exact hs_lo, by rw [hsu]; exact hs_hi, hΨ1⟩, ?_⟩
    ext i; fin_cases i
    · change ℓ_trim + (max (|(Ψ_fr x) 0 - 2|) (|(Ψ_fr x) 2|) - 1) * d = x 0
      rw [hsu]
      dsimp [s]
      field_simp [hd_ne]
      ring
    · change p.1 + r₀ * sqFlareCoord (max (|(Ψ_fr x) 0 - 2|) (|(Ψ_fr x) 2|)) 1 ((Ψ_fr x) 0 - 2) = x 1
      rw [hsu, hΨ0, add_sub_cancel_left, (hSqFlareCoord_props 1 s q₁).2]
      dsimp [q₁]
      field_simp [hr₀_ne]
      ring
    · change p.2 + r₀ * sqFlareCoord (max (|(Ψ_fr x) 0 - 2|) (|(Ψ_fr x) 2|)) 1 ((Ψ_fr x) 2) = x 2
      rw [hsu, hΨ2, (hSqFlareCoord_props 1 s q₂).2]
      dsimp [q₂]
      field_simp [hr₀_ne]
      ring

  have hBwd : ∀ u ∈ planarFrame 0 1 2,
      Ψ_fr_inv u ∈ C_cyl ∧ Ψ_fr (Ψ_fr_inv u) = u := by
    rintro u ⟨hsu_lo, hsu_hi, hu1⟩
    set su : ℝ := max (|u 0 - 2|) (|u 2|)
    let x : R3 := Ψ_fr_inv u
    have hx0 : x 0 = ℓ_trim + (su - 1) * d := rfl
    have hx1 : x 1 = p.1 + r₀ * sqFlareCoord su 1 (u 0 - 2) := rfl
    have hx2 : x 2 = p.2 + r₀ * sqFlareCoord su 1 (u 2) := rfl
    have hx0_lo : ℓ_trim ≤ x 0 := by
      rw [hx0]
      have : 0 ≤ (su - 1) * d := mul_nonneg (by linarith) (le_of_lt hd)
      linarith
    have hx0_hi : x 0 ≤ c₁ := by
      rw [hx0]
      have : (su - 1) * d ≤ 1 * d := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd)
      dsimp [d] at this
      linarith
    have hmax1 : max (|sqFlareCoord su 1 (u 0 - 2)|) (|sqFlareCoord su 1 (u 2)|) = 1 :=
      hSqFlareMax su 1 (u 0 - 2) (u 2) (by linarith) (by linarith) (by linarith) rfl
    have hxm : max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ := by
      rw [hx1, hx2, add_sub_cancel_left, add_sub_cancel_left,
        abs_mul, abs_mul, abs_of_pos hr₀, ← mul_max_of_nonneg _ _ (le_of_lt hr₀), hmax1, mul_one]
    refine ⟨⟨hx0_lo, hx0_hi, hxm⟩, ?_⟩
    have hs_eq : 1 + (x 0 - ℓ_trim) / d = su := by
      rw [hx0]; field_simp [hd_ne]; ring
    have hq1_eq : (x 1 - p.1) / r₀ = sqFlareCoord su 1 (u 0 - 2) := by
      rw [hx1]; field_simp [hr₀_ne]; ring
    have hq2_eq : (x 2 - p.2) / r₀ = sqFlareCoord su 1 (u 2) := by
      rw [hx2]; field_simp [hr₀_ne]; ring
    ext i; fin_cases i
    · change 2 + sqFlareCoord 1 (1 + (x 0 - ℓ_trim) / d) ((x 1 - p.1) / r₀) = u 0
      rw [hs_eq, hq1_eq, (hSqFlareCoord_props su 1 (u 0 - 2)).2]
      ring
    · change (0 : ℝ) = u 1
      exact hu1.symm
    · change sqFlareCoord 1 (1 + (x 0 - ℓ_trim) / d) ((x 2 - p.2) / r₀) = u 2
      rw [hs_eq, hq2_eq, (hSqFlareCoord_props su 1 (u 2)).2]

  have hInj : Set.InjOn Ψ_fr C_cyl :=
    Set.LeftInvOn.injOn (fun x hx => (hFwd x hx).2.2.2.2.2)

  have hImg_cyl : Ψ_fr '' C_cyl = planarFrame 0 1 2 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hFwd x hx).2.2.2.2.1
    · intro u hu
      exact ⟨Ψ_fr_inv u, (hBwd u hu).1, (hBwd u hu).2⟩

  have hImg_bdry : Ψ_fr '' C_bdry = planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨hx0_or, hxm⟩, rfl⟩
      rcases hx0_or with hx0 | hx0
      · have hx_cyl : x ∈ C_cyl := ⟨le_of_eq hx0.symm, by linarith, hxm⟩
        obtain ⟨_, _, hsu, h1, _, _⟩ := hFwd x hx_cyl
        left
        refine ⟨?_, h1⟩
        rw [hsu, hx0, sub_self, zero_div, add_zero]
      · have hx_cyl : x ∈ C_cyl := ⟨by linarith, le_of_eq hx0, hxm⟩
        obtain ⟨_, _, hsu, h1, _, _⟩ := hFwd x hx_cyl
        right
        refine ⟨?_, h1⟩
        rw [hsu, hx0]
        change 1 + d / d = 2
        rw [div_self hd_ne]; norm_num
    · rintro u (⟨hsu1, hu1⟩ | ⟨hsu2, hu1⟩)
      · have hu_fr : u ∈ planarFrame 0 1 2 := ⟨by linarith, by linarith, hu1⟩
        obtain ⟨hx_cyl, hRight⟩ := hBwd u hu_fr
        refine ⟨Ψ_fr_inv u, ⟨Or.inl ?_, hx_cyl.2.2⟩, hRight⟩
        change ℓ_trim + (max (|u 0 - 2|) (|u 2|) - 1) * d = ℓ_trim
        rw [hsu1]; ring
      · have hu_fr : u ∈ planarFrame 0 1 2 := ⟨by linarith, by linarith, hu1⟩
        obtain ⟨hx_cyl, hRight⟩ := hBwd u hu_fr
        refine ⟨Ψ_fr_inv u, ⟨Or.inr ?_, hx_cyl.2.2⟩, hRight⟩
        change ℓ_trim + (max (|u 0 - 2|) (|u 2|) - 1) * d = c₁
        rw [hsu2]; dsimp [d]; ring

  let mkAff3 : R3 → ℝ → R3 → ℝ → R3 → ℝ → (R3 →ᵃ[ℝ] R3) := fun u₀ c₀ u₁ c₁' u₂ c₂ =>
    ({ toFun := fun z => BraidClosure.mkR3 (inner ℝ u₀ z) (inner ℝ u₁ z) (inner ℝ u₂ z)
       map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
       map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] } :
      R3 →ₗ[ℝ] R3).toAffineMap +
      AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ c₁' c₂)

  have hPosGe1 : ∀ s u : ℝ, 1 ≤ s → 0 ≤ u → sqFlarePos 1 s u = min (2 * u) (u + s - 1) := by
    intro s u hs hu
    unfold sqFlarePos
    exact max_eq_right (le_min (by linarith) (by linarith))

  refine ⟨hInj, hImg_cyl, hImg_bdry, ?_⟩
  intro T hT_lo hT_cr
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have he₀ : ∀ x : R3, inner ℝ e₀ x = x 0 := by intro x; dsimp [e₀]; rw [hInner_mkR3]; ring
  have he₁ : ∀ x : R3, inner ℝ e₁ x = x 1 := by intro x; dsimp [e₁]; rw [hInner_mkR3]; ring
  have he₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by intro x; dsimp [e₂]; rw [hInner_mkR3]; ring

  have hCoordSector : ∀ (k : Fin 3) (e_k : R3) (pk : ℝ),
      (∀ x : R3, inner ℝ e_k x = x k) →
      ((∀ x ∈ T, x k ≤ pk) ∨ (∀ x ∈ T, pk ≤ x k)) →
      ((∀ x ∈ T, -r₀ * x 0 + d * x k ≤ d * pk - r₀ * ℓ_trim) ∨
       (∀ x ∈ T, d * pk - r₀ * ℓ_trim ≤ -r₀ * x 0 + d * x k)) →
      ((∀ x ∈ T, -r₀ * x 0 - d * x k ≤ -d * pk - r₀ * ℓ_trim) ∨
       (∀ x ∈ T, -d * pk - r₀ * ℓ_trim ≤ -r₀ * x 0 - d * x k)) →
      ∃ (w : R3) (b : ℝ), ∀ x ∈ T,
        sqFlareCoord 1 (1 + (x 0 - ℓ_trim) / d) ((x k - pk) / r₀) = inner ℝ w x + b := by
    intro k e_k pk he_k hAxis hDiagPos hDiagNeg
    have hPos0 : ∀ s : ℝ, sqFlarePos 1 s 0 = 0 := fun s => (hSqFlarePos_props 1 s 0 le_rfl).2.1 rfl
    rcases hAxis with hAxLe | hAxGe
    · rcases hDiagNeg with hDnLe | hDnGe
      · refine ⟨(2 / r₀) • e_k, -(2 * pk / r₀), fun x hx => ?_⟩
        set s : ℝ := 1 + (x 0 - ℓ_trim) / d
        set q : ℝ := (x k - pk) / r₀
        have hs1 : 1 ≤ s := by
          have : 0 ≤ (x 0 - ℓ_trim) / d := div_nonneg (by linarith [hT_lo x hx]) (le_of_lt hd)
          linarith
        have hq_le : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hAxLe x hx]) (le_of_lt hr₀)
        have hdiff : 2 * (-q) - (-q + s - 1) =
            ((-r₀ * x 0 - d * x k) - (-d * pk - r₀ * ℓ_trim)) / (d * r₀) := by
          dsimp [s, q]; field_simp [hd_ne, hr₀_ne]; ring
        have hcmp : 2 * (-q) ≤ -q + s - 1 := by
          have hnonpos : 2 * (-q) - (-q + s - 1) ≤ 0 := by
            rw [hdiff]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [hDnLe x hx]) (le_of_lt hdr₀)
          linarith
        unfold sqFlareCoord
        rw [max_eq_left hq_le, max_eq_right (by linarith : 0 ≤ -q), hPos0 s,
          hPosGe1 s (-q) hs1 (by linarith), min_eq_left hcmp, inner_smul_left, he_k x]
        simp only [RCLike.conj_to_real]
        dsimp [q]; ring
      · refine ⟨(-(1 / d)) • e₀ + (1 / r₀) • e_k, ℓ_trim / d - pk / r₀, fun x hx => ?_⟩
        set s : ℝ := 1 + (x 0 - ℓ_trim) / d
        set q : ℝ := (x k - pk) / r₀
        have hs1 : 1 ≤ s := by
          have : 0 ≤ (x 0 - ℓ_trim) / d := div_nonneg (by linarith [hT_lo x hx]) (le_of_lt hd)
          linarith
        have hq_le : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hAxLe x hx]) (le_of_lt hr₀)
        have hdiff : 2 * (-q) - (-q + s - 1) =
            ((-r₀ * x 0 - d * x k) - (-d * pk - r₀ * ℓ_trim)) / (d * r₀) := by
          dsimp [s, q]; field_simp [hd_ne, hr₀_ne]; ring
        have hcmp : -q + s - 1 ≤ 2 * (-q) := by
          have hnonneg : 0 ≤ 2 * (-q) - (-q + s - 1) := by
            rw [hdiff]
            exact div_nonneg (by linarith [hDnGe x hx]) (le_of_lt hdr₀)
          linarith
        unfold sqFlareCoord
        rw [max_eq_left hq_le, max_eq_right (by linarith : 0 ≤ -q), hPos0 s,
          hPosGe1 s (-q) hs1 (by linarith), min_eq_right hcmp,
          inner_add_left, inner_smul_left, inner_smul_left, he₀ x, he_k x]
        simp only [RCLike.conj_to_real]
        dsimp [s, q]; ring
    · rcases hDiagPos with hDpLe | hDpGe
      · refine ⟨(2 / r₀) • e_k, -(2 * pk / r₀), fun x hx => ?_⟩
        set s : ℝ := 1 + (x 0 - ℓ_trim) / d
        set q : ℝ := (x k - pk) / r₀
        have hs1 : 1 ≤ s := by
          have : 0 ≤ (x 0 - ℓ_trim) / d := div_nonneg (by linarith [hT_lo x hx]) (le_of_lt hd)
          linarith
        have hq_ge : 0 ≤ q := div_nonneg (by linarith [hAxGe x hx]) (le_of_lt hr₀)
        have hdiff : 2 * q - (q + s - 1) =
            ((-r₀ * x 0 + d * x k) - (d * pk - r₀ * ℓ_trim)) / (d * r₀) := by
          dsimp [s, q]; field_simp [hd_ne, hr₀_ne]; ring
        have hcmp : 2 * q ≤ q + s - 1 := by
          have hnonpos : 2 * q - (q + s - 1) ≤ 0 := by
            rw [hdiff]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith [hDpLe x hx]) (le_of_lt hdr₀)
          linarith
        unfold sqFlareCoord
        rw [max_eq_right hq_ge, max_eq_left (by linarith : -q ≤ 0), hPos0 s,
          hPosGe1 s q hs1 hq_ge, min_eq_left hcmp, inner_smul_left, he_k x]
        simp only [RCLike.conj_to_real]
        dsimp [q]; ring
      · refine ⟨(1 / d) • e₀ + (1 / r₀) • e_k, -(ℓ_trim / d + pk / r₀), fun x hx => ?_⟩
        set s : ℝ := 1 + (x 0 - ℓ_trim) / d
        set q : ℝ := (x k - pk) / r₀
        have hs1 : 1 ≤ s := by
          have : 0 ≤ (x 0 - ℓ_trim) / d := div_nonneg (by linarith [hT_lo x hx]) (le_of_lt hd)
          linarith
        have hq_ge : 0 ≤ q := div_nonneg (by linarith [hAxGe x hx]) (le_of_lt hr₀)
        have hdiff : 2 * q - (q + s - 1) =
            ((-r₀ * x 0 + d * x k) - (d * pk - r₀ * ℓ_trim)) / (d * r₀) := by
          dsimp [s, q]; field_simp [hd_ne, hr₀_ne]; ring
        have hcmp : q + s - 1 ≤ 2 * q := by
          have hnonneg : 0 ≤ 2 * q - (q + s - 1) := by
            rw [hdiff]
            exact div_nonneg (by linarith [hDpGe x hx]) (le_of_lt hdr₀)
          linarith
        unfold sqFlareCoord
        rw [max_eq_right hq_ge, max_eq_left (by linarith : -q ≤ 0), hPos0 s,
          hPosGe1 s q hs1 hq_ge, min_eq_right hcmp,
          inner_add_left, inner_smul_left, inner_smul_left, he₀ x, he_k x]
        simp only [RCLike.conj_to_real]
        dsimp [s, q]; ring

  have hAx1 : (∀ x ∈ T, x 1 ≤ p.1) ∨ (∀ x ∈ T, p.1 ≤ x 1) := by
    rcases hT_cr (BraidClosure.mkR3 0 1 0, p.1) (by simp [sqFlareCreasePlanes]) with h | h
    · left; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
    · right; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
  have hAx2 : (∀ x ∈ T, x 2 ≤ p.2) ∨ (∀ x ∈ T, p.2 ≤ x 2) := by
    rcases hT_cr (BraidClosure.mkR3 0 0 1, p.2) (by simp [sqFlareCreasePlanes]) with h | h
    · left; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
    · right; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
  have hDp1 : (∀ x ∈ T, -r₀ * x 0 + d * x 1 ≤ d * p.1 - r₀ * ℓ_trim) ∨
      (∀ x ∈ T, d * p.1 - r₀ * ℓ_trim ≤ -r₀ * x 0 + d * x 1) := by
    rcases hT_cr (BraidClosure.mkR3 (-r₀) d 0, d * p.1 - r₀ * ℓ_trim)
        (by simp [sqFlareCreasePlanes, d]) with h | h
    · left; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
    · right; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
  have hDn1 : (∀ x ∈ T, -r₀ * x 0 - d * x 1 ≤ -d * p.1 - r₀ * ℓ_trim) ∨
      (∀ x ∈ T, -d * p.1 - r₀ * ℓ_trim ≤ -r₀ * x 0 - d * x 1) := by
    rcases hT_cr (BraidClosure.mkR3 (-r₀) (-d) 0, -d * p.1 - r₀ * ℓ_trim)
        (by simp [sqFlareCreasePlanes, d]) with h | h
    · left; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
    · right; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
  have hDp2 : (∀ x ∈ T, -r₀ * x 0 + d * x 2 ≤ d * p.2 - r₀ * ℓ_trim) ∨
      (∀ x ∈ T, d * p.2 - r₀ * ℓ_trim ≤ -r₀ * x 0 + d * x 2) := by
    rcases hT_cr (BraidClosure.mkR3 (-r₀) 0 d, d * p.2 - r₀ * ℓ_trim)
        (by simp [sqFlareCreasePlanes, d]) with h | h
    · left; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
    · right; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
  have hDn2 : (∀ x ∈ T, -r₀ * x 0 - d * x 2 ≤ -d * p.2 - r₀ * ℓ_trim) ∨
      (∀ x ∈ T, -d * p.2 - r₀ * ℓ_trim ≤ -r₀ * x 0 - d * x 2) := by
    rcases hT_cr (BraidClosure.mkR3 (-r₀) 0 (-d), -d * p.2 - r₀ * ℓ_trim)
        (by simp [sqFlareCreasePlanes, d]) with h | h
    · left; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith
    · right; intro x hx; have h' := h x hx; rw [hInner_mkR3] at h'; linarith

  obtain ⟨w₁, b₁, hw₁⟩ := hCoordSector 1 e₁ p.1 he₁ hAx1 hDp1 hDn1
  obtain ⟨w₂, b₂, hw₂⟩ := hCoordSector 2 e₂ p.2 he₂ hAx2 hDp2 hDn2
  refine ⟨mkAff3 w₁ (2 + b₁) 0 0 w₂ b₂, fun x hx => ?_⟩
  ext i; fin_cases i
  · change 2 + sqFlareCoord 1 (1 + (x 0 - ℓ_trim) / d) ((x 1 - p.1) / r₀) =
      inner ℝ w₁ x + (2 + b₁)
    rw [hw₁ x hx]; ring
  · change (0 : ℝ) = inner ℝ (0 : R3) x + 0
    simp
  · change sqFlareCoord 1 (1 + (x 0 - ℓ_trim) / d) ((x 2 - p.2) / r₀) =
      inner ℝ w₂ x + b₂
    exact hw₂ x hx

