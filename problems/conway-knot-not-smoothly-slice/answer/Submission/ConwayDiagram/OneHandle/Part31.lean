import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part30

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sq_tube_annulus_buffered_core_trim (_hCut : CutSurfByPlanesProp)
    (_hPartChi : TriSurfPartitionFansChiAddProp)
    (_hPush : InjAffineTriSurfPushProp)
    (_hCylChi : SqTubeCylZeroChiProp)
    (c₁ c_a c_b : ℝ) (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (h_tilde h_tilde_inv Φ_m : R3 → R3) (K_neck : List AnnTri3)
    (hc_a : 0 < c_a) (hcab : c_a < c_b) (hcb1 : c_b < c₁)
    (hδ_pos : 0 < δ_r) (hδ_lt : δ_r < r₀)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_m z i))
    (hK_neck : IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_a c_b p r₀ δ_r K_neck)
    (hΦ_col : ∀ x : R3, c_a ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → Φ_m (h_tilde x) = x)
    (hΦ_mid : ∀ z ∈ annSurfCarrier K_neck,
      |h_tilde_inv z 0| < c_a → |Φ_m z 0| < (3 * c_a + c_b) / 4) :
    let c_cut : ℝ := (c_a + c_b) / 2
    ∃ K_core' : List AnnTri3,
      K_core' ≠ [] ∧
      IsOrientedTriSurf2 K_core' ∧
      IsPreconnected (annSurfCarrier K_core') ∧
      annNegTwoChi K_core' = 0 ∧
      annSurfCarrier K_core' =
        {z : R3 | z ∈ annSurfCarrier K_neck ∧ |h_tilde_inv z 0| ≤ c_cut} ∧
      annBdryCarrier K_core' =
        h_tilde '' {u : R3 | |u 0| = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} ∧
      (∀ t ∈ K_core', ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_m A (annTriSet t)) :=
by
  classical
  intro c_cut
  let c_buf : ℝ := (3 * c_a + c_b) / 4
  have hr_pos : 0 < r₀ := lt_trans hδ_pos hδ_lt
  have hca_lt_buf : c_a < c_buf := by dsimp [c_buf]; linarith
  have hbuf_lt_cut : c_buf < c_cut := by dsimp [c_buf, c_cut]; linarith
  have hcut_lt_cb : c_cut < c_b := by dsimp [c_cut]; linarith
  have hca_lt_cut : c_a < c_cut := lt_trans hca_lt_buf hbuf_lt_cut
  have hcut_lt_c1 : c_cut < c₁ := lt_trans hcut_lt_cb hcb1
  have hcut_pos : 0 < c_cut := lt_trans hc_a hca_lt_cut
  have hc1_pos : 0 < c₁ := lt_trans hcut_pos hcut_lt_c1

  
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hV1 : ∀ t : AnnTri3, t.1 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ _ (Or.inl rfl)
  have hV2 : ∀ t : AnnTri3, t.2.1 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
  have hV3 : ∀ t : AnnTri3, t.2.2 ∈ annTriSet t :=
    fun t => subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
  have hCentHull : ∀ p₀ p₁ p₂ : R3,
      (1 / 3 : ℝ) • (p₀ + p₁ + p₂) ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
    intro p₀ p₁ p₂
    let S₀ : Set R3 := {p₀, p₁, p₂}
    have hm12 : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ ∈ convexHull ℝ S₀ :=
      (convex_convexHull ℝ S₀) (subset_convexHull ℝ S₀ (Or.inl rfl))
        (subset_convexHull ℝ S₀ (Or.inr (Or.inl rfl)))
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hm123 :
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁) + (1 / 3 : ℝ) • p₂ ∈
          convexHull ℝ S₀ :=
      (convex_convexHull ℝ S₀) hm12
        (subset_convexHull ℝ S₀ (Or.inr (Or.inr rfl)))
        (a := (2 / 3 : ℝ)) (b := (1 / 3 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hEq :
        (2 / 3 : ℝ) • ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁) + (1 / 3 : ℝ) • p₂ =
          (1 / 3 : ℝ) • (p₀ + p₁ + p₂) := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [← hEq]
  have hCentMem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t :=
    fun t => hCentHull t.1 t.2.1 t.2.2
  have hAffDecompR : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (x : R3), ℓ x = ℓ.linear x + ℓ 0 := by
    intro ℓ x
    simpa [vadd_eq_add] using ℓ.map_vadd 0 x
  have hAffDecomp3 : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
    intro A x
    simpa [vadd_eq_add] using A.map_vadd 0 x
  have hAffCentR : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (t : AnnTri3),
      ℓ (triCentroid t) = (1 / 3 : ℝ) * (ℓ t.1 + ℓ t.2.1 + ℓ t.2.2) := by
    intro ℓ t
    rw [hAffDecompR ℓ, hAffDecompR ℓ t.1, hAffDecompR ℓ t.2.1, hAffDecompR ℓ t.2.2]
    dsimp [triCentroid]
    simp only [map_smul, map_add, smul_eq_mul]
    ring
  have hAffComb3 : ∀ (A : R3 →ᵃ[ℝ] R3) (a b : ℝ) (x y : R3),
      a + b = 1 → A (a • x + b • y) = a • A x + b • A y := by
    intro A a b x y hab
    have hb : b = 1 - a := by linarith
    subst hb
    rw [hAffDecomp3 A, hAffDecomp3 A x, hAffDecomp3 A y, map_add, map_smul, map_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEmpty]; exact isClosed_empty
    | cons t rest ih =>
        have hCons : annSurfCarrier (t :: rest) = annTriSet t ∪ annSurfCarrier rest := by
          ext y; simp [annSurfCarrier]
        rw [hCons]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
        exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed.union ih
  have hMemSurfVerts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro L v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  
  
  
  have h_refine : ∀ (levels : List ℝ) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      ∃ S' : List AnnTri3,
        (S ≠ [] → S' ≠ []) ∧
        IsOrientedTriSurf2 S' ∧
        annSurfCarrier S' = annSurfCarrier S ∧
        annBdryCarrier S' = annBdryCarrier S ∧
        annNegTwoChi S' = annNegTwoChi S ∧
        (∀ t ∈ S', ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_m A (annTriSet t)) ∧
        (∀ t ∈ S', ∀ r ∈ levels,
          (∀ y ∈ annTriSet t, Φ_m y 0 ≤ r) ∨ (∀ y ∈ annTriSet t, r ≤ Φ_m y 0)) := by
    intro levels S hOriS
    let cells : Fin 3 → List PolyCell3 := fun i => Classical.choose (hGPA_Φ i).2
    have hCellsSpec : ∀ i : Fin 3,
        IsPolyCellPartition Set.univ (cells i) ∧
        ∀ H ∈ cells i, ∃ (w : R3) (c : ℝ), ∀ x ∈ polyCellSet H, Φ_m x i = inner ℝ w x + c :=
      fun i => Classical.choose_spec (hGPA_Φ i).2
    let wd : Fin 3 → PolyCell3 → R3 × ℝ := fun i H =>
      if hH : H ∈ cells i then
        let ex := (hCellsSpec i).2 H hH
        (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
      else (0, 0)
    have hwd_eq : ∀ (i : Fin 3) (H : PolyCell3), H ∈ cells i →
        ∀ x ∈ polyCellSet H, Φ_m x i = inner ℝ (wd i H).1 x + (wd i H).2 := by
      intro i H hH x hx
      dsimp only [wd]
      rw [dif_pos hH]
      exact Classical.choose_spec (Classical.choose_spec ((hCellsSpec i).2 H hH)) x hx
    let planes_all : List (R3 × ℝ) :=
      (cells 0).flatten ++ (cells 1).flatten ++ (cells 2).flatten ++
        (cells 0).flatMap (fun H => levels.map (fun r => ((wd 0 H).1, r - (wd 0 H).2)))
    obtain ⟨hNe', hOri', hCar', hBdry', hChi', _hSub', hSign'⟩ := _hCut planes_all S hOriS
    let S' := cutSurfByPlanes planes_all S
    have hCentHalf : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
        ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
        inner ℝ w (triCentroid t) ≤ b →
        ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
      intro t w b hOr hCentLe
      rcases hOr with hle | hge
      · exact hle
      · have h1 : b ≤ inner ℝ w t.1 := hge t.1 (hV1 t)
        have h2 : b ≤ inner ℝ w t.2.1 := hge t.2.1 (hV2 t)
        have h3 : b ≤ inner ℝ w t.2.2 := hge t.2.2 (hV3 t)
        have hAvg : inner ℝ w (triCentroid t) =
            (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
          dsimp [triCentroid]
          rw [inner_smul_right, inner_add_right, inner_add_right]
        have hConv : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
          intro y₁ hy₁ y₂ hy₂ a c ha hc hac
          change inner ℝ w (a • y₁ + c • y₂) ≤ b
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          change inner ℝ w y₁ ≤ b at hy₁
          change inner ℝ w y₂ ≤ b at hy₂
          calc a * inner ℝ w y₁ + c * inner ℝ w y₂
              ≤ a * b + c * b :=
                add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hc)
            _ = (a + c) * b := by ring
            _ = b := by rw [hac, one_mul]
        have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | inner ℝ w y ≤ b} := by
          intro v hv
          rcases hv with rfl | rfl | rfl <;> change inner ℝ w _ ≤ b <;> linarith
        exact convexHull_min hSub hConv
    have hCellMem : ∀ (t : AnnTri3), t ∈ S' → ∀ i : Fin 3,
        ∃ H ∈ cells i, ∀ y ∈ annTriSet t, y ∈ polyCellSet H := by
      intro t ht i
      have hUniv : triCentroid t ∈ ({x : R3 | ∃ H ∈ cells i, x ∈ polyCellSet H} : Set R3) := by
        rw [← (hCellsSpec i).1.2.2]; exact Set.mem_univ _
      rcases hUniv with ⟨H, hH, hCentH⟩
      refine ⟨H, hH, fun y hy q hq => ?_⟩
      have hq_flat : q ∈ (cells i).flatten := List.mem_flatten.mpr ⟨H, hH, hq⟩
      have hq_all : q ∈ planes_all := by
        dsimp only [planes_all]
        fin_cases i
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq_flat))
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq_flat))
        · exact List.mem_append_left _ (List.mem_append_right _ hq_flat)
      exact hCentHalf t q.1 q.2 (hSign' t ht q hq_all) (hCentH q hq) y hy
    refine ⟨S', hNe', hOri', hCar', hBdry', hChi', ?_, ?_⟩
    · intro t ht
      let H_of : Fin 3 → PolyCell3 := fun i => Classical.choose (hCellMem t ht i)
      have hH_spec : ∀ i : Fin 3,
          H_of i ∈ cells i ∧ ∀ y ∈ annTriSet t, y ∈ polyCellSet (H_of i) :=
        fun i => Classical.choose_spec (hCellMem t ht i)
      let W : Fin 3 → R3 := fun i => (wd i (H_of i)).1
      let D : Fin 3 → ℝ := fun i => (wd i (H_of i)).2
      let L_raw : R3 →ₗ[ℝ] (Fin 3 → ℝ) :=
        LinearMap.pi (fun i : Fin 3 => (innerSL ℝ (W i)).toLinearMap)
      let L : R3 →ₗ[ℝ] R3 :=
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp L_raw
      let A_t : R3 →ᵃ[ℝ] R3 :=
        { toFun := fun y => L y + WithLp.toLp 2 D
          linear := L
          map_vadd' := fun q v => by
            change L (v +ᵥ q) + WithLp.toLp 2 D = L v +ᵥ (L q + WithLp.toLp 2 D)
            rw [vadd_eq_add, vadd_eq_add, map_add]
            abel }
      refine ⟨A_t, fun y hy => ?_⟩
      ext i
      have hyH : y ∈ polyCellSet (H_of i) := (hH_spec i).2 y hy
      have hΦi : Φ_m y i = inner ℝ (W i) y + D i := hwd_eq i (H_of i) (hH_spec i).1 y hyH
      change Φ_m y i = (L y + WithLp.toLp 2 D) i
      rw [hΦi]
      rfl
    · intro t ht r hr
      rcases hCellMem t ht 0 with ⟨H₀, hH₀, hSub₀⟩
      let q_r : R3 × ℝ := ((wd 0 H₀).1, r - (wd 0 H₀).2)
      have hqr_all : q_r ∈ planes_all := by
        dsimp only [planes_all]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨H₀, hH₀, ?_⟩)
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
      rcases hSign' t ht q_r hqr_all with hle | hge
      · left
        intro y hy
        have hΦ0 := hwd_eq 0 H₀ hH₀ y (hSub₀ y hy)
        have h1 := hle y hy
        dsimp only [q_r] at h1
        linarith
      · right
        intro y hy
        have hΦ0 := hwd_eq 0 H₀ hH₀ y (hSub₀ y hy)
        have h1 := hge y hy
        dsimp only [q_r] at h1
        linarith

  
  
  
  have h_geom_noncol : ∀ (p₀ p₁ p₂ : R3) (c_lvl : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ¬ (∀ u ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3),
        u 0 = c_lvl ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀) := by
    intro p₀ p₁ p₂ c_lvl hNonCol hAll
    have hp₀ := hAll p₀ (subset_convexHull ℝ _ (Or.inl rfl))
    have hp₁ := hAll p₁ (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
    have hp₂ := hAll p₂ (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
    let u_c : R3 := (1 / 3 : ℝ) • (p₀ + p₁ + p₂)
    have huc := hAll u_c (hCentHull p₀ p₁ p₂)
    have hp₀_1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hp₀.2))
    have hp₁_1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hp₁.2))
    have hp₂_1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hp₂.2))
    have hp₀_2 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hp₀.2))
    have hp₁_2 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hp₁.2))
    have hp₂_2 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hp₂.2))
    have huc1_eq : u_c 1 = (1 / 3 : ℝ) * (p₀ 1 + p₁ 1 + p₂ 1) := by
      simp [u_c, smul_eq_mul]; ring
    have huc2_eq : u_c 2 = (1 / 3 : ℝ) * (p₀ 2 + p₁ 2 + p₂ 2) := by
      simp [u_c, smul_eq_mul]; ring
    rcases max_choice (|u_c 1 - p.1|) (|u_c 2 - p.2|) with hm1 | hm2
    · rw [hm1] at huc
      have hConst1 : ∃ q₁_star : ℝ, p₀ 1 = q₁_star ∧ p₁ 1 = q₁_star ∧ p₂ 1 = q₁_star := by
        rcases eq_or_eq_neg_of_abs_eq huc.2 with hpos | hneg
        · exact ⟨p.1 + r₀, by linarith, by linarith, by linarith⟩
        · exact ⟨p.1 - r₀, by linarith, by linarith, by linarith⟩
      rcases hConst1 with ⟨q₁_star, hq0, hq1, hq2⟩
      apply hNonCol
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨BraidClosure.mkR3 c_lvl q₁_star 0, BraidClosure.mkR3 0 0 1, fun q hq => ⟨q 2, ?_⟩⟩
      have hq_01 : q 0 = c_lvl ∧ q 1 = q₁_star := by
        rcases hq with rfl | rfl | rfl
        · exact ⟨hp₀.1, hq0⟩
        · exact ⟨hp₁.1, hq1⟩
        · exact ⟨hp₂.1, hq2⟩
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3, vadd_eq_add, hq_01.1, hq_01.2]
    · rw [hm2] at huc
      have hConst2 : ∃ q₂_star : ℝ, p₀ 2 = q₂_star ∧ p₁ 2 = q₂_star ∧ p₂ 2 = q₂_star := by
        rcases eq_or_eq_neg_of_abs_eq huc.2 with hpos | hneg
        · exact ⟨p.2 + r₀, by linarith, by linarith, by linarith⟩
        · exact ⟨p.2 - r₀, by linarith, by linarith, by linarith⟩
      rcases hConst2 with ⟨q₂_star, hq0, hq1, hq2⟩
      apply hNonCol
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨BraidClosure.mkR3 c_lvl 0 q₂_star, BraidClosure.mkR3 0 1 0, fun q hq => ⟨q 1, ?_⟩⟩
      have hq_02 : q 0 = c_lvl ∧ q 2 = q₂_star := by
        rcases hq with rfl | rfl | rfl
        · exact ⟨hp₀.1, hq0⟩
        · exact ⟨hp₁.1, hq1⟩
        · exact ⟨hp₂.1, hq2⟩
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3, vadd_eq_add, hq_02.1, hq_02.2]

  have h_geom_rays : ∀ (c_lvl : ℝ) (u_v : R3),
      u_v 0 = c_lvl →
      max (|u_v 1 - p.1|) (|u_v 2 - p.2|) = r₀ →
      ∃ d₁ d₂ : R3, ∀ w : R3, w ≠ u_v →
        (∀ u ∈ segment ℝ u_v w, u 0 = c_lvl ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀) →
        ∃ s : ℝ, 0 < s ∧ (w - u_v = s • d₁ ∨ w - u_v = s • d₂) := by
    intro c_lvl u_v huv0 huv_max
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let x_v : ℝ := u_v 1 - p.1
    let z_v : ℝ := u_v 2 - p.2
    have hxv_le : |x_v| ≤ r₀ := le_trans (le_max_left _ _) (le_of_eq huv_max)
    have hzv_le : |z_v| ≤ r₀ := le_trans (le_max_right _ _) (le_of_eq huv_max)
    have hMidExt : ∀ a b : ℝ, |a| ≤ r₀ → |b| ≤ r₀ →
        |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b| = r₀ → |a| = r₀ ∧ b = a := by
      intro a b ha hb hm
      rcases abs_le.mp ha with ⟨ha_lo, ha_hi⟩
      rcases abs_le.mp hb with ⟨hb_lo, hb_hi⟩
      rcases eq_or_eq_neg_of_abs_eq hm with hpos | hneg
      · have ha_eq : a = r₀ := by linarith
        have hb_eq : b = r₀ := by linarith
        rw [ha_eq, hb_eq, abs_of_pos hr_pos]
        exact ⟨rfl, rfl⟩
      · have ha_eq : a = -r₀ := by linarith
        have hb_eq : b = -r₀ := by linarith
        rw [ha_eq, hb_eq, abs_neg, abs_of_pos hr_pos]
        exact ⟨rfl, rfl⟩
    by_cases hA : |x_v| = r₀ ∧ |z_v| < r₀
    · refine ⟨e₂, -e₂, fun w hw_ne hSeg => ?_⟩
      have hw := hSeg w (right_mem_segment ℝ u_v w)
      let m : R3 := (1 / 2 : ℝ) • u_v + (1 / 2 : ℝ) • w
      have hm_mem : m ∈ segment ℝ u_v w := by
        rw [segment_eq_image₂]
        exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
      have hm := hSeg m hm_mem
      have hwx_le : |w 1 - p.1| ≤ r₀ := le_trans (le_max_left _ _) (le_of_eq hw.2)
      have hwz_le : |w 2 - p.2| ≤ r₀ := le_trans (le_max_right _ _) (le_of_eq hw.2)
      have hm1 : m 1 - p.1 = (1 / 2 : ℝ) * x_v + (1 / 2 : ℝ) * (w 1 - p.1) := by
        dsimp [m, x_v]; ring
      have hm2 : m 2 - p.2 = (1 / 2 : ℝ) * z_v + (1 / 2 : ℝ) * (w 2 - p.2) := by
        dsimp [m, z_v]; ring
      have hwx_eq : w 1 = u_v 1 := by
        rcases max_choice (|m 1 - p.1|) (|m 2 - p.2|) with hc1 | hc2
        · rw [hc1, hm1] at hm
          have h := (hMidExt x_v (w 1 - p.1) hxv_le hwx_le hm.2).2
          dsimp [x_v] at h; linarith
        · rw [hc2, hm2] at hm
          have h := (hMidExt z_v (w 2 - p.2) hzv_le hwz_le hm.2).1
          exfalso; linarith [hA.2]
      let Δ₂ : ℝ := w 2 - u_v 2
      have hDiff : w - u_v = Δ₂ • e₂ := by
        ext i; fin_cases i <;> simp [Δ₂, e₂, BraidClosure.mkR3, hw.1, huv0, hwx_eq]
      have hΔ₂_ne : Δ₂ ≠ 0 := by
        intro h0
        apply hw_ne
        ext i; fin_cases i <;> dsimp
        · exact hw.1.trans huv0.symm
        · exact hwx_eq
        · dsimp [Δ₂] at h0; linarith
      rcases lt_or_gt_of_ne hΔ₂_ne with hneg | hpos
      · refine ⟨-Δ₂, by linarith, Or.inr ?_⟩
        rw [hDiff]; ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3]
      · exact ⟨Δ₂, hpos, Or.inl hDiff⟩
    · by_cases hB : |x_v| < r₀ ∧ |z_v| = r₀
      · refine ⟨e₁, -e₁, fun w hw_ne hSeg => ?_⟩
        have hw := hSeg w (right_mem_segment ℝ u_v w)
        let m : R3 := (1 / 2 : ℝ) • u_v + (1 / 2 : ℝ) • w
        have hm_mem : m ∈ segment ℝ u_v w := by
          rw [segment_eq_image₂]
          exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
        have hm := hSeg m hm_mem
        have hwx_le : |w 1 - p.1| ≤ r₀ := le_trans (le_max_left _ _) (le_of_eq hw.2)
        have hwz_le : |w 2 - p.2| ≤ r₀ := le_trans (le_max_right _ _) (le_of_eq hw.2)
        have hm1 : m 1 - p.1 = (1 / 2 : ℝ) * x_v + (1 / 2 : ℝ) * (w 1 - p.1) := by
          dsimp [m, x_v]; ring
        have hm2 : m 2 - p.2 = (1 / 2 : ℝ) * z_v + (1 / 2 : ℝ) * (w 2 - p.2) := by
          dsimp [m, z_v]; ring
        have hwz_eq : w 2 = u_v 2 := by
          rcases max_choice (|m 1 - p.1|) (|m 2 - p.2|) with hc1 | hc2
          · rw [hc1, hm1] at hm
            have h := (hMidExt x_v (w 1 - p.1) hxv_le hwx_le hm.2).1
            exfalso; linarith [hB.1]
          · rw [hc2, hm2] at hm
            have h := (hMidExt z_v (w 2 - p.2) hzv_le hwz_le hm.2).2
            dsimp [z_v] at h; linarith
        let Δ₁ : ℝ := w 1 - u_v 1
        have hDiff : w - u_v = Δ₁ • e₁ := by
          ext i; fin_cases i <;> simp [Δ₁, e₁, BraidClosure.mkR3, hw.1, huv0, hwz_eq]
        have hΔ₁_ne : Δ₁ ≠ 0 := by
          intro h0
          apply hw_ne
          ext i; fin_cases i <;> dsimp
          · exact hw.1.trans huv0.symm
          · dsimp [Δ₁] at h0; linarith
          · exact hwz_eq
        rcases lt_or_gt_of_ne hΔ₁_ne with hneg | hpos
        · refine ⟨-Δ₁, by linarith, Or.inr ?_⟩
          rw [hDiff]; ext i; fin_cases i <;> simp [e₁, BraidClosure.mkR3]
        · exact ⟨Δ₁, hpos, Or.inl hDiff⟩
      · have hCorner : |x_v| = r₀ ∧ |z_v| = r₀ := by
          rcases max_choice (|x_v|) (|z_v|) with hx_max | hz_max
          · rw [hx_max] at huv_max
            refine ⟨huv_max, ?_⟩
            rcases lt_or_eq_of_le hzv_le with hlt | heq
            · exfalso; exact hA ⟨huv_max, hlt⟩
            · exact heq
          · rw [hz_max] at huv_max
            refine ⟨?_, huv_max⟩
            rcases lt_or_eq_of_le hxv_le with hlt | heq
            · exfalso; exact hB ⟨hlt, huv_max⟩
            · exact heq
        let σ₁ : ℝ := if 0 ≤ x_v then 1 else -1
        let σ₂ : ℝ := if 0 ≤ z_v then 1 else -1
        refine ⟨(-σ₂) • e₂, (-σ₁) • e₁, fun w hw_ne hSeg => ?_⟩
        have hw := hSeg w (right_mem_segment ℝ u_v w)
        let m : R3 := (1 / 2 : ℝ) • u_v + (1 / 2 : ℝ) • w
        have hm_mem : m ∈ segment ℝ u_v w := by
          rw [segment_eq_image₂]
          exact ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
        have hm := hSeg m hm_mem
        have hwx_le : |w 1 - p.1| ≤ r₀ := le_trans (le_max_left _ _) (le_of_eq hw.2)
        have hwz_le : |w 2 - p.2| ≤ r₀ := le_trans (le_max_right _ _) (le_of_eq hw.2)
        have hm1 : m 1 - p.1 = (1 / 2 : ℝ) * x_v + (1 / 2 : ℝ) * (w 1 - p.1) := by
          dsimp [m, x_v]; ring
        have hm2 : m 2 - p.2 = (1 / 2 : ℝ) * z_v + (1 / 2 : ℝ) * (w 2 - p.2) := by
          dsimp [m, z_v]; ring
        rcases max_choice (|m 1 - p.1|) (|m 2 - p.2|) with hc1 | hc2
        · rw [hc1, hm1] at hm
          have hwx_eq : w 1 = u_v 1 := by
            have h := (hMidExt x_v (w 1 - p.1) hxv_le hwx_le hm.2).2
            dsimp [x_v] at h; linarith
          let Δ₂ : ℝ := w 2 - u_v 2
          have hDiff : w - u_v = Δ₂ • e₂ := by
            ext i; fin_cases i <;> simp [Δ₂, e₂, BraidClosure.mkR3, hw.1, huv0, hwx_eq]
          have hΔ₂_ne : Δ₂ ≠ 0 := by
            intro h0; apply hw_ne; ext i; fin_cases i <;> dsimp
            · exact hw.1.trans huv0.symm
            · exact hwx_eq
            · dsimp [Δ₂] at h0; linarith
          rcases abs_le.mp hwz_le with ⟨hwz_lo, hwz_hi⟩
          by_cases hzv0 : 0 ≤ z_v
          · have hσ₂ : σ₂ = 1 := if_pos hzv0
            have hzv_val : z_v = r₀ := by
              have h := hCorner.2
              rwa [abs_of_nonneg hzv0] at h
            have hΔ₂_neg : Δ₂ < 0 := by
              have hle0 : Δ₂ ≤ 0 := by dsimp [Δ₂]; dsimp [z_v] at hzv_val; linarith
              exact lt_of_le_of_ne hle0 hΔ₂_ne
            refine ⟨-Δ₂, by linarith, Or.inl ?_⟩
            rw [hDiff, hσ₂]
            ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3]
          · have hσ₂ : σ₂ = -1 := if_neg hzv0
            have hzv_val : z_v = -r₀ := by
              have h := hCorner.2
              rw [abs_of_neg (not_le.mp hzv0)] at h
              linarith
            have hΔ₂_pos : 0 < Δ₂ := by
              have hge0 : 0 ≤ Δ₂ := by dsimp [Δ₂]; dsimp [z_v] at hzv_val; linarith
              exact lt_of_le_of_ne hge0 (Ne.symm hΔ₂_ne)
            refine ⟨Δ₂, hΔ₂_pos, Or.inl ?_⟩
            rw [hDiff, hσ₂]
            ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3]
        · rw [hc2, hm2] at hm
          have hwz_eq : w 2 = u_v 2 := by
            have h := (hMidExt z_v (w 2 - p.2) hzv_le hwz_le hm.2).2
            dsimp [z_v] at h; linarith
          let Δ₁ : ℝ := w 1 - u_v 1
          have hDiff : w - u_v = Δ₁ • e₁ := by
            ext i; fin_cases i <;> simp [Δ₁, e₁, BraidClosure.mkR3, hw.1, huv0, hwz_eq]
          have hΔ₁_ne : Δ₁ ≠ 0 := by
            intro h0; apply hw_ne; ext i; fin_cases i <;> dsimp
            · exact hw.1.trans huv0.symm
            · dsimp [Δ₁] at h0; linarith
            · exact hwz_eq
          rcases abs_le.mp hwx_le with ⟨hwx_lo, hwx_hi⟩
          by_cases hxv0 : 0 ≤ x_v
          · have hσ₁ : σ₁ = 1 := if_pos hxv0
            have hxv_val : x_v = r₀ := by
              have h := hCorner.1
              rwa [abs_of_nonneg hxv0] at h
            have hΔ₁_neg : Δ₁ < 0 := by
              have hle0 : Δ₁ ≤ 0 := by dsimp [Δ₁]; dsimp [x_v] at hxv_val; linarith
              exact lt_of_le_of_ne hle0 hΔ₁_ne
            refine ⟨-Δ₁, by linarith, Or.inr ?_⟩
            rw [hDiff, hσ₁]
            ext i; fin_cases i <;> simp [e₁, BraidClosure.mkR3]
          · have hσ₁ : σ₁ = -1 := if_neg hxv0
            have hxv_val : x_v = -r₀ := by
              have h := hCorner.1
              rw [abs_of_neg (not_le.mp hxv0)] at h
              linarith
            have hΔ₁_pos : 0 < Δ₁ := by
              have hge0 : 0 ≤ Δ₁ := by dsimp [Δ₁]; dsimp [x_v] at hxv_val; linarith
              exact lt_of_le_of_ne hge0 (Ne.symm hΔ₁_ne)
            refine ⟨Δ₁, hΔ₁_pos, Or.inr ?_⟩
            rw [hDiff, hσ₁]
            ext i; fin_cases i <;> simp [e₁, BraidClosure.mkR3]

  
  
  
  have hDirEdgesDisj : ∀ {L : List AnnTri3},
      L.Nodup → (annDirEdges L).Nodup →
      ∀ {τ₁ τ₂ : AnnTri3}, τ₁ ∈ L → τ₂ ∈ L → τ₁ ≠ τ₂ →
      ∀ {e : R3 × R3},
        e ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        e ∉ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] := by
    intro L hNodupL hNodupE
    induction L with
    | nil =>
        intro τ₁ _ h₁; cases h₁
    | cons hd tl ih =>
        rw [List.nodup_cons] at hNodupL
        have hEdgeCons :
            annDirEdges (hd :: tl) =
              [(hd.1, hd.2.1), (hd.2.1, hd.2.2), (hd.2.2, hd.1)] ++ annDirEdges tl := rfl
        rw [hEdgeCons, List.nodup_append] at hNodupE
        obtain ⟨_, hNodupTlE, hDisjHdTl⟩ := hNodupE
        intro τ₁ τ₂ h₁ h₂ hne e he₁ he₂
        rcases List.mem_cons.mp h₁ with rfl | h₁_tl
        · rcases List.mem_cons.mp h₂ with rfl | h₂_tl
          · exact hne rfl
          · exact hDisjHdTl e he₁ e (List.mem_flatMap.mpr ⟨τ₂, h₂_tl, he₂⟩) rfl
        · rcases List.mem_cons.mp h₂ with rfl | h₂_tl
          · exact hDisjHdTl e he₂ e (List.mem_flatMap.mpr ⟨τ₁, h₁_tl, he₁⟩) rfl
          · exact ih hNodupL.2 hNodupTlE h₁_tl h₂_tl hne he₁ he₂

  have h_seam_split : ∀ (r_lo c_lvl r_hi : ℝ) (S : List AnnTri3),
      r_lo < c_lvl → c_lvl < r_hi →
      IsOrientedTriSurf2 S →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_m A (annTriSet t)) →
      {z : R3 | z ∈ annSurfCarrier S ∧ r_lo ≤ Φ_m z 0 ∧ Φ_m z 0 ≤ r_hi} =
        h_tilde '' {u : R3 | r_lo ≤ u 0 ∧ u 0 ≤ r_hi ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} →
      (∀ u : R3, r_lo ≤ u 0 → u 0 ≤ r_hi →
        max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ → Φ_m (h_tilde u) = u) →
      (∀ t ∈ S, (∃ y ∈ annTriSet t, Φ_m y 0 = c_lvl) →
        ∀ y ∈ annTriSet t, r_lo ≤ Φ_m y 0 ∧ Φ_m y 0 ≤ r_hi) →
      (∀ y ∈ annBdryCarrier S, Φ_m y 0 ≠ c_lvl) →
      (∀ t ∈ S,
        (∀ y ∈ annTriSet t, Φ_m y 0 ≤ c_lvl) ∨ (∀ y ∈ annTriSet t, c_lvl ≤ Φ_m y 0)) →
      ∃ S_lo S_hi : List AnnTri3,
        (∀ t ∈ S_lo, t ∈ S) ∧
        (∀ t ∈ S_hi, t ∈ S) ∧
        IsOrientedTriSurf2 S_lo ∧
        IsOrientedTriSurf2 S_hi ∧
        annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
        annSurfCarrier S_lo = {z : R3 | z ∈ annSurfCarrier S ∧ Φ_m z 0 ≤ c_lvl} ∧
        annSurfCarrier S_hi = {z : R3 | z ∈ annSurfCarrier S ∧ c_lvl ≤ Φ_m z 0} ∧
        annBdryCarrier S_lo =
          {z : R3 | z ∈ annBdryCarrier S ∧ Φ_m z 0 < c_lvl} ∪
          h_tilde '' {u : R3 | u 0 = c_lvl ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} ∧
        annBdryCarrier S_hi =
          {z : R3 | z ∈ annBdryCarrier S ∧ c_lvl < Φ_m z 0} ∪
          h_tilde '' {u : R3 | u 0 = c_lvl ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
    intro r_lo c_lvl r_hi S hlo_lt hlvl_lt hOri hAff hStrip hColId hBuf hBdryNe hCutSign
    have hCollarPt : ∀ y ∈ annSurfCarrier S, r_lo ≤ Φ_m y 0 → Φ_m y 0 ≤ r_hi →
        h_tilde (Φ_m y) = y ∧ max (|Φ_m y 1 - p.1|) (|Φ_m y 2 - p.2|) = r₀ := by
      intro y hy h1 h2
      have hy_mem : y ∈ {z : R3 | z ∈ annSurfCarrier S ∧ r_lo ≤ Φ_m z 0 ∧ Φ_m z 0 ≤ r_hi} :=
        ⟨hy, h1, h2⟩
      rw [hStrip] at hy_mem
      rcases hy_mem with ⟨u, ⟨hu_lo, hu_hi, hu_max⟩, rfl⟩
      have hEq := hColId u hu_lo hu_hi hu_max
      rw [hEq]
      exact ⟨rfl, hu_max⟩
    have hVertInTri : ∀ v ∈ annSurfVerts S, ∀ t ∈ S, v ∈ annTriSet t →
        v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro v hv t ht hv_tri
      rcases (hMemSurfVerts S v).mp hv with ⟨t₀, ht₀, hv_t₀⟩
      have hv_inter : v ∈ annTriSet t₀ ∩ annTriSet t :=
        ⟨subset_convexHull ℝ _ hv_t₀, hv_tri⟩
      rw [hOri.2.2.2.1 t₀ ht₀ t ht] at hv_inter
      by_contra hv_not
      apply hOri.2.2.1 t₀ ht₀
      rcases hv_t₀ with h1 | h2 | h3
      · have hSub :
            (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)) ⊆
              ({t₀.2.1, t₀.2.2} : Set R3) := by
          intro z ⟨hz₀, hzt⟩
          rcases hz₀ with rfl | hz2 | hz3
          · exfalso; exact hv_not (h1 ▸ hzt)
          · exact Or.inl hz2
          · exact Or.inr hz3
        have hv_aff : t₀.1 ∈ affineSpan ℝ ({t₀.2.1, t₀.2.2} : Set R3) := by
          rw [← h1]
          exact convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
        exact collinear_triple_of_mem_affineSpan_pair hv_aff
          (subset_affineSpan ℝ _ (Or.inl rfl))
          (subset_affineSpan ℝ _ (Or.inr rfl))
      · have hSub :
            (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)) ⊆
              ({t₀.1, t₀.2.2} : Set R3) := by
          intro z ⟨hz₀, hzt⟩
          rcases hz₀ with hz1 | rfl | hz3
          · exact Or.inl hz1
          · exfalso; exact hv_not (h2 ▸ hzt)
          · exact Or.inr hz3
        have hv_aff : t₀.2.1 ∈ affineSpan ℝ ({t₀.1, t₀.2.2} : Set R3) := by
          rw [← h2]
          exact convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
        exact collinear_triple_of_mem_affineSpan_pair
          (subset_affineSpan ℝ _ (Or.inl rfl)) hv_aff
          (subset_affineSpan ℝ _ (Or.inr rfl))
      · have hSub :
            (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)) ⊆
              ({t₀.1, t₀.2.1} : Set R3) := by
          intro z ⟨hz₀, hzt⟩
          rcases hz₀ with hz1 | hz2 | rfl
          · exact Or.inl hz1
          · exact Or.inr hz2
          · exfalso; exact hv_not (h3 ▸ hzt)
        have hv_aff : t₀.2.2 ∈ affineSpan ℝ ({t₀.1, t₀.2.1} : Set R3) := by
          rw [← h3]
          exact convexHull_subset_affineSpan _ (convexHull_mono hSub hv_inter)
        exact collinear_triple_of_mem_affineSpan_pair
          (subset_affineSpan ℝ _ (Or.inl rfl))
          (subset_affineSpan ℝ _ (Or.inr rfl)) hv_aff
    have hCentNe : ∀ t ∈ S, Φ_m (triCentroid t) 0 ≠ c_lvl := by
      intro t ht hEq_c
      obtain ⟨A_t, hA_t⟩ := hAff t ht
      let ℓ_t : R3 →ᵃ[ℝ] ℝ :=
        (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3)).toAffineMap.comp A_t
      have hℓ_eq : ∀ y ∈ annTriSet t, Φ_m y 0 = ℓ_t y := by
        intro y hy
        change Φ_m y 0 = (A_t y) 0
        rw [hA_t hy]
      have hℓ_avg := hAffCentR ℓ_t t
      rw [← hℓ_eq _ (hCentMem t), ← hℓ_eq _ (hV1 t), ← hℓ_eq _ (hV2 t), ← hℓ_eq _ (hV3 t)] at hℓ_avg
      have hVertsEq : Φ_m t.1 0 = c_lvl ∧ Φ_m t.2.1 0 = c_lvl ∧ Φ_m t.2.2 0 = c_lvl := by
        rcases hCutSign t ht with hle | hge
        · have h1 := hle _ (hV1 t); have h2 := hle _ (hV2 t); have h3 := hle _ (hV3 t)
          exact ⟨by linarith, by linarith, by linarith⟩
        · have h1 := hge _ (hV1 t); have h2 := hge _ (hV2 t); have h3 := hge _ (hV3 t)
          exact ⟨by linarith, by linarith, by linarith⟩
      have hAllLvl : ∀ y ∈ annTriSet t, (A_t y) 0 = c_lvl := by
        have hConv : Convex ℝ {y : R3 | ℓ_t y = c_lvl} := by
          intro y₁ hy₁ y₂ hy₂ a b ha hb hab
          change ℓ_t y₁ = c_lvl at hy₁
          change ℓ_t y₂ = c_lvl at hy₂
          change ℓ_t (a • y₁ + b • y₂) = c_lvl
          have hb' : b = 1 - a := by linarith
          subst hb'
          rw [hAffDecompR ℓ_t] at hy₁ hy₂ ⊢
          rw [map_add, map_smul, map_smul]
          simp only [smul_eq_mul]
          have h1 : ℓ_t.linear y₁ = c_lvl - ℓ_t 0 := by linarith
          have h2 : ℓ_t.linear y₂ = c_lvl - ℓ_t 0 := by linarith
          rw [h1, h2]
          ring
        have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {y : R3 | ℓ_t y = c_lvl} := by
          intro v hv
          rcases hv with rfl | rfl | rfl
          · change ℓ_t t.1 = c_lvl; rw [← hℓ_eq _ (hV1 t)]; exact hVertsEq.1
          · change ℓ_t t.2.1 = c_lvl; rw [← hℓ_eq _ (hV2 t)]; exact hVertsEq.2.1
          · change ℓ_t t.2.2 = c_lvl; rw [← hℓ_eq _ (hV3 t)]; exact hVertsEq.2.2
        intro y hy
        exact convexHull_min hSub hConv hy
      have hBufAll := hBuf t ht ⟨triCentroid t, hCentMem t, hEq_c⟩
      have hInvAll : ∀ y ∈ annTriSet t,
          h_tilde (A_t y) = y ∧ max (|(A_t y) 1 - p.1|) (|(A_t y) 2 - p.2|) = r₀ := by
        intro y hy
        obtain ⟨hlo_y, hhi_y⟩ := hBufAll y hy
        obtain ⟨hinv_y, hmax_y⟩ := hCollarPt y ⟨t, ht, hy⟩ hlo_y hhi_y
        rw [hA_t hy] at hinv_y hmax_y
        exact ⟨hinv_y, hmax_y⟩
      have hInj_At : Set.InjOn A_t (annTriSet t) := by
        intro y₁ hy₁ y₂ hy₂ hEqA
        calc y₁ = h_tilde (A_t y₁) := (hInvAll y₁ hy₁).1.symm
          _ = h_tilde (A_t y₂) := by rw [hEqA]
          _ = y₂ := (hInvAll y₂ hy₂).1
      have hNonColA : ¬ Collinear ℝ ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) :=
        _hPush.1 t.1 t.2.1 t.2.2 A_t (hOri.2.2.1 t ht) hInj_At
      refine h_geom_noncol (A_t t.1) (A_t t.2.1) (A_t t.2.2) c_lvl hNonColA (fun u hu => ?_)
      have hImgEq :
          ({A_t t.1, A_t t.2.1, A_t t.2.2} : Set R3) = A_t '' ({t.1, t.2.1, t.2.2} : Set R3) := by
        rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      rw [hImgEq, ← AffineMap.image_convexHull] at hu
      rcases hu with ⟨y, hy, rfl⟩
      exact ⟨hAllLvl y hy, (hInvAll y hy).2⟩
    let P : AnnTri3 → Bool := fun t => @decide (Φ_m (triCentroid t) 0 < c_lvl) (Classical.propDecidable _)
    have hP_true : ∀ t ∈ S, P t = true ↔ ∀ y ∈ annTriSet t, Φ_m y 0 ≤ c_lvl := by
      intro t ht
      dsimp only [P]
      rw [decide_eq_true_iff]
      constructor
      · intro hlt
        rcases hCutSign t ht with hle | hge
        · exact hle
        · exfalso; linarith [hge _ (hCentMem t)]
      · intro hle
        exact lt_of_le_of_ne (hle _ (hCentMem t)) (hCentNe t ht)
    have hP_false : ∀ t ∈ S, P t = false ↔ ∀ y ∈ annTriSet t, c_lvl ≤ Φ_m y 0 := by
      intro t ht
      dsimp only [P]
      rw [decide_eq_false_iff_not, not_lt]
      constructor
      · intro hge_c
        have hgt : c_lvl < Φ_m (triCentroid t) 0 :=
          lt_of_le_of_ne hge_c (Ne.symm (hCentNe t ht))
        rcases hCutSign t ht with hle | hge
        · exfalso; linarith [hle _ (hCentMem t)]
        · exact hge
      · intro hge
        exact hge _ (hCentMem t)
    have hFans : ∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂) := by
      intro v _hv ⟨t₁, ht₁S, hv₁, hPt₁⟩ ⟨t₂, ht₂S, hv₂, hPt₂⟩
      have hv_le : Φ_m v 0 ≤ c_lvl := (hP_true t₁ ht₁S).mp hPt₁ v (subset_convexHull ℝ _ hv₁)
      have hv_ge : c_lvl ≤ Φ_m v 0 := (hP_false t₂ ht₂S).mp hPt₂ v (subset_convexHull ℝ _ hv₂)
      have hΦv0 : Φ_m v 0 = c_lvl := le_antisymm hv_le hv_ge
      refine ⟨fun w hw => hBdryNe v ⟨(v, w), hw, left_mem_segment ℝ v w⟩ hΦv0, ?_⟩
      obtain ⟨hlo_v, hhi_v⟩ := hBuf t₁ ht₁S ⟨v, subset_convexHull ℝ _ hv₁, hΦv0⟩ v
        (subset_convexHull ℝ _ hv₁)
      obtain ⟨hinv_v, hmax_v⟩ := hCollarPt v ⟨t₁, ht₁S, subset_convexHull ℝ _ hv₁⟩ hlo_v hhi_v
      let u_v : R3 := Φ_m v
      obtain ⟨d₁, d₂, hd_rays⟩ := h_geom_rays c_lvl u_v hΦv0 hmax_v
      let IsMixedNbr : R3 → Prop := fun x =>
        x ≠ v ∧
        (∃ τ₁ ∈ S, v ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∧
          x ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∧ P τ₁ = true) ∧
        (∃ τ₂ ∈ S, v ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∧
          x ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∧ P τ₂ = false)
      have hMixedProps : ∀ x : R3, IsMixedNbr x →
          x ∈ annSurfVerts S ∧ h_tilde (Φ_m x) = x ∧
          ∃ s : ℝ, 0 < s ∧ (Φ_m x - u_v = s • d₁ ∨ Φ_m x - u_v = s • d₂) := by
        intro x ⟨hx_ne, ⟨τ₁, hτ₁S, hv_τ₁, hx_τ₁, hPτ₁⟩, ⟨τ₂, hτ₂S, _, hx_τ₂, hPτ₂⟩⟩
        have hx_verts : x ∈ annSurfVerts S :=
          (hMemSurfVerts S x).mpr ⟨τ₁, hτ₁S, hx_τ₁⟩
        have hx_le : Φ_m x 0 ≤ c_lvl := (hP_true τ₁ hτ₁S).mp hPτ₁ x (subset_convexHull ℝ _ hx_τ₁)
        have hx_ge : c_lvl ≤ Φ_m x 0 := (hP_false τ₂ hτ₂S).mp hPτ₂ x (subset_convexHull ℝ _ hx_τ₂)
        have hΦx0 : Φ_m x 0 = c_lvl := le_antisymm hx_le hx_ge
        have hBufτ₁ := hBuf τ₁ hτ₁S ⟨v, subset_convexHull ℝ _ hv_τ₁, hΦv0⟩
        have hColτ₁ : ∀ y ∈ annTriSet τ₁,
            h_tilde (Φ_m y) = y ∧ max (|Φ_m y 1 - p.1|) (|Φ_m y 2 - p.2|) = r₀ :=
          fun y hy => hCollarPt y ⟨τ₁, hτ₁S, hy⟩ (hBufτ₁ y hy).1 (hBufτ₁ y hy).2
        have hinv_x : h_tilde (Φ_m x) = x := (hColτ₁ x (subset_convexHull ℝ _ hx_τ₁)).1
        have hΦx_ne : Φ_m x ≠ u_v := by
          intro hEq
          apply hx_ne
          calc x = h_tilde (Φ_m x) := hinv_x.symm
            _ = h_tilde u_v := by rw [hEq]
            _ = v := hinv_v
        obtain ⟨A₁, hA₁⟩ := hAff τ₁ hτ₁S
        have hSegQ : ∀ u ∈ segment ℝ u_v (Φ_m x),
            u 0 = c_lvl ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ := by
          intro u hu
          rw [segment_eq_image₂] at hu
          rcases hu with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
          dsimp only at ha hb hab ⊢
          let y : R3 := a • v + b • x
          have hy_tri : y ∈ annTriSet τ₁ :=
            (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv_τ₁)
              (subset_convexHull ℝ _ hx_τ₁) (a := a) (b := b) ha hb hab
          have hy_A : Φ_m y = a • u_v + b • Φ_m x := by
            rw [hA₁ hy_tri, hAffComb3 A₁ a b v x hab,
              ← hA₁ (subset_convexHull ℝ _ hv_τ₁), ← hA₁ (subset_convexHull ℝ _ hx_τ₁)]
          rw [← hy_A]
          refine ⟨?_, (hColτ₁ y hy_tri).2⟩
          rw [hy_A]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [u_v]
          rw [hΦv0, hΦx0]
          calc a * c_lvl + b * c_lvl = (a + b) * c_lvl := by ring
            _ = 1 * c_lvl := by rw [hab]
            _ = c_lvl := one_mul c_lvl
        exact ⟨hx_verts, hinv_x, hd_rays (Φ_m x) hΦx_ne hSegQ⟩
      have hSameRayAsym : ∀ (d : R3) (x x' : R3) (s s' : ℝ),
          IsMixedNbr x → IsMixedNbr x' →
          0 < s → 0 < s' → s ≤ s' →
          Φ_m x - u_v = s • d → Φ_m x' - u_v = s' • d → x = x' := by
        intro d x x' s s' hMx hMx' hs hs' hss' hRay_x hRay_x'
        obtain ⟨hx_verts, hinv_x, _⟩ := hMixedProps x hMx
        obtain ⟨τ₁', hτ₁'S, hv_τ₁', hx'_τ₁', _⟩ := hMx'.2.1
        have hBufτ' := hBuf τ₁' hτ₁'S ⟨v, subset_convexHull ℝ _ hv_τ₁', hΦv0⟩
        obtain ⟨A', hA'⟩ := hAff τ₁' hτ₁'S
        let α : ℝ := s / s'
        have hα0 : 0 ≤ α := div_nonneg (le_of_lt hs) (le_of_lt hs')
        have hα1 : α ≤ 1 := (div_le_one hs').mpr hss'
        let y₀ : R3 := (1 - α) • v + α • x'
        have hy₀_tri : y₀ ∈ annTriSet τ₁' :=
          (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv_τ₁')
            (subset_convexHull ℝ _ hx'_τ₁') (a := 1 - α) (b := α)
            (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
        have hΦy₀ : Φ_m y₀ = Φ_m x := by
          have hComb : Φ_m y₀ = (1 - α) • u_v + α • Φ_m x' := by
            rw [hA' hy₀_tri, hAffComb3 A' (1 - α) α v x' (sub_add_cancel 1 α),
              ← hA' (subset_convexHull ℝ _ hv_τ₁'), ← hA' (subset_convexHull ℝ _ hx'_τ₁')]
          have hs_mul : α * s' = s := div_mul_cancel₀ s (ne_of_gt hs')
          rw [hComb]
          ext i
          have hx_i : Φ_m x i - u_v i = s * d i := by
            simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun z : R3 => z i) hRay_x
          have hx'_i : Φ_m x' i - u_v i = s' * d i := by
            simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun z : R3 => z i) hRay_x'
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc (1 - α) * u_v i + α * Φ_m x' i
              = u_v i + α * (Φ_m x' i - u_v i) := by ring
            _ = u_v i + α * (s' * d i) := by rw [hx'_i]
            _ = u_v i + (α * s') * d i := by ring
            _ = u_v i + s * d i := by rw [hs_mul]
            _ = Φ_m x i := by linarith
        have hinv_y₀ : h_tilde (Φ_m y₀) = y₀ :=
          (hCollarPt y₀ ⟨τ₁', hτ₁'S, hy₀_tri⟩ (hBufτ' y₀ hy₀_tri).1 (hBufτ' y₀ hy₀_tri).2).1
        have hy₀_eq_x : y₀ = x := by
          calc y₀ = h_tilde (Φ_m y₀) := hinv_y₀.symm
            _ = h_tilde (Φ_m x) := by rw [hΦy₀]
            _ = x := hinv_x
        have hx_τ₁' : x ∈ ({τ₁'.1, τ₁'.2.1, τ₁'.2.2} : Set R3) :=
          hVertInTri x hx_verts τ₁' hτ₁'S (hy₀_eq_x ▸ hy₀_tri)
        by_contra hne_xx'
        have hx_ne_v : x ≠ v := hMx.1
        have hx'_ne_v : x' ≠ v := hMx'.1
        have hx_aff : x ∈ affineSpan ℝ ({v, x'} : Set R3) := by
          rw [← hy₀_eq_x]
          let S_vx : Set R3 := {v, x'}
          refine convexHull_subset_affineSpan S_vx ?_
          exact (convex_convexHull ℝ S_vx)
            (subset_convexHull ℝ S_vx (Or.inl rfl))
            (subset_convexHull ℝ S_vx (Or.inr rfl))
            (a := 1 - α) (b := α)
            (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
        have hSubV : ({τ₁'.1, τ₁'.2.1, τ₁'.2.2} : Set R3) ⊆ affineSpan ℝ ({v, x'} : Set R3) := by
          have hv_aff : v ∈ affineSpan ℝ ({v, x'} : Set R3) := subset_affineSpan ℝ _ (Or.inl rfl)
          have hx'_aff : x' ∈ affineSpan ℝ ({v, x'} : Set R3) := subset_affineSpan ℝ _ (Or.inr rfl)
          have hAllIn : ({τ₁'.1, τ₁'.2.1, τ₁'.2.2} : Set R3) ⊆ ({v, x', x} : Set R3) := by
            intro q hq
            rcases hv_τ₁' with hv1 | hv2 | hv3 <;>
            rcases hx'_τ₁' with hx'1 | hx'2 | hx'3 <;>
            rcases hx_τ₁' with hx1 | hx2 | hx3
            all_goals
              try (exfalso; exact hx'_ne_v (hx'1.trans hv1.symm))
              try (exfalso; exact hx'_ne_v (hx'2.trans hv2.symm))
              try (exfalso; exact hx'_ne_v (hx'3.trans hv3.symm))
              try (exfalso; exact hx_ne_v (hx1.trans hv1.symm))
              try (exfalso; exact hx_ne_v (hx2.trans hv2.symm))
              try (exfalso; exact hx_ne_v (hx3.trans hv3.symm))
              try (exfalso; exact hne_xx' (hx1.trans hx'1.symm))
              try (exfalso; exact hne_xx' (hx2.trans hx'2.symm))
              try (exfalso; exact hne_xx' (hx3.trans hx'3.symm))
            all_goals
              rcases hq with rfl | rfl | rfl
              all_goals
                first
                | exact Or.inl hv1.symm
                | exact Or.inl hv2.symm
                | exact Or.inl hv3.symm
                | exact Or.inr (Or.inl hx'1.symm)
                | exact Or.inr (Or.inl hx'2.symm)
                | exact Or.inr (Or.inl hx'3.symm)
                | exact Or.inr (Or.inr hx1.symm)
                | exact Or.inr (Or.inr hx2.symm)
                | exact Or.inr (Or.inr hx3.symm)
          intro q hq
          rcases hAllIn hq with rfl | rfl | rfl
          · exact hv_aff
          · exact hx'_aff
          · exact hx_aff
        exact hOri.2.2.1 τ₁' hτ₁'S
          (collinear_triple_of_mem_affineSpan_pair
            (hSubV (Or.inl rfl))
            (hSubV (Or.inr (Or.inl rfl)))
            (hSubV (Or.inr (Or.inr rfl))))
      have hSameRay : ∀ (d : R3) (x x' : R3) (s s' : ℝ),
          IsMixedNbr x → IsMixedNbr x' →
          0 < s → 0 < s' →
          Φ_m x - u_v = s • d → Φ_m x' - u_v = s' • d → x = x' := by
        intro d x x' s s' hMx hMx' hs hs' hRx hRx'
        rcases le_total s s' with hle | hge
        · exact hSameRayAsym d x x' s s' hMx hMx' hs hs' hle hRx hRx'
        · exact (hSameRayAsym d x' x s' s hMx' hMx hs' hs hge hRx' hRx).symm
      let u₁ : R3 :=
        if h₁ : ∃ x : R3, IsMixedNbr x ∧ ∃ s : ℝ, 0 < s ∧ Φ_m x - u_v = s • d₁ then
          Classical.choose h₁
        else v
      let u₂ : R3 :=
        if h₂ : ∃ x : R3, IsMixedNbr x ∧ ∃ s : ℝ, 0 < s ∧ Φ_m x - u_v = s • d₂ then
          Classical.choose h₂
        else v
      refine ⟨u₁, u₂, fun x hx_ne hτ₁ hτ₂ => ?_⟩
      have hMx : IsMixedNbr x := ⟨hx_ne, hτ₁, hτ₂⟩
      obtain ⟨_, _, s, hs, hRay⟩ := hMixedProps x hMx
      rcases hRay with hR1 | hR2
      · left
        have hex₁ : ∃ y : R3, IsMixedNbr y ∧ ∃ s' : ℝ, 0 < s' ∧ Φ_m y - u_v = s' • d₁ :=
          ⟨x, hMx, s, hs, hR1⟩
        dsimp only [u₁]
        rw [dif_pos hex₁]
        obtain ⟨hMy, s', hs', hRy⟩ := Classical.choose_spec hex₁
        exact hSameRay d₁ x (Classical.choose hex₁) s s' hMx hMy hs hs' hR1 hRy
      · right
        have hex₂ : ∃ y : R3, IsMixedNbr y ∧ ∃ s' : ℝ, 0 < s' ∧ Φ_m y - u_v = s' • d₂ :=
          ⟨x, hMx, s, hs, hR2⟩
        dsimp only [u₂]
        rw [dif_pos hex₂]
        obtain ⟨hMy, s', hs', hRy⟩ := Classical.choose_spec hex₂
        exact hSameRay d₂ x (Classical.choose hex₂) s s' hMx hMy hs hs' hR2 hRy
    obtain ⟨hOri_lo, hOri_hi, hChi_eq, hSeamOut, hBdryLo, hBdryHi⟩ := _hPartChi S P hOri hFans
    let S_lo := S.filter (fun t => P t)
    let S_hi := S.filter (fun t => !P t)
    let B_seam : Set R3 :=
      h_tilde '' {u : R3 | u 0 = c_lvl ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀}
    have hStrictLo : ∀ z ∈ annSurfCarrier S, Φ_m z 0 < c_lvl → z ∈ annSurfCarrier S_lo := by
      rintro z ⟨t, htS, hzt⟩ hlt
      refine ⟨t, List.mem_filter.mpr ⟨htS, ?_⟩, hzt⟩
      cases hP : P t with
      | false => exfalso; linarith [(hP_false t htS).mp hP z hzt]
      | true => rfl
    have hStrictHi : ∀ z ∈ annSurfCarrier S, c_lvl < Φ_m z 0 → z ∈ annSurfCarrier S_hi := by
      rintro z ⟨t, htS, hzt⟩ hgt
      refine ⟨t, List.mem_filter.mpr ⟨htS, ?_⟩, hzt⟩
      cases hP : P t with
      | false => rfl
      | true => exfalso; linarith [(hP_true t htS).mp hP z hzt]
    have hSeamInCar : B_seam ⊆ annSurfCarrier S_lo ∧ B_seam ⊆ annSurfCarrier S_hi := by
      have hPtBoth : ∀ u : R3, u 0 = c_lvl → max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ →
          h_tilde u ∈ annSurfCarrier S_lo ∧ h_tilde u ∈ annSurfCarrier S_hi := by
        intro u hu0 humax
        let γ : ℝ → R3 := fun r => h_tilde (BraidClosure.mkR3 r (u 1) (u 2))
        have hγ_lvl : γ c_lvl = h_tilde u := by
          apply congr_arg h_tilde
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, hu0]
        have hCont_γ : Continuous γ := by
          refine hCont_ht.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
          fin_cases i <;> dsimp
          · exact continuous_id
          · exact continuous_const
          · exact continuous_const
        have hγ_strip : ∀ r : ℝ, r_lo ≤ r → r ≤ r_hi →
            γ r ∈ annSurfCarrier S ∧ Φ_m (γ r) 0 = r := by
          intro r hr1 hr2
          let u_r : R3 := BraidClosure.mkR3 r (u 1) (u 2)
          have hur0 : u_r 0 = r := hmk0 r (u 1) (u 2)
          have hur_max : max (|u_r 1 - p.1|) (|u_r 2 - p.2|) = r₀ := by
            rw [hmk1, hmk2]; exact humax
          have hmem : h_tilde u_r ∈
              h_tilde '' {x : R3 | r_lo ≤ x 0 ∧ x 0 ≤ r_hi ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} :=
            ⟨u_r, ⟨hur0.symm ▸ hr1, hur0.symm ▸ hr2, hur_max⟩, rfl⟩
          rw [← hStrip] at hmem
          have hId := hColId u_r (hur0.symm ▸ hr1) (hur0.symm ▸ hr2) hur_max
          exact ⟨hmem.1, by change Φ_m (h_tilde u_r) 0 = r; rw [hId, hur0]⟩
        constructor
        · by_contra hNotLo
          have hOpen : IsOpen (γ ⁻¹' (annSurfCarrier S_lo)ᶜ) :=
            (hClosedCarrier S_lo).isOpen_compl.preimage hCont_γ
          have hMem_c : c_lvl ∈ γ ⁻¹' (annSurfCarrier S_lo)ᶜ := by
            change γ c_lvl ∉ annSurfCarrier S_lo
            rwa [hγ_lvl]
          obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen c_lvl hMem_c
          let r' : ℝ := max r_lo (c_lvl - δ / 2)
          have hr'_lo : r_lo ≤ r' := le_max_left _ _
          have hr'_lt : r' < c_lvl := max_lt hlo_lt (by linarith)
          have hr'_hi : r' ≤ r_hi := le_of_lt (lt_trans hr'_lt hlvl_lt)
          have hr'_dist : dist r' c_lvl < δ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have hge : c_lvl - δ / 2 ≤ r' := le_max_right _ _
            linarith
          have hNot_r' : γ r' ∉ annSurfCarrier S_lo := hBall hr'_dist
          obtain ⟨hCar_r', hΦ_r'⟩ := hγ_strip r' hr'_lo hr'_hi
          exact hNot_r' (hStrictLo (γ r') hCar_r' (by linarith))
        · by_contra hNotHi
          have hOpen : IsOpen (γ ⁻¹' (annSurfCarrier S_hi)ᶜ) :=
            (hClosedCarrier S_hi).isOpen_compl.preimage hCont_γ
          have hMem_c : c_lvl ∈ γ ⁻¹' (annSurfCarrier S_hi)ᶜ := by
            change γ c_lvl ∉ annSurfCarrier S_hi
            rwa [hγ_lvl]
          obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen c_lvl hMem_c
          let r' : ℝ := min r_hi (c_lvl + δ / 2)
          have hr'_hi : r' ≤ r_hi := min_le_left _ _
          have hr'_gt : c_lvl < r' := lt_min hlvl_lt (by linarith)
          have hr'_lo : r_lo ≤ r' := le_of_lt (lt_trans hlo_lt hr'_gt)
          have hr'_dist : dist r' c_lvl < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have hle : r' ≤ c_lvl + δ / 2 := min_le_right _ _
            linarith
          have hNot_r' : γ r' ∉ annSurfCarrier S_hi := hBall hr'_dist
          obtain ⟨hCar_r', hΦ_r'⟩ := hγ_strip r' hr'_lo hr'_hi
          exact hNot_r' (hStrictHi (γ r') hCar_r' (by linarith))
      exact ⟨by rintro _ ⟨u, ⟨hu0, humax⟩, rfl⟩; exact (hPtBoth u hu0 humax).1,
             by rintro _ ⟨u, ⟨hu0, humax⟩, rfl⟩; exact (hPtBoth u hu0 humax).2⟩
    have hCarLo : annSurfCarrier S_lo = {z : R3 | z ∈ annSurfCarrier S ∧ Φ_m z 0 ≤ c_lvl} := by
      ext z; constructor
      · rintro ⟨t, ht_lo, hzt⟩
        obtain ⟨htS, hPt⟩ := List.mem_filter.mp ht_lo
        exact ⟨⟨t, htS, hzt⟩, (hP_true t htS).mp hPt z hzt⟩
      · rintro ⟨hzS, hz_le⟩
        rcases lt_or_eq_of_le hz_le with hlt | heq
        · exact hStrictLo z hzS hlt
        · obtain ⟨hinv_z, hmax_z⟩ :=
            hCollarPt z hzS (by linarith) (by linarith)
          exact hSeamInCar.1 ⟨Φ_m z, ⟨heq, hmax_z⟩, hinv_z⟩
    have hCarHi : annSurfCarrier S_hi = {z : R3 | z ∈ annSurfCarrier S ∧ c_lvl ≤ Φ_m z 0} := by
      ext z; constructor
      · rintro ⟨t, ht_hi, hzt⟩
        obtain ⟨htS, hPt⟩ := List.mem_filter.mp ht_hi
        have hPf : P t = false := by simpa using hPt
        exact ⟨⟨t, htS, hzt⟩, (hP_false t htS).mp hPf z hzt⟩
      · rintro ⟨hzS, hz_ge⟩
        rcases lt_or_eq_of_le hz_ge with hgt | heq
        · exact hStrictHi z hzS hgt
        · obtain ⟨hinv_z, hmax_z⟩ :=
            hCollarPt z hzS (by linarith) (by linarith)
          exact hSeamInCar.2 ⟨Φ_m z, ⟨heq.symm, hmax_z⟩, hinv_z⟩
    have hSeamInBdry : B_seam ⊆ annBdryCarrier S_lo ∧ B_seam ⊆ annBdryCarrier S_hi := by
      have hBoth : ∀ y ∈ B_seam, y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
        intro y hy
        obtain ⟨t₁, ht₁_lo, hy₁⟩ := hSeamInCar.1 hy
        obtain ⟨t₂, ht₂_hi, hy₂⟩ := hSeamInCar.2 hy
        obtain ⟨ht₁S, hPt₁⟩ := List.mem_filter.mp ht₁_lo
        obtain ⟨ht₂S, hPt₂_neg⟩ := List.mem_filter.mp ht₂_hi
        have hPt₂ : P t₂ = false := by simpa using hPt₂_neg
        have ht_ne : t₁ ≠ t₂ := by
          intro hEq; rw [hEq, hPt₂] at hPt₁; exact Bool.false_ne_true hPt₁
        have hy_inter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
        rw [hOri.2.2.2.1 t₁ ht₁S t₂ ht₂S] at hy_inter
        let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
        let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
        have hNonCol₁ := hOri.2.2.1 t₁ ht₁S
        have hne12 : t₁.1 ≠ t₁.2.1 := by
          intro hEq; apply hNonCol₁
          have hPair : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ ({t₁.2.1, t₁.2.2} : Set R3) := by
            intro q hq; rcases hq with rfl | hq2 | hq3
            · exact Or.inl hEq
            · exact Or.inl hq2
            · exact Or.inr hq3
          exact (collinear_pair ℝ t₁.2.1 t₁.2.2).subset hPair
        have hne23 : t₁.2.1 ≠ t₁.2.2 := by
          intro hEq; apply hNonCol₁
          have hPair : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ ({t₁.1, t₁.2.2} : Set R3) := by
            intro q hq; rcases hq with hq1 | rfl | hq3
            · exact Or.inl hq1
            · exact Or.inr hEq
            · exact Or.inr hq3
          exact (collinear_pair ℝ t₁.1 t₁.2.2).subset hPair
        have hne31 : t₁.2.2 ≠ t₁.1 := by
          intro hEq; apply hNonCol₁
          have hPair : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ ({t₁.1, t₁.2.1} : Set R3) := by
            intro q hq; rcases hq with hq1 | hq2 | rfl
            · exact Or.inl hq1
            · exact Or.inr hq2
            · exact Or.inl hEq
          exact (collinear_pair ℝ t₁.1 t₁.2.1).subset hPair
        have hSingleCase : ∀ v : R3, v ∈ V₁ → v ∈ V₂ → V₁ ∩ V₂ = ({v} : Set R3) →
            y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
          intro v hv₁ hv₂ hI
          have hy_eq : y = v := by
            change y ∈ convexHull ℝ (V₁ ∩ V₂) at hy_inter
            rw [hI, convexHull_singleton] at hy_inter
            exact hy_inter
          have hv_lo : v ∈ annSurfVerts S_lo :=
            (hMemSurfVerts S_lo v).mpr ⟨t₁, ht₁_lo, hv₁⟩
          have hv_hi : v ∈ annSurfVerts S_hi :=
            (hMemSurfVerts S_hi v).mpr ⟨t₂, ht₂_hi, hv₂⟩
          obtain ⟨x, hx_lo, hx_hi⟩ := hSeamOut v hv_lo hv_hi
          have hb_lo : (v, x) ∈ annBdryEdges S_lo :=
            (hBdryLo (v, x)).mpr (Or.inr ⟨hx_lo, hx_hi⟩)
          have hb_hi : (x, v) ∈ annBdryEdges S_hi :=
            (hBdryHi (x, v)).mpr (Or.inr ⟨hx_hi, hx_lo⟩)
          rw [hy_eq]
          exact ⟨⟨(v, x), hb_lo, left_mem_segment ℝ v x⟩,
                 ⟨(x, v), hb_hi, right_mem_segment ℝ x v⟩⟩
        have hEdgeCase : ∀ q₁ q₂ : R3, q₁ ≠ q₂ →
            (q₁, q₂) ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
            q₁ ∈ V₂ → q₂ ∈ V₂ → V₁ ∩ V₂ = ({q₁, q₂} : Set R3) →
            y ∈ annBdryCarrier S_lo ∧ y ∈ annBdryCarrier S_hi := by
          intro q₁ q₂ hne_q he₁ hq₁₂ hq₂₂ hI
          have he_lo : (q₁, q₂) ∈ annDirEdges S_lo :=
            List.mem_flatMap.mpr ⟨t₁, ht₁_lo, he₁⟩
          have hNotFwd : (q₁, q₂) ∉ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] :=
            hDirEdgesDisj hOri.1 hOri.2.1 ht₁S ht₂S ht_ne he₁
          have he_rev_t₂ : (q₂, q₁) ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
            rcases hq₁₂ with rfl | rfl | rfl <;> rcases hq₂₂ with h1 | h2 | h3
            · exfalso; exact hne_q h1.symm
            · exfalso; exact hNotFwd (by rw [h2]; simp)
            · rw [h3]; simp
            · rw [h1]; simp
            · exfalso; exact hne_q h2.symm
            · exfalso; exact hNotFwd (by rw [h3]; simp)
            · exfalso; exact hNotFwd (by rw [h1]; simp)
            · rw [h2]; simp
            · exfalso; exact hne_q h3.symm
          have he_hi : (q₂, q₁) ∈ annDirEdges S_hi :=
            List.mem_flatMap.mpr ⟨t₂, ht₂_hi, he_rev_t₂⟩
          have hb_lo : (q₁, q₂) ∈ annBdryEdges S_lo :=
            (hBdryLo (q₁, q₂)).mpr (Or.inr ⟨he_lo, he_hi⟩)
          have hb_hi : (q₂, q₁) ∈ annBdryEdges S_hi :=
            (hBdryHi (q₂, q₁)).mpr (Or.inr ⟨he_hi, he_lo⟩)
          have hy_seg : y ∈ segment ℝ q₁ q₂ := by
            change y ∈ convexHull ℝ (V₁ ∩ V₂) at hy_inter
            rwa [hI, convexHull_pair] at hy_inter
          exact ⟨⟨(q₁, q₂), hb_lo, hy_seg⟩,
                 ⟨(q₂, q₁), hb_hi, by rwa [segment_symm]⟩⟩
        by_cases hm1 : t₁.1 ∈ V₂ <;> by_cases hm2 : t₁.2.1 ∈ V₂ <;> by_cases hm3 : t₁.2.2 ∈ V₂
        · exfalso
          have h1 : Φ_m t₁.1 0 = c_lvl := le_antisymm
            ((hP_true t₁ ht₁S).mp hPt₁ _ (hV1 t₁))
            ((hP_false t₂ ht₂S).mp hPt₂ _ (subset_convexHull ℝ _ hm1))
          have h2 : Φ_m t₁.2.1 0 = c_lvl := le_antisymm
            ((hP_true t₁ ht₁S).mp hPt₁ _ (hV2 t₁))
            ((hP_false t₂ ht₂S).mp hPt₂ _ (subset_convexHull ℝ _ hm2))
          have h3 : Φ_m t₁.2.2 0 = c_lvl := le_antisymm
            ((hP_true t₁ ht₁S).mp hPt₁ _ (hV3 t₁))
            ((hP_false t₂ ht₂S).mp hPt₂ _ (subset_convexHull ℝ _ hm3))
          obtain ⟨A₁, hA₁⟩ := hAff t₁ ht₁S
          let ℓ₁ : R3 →ᵃ[ℝ] ℝ :=
            (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3)).toAffineMap.comp A₁
          have hAvg := hAffCentR ℓ₁ t₁
          have hEqℓ : ∀ z ∈ annTriSet t₁, ℓ₁ z = Φ_m z 0 := by
            intro z hz; change (A₁ z) 0 = Φ_m z 0; rw [hA₁ hz]
          rw [hEqℓ _ (hCentMem t₁), hEqℓ _ (hV1 t₁), hEqℓ _ (hV2 t₁), hEqℓ _ (hV3 t₁),
              h1, h2, h3] at hAvg
          exact hCentNe t₁ ht₁S (by linarith)
        · refine hEdgeCase t₁.1 t₁.2.1 hne12 (by simp) hm1 hm2 ?_
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, V₁]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; exact hm3 hz2
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hm1⟩
            · exact ⟨Or.inr (Or.inl rfl), hm2⟩
        · refine hEdgeCase t₁.2.2 t₁.1 hne31 (by simp) hm3 hm1 ?_
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, V₁]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exact Or.inr rfl
            · exfalso; exact hm2 hz2
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), hm3⟩
            · exact ⟨Or.inl rfl, hm1⟩
        · refine hSingleCase t₁.1 (Or.inl rfl) hm1 ?_
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, V₁]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · rfl
            · exfalso; exact hm2 hz2
            · exfalso; exact hm3 hz2
          · rintro rfl; exact ⟨Or.inl rfl, hm1⟩
        · refine hEdgeCase t₁.2.1 t₁.2.2 hne23 (by simp) hm2 hm3 ?_
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, V₁]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exfalso; exact hm1 hz2
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hm2⟩
            · exact ⟨Or.inr (Or.inr rfl), hm3⟩
        · refine hSingleCase t₁.2.1 (Or.inr (Or.inl rfl)) hm2 ?_
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, V₁]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exfalso; exact hm1 hz2
            · rfl
            · exfalso; exact hm3 hz2
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hm2⟩
        · refine hSingleCase t₁.2.2 (Or.inr (Or.inr rfl)) hm3 ?_
          ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, V₁]
          constructor
          · rintro ⟨rfl | rfl | rfl, hz2⟩
            · exfalso; exact hm1 hz2
            · exfalso; exact hm2 hz2
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hm3⟩
        · exfalso
          have hEmpty : V₁ ∩ V₂ = ∅ := by
            ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and, V₁]
            rintro (rfl | rfl | rfl)
            · exact hm1
            · exact hm2
            · exact hm3
          change y ∈ convexHull ℝ (V₁ ∩ V₂) at hy_inter
          rw [hEmpty, convexHull_empty] at hy_inter
          exact hy_inter
      exact ⟨fun y hy => (hBoth y hy).1, fun y hy => (hBoth y hy).2⟩
    have hDirSegInTri : ∀ {L : List AnnTri3} {e : R3 × R3} {z : R3},
        e ∈ annDirEdges L → z ∈ segment ℝ e.1 e.2 →
        ∃ t ∈ L, z ∈ annTriSet t := by
      intro L e z he hz
      unfold annDirEdges at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨t, ht, he_t⟩
      refine ⟨t, ht, ?_⟩
      rw [← convexHull_pair] at hz
      refine convexHull_mono ?_ hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      intro q hq
      rcases he_t with rfl | rfl | rfl <;> rcases hq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    have hBdryLoEq :
        annBdryCarrier S_lo =
          {z : R3 | z ∈ annBdryCarrier S ∧ Φ_m z 0 < c_lvl} ∪ B_seam := by
      ext z; constructor
      · rintro ⟨e, he_bdry, hz_seg⟩
        rcases (hBdryLo e).mp he_bdry with ⟨heS, he_lo⟩ | ⟨he_lo, he_hi⟩
        · obtain ⟨t₁, ht₁_lo, hzt₁⟩ := hDirSegInTri he_lo hz_seg
          obtain ⟨ht₁S, hPt₁⟩ := List.mem_filter.mp ht₁_lo
          have hz_le := (hP_true t₁ ht₁S).mp hPt₁ z hzt₁
          have hz_ne := hBdryNe z ⟨e, heS, hz_seg⟩
          exact Or.inl ⟨⟨e, heS, hz_seg⟩, lt_of_le_of_ne hz_le hz_ne⟩
        · obtain ⟨t₁, ht₁_lo, hzt₁⟩ := hDirSegInTri he_lo hz_seg
          obtain ⟨ht₁S, hPt₁⟩ := List.mem_filter.mp ht₁_lo
          have hz_seg_rev : z ∈ segment ℝ e.2 e.1 := by rwa [segment_symm]
          obtain ⟨t₂, ht₂_hi, hzt₂⟩ := hDirSegInTri he_hi hz_seg_rev
          obtain ⟨ht₂S, hPt₂_neg⟩ := List.mem_filter.mp ht₂_hi
          have hPt₂ : P t₂ = false := by simpa using hPt₂_neg
          have hz_eq : Φ_m z 0 = c_lvl := le_antisymm
            ((hP_true t₁ ht₁S).mp hPt₁ z hzt₁) ((hP_false t₂ ht₂S).mp hPt₂ z hzt₂)
          obtain ⟨hinv_z, hmax_z⟩ := hCollarPt z ⟨t₁, ht₁S, hzt₁⟩ (by linarith) (by linarith)
          exact Or.inr ⟨Φ_m z, ⟨hz_eq, hmax_z⟩, hinv_z⟩
      · rintro (⟨⟨e, heS, hz_seg⟩, hz_lt⟩ | hz_seam)
        · have he_dirS : e ∈ annDirEdges S := (List.mem_filter.mp heS).1
          unfold annDirEdges at he_dirS
          rw [List.mem_flatMap] at he_dirS
          rcases he_dirS with ⟨t, htS, he_t⟩
          have hzt : z ∈ annTriSet t := by
            rw [← convexHull_pair] at hz_seg
            refine convexHull_mono ?_ hz_seg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
            intro q hq
            rcases he_t with rfl | rfl | rfl <;> rcases hq with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
          have hPt : P t = true := by
            cases hP : P t with
            | false => exfalso; linarith [(hP_false t htS).mp hP z hzt]
            | true => rfl
          have he_lo : e ∈ annDirEdges S_lo :=
            List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨htS, hPt⟩, he_t⟩
          exact ⟨e, (hBdryLo e).mpr (Or.inl ⟨heS, he_lo⟩), hz_seg⟩
        · exact hSeamInBdry.1 hz_seam
    have hBdryHiEq :
        annBdryCarrier S_hi =
          {z : R3 | z ∈ annBdryCarrier S ∧ c_lvl < Φ_m z 0} ∪ B_seam := by
      ext z; constructor
      · rintro ⟨e, he_bdry, hz_seg⟩
        rcases (hBdryHi e).mp he_bdry with ⟨heS, he_hi⟩ | ⟨he_hi, he_lo⟩
        · obtain ⟨t₂, ht₂_hi, hzt₂⟩ := hDirSegInTri he_hi hz_seg
          obtain ⟨ht₂S, hPt₂_neg⟩ := List.mem_filter.mp ht₂_hi
          have hPt₂ : P t₂ = false := by simpa using hPt₂_neg
          have hz_ge := (hP_false t₂ ht₂S).mp hPt₂ z hzt₂
          have hz_ne := hBdryNe z ⟨e, heS, hz_seg⟩
          exact Or.inl ⟨⟨e, heS, hz_seg⟩, lt_of_le_of_ne hz_ge (Ne.symm hz_ne)⟩
        · obtain ⟨t₂, ht₂_hi, hzt₂⟩ := hDirSegInTri he_hi hz_seg
          obtain ⟨ht₂S, hPt₂_neg⟩ := List.mem_filter.mp ht₂_hi
          have hPt₂ : P t₂ = false := by simpa using hPt₂_neg
          have hz_seg_rev : z ∈ segment ℝ e.2 e.1 := by rwa [segment_symm]
          obtain ⟨t₁, ht₁_lo, hzt₁⟩ := hDirSegInTri he_lo hz_seg_rev
          obtain ⟨ht₁S, hPt₁⟩ := List.mem_filter.mp ht₁_lo
          have hz_eq : Φ_m z 0 = c_lvl := le_antisymm
            ((hP_true t₁ ht₁S).mp hPt₁ z hzt₁) ((hP_false t₂ ht₂S).mp hPt₂ z hzt₂)
          obtain ⟨hinv_z, hmax_z⟩ := hCollarPt z ⟨t₁, ht₁S, hzt₁⟩ (by linarith) (by linarith)
          exact Or.inr ⟨Φ_m z, ⟨hz_eq, hmax_z⟩, hinv_z⟩
      · rintro (⟨⟨e, heS, hz_seg⟩, hz_gt⟩ | hz_seam)
        · have he_dirS : e ∈ annDirEdges S := (List.mem_filter.mp heS).1
          unfold annDirEdges at he_dirS
          rw [List.mem_flatMap] at he_dirS
          rcases he_dirS with ⟨t, htS, he_t⟩
          have hzt : z ∈ annTriSet t := by
            rw [← convexHull_pair] at hz_seg
            refine convexHull_mono ?_ hz_seg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
            intro q hq
            rcases he_t with rfl | rfl | rfl <;> rcases hq with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
          have hPt : (!P t) = true := by
            cases hP : P t with
            | false => rfl
            | true => exfalso; linarith [(hP_true t htS).mp hP z hzt]
          have he_hi : e ∈ annDirEdges S_hi :=
            List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨htS, hPt⟩, he_t⟩
          exact ⟨e, (hBdryHi e).mpr (Or.inl ⟨heS, he_hi⟩), hz_seg⟩
        · exact hSeamInBdry.2 hz_seam
    exact ⟨S_lo, S_hi,
      fun t ht => (List.mem_filter.mp ht).1,
      fun t ht => (List.mem_filter.mp ht).1,
      hOri_lo, hOri_hi, hChi_eq, hCarLo, hCarHi, hBdryLoEq, hBdryHiEq⟩

  
  
  
  obtain ⟨hKne, hKori, hKconn, hKchi, hKsub, _hKmid_or, hKcol, hKbdry⟩ := hK_neck

  have hK_univ : annSurfCarrier K_neck ⊆ h_tilde '' Set.univ := by
    intro z hz
    rcases hKsub hz with ⟨u, _, rfl⟩
    exact ⟨u, Set.mem_univ u, rfl⟩

  have h_retract :
      {z : R3 | z ∈ annSurfCarrier K_neck ∧ |h_tilde_inv z 0| ≤ c_cut}.Nonempty ∧
      IsPreconnected {z : R3 | z ∈ annSurfCarrier K_neck ∧ |h_tilde_inv z 0| ≤ c_cut} := by
    let X : Set R3 := annSurfCarrier K_neck
    have hX_ne : X.Nonempty := by
      cases K_neck with
      | nil => exact absurd rfl hKne
      | cons t rest => exact ⟨t.1, t, List.mem_cons_self, hV1 t⟩
    have hX_closed : IsClosed X := hClosedCarrier K_neck
    let g : R3 → ℝ := fun z => |h_tilde_inv z 0|
    have hCont_g : ContinuousOn g X :=
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).comp_continuousOn
        (hCont_inv.mono hK_univ)
    let X_core : Set R3 := {z : R3 | z ∈ X ∧ g z ≤ c_cut}
    let X_col : Set R3 := {z : R3 | z ∈ X ∧ c_a ≤ g z}
    have hClosed_core : IsClosed X_core := by
      have hEq : X_core = X ∩ g ⁻¹' Set.Iic c_cut := rfl
      rw [hEq]
      exact hCont_g.preimage_isClosed_of_isClosed hX_closed isClosed_Iic
    have hClosed_col : IsClosed X_col := by
      have hEq : X_col = X ∩ g ⁻¹' Set.Ici c_a := rfl
      rw [hEq]
      exact hCont_g.preimage_isClosed_of_isClosed hX_closed isClosed_Ici
    have hX_union : X = X_core ∪ X_col := by
      ext z; constructor
      · intro hz
        rcases le_total (g z) c_cut with hle | hge
        · exact Or.inl ⟨hz, hle⟩
        · exact Or.inr ⟨hz, le_trans (le_of_lt hca_lt_cut) hge⟩
      · rintro (hz | hz) <;> exact hz.1
    let clamp0 : R3 → R3 :=
      fun u => BraidClosure.mkR3 (max (-c_cut) (min c_cut (u 0))) (u 1) (u 2)
    have hCont_clamp : Continuous clamp0 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp
      · exact continuous_const.max
          (continuous_const.min (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))
      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    let ρ : R3 → R3 := fun z =>
      if @decide (g z ≤ c_cut) (Classical.propDecidable _) then z
      else h_tilde (clamp0 (h_tilde_inv z))
    let ρ_col : R3 → R3 := fun z => h_tilde (clamp0 (h_tilde_inv z))
    have hCont_ρ_core : ContinuousOn ρ X_core := by
      refine continuousOn_id.congr (fun z hz => ?_)
      dsimp only [ρ]
      rw [if_pos (decide_eq_true hz.2)]
      rfl
    have hCont_ρ_col : ContinuousOn ρ X_col := by
      have hBase : ContinuousOn ρ_col X_col :=
        (hCont_ht.comp hCont_clamp).comp_continuousOn
          (hCont_inv.mono (Set.Subset.trans (fun _ hz => hz.1) hK_univ))
      refine hBase.congr (fun z hz => ?_)
      have hz_col : z ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} := hz
      rw [hKcol] at hz_col
      rcases hz_col with ⟨x, _, rfl⟩
      by_cases hle : g (h_tilde x) ≤ c_cut
      · dsimp only [ρ, ρ_col]
        rw [if_pos (decide_eq_true hle), hLeft_ht x]
        have hx_abs : |x 0| ≤ c_cut := by simpa [g, hLeft_ht x] using hle
        rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
        have hcl_eq : clamp0 x = x := by
          ext i; fin_cases i <;> simp [clamp0, BraidClosure.mkR3]
          rw [min_eq_right hx_hi, max_eq_right hx_lo]
        rw [hcl_eq]
      · dsimp only [ρ, ρ_col]
        rw [if_neg (by simpa using hle)]
    have hCont_ρ : ContinuousOn ρ X := by
      rw [hX_union]
      exact ContinuousOn.union_of_isClosed hCont_ρ_core hCont_ρ_col hClosed_core hClosed_col
    have hImg_ρ : ρ '' X = X_core := by
      ext w; constructor
      · rintro ⟨z, hzX, rfl⟩
        by_cases hle : g z ≤ c_cut
        · dsimp only [ρ]; rw [if_pos (decide_eq_true hle)]
          exact ⟨hzX, hle⟩
        · dsimp only [ρ]; rw [if_neg (by simpa using hle)]
          have hz_gt : c_cut < g z := not_le.mp hle
          have hz_col : z ∈ {y : R3 | y ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv y 0|} :=
            ⟨hzX, le_of_lt (lt_trans hca_lt_cut hz_gt)⟩
          rw [hKcol] at hz_col
          rcases hz_col with ⟨x, ⟨_, _, hx_max⟩, rfl⟩
          rw [hLeft_ht x]
          have hx_gt : c_cut < |x 0| := by simpa [g, hLeft_ht x] using hz_gt
          let u' : R3 := clamp0 x
          have hu'0_abs : |u' 0| = c_cut := by
            have hu'0 : u' 0 = max (-c_cut) (min c_cut (x 0)) := hmk0 _ _ _
            rw [hu'0]
            rcases lt_abs.mp hx_gt with hpos | hneg
            · rw [min_eq_left (le_of_lt hpos), max_eq_right (by linarith), abs_of_pos hcut_pos]
            · have hx_lt_neg : x 0 < -c_cut := by linarith
              rw [min_eq_right (by linarith), max_eq_left (le_of_lt hx_lt_neg),
                  abs_neg, abs_of_pos hcut_pos]
          have hu'_max : max (|u' 1 - p.1|) (|u' 2 - p.2|) = r₀ := by
            dsimp [u', clamp0]; rw [hmk1, hmk2]; exact hx_max
          have hu'_in_col : h_tilde u' ∈ {y : R3 | y ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv y 0|} := by
            rw [hKcol]
            exact ⟨u', ⟨by linarith, by linarith, hu'_max⟩, rfl⟩
          refine ⟨hu'_in_col.1, ?_⟩
          dsimp [g]
          rw [hLeft_ht u', hu'0_abs]
      · intro hw
        refine ⟨w, hw.1, ?_⟩
        dsimp only [ρ]
        rw [if_pos (decide_eq_true hw.2)]
    change X_core.Nonempty ∧ IsPreconnected X_core
    rw [← hImg_ρ]
    exact ⟨hX_ne.image ρ, hKconn.image ρ hCont_ρ⟩

  
  
  
  have hΦ_ge_buf : ∀ z ∈ annSurfCarrier K_neck, c_buf ≤ |Φ_m z 0| →
      Φ_m z = h_tilde_inv z ∧
      |Φ_m z 0| ≤ c₁ ∧
      max (|Φ_m z 1 - p.1|) (|Φ_m z 2 - p.2|) = r₀ ∧
      h_tilde (Φ_m z) = z := by
    intro z hz hge_buf
    have hge_ca : c_a ≤ |h_tilde_inv z 0| := by
      by_contra hlt_not
      have hlt_ca : |h_tilde_inv z 0| < c_a := not_le.mp hlt_not
      have hmid := hΦ_mid z hz hlt_ca
      dsimp [c_buf] at hge_buf
      linarith
    have hz_col : z ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} :=
      ⟨hz, hge_ca⟩
    rw [hKcol] at hz_col
    rcases hz_col with ⟨x, ⟨hx_lo, hx_hi, hx_max⟩, rfl⟩
    have hΦx : Φ_m (h_tilde x) = x := hΦ_col x hx_lo hx_hi hx_max
    rw [hΦx, hLeft_ht x]
    exact ⟨rfl, hx_hi, hx_max, rfl⟩

  have hCore_iff : ∀ z ∈ annSurfCarrier K_neck,
      |Φ_m z 0| ≤ c_cut ↔ |h_tilde_inv z 0| ≤ c_cut := by
    intro z hz
    by_cases hlt_ca : |h_tilde_inv z 0| < c_a
    · have h1 : |Φ_m z 0| ≤ c_cut := le_of_lt (lt_trans (hΦ_mid z hz hlt_ca) hbuf_lt_cut)
      have h2 : |h_tilde_inv z 0| ≤ c_cut := le_of_lt (lt_trans hlt_ca hca_lt_cut)
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have hge_ca : c_a ≤ |h_tilde_inv z 0| := not_lt.mp hlt_ca
      have hz_col : z ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} :=
        ⟨hz, hge_ca⟩
      rw [hKcol] at hz_col
      rcases hz_col with ⟨x, ⟨hx_lo, hx_hi, hx_max⟩, rfl⟩
      rw [hΦ_col x hx_lo hx_hi hx_max, hLeft_ht x]

  
  obtain ⟨K₁, _hK₁_ne, hK₁_ori, hK₁_car, hK₁_bdry, hK₁_chi, hK₁_aff, hK₁_sign⟩ :=
    h_refine [-c_cut, -c_buf, c_buf, c_cut] K_neck hKori
  rw [hKchi] at hK₁_chi

  
  have hStrip_top :
      {z : R3 | z ∈ annSurfCarrier K₁ ∧ c_buf ≤ Φ_m z 0 ∧ Φ_m z 0 ≤ c₁} =
        h_tilde '' {u : R3 | c_buf ≤ u 0 ∧ u 0 ≤ c₁ ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
    rw [hK₁_car]
    ext z; constructor
    · rintro ⟨hz, hlo, hhi⟩
      obtain ⟨_, _, hmax, hinv⟩ := hΦ_ge_buf z hz (le_trans hlo (le_abs_self _))
      exact ⟨Φ_m z, ⟨hlo, hhi, hmax⟩, hinv⟩
    · rintro ⟨u, ⟨hu_lo, hu_hi, hu_max⟩, rfl⟩
      have hu0_pos : 0 < u 0 := lt_of_lt_of_le (lt_trans hc_a hca_lt_buf) hu_lo
      have hu_abs_lo : c_a ≤ |u 0| := by rw [abs_of_pos hu0_pos]; linarith
      have hu_abs_hi : |u 0| ≤ c₁ := by rw [abs_of_pos hu0_pos]; exact hu_hi
      have hz_col : h_tilde u ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} := by
        rw [hKcol]; exact ⟨u, ⟨hu_abs_lo, hu_abs_hi, hu_max⟩, rfl⟩
      simp only [Set.mem_setOf_eq]
      rw [hΦ_col u hu_abs_lo hu_abs_hi hu_max]
      exact ⟨hz_col.1, hu_lo, hu_hi⟩

  have hColId_top : ∀ u : R3, c_buf ≤ u 0 → u 0 ≤ c₁ →
      max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ → Φ_m (h_tilde u) = u := by
    intro u hlo hhi hmax
    have hu0_pos : 0 < u 0 := lt_of_lt_of_le (lt_trans hc_a hca_lt_buf) hlo
    exact hΦ_col u (by rw [abs_of_pos hu0_pos]; linarith) (by rw [abs_of_pos hu0_pos]; exact hhi) hmax

  have hBuf_top : ∀ t ∈ K₁, (∃ y ∈ annTriSet t, Φ_m y 0 = c_cut) →
      ∀ y ∈ annTriSet t, c_buf ≤ Φ_m y 0 ∧ Φ_m y 0 ≤ c₁ := by
    rintro t ht ⟨y₀, hy₀, hEq₀⟩ y hy
    have hge_buf : c_buf ≤ Φ_m y 0 := by
      rcases hK₁_sign t ht c_buf (by simp) with hle_all | hge_all
      · exfalso; linarith [hle_all y₀ hy₀]
      · exact hge_all y hy
    have hy_neck : y ∈ annSurfCarrier K_neck := hK₁_car ▸ ⟨t, ht, hy⟩
    obtain ⟨_, hhi_abs, _, _⟩ := hΦ_ge_buf y hy_neck (le_trans hge_buf (le_abs_self _))
    exact ⟨hge_buf, le_trans (le_abs_self _) hhi_abs⟩

  have hBdryNe_top : ∀ y ∈ annBdryCarrier K₁, Φ_m y 0 ≠ c_cut := by
    intro y hy hEq
    rw [hK₁_bdry, hKbdry] at hy
    rcases hy with ⟨x, ⟨hx0, hxmax⟩, rfl⟩
    rw [hΦ_col x (by linarith) (by linarith) hxmax] at hEq
    rw [hEq, abs_of_pos hcut_pos] at hx0
    linarith

  obtain ⟨K_le, K_cap_top, hKle_sub, hKtop_sub, hKle_ori, hKtop_ori,
      hChi_split1, hKle_car, hKtop_car, hKle_bdry, hKtop_bdry⟩ :=
    h_seam_split c_buf c_cut c₁ K₁ hbuf_lt_cut hcut_lt_c1 hK₁_ori hK₁_aff
      hStrip_top hColId_top hBuf_top hBdryNe_top
      (fun t ht => hK₁_sign t ht c_cut (by simp))

  
  have hStrip_bot :
      {z : R3 | z ∈ annSurfCarrier K_le ∧ -c₁ ≤ Φ_m z 0 ∧ Φ_m z 0 ≤ -c_buf} =
        h_tilde '' {u : R3 | -c₁ ≤ u 0 ∧ u 0 ≤ -c_buf ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
    rw [hKle_car, hK₁_car]
    ext z; constructor
    · rintro ⟨⟨hz, _⟩, hlo, hhi⟩
      have habs_ge : c_buf ≤ |Φ_m z 0| := le_trans (by linarith) (neg_le_abs _)
      obtain ⟨_, _, hmax, hinv⟩ := hΦ_ge_buf z hz habs_ge
      exact ⟨Φ_m z, ⟨hlo, hhi, hmax⟩, hinv⟩
    · rintro ⟨u, ⟨hu_lo, hu_hi, hu_max⟩, rfl⟩
      have hu0_neg : u 0 < 0 := lt_of_le_of_lt hu_hi (by linarith)
      have hu_abs_lo : c_a ≤ |u 0| := by rw [abs_of_neg hu0_neg]; linarith
      have hu_abs_hi : |u 0| ≤ c₁ := by rw [abs_of_neg hu0_neg]; linarith
      have hz_col : h_tilde u ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} := by
        rw [hKcol]; exact ⟨u, ⟨hu_abs_lo, hu_abs_hi, hu_max⟩, rfl⟩
      simp only [Set.mem_setOf_eq]
      rw [hΦ_col u hu_abs_lo hu_abs_hi hu_max]
      exact ⟨⟨hz_col.1, by linarith⟩, hu_lo, hu_hi⟩

  have hColId_bot : ∀ u : R3, -c₁ ≤ u 0 → u 0 ≤ -c_buf →
      max (|u 1 - p.1|) (|u 2 - p.2|) = r₀ → Φ_m (h_tilde u) = u := by
    intro u hlo hhi hmax
    have hu0_neg : u 0 < 0 := lt_of_le_of_lt hhi (by linarith)
    exact hΦ_col u (by rw [abs_of_neg hu0_neg]; linarith) (by rw [abs_of_neg hu0_neg]; linarith) hmax

  have hBuf_bot : ∀ t ∈ K_le, (∃ y ∈ annTriSet t, Φ_m y 0 = -c_cut) →
      ∀ y ∈ annTriSet t, -c₁ ≤ Φ_m y 0 ∧ Φ_m y 0 ≤ -c_buf := by
    rintro t ht ⟨y₀, hy₀, hEq₀⟩ y hy
    have ht₁ : t ∈ K₁ := hKle_sub t ht
    have hle_nbuf : Φ_m y 0 ≤ -c_buf := by
      rcases hK₁_sign t ht₁ (-c_buf) (by simp) with hle_all | hge_all
      · exact hle_all y hy
      · exfalso; linarith [hge_all y₀ hy₀]
    have hy_neck : y ∈ annSurfCarrier K_neck := hK₁_car ▸ ⟨t, ht₁, hy⟩
    have habs_ge : c_buf ≤ |Φ_m y 0| := le_trans (by linarith) (neg_le_abs _)
    obtain ⟨_, hhi_abs, _, _⟩ := hΦ_ge_buf y hy_neck habs_ge
    exact ⟨(abs_le.mp hhi_abs).1, hle_nbuf⟩

  have hBdryNe_bot : ∀ y ∈ annBdryCarrier K_le, Φ_m y 0 ≠ -c_cut := by
    intro y hy hEq
    rw [hKle_bdry, hK₁_bdry, hKbdry] at hy
    rcases hy with ⟨⟨x, ⟨hx0, hxmax⟩, rfl⟩, _⟩ | ⟨u, ⟨hu0, humax⟩, rfl⟩
    · rw [hΦ_col x (by linarith) (by linarith) hxmax] at hEq
      rw [hEq, abs_neg, abs_of_pos hcut_pos] at hx0
      linarith
    · rw [hColId_top u (by linarith) (by linarith) humax, hu0] at hEq
      linarith

  obtain ⟨K_cap_bot, K_core', hKbot_sub, hKcore_sub, hKbot_ori, hKcore_ori,
      hChi_split2, hKbot_car, hKcore_car, hKbot_bdry, hKcore_bdry⟩ :=
    h_seam_split (-c₁) (-c_cut) (-c_buf) K_le
      (by linarith) (by linarith) hKle_ori
      (fun t ht => hK₁_aff t (hKle_sub t ht))
      hStrip_bot hColId_bot hBuf_bot hBdryNe_bot
      (fun t ht => hK₁_sign t (hKle_sub t ht) (-c_cut) (by simp))

  
  have hCar_core_final :
      annSurfCarrier K_core' =
        {z : R3 | z ∈ annSurfCarrier K_neck ∧ |h_tilde_inv z 0| ≤ c_cut} := by
    rw [hKcore_car, hKle_car, hK₁_car]
    ext z; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hz, hhi⟩, hlo⟩
      exact ⟨hz, (hCore_iff z hz).mp (abs_le.mpr ⟨hlo, hhi⟩)⟩
    · rintro ⟨hz, hinv_le⟩
      obtain ⟨hlo, hhi⟩ := abs_le.mp ((hCore_iff z hz).mpr hinv_le)
      exact ⟨⟨hz, hhi⟩, hlo⟩

  have hBdry_core_final :
      annBdryCarrier K_core' =
        h_tilde '' {u : R3 | |u 0| = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
    rw [hKcore_bdry, hKle_bdry, hK₁_bdry, hKbdry]
    ext z; constructor
    · rintro (⟨⟨⟨x, ⟨hx0, hxmax⟩, rfl⟩, hx_lt_cut⟩ | ⟨u, ⟨hu0, humax⟩, rfl⟩, hz_gt_ncut⟩ |
              ⟨u, ⟨hu0, humax⟩, rfl⟩)
      · exfalso
        have hΦx : Φ_m (h_tilde x) = x := hΦ_col x (by linarith) (by linarith) hxmax
        rw [hΦx] at hx_lt_cut hz_gt_ncut
        rcases (abs_eq (le_of_lt hc1_pos)).mp hx0 with hpos | hneg <;> linarith
      · exact ⟨u, ⟨by rw [hu0, abs_of_pos hcut_pos], humax⟩, rfl⟩
      · exact ⟨u, ⟨by rw [hu0, abs_neg, abs_of_pos hcut_pos], humax⟩, rfl⟩
    · rintro ⟨u, ⟨hu0_abs, humax⟩, rfl⟩
      rcases (abs_eq (le_of_lt hcut_pos)).mp hu0_abs with hpos | hneg
      · left
        refine ⟨Or.inr ⟨u, ⟨hpos, humax⟩, rfl⟩, ?_⟩
        rw [hΦ_col u (by linarith) (by linarith) humax, hpos]
        linarith
      · exact Or.inr ⟨u, ⟨hneg, humax⟩, rfl⟩

  
  have hChi_top : annNegTwoChi K_cap_top = 0 := by
    have hInj_top : Set.InjOn Φ_m (annSurfCarrier K_cap_top) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hKtop_car, hK₁_car] at hz₁ hz₂
      have hinv₁ := (hΦ_ge_buf z₁ hz₁.1 (le_trans (le_of_lt hbuf_lt_cut) (le_trans hz₁.2 (le_abs_self _)))).2.2.2
      have hinv₂ := (hΦ_ge_buf z₂ hz₂.1 (le_trans (le_of_lt hbuf_lt_cut) (le_trans hz₂.2 (le_abs_self _)))).2.2.2
      calc z₁ = h_tilde (Φ_m z₁) := hinv₁.symm
        _ = h_tilde (Φ_m z₂) := by rw [hEq]
        _ = z₂ := hinv₂
    have hAff_top : ∀ t ∈ K_cap_top, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_m A (annTriSet t) :=
      fun t ht => hK₁_aff t (hKtop_sub t ht)
    obtain ⟨hOri_T, hCar_T, hBdry_T, hChi_T⟩ := _hPush.2 K_cap_top Φ_m hKtop_ori hInj_top hAff_top
    let T_top := K_cap_top.map (fun t => (Φ_m t.1, Φ_m t.2.1, Φ_m t.2.2))
    have hCar_T_eq :
        annSurfCarrier T_top =
          {u : R3 | c_cut ≤ u 0 ∧ u 0 ≤ c₁ ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
      rw [hCar_T, hKtop_car, hK₁_car]
      ext u; constructor
      · rintro ⟨z, ⟨hz, hz_ge⟩, rfl⟩
        obtain ⟨_, hhi, hmax, _⟩ :=
          hΦ_ge_buf z hz (le_trans (le_of_lt hbuf_lt_cut) (le_trans hz_ge (le_abs_self _)))
        exact ⟨hz_ge, le_trans (le_abs_self _) hhi, hmax⟩
      · rintro ⟨hu_lo, hu_hi, hu_max⟩
        have hu0_pos : 0 < u 0 := lt_of_lt_of_le hcut_pos hu_lo
        have hu_abs_lo : c_a ≤ |u 0| := by rw [abs_of_pos hu0_pos]; linarith
        have hu_abs_hi : |u 0| ≤ c₁ := by rw [abs_of_pos hu0_pos]; exact hu_hi
        have hz_col : h_tilde u ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} := by
          rw [hKcol]; exact ⟨u, ⟨hu_abs_lo, hu_abs_hi, hu_max⟩, rfl⟩
        have hΦu := hΦ_col u hu_abs_lo hu_abs_hi hu_max
        exact ⟨h_tilde u, ⟨hz_col.1, by rw [hΦu]; exact hu_lo⟩, hΦu⟩
    have hBdry_T_eq :
        annBdryCarrier T_top =
          {u : R3 | (u 0 = c_cut ∨ u 0 = c₁) ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
      rw [hBdry_T, hKtop_bdry, hK₁_bdry, hKbdry]
      ext u; constructor
      · rintro ⟨z, ⟨⟨x, ⟨hx0, hxmax⟩, rfl⟩, hgt⟩ | ⟨x, ⟨hx0, hxmax⟩, rfl⟩, rfl⟩
        · have hΦx := hΦ_col x (by linarith) (by linarith) hxmax
          rw [hΦx] at hgt ⊢
          rcases (abs_eq (le_of_lt hc1_pos)).mp hx0 with hpos | hneg
          · exact ⟨Or.inr hpos, hxmax⟩
          · exfalso; linarith
        · rw [hΦ_col x (by rw [hx0, abs_of_pos hcut_pos]; linarith)
              (by rw [hx0, abs_of_pos hcut_pos]; linarith) hxmax]
          exact ⟨Or.inl hx0, hxmax⟩
      · rintro ⟨h0 | h1, hu_max⟩
        · have hΦu := hΦ_col u (by rw [h0, abs_of_pos hcut_pos]; linarith)
            (by rw [h0, abs_of_pos hcut_pos]; linarith) hu_max
          exact ⟨h_tilde u, Or.inr ⟨u, ⟨h0, hu_max⟩, rfl⟩, hΦu⟩
        · have hu_abs : |u 0| = c₁ := by rw [h1, abs_of_pos hc1_pos]
          have hΦu := hΦ_col u (by linarith) (by linarith) hu_max
          exact ⟨h_tilde u, Or.inl ⟨⟨u, ⟨hu_abs, hu_max⟩, rfl⟩, by rw [hΦu, h1]; exact hcut_lt_c1⟩, hΦu⟩
    have hZero := _hCylChi c_cut c₁ p r₀ T_top hcut_lt_c1 hr_pos hOri_T hCar_T_eq hBdry_T_eq
    linarith

  have hChi_bot : annNegTwoChi K_cap_bot = 0 := by
    have hInj_bot : Set.InjOn Φ_m (annSurfCarrier K_cap_bot) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hKbot_car, hKle_car, hK₁_car] at hz₁ hz₂
      have habs₁ : c_buf ≤ |Φ_m z₁ 0| := le_trans (by linarith [hz₁.2]) (neg_le_abs _)
      have habs₂ : c_buf ≤ |Φ_m z₂ 0| := le_trans (by linarith [hz₂.2]) (neg_le_abs _)
      have hinv₁ := (hΦ_ge_buf z₁ hz₁.1.1 habs₁).2.2.2
      have hinv₂ := (hΦ_ge_buf z₂ hz₂.1.1 habs₂).2.2.2
      calc z₁ = h_tilde (Φ_m z₁) := hinv₁.symm
        _ = h_tilde (Φ_m z₂) := by rw [hEq]
        _ = z₂ := hinv₂
    have hAff_bot : ∀ t ∈ K_cap_bot, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_m A (annTriSet t) :=
      fun t ht => hK₁_aff t (hKle_sub t (hKbot_sub t ht))
    obtain ⟨hOri_T, hCar_T, hBdry_T, hChi_T⟩ := _hPush.2 K_cap_bot Φ_m hKbot_ori hInj_bot hAff_bot
    let T_bot := K_cap_bot.map (fun t => (Φ_m t.1, Φ_m t.2.1, Φ_m t.2.2))
    have hCar_T_eq :
        annSurfCarrier T_bot =
          {u : R3 | -c₁ ≤ u 0 ∧ u 0 ≤ -c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
      rw [hCar_T, hKbot_car, hKle_car, hK₁_car]
      ext u; constructor
      · rintro ⟨z, ⟨⟨hz, _⟩, hz_le⟩, rfl⟩
        have habs : c_buf ≤ |Φ_m z 0| := le_trans (by linarith) (neg_le_abs _)
        obtain ⟨_, hhi, hmax, _⟩ := hΦ_ge_buf z hz habs
        exact ⟨(abs_le.mp hhi).1, hz_le, hmax⟩
      · rintro ⟨hu_lo, hu_hi, hu_max⟩
        have hu0_neg : u 0 < 0 := lt_of_le_of_lt hu_hi (by linarith)
        have hu_abs_lo : c_a ≤ |u 0| := by rw [abs_of_neg hu0_neg]; linarith
        have hu_abs_hi : |u 0| ≤ c₁ := by rw [abs_of_neg hu0_neg]; linarith
        have hz_col : h_tilde u ∈ {w : R3 | w ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv w 0|} := by
          rw [hKcol]; exact ⟨u, ⟨hu_abs_lo, hu_abs_hi, hu_max⟩, rfl⟩
        have hΦu := hΦ_col u hu_abs_lo hu_abs_hi hu_max
        exact ⟨h_tilde u, ⟨⟨hz_col.1, by rw [hΦu]; linarith⟩, by rw [hΦu]; exact hu_hi⟩, hΦu⟩
    have hBdry_T_eq :
        annBdryCarrier T_bot =
          {u : R3 | (u 0 = -c₁ ∨ u 0 = -c_cut) ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
      rw [hBdry_T, hKbot_bdry, hKle_bdry, hK₁_bdry, hKbdry]
      ext u; constructor
      · rintro ⟨z, ⟨⟨⟨x, ⟨hx0, hxmax⟩, rfl⟩, _⟩ | ⟨x, ⟨hx0, hxmax⟩, rfl⟩, hlt_ncut⟩ |
                   ⟨x, ⟨hx0, hxmax⟩, rfl⟩, rfl⟩
        · have hΦx := hΦ_col x (by linarith) (by linarith) hxmax
          rw [hΦx] at hlt_ncut ⊢
          rcases (abs_eq (le_of_lt hc1_pos)).mp hx0 with hpos | hneg
          · exfalso; linarith
          · exact ⟨Or.inl hneg, hxmax⟩
        · exfalso
          have hΦx := hΦ_col x (by rw [hx0, abs_of_pos hcut_pos]; linarith)
            (by rw [hx0, abs_of_pos hcut_pos]; linarith) hxmax
          rw [hΦx, hx0] at hlt_ncut
          linarith
        · rw [hΦ_col x (by rw [hx0, abs_neg, abs_of_pos hcut_pos]; linarith)
              (by rw [hx0, abs_neg, abs_of_pos hcut_pos]; linarith) hxmax]
          exact ⟨Or.inr hx0, hxmax⟩
      · rintro ⟨h1 | h2, hu_max⟩
        · have hu_abs : |u 0| = c₁ := by rw [h1, abs_neg, abs_of_pos hc1_pos]
          have hΦu := hΦ_col u (by linarith) (by linarith) hu_max
          exact ⟨h_tilde u, Or.inl ⟨Or.inl ⟨⟨u, ⟨hu_abs, hu_max⟩, rfl⟩, by rw [hΦu, h1]; linarith⟩,
            by rw [hΦu, h1]; linarith⟩, hΦu⟩
        · have hΦu := hΦ_col u (by rw [h2, abs_neg, abs_of_pos hcut_pos]; linarith)
            (by rw [h2, abs_neg, abs_of_pos hcut_pos]; linarith) hu_max
          exact ⟨h_tilde u, Or.inr ⟨u, ⟨h2, hu_max⟩, rfl⟩, hΦu⟩
    have hZero := _hCylChi (-c₁) (-c_cut) p r₀ T_bot (by linarith) hr_pos hOri_T hCar_T_eq hBdry_T_eq
    linarith

  have hChi_core : annNegTwoChi K_core' = 0 := by linarith
  rw [← hCar_core_final] at h_retract
  have hKcore_ne : K_core' ≠ [] := by
    intro hEmpty
    rcases h_retract.1 with ⟨z, t, ht, _⟩
    rw [hEmpty] at ht
    cases ht

  exact ⟨K_core', hKcore_ne, hKcore_ori, h_retract.2, hChi_core,
    hCar_core_final, hBdry_core_final,
    fun t ht => hK₁_aff t (hKle_sub t (hKcore_sub t ht))⟩


theorem tri_surf_conformity_and_generic_level_rays : TriSurfConformityAndChordProp :=
by
  
  
  
  have hAff_decomp : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (x : R3), ℓ x = ℓ.linear x + ℓ 0 := by
    intro ℓ x
    have h : ℓ (x +ᵥ (0 : R3)) = ℓ.linear x +ᵥ ℓ 0 := ℓ.map_vadd 0 x
    change ℓ (x + 0) = ℓ.linear x + ℓ 0 at h
    simpa only [add_zero] using h

  have hAff2 : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (a b : ℝ) (p₀ p₁ : R3),
      a + b = 1 → ℓ (a • p₀ + b • p₁) = a * ℓ p₀ + b * ℓ p₁ := by
    intro ℓ a b p₀ p₁ hab
    rw [hAff_decomp ℓ (a • p₀ + b • p₁), hAff_decomp ℓ p₀, hAff_decomp ℓ p₁]
    simp only [map_add, map_smul, smul_eq_mul]
    calc a * ℓ.linear p₀ + b * ℓ.linear p₁ + ℓ 0
        = a * ℓ.linear p₀ + b * ℓ.linear p₁ + 1 * ℓ 0 := by ring
      _ = a * ℓ.linear p₀ + b * ℓ.linear p₁ + (a + b) * ℓ 0 := by rw [hab]
      _ = a * (ℓ.linear p₀ + ℓ 0) + b * (ℓ.linear p₁ + ℓ 0) := by ring

  have hAff3 : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (w₀ w₁ w₂ : ℝ) (p₀ p₁ p₂ : R3),
      w₀ + w₁ + w₂ = 1 →
      ℓ (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ * ℓ p₀ + w₁ * ℓ p₁ + w₂ * ℓ p₂ := by
    intro ℓ w₀ w₁ w₂ p₀ p₁ p₂ hw
    rw [hAff_decomp ℓ (w₀ • p₀ + w₁ • p₁ + w₂ • p₂),
        hAff_decomp ℓ p₀, hAff_decomp ℓ p₁, hAff_decomp ℓ p₂]
    simp only [map_add, map_smul, smul_eq_mul]
    calc w₀ * ℓ.linear p₀ + w₁ * ℓ.linear p₁ + w₂ * ℓ.linear p₂ + ℓ 0
        = w₀ * ℓ.linear p₀ + w₁ * ℓ.linear p₁ + w₂ * ℓ.linear p₂ + 1 * ℓ 0 := by ring
      _ = w₀ * ℓ.linear p₀ + w₁ * ℓ.linear p₁ + w₂ * ℓ.linear p₂ + (w₀ + w₁ + w₂) * ℓ 0 := by
          rw [hw]
      _ = w₀ * (ℓ.linear p₀ + ℓ 0) + w₁ * (ℓ.linear p₁ + ℓ 0) + w₂ * (ℓ.linear p₂ + ℓ 0) := by
          ring

  have hMemSeg2 : ∀ {x y z : R3}, z ∈ segment ℝ x y ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x + b • y = z := by
    intro x y z
    rw [segment_eq_image₂]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, and_assoc]

  have hMemOpenSeg2 : ∀ {x y z : R3}, z ∈ openSegment ℝ x y ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • x + b • y = z := by
    intro x y z
    rw [openSegment_eq_image₂]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, and_assoc]

  have hZeroSum : ∀ {a b d : R3}, ¬ Collinear ℝ ({a, b, d} : Set R3) →
      ∀ {c₀ c₁ c₂ : ℝ}, c₀ + c₁ + c₂ = 0 → c₀ • a + c₁ • b + c₂ • d = 0 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro a b d hNC c₀ c₁ c₂ hsum hvec
    have hAI : AffineIndependent ℝ ![a, b, d] :=
      affineIndependent_iff_not_collinear_set.mpr hNC
    have hall := affineIndependent_iff.mp hAI Finset.univ ![c₀, c₁, c₂]
      (by
        change ∑ i : Fin 3, ![c₀, c₁, c₂] i = 0
        rw [Fin.sum_univ_three]
        exact hsum)
      (by
        rw [Fin.sum_univ_three]
        exact hvec)
    exact ⟨by simpa using hall 0 (Finset.mem_univ 0),
           by simpa using hall 1 (Finset.mem_univ 1),
           by simpa using hall 2 (Finset.mem_univ 2)⟩

  have hDistinct3 : ∀ {a b d : R3}, ¬ Collinear ℝ ({a, b, d} : Set R3) →
      a ≠ b ∧ b ≠ d ∧ d ≠ a := by
    intro a b d hNC
    have hInj := (affineIndependent_iff_not_collinear_set.mpr hNC).injective
    refine ⟨?_, ?_, ?_⟩
    · intro hab
      have h01 : (0 : Fin 3) = 1 := hInj (by simpa using hab)
      exact absurd h01 (by decide)
    · intro hbd
      have h12 : (1 : Fin 3) = 2 := hInj (by simpa using hbd)
      exact absurd h12 (by decide)
    · intro hda
      have h20 : (2 : Fin 3) = 0 := hInj (by simpa using hda)
      exact absurd h20 (by decide)

  have hBaryUnique : ∀ {a b d : R3}, ¬ Collinear ℝ ({a, b, d} : Set R3) →
      ∀ {u₀ u₁ u₂ v₀ v₁ v₂ : ℝ},
      u₀ + u₁ + u₂ = 1 → v₀ + v₁ + v₂ = 1 →
      u₀ • a + u₁ • b + u₂ • d = v₀ • a + v₁ • b + v₂ • d →
      u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂ := by
    intro a b d hNC u₀ u₁ u₂ v₀ v₁ v₂ hu hv hEq
    have hvec : (u₀ - v₀) • a + (u₁ - v₁) • b + (u₂ - v₂) • d = 0 := by
      calc (u₀ - v₀) • a + (u₁ - v₁) • b + (u₂ - v₂) • d
          = (u₀ • a + u₁ • b + u₂ • d) - (v₀ • a + v₁ • b + v₂ • d) := by module
        _ = 0 := sub_eq_zero.mpr hEq
    obtain ⟨h0, h1, h2⟩ := hZeroSum hNC (by linarith) hvec
    exact ⟨by linarith, by linarith, by linarith⟩

  have hNoThreeInTwo : ∀ {a b d u w : R3},
      a ≠ b → b ≠ d → d ≠ a →
      a ∈ ({u, w} : Set R3) → b ∈ ({u, w} : Set R3) → d ∈ ({u, w} : Set R3) → False := by
    intro a b d u w hab hbd hda ha hb hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
    · exact hab rfl
    · exact hab rfl
    · exact hda rfl
    · exact hbd rfl
    · exact hbd rfl
    · exact hda rfl
    · exact hab rfl
    · exact hab rfl

  have hTriBaryIff : ∀ (a b d x : R3),
      x ∈ convexHull ℝ ({a, b, d} : Set R3) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          x = w₀ • a + w₁ • b + w₂ • d := by
    intro a b d x
    constructor
    · intro hx
      let B : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ z = w₀ • a + w₁ • b + w₂ • d}
      have hSubB : ({a, b, d} : Set R3) ⊆ B := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      have hConvB : Convex ℝ B := by
        rintro z₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum_u, rfl⟩
               z₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hsum_v, rfl⟩ p q hp hq hpq
        refine ⟨p * u₀ + q * v₀, p * u₁ + q * v₁, p * u₂ + q * v₂,
          by positivity, by positivity, by positivity, ?_, by module⟩
        calc (p * u₀ + q * v₀) + (p * u₁ + q * v₁) + (p * u₂ + q * v₂)
            = p * (u₀ + u₁ + u₂) + q * (v₀ + v₁ + v₂) := by ring
          _ = p * 1 + q * 1 := by rw [hsum_u, hsum_v]
          _ = 1 := by linarith
      exact convexHull_min hSubB hConvB hx
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have ha_mem : a ∈ convexHull ℝ ({a, b, d} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ convexHull ℝ ({a, b, d} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hd_mem : d ∈ convexHull ℝ ({a, b, d} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({a, b, d} : Set R3)
      by_cases h12 : w₁ + w₂ = 0
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        subst hw₁0; subst hw₂0; subst hw₀1
        simpa using ha_mem
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
        let q : R3 := (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • d
        have hq_mem : q ∈ convexHull ℝ ({a, b, d} : Set R3) :=
          hConv hb_mem hd_mem (div_nonneg hw₁ (le_of_lt h12_pos))
            (div_nonneg hw₂ (le_of_lt h12_pos))
            (by field_simp [h12_ne])
        have hcomb : w₀ • a + (w₁ + w₂) • q ∈ convexHull ℝ ({a, b, d} : Set R3) :=
          hConv ha_mem hq_mem hw₀ (le_of_lt h12_pos) (by linarith)
        have hEq : w₀ • a + (w₁ + w₂) • q = w₀ • a + w₁ • b + w₂ • d := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ h12_ne, mul_div_cancel₀ _ h12_ne, add_assoc]
        rwa [hEq] at hcomb

  have hFaceSupport0 : ∀ {a b d : R3} {S : Set R3} {w₀ w₁ w₂ : ℝ},
      ¬ Collinear ℝ ({a, b, d} : Set R3) →
      S ⊆ ({a, b, d} : Set R3) →
      w₀ + w₁ + w₂ = 1 →
      w₀ • a + w₁ • b + w₂ • d ∈ convexHull ℝ S →
      0 < w₀ → a ∈ S := by
    intro a b d S w₀ w₁ w₂ hNC hS hw hmem hw₀_pos
    by_contra ha_not
    have hSub_bd : S ⊆ ({b, d} : Set R3) := by
      intro z hz
      have hz_abd := hS hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_abd ⊢
      rcases hz_abd with rfl | h_or
      · exact False.elim (ha_not hz)
      · exact h_or
    have hseg : w₀ • a + w₁ • b + w₂ • d ∈ segment ℝ b d := by
      rw [← convexHull_pair]
      exact convexHull_mono hSub_bd hmem
    obtain ⟨u₁, u₂, _, _, hu_sum, hu_eq⟩ := hMemSeg2.mp hseg
    have hu_eq' : (0 : ℝ) • a + u₁ • b + u₂ • d = w₀ • a + w₁ • b + w₂ • d := by
      simpa using hu_eq
    have h0 := (hBaryUnique hNC (by linarith : (0 : ℝ) + u₁ + u₂ = 1) hw hu_eq').1
    linarith

  have hFaceSupport : ∀ {a b d : R3} {S : Set R3} {w₀ w₁ w₂ : ℝ},
      ¬ Collinear ℝ ({a, b, d} : Set R3) →
      S ⊆ ({a, b, d} : Set R3) →
      w₀ + w₁ + w₂ = 1 →
      w₀ • a + w₁ • b + w₂ • d ∈ convexHull ℝ S →
      (0 < w₀ → a ∈ S) ∧ (0 < w₁ → b ∈ S) ∧ (0 < w₂ → d ∈ S) := by
    intro a b d S w₀ w₁ w₂ hNC hS hw hmem
    have hSet1 : ({b, d, a} : Set R3) = {a, b, d} := by ext z; simp; tauto
    have hSet2 : ({d, a, b} : Set R3) = {a, b, d} := by ext z; simp; tauto
    refine ⟨hFaceSupport0 hNC hS hw hmem, ?_, ?_⟩
    · refine hFaceSupport0 (hSet1.symm ▸ hNC) (hSet1.symm ▸ hS) (by linarith : w₁ + w₂ + w₀ = 1) ?_
      have hEq : w₁ • b + w₂ • d + w₀ • a = w₀ • a + w₁ • b + w₂ • d := by module
      rwa [hEq]
    · refine hFaceSupport0 (hSet2.symm ▸ hNC) (hSet2.symm ▸ hS) (by linarith : w₂ + w₀ + w₁ = 1) ?_
      have hEq : w₂ • d + w₀ • a + w₁ • b = w₀ • a + w₁ • b + w₂ • d := by module
      rwa [hEq]

  
  
  
  have hConj2 : ∀ (σ t : AnnTri3) (ℓ : R3 →ᵃ[ℝ] ℝ) (c : ℝ),
      ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) →
      annTriSet σ ⊆ annTriSet t →
      ℓ σ.1 = c → ℓ σ.2.1 = c → ℓ σ.2.2 = c →
      ℓ t.1 = c := by
    intro σ t ℓ c hNC hSub h1 h2 h3
    have hσ0_mem : σ.1 ∈ annTriSet t := hSub (subset_convexHull ℝ _ (by simp))
    have hσ1_mem : σ.2.1 ∈ annTriSet t := hSub (subset_convexHull ℝ _ (by simp))
    have hσ2_mem : σ.2.2 ∈ annTriSet t := hSub (subset_convexHull ℝ _ (by simp))
    obtain ⟨α₀, β₀, γ₀, _, _, _, hsum0, hEq0⟩ := (hTriBaryIff t.1 t.2.1 t.2.2 σ.1).mp hσ0_mem
    obtain ⟨α₁, β₁, γ₁, _, _, _, hsum1, hEq1⟩ := (hTriBaryIff t.1 t.2.1 t.2.2 σ.2.1).mp hσ1_mem
    obtain ⟨α₂, β₂, γ₂, _, _, _, hsum2, hEq2⟩ := (hTriBaryIff t.1 t.2.1 t.2.2 σ.2.2).mp hσ2_mem
    let D : ℝ := (β₁ - β₀) * (γ₂ - γ₀) - (β₂ - β₀) * (γ₁ - γ₀)
    have hD : D ≠ 0 := by
      intro hD0
      have hβ01 : β₀ = β₁ := by
        have hvec_u : (β₁ - β₂) • σ.1 + (β₂ - β₀) • σ.2.1 + (β₀ - β₁) • σ.2.2 = 0 := by
          have hc1 : (β₁ - β₂) * α₀ + (β₂ - β₀) * α₁ + (β₀ - β₁) * α₂ = 0 := by
            have hα0 : α₀ = 1 - β₀ - γ₀ := by linarith
            have hα1 : α₁ = 1 - β₁ - γ₁ := by linarith
            have hα2 : α₂ = 1 - β₂ - γ₂ := by linarith
            rw [hα0, hα1, hα2]
            dsimp only [D] at hD0
            linarith
          have hc2 : (β₁ - β₂) * β₀ + (β₂ - β₀) * β₁ + (β₀ - β₁) * β₂ = 0 := by ring
          have hc3 : (β₁ - β₂) * γ₀ + (β₂ - β₀) * γ₁ + (β₀ - β₁) * γ₂ = 0 := by
            dsimp only [D] at hD0
            linarith
          rw [hEq0, hEq1, hEq2]
          calc (β₁ - β₂) • (α₀ • t.1 + β₀ • t.2.1 + γ₀ • t.2.2) +
               (β₂ - β₀) • (α₁ • t.1 + β₁ • t.2.1 + γ₁ • t.2.2) +
               (β₀ - β₁) • (α₂ • t.1 + β₂ • t.2.1 + γ₂ • t.2.2)
              = ((β₁ - β₂) * α₀ + (β₂ - β₀) * α₁ + (β₀ - β₁) * α₂) • t.1 +
                ((β₁ - β₂) * β₀ + (β₂ - β₀) * β₁ + (β₀ - β₁) * β₂) • t.2.1 +
                ((β₁ - β₂) * γ₀ + (β₂ - β₀) * γ₁ + (β₀ - β₁) * γ₂) • t.2.2 := by module
            _ = (0 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 := by rw [hc1, hc2, hc3]
            _ = 0 := by simp
        have hu2 := (hZeroSum hNC (by ring : (β₁ - β₂) + (β₂ - β₀) + (β₀ - β₁) = 0) hvec_u).2.2
        linarith
      have hγ01 : γ₀ = γ₁ := by
        have hvec_v : (γ₁ - γ₂) • σ.1 + (γ₂ - γ₀) • σ.2.1 + (γ₀ - γ₁) • σ.2.2 = 0 := by
          have hc1 : (γ₁ - γ₂) * α₀ + (γ₂ - γ₀) * α₁ + (γ₀ - γ₁) * α₂ = 0 := by
            have hα0 : α₀ = 1 - β₀ - γ₀ := by linarith
            have hα1 : α₁ = 1 - β₁ - γ₁ := by linarith
            have hα2 : α₂ = 1 - β₂ - γ₂ := by linarith
            rw [hα0, hα1, hα2]
            dsimp only [D] at hD0
            linarith
          have hc2 : (γ₁ - γ₂) * β₀ + (γ₂ - γ₀) * β₁ + (γ₀ - γ₁) * β₂ = 0 := by
            dsimp only [D] at hD0
            linarith
          have hc3 : (γ₁ - γ₂) * γ₀ + (γ₂ - γ₀) * γ₁ + (γ₀ - γ₁) * γ₂ = 0 := by ring
          rw [hEq0, hEq1, hEq2]
          calc (γ₁ - γ₂) • (α₀ • t.1 + β₀ • t.2.1 + γ₀ • t.2.2) +
               (γ₂ - γ₀) • (α₁ • t.1 + β₁ • t.2.1 + γ₁ • t.2.2) +
               (γ₀ - γ₁) • (α₂ • t.1 + β₂ • t.2.1 + γ₂ • t.2.2)
              = ((γ₁ - γ₂) * α₀ + (γ₂ - γ₀) * α₁ + (γ₀ - γ₁) * α₂) • t.1 +
                ((γ₁ - γ₂) * β₀ + (γ₂ - γ₀) * β₁ + (γ₀ - γ₁) * β₂) • t.2.1 +
                ((γ₁ - γ₂) * γ₀ + (γ₂ - γ₀) * γ₁ + (γ₀ - γ₁) * γ₂) • t.2.2 := by module
            _ = (0 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 := by rw [hc1, hc2, hc3]
            _ = 0 := by simp
        have hv2 := (hZeroSum hNC (by ring : (γ₁ - γ₂) + (γ₂ - γ₀) + (γ₀ - γ₁) = 0) hvec_v).2.2
        linarith
      have hα01 : α₀ = α₁ := by linarith
      have hσ01 : σ.1 = σ.2.1 := by rw [hEq0, hEq1, hα01, hβ01, hγ01]
      exact (hDistinct3 hNC).1 hσ01
    let lam₀ : ℝ := (β₁ * γ₂ - γ₁ * β₂) / D
    let lam₁ : ℝ := (γ₀ * β₂ - β₀ * γ₂) / D
    let lam₂ : ℝ := (β₀ * γ₁ - γ₀ * β₁) / D
    have hlam_sum : lam₀ + lam₁ + lam₂ = 1 := by
      dsimp only [lam₀, lam₁, lam₂]
      field_simp [hD]
      dsimp only [D]
      ring
    have hlam_β : lam₀ * β₀ + lam₁ * β₁ + lam₂ * β₂ = 0 := by
      dsimp only [lam₀, lam₁, lam₂]
      field_simp [hD]
      ring
    have hlam_γ : lam₀ * γ₀ + lam₁ * γ₁ + lam₂ * γ₂ = 0 := by
      dsimp only [lam₀, lam₁, lam₂]
      field_simp [hD]
      ring
    have hlam_α : lam₀ * α₀ + lam₁ * α₁ + lam₂ * α₂ = 1 := by
      have hα0 : α₀ = 1 - β₀ - γ₀ := by linarith
      have hα1 : α₁ = 1 - β₁ - γ₁ := by linarith
      have hα2 : α₂ = 1 - β₂ - γ₂ := by linarith
      rw [hα0, hα1, hα2]
      linarith
    have ht1_eq : t.1 = lam₀ • σ.1 + lam₁ • σ.2.1 + lam₂ • σ.2.2 := by
      rw [hEq0, hEq1, hEq2]
      calc t.1
          = (1 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 := by simp
        _ = (lam₀ * α₀ + lam₁ * α₁ + lam₂ * α₂) • t.1 +
            (lam₀ * β₀ + lam₁ * β₁ + lam₂ * β₂) • t.2.1 +
            (lam₀ * γ₀ + lam₁ * γ₁ + lam₂ * γ₂) • t.2.2 := by rw [hlam_α, hlam_β, hlam_γ]
        _ = lam₀ • (α₀ • t.1 + β₀ • t.2.1 + γ₀ • t.2.2) +
            lam₁ • (α₁ • t.1 + β₁ • t.2.1 + γ₁ • t.2.2) +
            lam₂ • (α₂ • t.1 + β₂ • t.2.1 + γ₂ • t.2.2) := by module
    rw [ht1_eq, hAff3 ℓ lam₀ lam₁ lam₂ σ.1 σ.2.1 σ.2.2 hlam_sum, h1, h2, h3]
    calc lam₀ * c + lam₁ * c + lam₂ * c = (lam₀ + lam₁ + lam₂) * c := by ring
      _ = 1 * c := by rw [hlam_sum]
      _ = c := one_mul c

  
  
  
  have hTriLevelChord : ∀ (t : AnnTri3) (ℓ : R3 →ᵃ[ℝ] ℝ) (t_star : ℝ),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      ℓ t.1 ≠ t_star → ℓ t.2.1 ≠ t_star → ℓ t.2.2 ≠ t_star →
      ∀ v₀ ∈ annTriSet t, ℓ v₀ = t_star →
      ∃ (e_a e_b : R3 × R3) (q_a q_b : R3),
        e_a ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        e_b ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        q_a ∈ openSegment ℝ e_a.1 e_a.2 ∧
        q_b ∈ openSegment ℝ e_b.1 e_b.2 ∧
        q_a ≠ q_b ∧
        {y : R3 | y ∈ annTriSet t ∧ ℓ y = t_star} = segment ℝ q_a q_b ∧
        (∀ z ∈ openSegment ℝ q_a q_b,
          ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) ∧
        (∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
          ∀ x ∈ segment ℝ u w, ℓ x = t_star →
            (x = q_a ∧ q_b ∉ segment ℝ u w) ∨ (x = q_b ∧ q_a ∉ segment ℝ u w)) := by
    intro t ℓ t_star hNC h1 h2 h3 v₀ hv₀_mem hv₀_lvl
    let h : R3 → ℝ := fun x => ℓ x - t_star
    have hh2 : ∀ (a b : ℝ) (p₀ p₁ : R3), a + b = 1 →
        h (a • p₀ + b • p₁) = a * h p₀ + b * h p₁ := by
      intro a b p₀ p₁ hab
      dsimp only [h]
      rw [hAff2 ℓ a b p₀ p₁ hab]
      calc a * ℓ p₀ + b * ℓ p₁ - t_star
          = a * ℓ p₀ + b * ℓ p₁ - 1 * t_star := by ring
        _ = a * ℓ p₀ + b * ℓ p₁ - (a + b) * t_star := by rw [hab]
        _ = a * (ℓ p₀ - t_star) + b * (ℓ p₁ - t_star) := by ring
    have hh3 : ∀ (w₀ w₁ w₂ : ℝ) (p₀ p₁ p₂ : R3), w₀ + w₁ + w₂ = 1 →
        h (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ * h p₀ + w₁ * h p₁ + w₂ * h p₂ := by
      intro w₀ w₁ w₂ p₀ p₁ p₂ hw
      dsimp only [h]
      rw [hAff3 ℓ w₀ w₁ w₂ p₀ p₁ p₂ hw]
      calc w₀ * ℓ p₀ + w₁ * ℓ p₁ + w₂ * ℓ p₂ - t_star
          = w₀ * ℓ p₀ + w₁ * ℓ p₁ + w₂ * ℓ p₂ - 1 * t_star := by ring
        _ = w₀ * ℓ p₀ + w₁ * ℓ p₁ + w₂ * ℓ p₂ - (w₀ + w₁ + w₂) * t_star := by rw [hw]
        _ = w₀ * (ℓ p₀ - t_star) + w₁ * (ℓ p₁ - t_star) + w₂ * (ℓ p₂ - t_star) := by ring
    have hApex : ∀ (p₀ p₁ p₂ : R3),
        ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
        h p₀ * h p₁ < 0 → h p₀ * h p₂ < 0 →
        ∃ (q_a q_b : R3),
          q_a ∈ openSegment ℝ p₀ p₁ ∧
          q_b ∈ openSegment ℝ p₂ p₀ ∧
          q_a ≠ q_b ∧
          {y : R3 | y ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) ∧ ℓ y = t_star} = segment ℝ q_a q_b ∧
          (∀ z ∈ openSegment ℝ q_a q_b,
            ∃ u₀ u₁ u₂ : ℝ, 0 < u₀ ∧ 0 < u₁ ∧ 0 < u₂ ∧ u₀ + u₁ + u₂ = 1 ∧
              z = u₀ • p₀ + u₁ • p₁ + u₂ • p₂) := by
      intro p₀ p₁ p₂ hNC_p h01_neg h02_neg
      have hp0_ne : h p₀ ≠ 0 := fun hp0 => by rw [hp0, zero_mul] at h01_neg; linarith
      let α_a : ℝ := -h p₁ / (h p₀ - h p₁)
      let β_a : ℝ := h p₀ / (h p₀ - h p₁)
      let α_b : ℝ := -h p₂ / (h p₀ - h p₂)
      let γ_b : ℝ := h p₀ / (h p₀ - h p₂)
      have hSigns : 0 < α_a ∧ 0 < β_a ∧ 0 < α_b ∧ 0 < γ_b ∧
          h p₀ - h p₁ ≠ 0 ∧ h p₀ - h p₂ ≠ 0 := by
        rcases lt_or_gt_of_ne hp0_ne with hp0_neg | hp0_pos
        · have hp1_pos : 0 < h p₁ := by nlinarith
          have hp2_pos : 0 < h p₂ := by nlinarith
          exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
                 div_pos_of_neg_of_neg hp0_neg (by linarith),
                 div_pos_of_neg_of_neg (by linarith) (by linarith),
                 div_pos_of_neg_of_neg hp0_neg (by linarith),
                 by linarith, by linarith⟩
        · have hp1_neg : h p₁ < 0 := by nlinarith
          have hp2_neg : h p₂ < 0 := by nlinarith
          exact ⟨div_pos (by linarith) (by linarith),
                 div_pos hp0_pos (by linarith),
                 div_pos (by linarith) (by linarith),
                 div_pos hp0_pos (by linarith),
                 by linarith, by linarith⟩
      obtain ⟨hαa_pos, hβa_pos, hαb_pos, hγb_pos, hd01_ne, hd02_ne⟩ := hSigns
      have hsum_a : α_a + β_a = 1 := by dsimp only [α_a, β_a]; field_simp [hd01_ne]; ring
      have hsum_b : γ_b + α_b = 1 := by dsimp only [α_b, γ_b]; field_simp [hd02_ne]; ring
      let q_a : R3 := α_a • p₀ + β_a • p₁
      let q_b : R3 := γ_b • p₂ + α_b • p₀
      have hqa_open : q_a ∈ openSegment ℝ p₀ p₁ :=
        hMemOpenSeg2.mpr ⟨α_a, β_a, hαa_pos, hβa_pos, hsum_a, rfl⟩
      have hqb_open : q_b ∈ openSegment ℝ p₂ p₀ :=
        hMemOpenSeg2.mpr ⟨γ_b, α_b, hγb_pos, hαb_pos, hsum_b, rfl⟩
      have hh_qa : h q_a = 0 := by
        dsimp only [q_a]
        rw [hh2 α_a β_a p₀ p₁ hsum_a]
        dsimp only [α_a, β_a]
        field_simp [hd01_ne]
        ring
      have hh_qb : h q_b = 0 := by
        dsimp only [q_b]
        rw [hh2 γ_b α_b p₂ p₀ hsum_b]
        dsimp only [α_b, γ_b]
        field_simp [hd02_ne]
        ring
      have hqa_tri : q_a ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        (hTriBaryIff p₀ p₁ p₂ q_a).mpr
          ⟨α_a, β_a, 0, le_of_lt hαa_pos, le_of_lt hβa_pos, le_rfl, by linarith, by dsimp [q_a]; module⟩
      have hqb_tri : q_b ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        (hTriBaryIff p₀ p₁ p₂ q_b).mpr
          ⟨α_b, 0, γ_b, le_of_lt hαb_pos, le_rfl, le_of_lt hγb_pos, by linarith, by dsimp [q_b]; module⟩
      have hq_ne : q_a ≠ q_b := by
        intro hEq
        have hEq' : α_a • p₀ + β_a • p₁ + (0 : ℝ) • p₂ = α_b • p₀ + (0 : ℝ) • p₁ + γ_b • p₂ := by
          calc α_a • p₀ + β_a • p₁ + (0 : ℝ) • p₂ = q_a := by dsimp [q_a]; module
            _ = q_b := hEq
            _ = α_b • p₀ + (0 : ℝ) • p₁ + γ_b • p₂ := by dsimp [q_b]; module
        have hβ0 := (hBaryUnique hNC_p (by linarith) (by linarith) hEq').2.1
        linarith
      refine ⟨q_a, q_b, hqa_open, hqb_open, hq_ne, ?_, ?_⟩
      · ext y
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hy_tri, hy_lvl⟩
          obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu_sum, rfl⟩ :=
            (hTriBaryIff p₀ p₁ p₂ y).mp hy_tri
          have hhy : h (u₀ • p₀ + u₁ • p₁ + u₂ • p₂) = 0 := sub_eq_zero.mpr hy_lvl
          rw [hh3 u₀ u₁ u₂ p₀ p₁ p₂ hu_sum] at hhy
          have hp0_comb : h p₀ = u₁ * (h p₀ - h p₁) + u₂ * (h p₀ - h p₂) := by
            have hu₀_eq : u₀ = 1 - u₁ - u₂ := by linarith
            rw [hu₀_eq] at hhy
            linarith
          let θ₁ : ℝ := u₁ / β_a
          let θ₂ : ℝ := u₂ / γ_b
          have hθ₁_nn : 0 ≤ θ₁ := div_nonneg hu₁ (le_of_lt hβa_pos)
          have hθ₂_nn : 0 ≤ θ₂ := div_nonneg hu₂ (le_of_lt hγb_pos)
          have hβa_ne : β_a ≠ 0 := ne_of_gt hβa_pos
          have hγb_ne : γ_b ≠ 0 := ne_of_gt hγb_pos
          have hθ₁_mul : θ₁ * β_a = u₁ := div_mul_cancel₀ u₁ hβa_ne
          have hθ₂_mul : θ₂ * γ_b = u₂ := div_mul_cancel₀ u₂ hγb_ne
          have hθ_sum : θ₁ + θ₂ = 1 := by
            dsimp only [θ₁, θ₂, β_a, γ_b]
            rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, ← hp0_comb, div_self hp0_ne]
          have hθ_α : θ₁ * α_a + θ₂ * α_b = u₀ := by
            have hαa_eq : α_a = 1 - β_a := by linarith
            have hαb_eq : α_b = 1 - γ_b := by linarith
            calc θ₁ * α_a + θ₂ * α_b
                = θ₁ * (1 - β_a) + θ₂ * (1 - γ_b) := by rw [hαa_eq, hαb_eq]
              _ = (θ₁ + θ₂) - θ₁ * β_a - θ₂ * γ_b := by ring
              _ = 1 - u₁ - u₂ := by rw [hθ_sum, hθ₁_mul, hθ₂_mul]
              _ = u₀ := by linarith
          refine hMemSeg2.mpr ⟨θ₁, θ₂, hθ₁_nn, hθ₂_nn, hθ_sum, ?_⟩
          dsimp only [q_a, q_b]
          calc θ₁ • (α_a • p₀ + β_a • p₁) + θ₂ • (γ_b • p₂ + α_b • p₀)
              = (θ₁ * α_a + θ₂ * α_b) • p₀ + (θ₁ * β_a) • p₁ + (θ₂ * γ_b) • p₂ := by module
            _ = u₀ • p₀ + u₁ • p₁ + u₂ • p₂ := by rw [hθ_α, hθ₁_mul, hθ₂_mul]
        · intro hy_seg
          obtain ⟨θ₁, θ₂, hθ₁_nn, hθ₂_nn, hθ_sum, rfl⟩ := hMemSeg2.mp hy_seg
          refine ⟨convex_convexHull ℝ _ hqa_tri hqb_tri hθ₁_nn hθ₂_nn hθ_sum, ?_⟩
          have hhy := hh2 θ₁ θ₂ q_a q_b hθ_sum
          rw [hh_qa, hh_qb] at hhy
          dsimp only [h] at hhy
          linarith
      · intro z hz_open
        obtain ⟨θ₁, θ₂, hθ₁_pos, hθ₂_pos, hθ_sum, rfl⟩ := hMemOpenSeg2.mp hz_open
        refine ⟨θ₁ * α_a + θ₂ * α_b, θ₁ * β_a, θ₂ * γ_b,
          by positivity, by positivity, by positivity, ?_, by dsimp [q_a, q_b]; module⟩
        calc (θ₁ * α_a + θ₂ * α_b) + θ₁ * β_a + θ₂ * γ_b
            = θ₁ * (α_a + β_a) + θ₂ * (γ_b + α_b) := by ring
          _ = θ₁ * 1 + θ₂ * 1 := by rw [hsum_a, hsum_b]
          _ = 1 := by linarith
    have hh_t1_ne : h t.1 ≠ 0 := sub_ne_zero.mpr h1
    have hh_t2_ne : h t.2.1 ≠ 0 := sub_ne_zero.mpr h2
    have hh_t3_ne : h t.2.2 ≠ 0 := sub_ne_zero.mpr h3
    obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hc_sum, hv₀_eq⟩ :=
      (hTriBaryIff t.1 t.2.1 t.2.2 v₀).mp hv₀_mem
    have hhv₀ : c₀ * h t.1 + c₁ * h t.2.1 + c₂ * h t.2.2 = 0 := by
      have hh0 : h v₀ = 0 := sub_eq_zero.mpr hv₀_lvl
      rw [hv₀_eq, hh3 c₀ c₁ c₂ t.1 t.2.1 t.2.2 hc_sum] at hh0
      exact hh0
    have hRotEx : ∃ (e_a e_b : R3 × R3) (q_a q_b : R3),
        e_a ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        e_b ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        q_a ∈ openSegment ℝ e_a.1 e_a.2 ∧
        q_b ∈ openSegment ℝ e_b.1 e_b.2 ∧
        q_a ≠ q_b ∧
        {y : R3 | y ∈ annTriSet t ∧ ℓ y = t_star} = segment ℝ q_a q_b ∧
        (∀ z ∈ openSegment ℝ q_a q_b,
          ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) := by
      have hSet1 : ({t.2.1, t.2.2, t.1} : Set R3) = {t.1, t.2.1, t.2.2} := by ext z; simp; tauto
      have hSet2 : ({t.2.2, t.1, t.2.1} : Set R3) = {t.1, t.2.1, t.2.2} := by ext z; simp; tauto
      have hc_pos_or : 0 < c₀ ∨ 0 < c₁ ∨ 0 < c₂ := by
        rcases eq_or_lt_of_le hc₀ with rfl | h0p
        · rcases eq_or_lt_of_le hc₁ with rfl | h1p
          · right; right; linarith
          · exact Or.inr (Or.inl h1p)
        · exact Or.inl h0p
      rcases lt_or_gt_of_ne hh_t1_ne with s1_neg | s1_pos <;>
        rcases lt_or_gt_of_ne hh_t2_ne with s2_neg | s2_pos <;>
        rcases lt_or_gt_of_ne hh_t3_ne with s3_neg | s3_pos
      · exfalso
        have hm1 : c₀ * h t.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₀ (le_of_lt s1_neg)
        have hm2 : c₁ * h t.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁ (le_of_lt s2_neg)
        have hm3 : c₂ * h t.2.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂ (le_of_lt s3_neg)
        rcases hc_pos_or with hp | hp | hp
        · linarith [mul_neg_of_pos_of_neg hp s1_neg]
        · linarith [mul_neg_of_pos_of_neg hp s2_neg]
        · linarith [mul_neg_of_pos_of_neg hp s3_neg]
      · obtain ⟨q_a, q_b, hqa, hqb, hne, hseg, hint⟩ :=
          hApex t.2.2 t.1 t.2.1 (hSet2.symm ▸ hNC) (by nlinarith) (by nlinarith)
        refine ⟨(t.2.2, t.1), (t.2.1, t.2.2), q_a, q_b, by simp, by simp, hqa, hqb, hne, ?_, ?_⟩
        · simpa only [annTriSet, hSet2] using hseg
        · intro z hz
          obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum, rfl⟩ := hint z hz
          exact ⟨u₁, u₂, u₀, hu₁, hu₂, hu₀, by linarith, by module⟩
      · obtain ⟨q_a, q_b, hqa, hqb, hne, hseg, hint⟩ :=
          hApex t.2.1 t.2.2 t.1 (hSet1.symm ▸ hNC) (by nlinarith) (by nlinarith)
        refine ⟨(t.2.1, t.2.2), (t.1, t.2.1), q_a, q_b, by simp, by simp, hqa, hqb, hne, ?_, ?_⟩
        · simpa only [annTriSet, hSet1] using hseg
        · intro z hz
          obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum, rfl⟩ := hint z hz
          exact ⟨u₂, u₀, u₁, hu₂, hu₀, hu₁, by linarith, by module⟩
      · obtain ⟨q_a, q_b, hqa, hqb, hne, hseg, hint⟩ :=
          hApex t.1 t.2.1 t.2.2 hNC (by nlinarith) (by nlinarith)
        exact ⟨(t.1, t.2.1), (t.2.2, t.1), q_a, q_b, by simp, by simp, hqa, hqb, hne, hseg, hint⟩
      · obtain ⟨q_a, q_b, hqa, hqb, hne, hseg, hint⟩ :=
          hApex t.1 t.2.1 t.2.2 hNC (by nlinarith) (by nlinarith)
        exact ⟨(t.1, t.2.1), (t.2.2, t.1), q_a, q_b, by simp, by simp, hqa, hqb, hne, hseg, hint⟩
      · obtain ⟨q_a, q_b, hqa, hqb, hne, hseg, hint⟩ :=
          hApex t.2.1 t.2.2 t.1 (hSet1.symm ▸ hNC) (by nlinarith) (by nlinarith)
        refine ⟨(t.2.1, t.2.2), (t.1, t.2.1), q_a, q_b, by simp, by simp, hqa, hqb, hne, ?_, ?_⟩
        · simpa only [annTriSet, hSet1] using hseg
        · intro z hz
          obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum, rfl⟩ := hint z hz
          exact ⟨u₂, u₀, u₁, hu₂, hu₀, hu₁, by linarith, by module⟩
      · obtain ⟨q_a, q_b, hqa, hqb, hne, hseg, hint⟩ :=
          hApex t.2.2 t.1 t.2.1 (hSet2.symm ▸ hNC) (by nlinarith) (by nlinarith)
        refine ⟨(t.2.2, t.1), (t.2.1, t.2.2), q_a, q_b, by simp, by simp, hqa, hqb, hne, ?_, ?_⟩
        · simpa only [annTriSet, hSet2] using hseg
        · intro z hz
          obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum, rfl⟩ := hint z hz
          exact ⟨u₁, u₂, u₀, hu₁, hu₂, hu₀, by linarith, by module⟩
      · exfalso
        have hm1 : 0 ≤ c₀ * h t.1 := mul_nonneg hc₀ (le_of_lt s1_pos)
        have hm2 : 0 ≤ c₁ * h t.2.1 := mul_nonneg hc₁ (le_of_lt s2_pos)
        have hm3 : 0 ≤ c₂ * h t.2.2 := mul_nonneg hc₂ (le_of_lt s3_pos)
        rcases hc_pos_or with hp | hp | hp
        · linarith [mul_pos hp s1_pos]
        · linarith [mul_pos hp s2_pos]
        · linarith [mul_pos hp s3_pos]
    obtain ⟨e_a, e_b, q_a, q_b, hea, heb, hqa_open, hqb_open, hq_ne, hChordEq, hIntPos⟩ := hRotEx
    refine ⟨e_a, e_b, q_a, q_b, hea, heb, hqa_open, hqb_open, hq_ne, hChordEq, hIntPos, ?_⟩
    intro u hu w hw x hx_seg hx_lvl
    have hqa_lvl : ℓ q_a = t_star := by
      have hmem : q_a ∈ {y : R3 | y ∈ annTriSet t ∧ ℓ y = t_star} := by
        rw [hChordEq]; exact left_mem_segment ℝ q_a q_b
      exact hmem.2
    have hqb_lvl : ℓ q_b = t_star := by
      have hmem : q_b ∈ {y : R3 | y ∈ annTriSet t ∧ ℓ y = t_star} := by
        rw [hChordEq]; exact right_mem_segment ℝ q_a q_b
      exact hmem.2
    have hSegUnique : ∀ y₁ ∈ segment ℝ u w, ∀ y₂ ∈ segment ℝ u w,
        ℓ y₁ = t_star → ℓ y₂ = t_star → y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂ hl₁ hl₂
      obtain ⟨a₁, b₁, _, _, hab₁, rfl⟩ := hMemSeg2.mp hy₁
      obtain ⟨a₂, b₂, _, _, hab₂, rfl⟩ := hMemSeg2.mp hy₂
      have hhu_ne : h u ≠ 0 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · exact hh_t1_ne
        · exact hh_t2_ne
        · exact hh_t3_ne
      have hh1_0 : a₁ * h u + b₁ * h w = 0 := by
        rw [← hh2 a₁ b₁ u w hab₁]; exact sub_eq_zero.mpr hl₁
      have hh2_0 : a₂ * h u + b₂ * h w = 0 := by
        rw [← hh2 a₂ b₂ u w hab₂]; exact sub_eq_zero.mpr hl₂
      have hdiff_ne : h w - h u ≠ 0 := by
        intro hd0
        have hwu : h w = h u := sub_eq_zero.mp hd0
        rw [hwu] at hh1_0
        have : (a₁ + b₁) * h u = 0 := by linarith
        rw [hab₁, one_mul] at this
        exact hhu_ne this
      have hb_eq : b₁ = b₂ := by
        have hprod : (b₁ - b₂) * (h w - h u) = 0 := by
          have ha1' : a₁ = 1 - b₁ := by linarith
          have ha2' : a₂ = 1 - b₂ := by linarith
          rw [ha1'] at hh1_0
          rw [ha2'] at hh2_0
          linarith
        rcases mul_eq_zero.mp hprod with hb0 | hd0
        · linarith
        · exact False.elim (hdiff_ne hd0)
      have ha_eq : a₁ = a₂ := by linarith
      rw [ha_eq, hb_eq]
    have hx_tri : x ∈ annTriSet t := segment_subset_convexHull hu hw hx_seg
    have hx_chord : x ∈ segment ℝ q_a q_b := by
      rw [← hChordEq]; exact ⟨hx_tri, hx_lvl⟩
    obtain ⟨ca, cb, hca_nn, hcb_nn, hcab, hx_eq⟩ := hMemSeg2.mp hx_chord
    by_cases hcb0 : cb = 0
    · left
      have hca1 : ca = 1 := by linarith
      have hx_qa : x = q_a := by rw [← hx_eq, hca1, hcb0]; simp
      refine ⟨hx_qa, fun hqb_seg => hq_ne ?_⟩
      exact hSegUnique q_a (hx_qa ▸ hx_seg) q_b hqb_seg hqa_lvl hqb_lvl
    · by_cases hca0 : ca = 0
      · right
        have hcb1 : cb = 1 := by linarith
        have hx_qb : x = q_b := by rw [← hx_eq, hca0, hcb1]; simp
        refine ⟨hx_qb, fun hqa_seg => hq_ne ?_⟩
        exact hSegUnique q_a hqa_seg q_b (hx_qb ▸ hx_seg) hqa_lvl hqb_lvl
      · exfalso
        have hca_pos : 0 < ca := lt_of_le_of_ne hca_nn (Ne.symm hca0)
        have hcb_pos : 0 < cb := lt_of_le_of_ne hcb_nn (Ne.symm hcb0)
        have hx_open : x ∈ openSegment ℝ q_a q_b :=
          hMemOpenSeg2.mpr ⟨ca, cb, hca_pos, hcb_pos, hcab, hx_eq⟩
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hx_bary⟩ := hIntPos x hx_open
        have hSub_uw : ({u, w} : Set R3) ⊆ {t.1, t.2.1, t.2.2} := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact hu
          · exact hw
        have hx_hull_uw : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 ∈ convexHull ℝ ({u, w} : Set R3) := by
          rw [← hx_bary, convexHull_pair]
          exact hx_seg
        obtain ⟨hf0, hf1, hf2⟩ := hFaceSupport hNC hSub_uw hw_sum hx_hull_uw
        obtain ⟨hd12, hd23, hd31⟩ := hDistinct3 hNC
        exact hNoThreeInTwo hd12 hd23 hd31 (hf0 hw₀) (hf1 hw₁) (hf2 hw₂)

  
  
  
  let dirEdgesOf : AnnTri3 → List (R3 × R3) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hNodupAppendDisj : ∀ {α : Type} {l₁ l₂ : List α} {x : α},
      (l₁ ++ l₂).Nodup → x ∈ l₁ → x ∈ l₂ → False := by
    intro α l₁
    induction l₁ with
    | nil =>
        intro _ _ _ hx₁ _
        cases hx₁
    | cons a as ih =>
        intro l₂ x hNod hx₁ hx₂
        rw [List.cons_append] at hNod
        obtain ⟨ha_not, has_nod⟩ := List.nodup_cons.mp hNod
        rcases List.mem_cons.mp hx₁ with rfl | hx_as
        · exact ha_not (List.mem_append_right as hx₂)
        · exact ih has_nod hx_as hx₂

  have hUniqueEdgeTri : ∀ (L : List AnnTri3),
      L.Nodup → (L.flatMap dirEdgesOf).Nodup →
      ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3,
        e ∈ dirEdgesOf t₁ → e ∈ dirEdgesOf t₂ → t₁ = t₂ := by
    intro L
    induction L with
    | nil =>
        intro _ _ t₁ ht₁
        cases ht₁
    | cons hd tl ih =>
        intro hNodupL hNodupE t₁ ht₁ t₂ ht₂ e he₁ he₂
        obtain ⟨_, hNodup_tl⟩ := List.nodup_cons.mp hNodupL
        rw [List.flatMap_cons] at hNodupE
        have hNodupE_tl : (tl.flatMap dirEdgesOf).Nodup := (List.nodup_append.mp hNodupE).2.1
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
        · rfl
        · exfalso
          exact hNodupAppendDisj hNodupE he₁ (List.mem_flatMap.mpr ⟨t₂, ht₂_tl, he₂⟩)
        · exfalso
          exact hNodupAppendDisj hNodupE he₂ (List.mem_flatMap.mpr ⟨t₁, ht₁_tl, he₁⟩)
        · exact ih hNodup_tl hNodupE_tl t₁ ht₁_tl t₂ ht₂_tl e he₁ he₂

  have hNoOppFan : ∀ {arrows : List (R3 × R3)} {a b d : R3},
      IsValidVertexFan arrows a → (b, d) ∈ arrows → (d, b) ∈ arrows → False := by
    rintro arrows a b d ⟨us, hNodup_us, _, hFanCases⟩ hbd hdb
    rcases hFanCases with ⟨hLen3, hPerm⟩ | ⟨hLen2, hPerm⟩
    · have hbd' := hPerm.mem_iff.mp hbd
      have hdb' := hPerm.mem_iff.mp hdb
      rcases List.mem_map.mp hbd' with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp hdb' with ⟨j, _, hj_eq⟩
      obtain ⟨hi_b, hi_d⟩ := Prod.mk.inj hi_eq
      obtain ⟨hj_d, hj_b⟩ := Prod.mk.inj hj_eq
      have hpos : 0 < us.length := by omega
      have hij : (i.val + 1) % us.length = j.val :=
        (hNodup_us.getElem_inj_iff
          (hi := Nat.mod_lt _ hpos) (hj := j.isLt)).mp (hi_d.trans hj_d.symm)
      have hji : (j.val + 1) % us.length = i.val :=
        (hNodup_us.getElem_inj_iff
          (hi := Nat.mod_lt _ hpos) (hj := i.isLt)).mp (hj_b.trans hi_b.symm)
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      by_cases hi1 : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi1] at hij
        by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hj1] at hji
          omega
        · have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at hji
          omega
      · have hi_end : i.val + 1 = us.length := by omega
        rw [hi_end, Nat.mod_self] at hij
        have hj1 : j.val + 1 < us.length := by omega
        rw [Nat.mod_eq_of_lt hj1] at hji
        omega
    · have hbd' := hPerm.mem_iff.mp hbd
      have hdb' := hPerm.mem_iff.mp hdb
      rcases List.mem_map.mp hbd' with ⟨i, _, hi_eq⟩
      rcases List.mem_map.mp hdb' with ⟨j, _, hj_eq⟩
      obtain ⟨hi_b, hi_d⟩ := Prod.mk.inj hi_eq
      obtain ⟨hj_d, hj_b⟩ := Prod.mk.inj hj_eq
      have hij : i.val + 1 = j.val :=
        (hNodup_us.getElem_inj_iff
          (hi := by omega) (hj := by omega)).mp (hi_d.trans hj_d.symm)
      have hji : j.val + 1 = i.val :=
        (hNodup_us.getElem_inj_iff
          (hi := by omega) (hj := by omega)).mp (hj_b.trans hi_b.symm)
      omega

  have hMemSurfVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ τ ∈ K, v ∈ ([τ.1, τ.2.1, τ.2.2] : List R3) := by
    intro K v
    unfold annSurfVerts
    exact (@List.mem_dedup R3 (Classical.decEq R3) v _).trans List.mem_flatMap

  have hVertInSurfVerts : ∀ (K : List AnnTri3) (t : AnnTri3), t ∈ K →
      t.1 ∈ annSurfVerts K ∧ t.2.1 ∈ annSurfVerts K ∧ t.2.2 ∈ annSurfVerts K := by
    intro K t ht
    exact ⟨(hMemSurfVerts K t.1).mpr ⟨t, ht, by simp⟩,
           (hMemSurfVerts K t.2.1).mpr ⟨t, ht, by simp⟩,
           (hMemSurfVerts K t.2.2).mpr ⟨t, ht, by simp⟩⟩

  have hConj1 : ∀ (K : List AnnTri3),
      IsOrientedTriSurf2 K →
      ∀ v ∈ annSurfVerts K, ∀ t ∈ K, v ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K hOri v hv t ht hv_t
    rcases (hMemSurfVerts K v).mp hv with ⟨τ, hτ, hv_τ_list⟩
    have hNC_τ := hOri.2.2.1 τ hτ
    have hv_τ_set : v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ_list
      simpa using hv_τ_list
    have hv_inter : v ∈ annTriSet τ ∩ annTriSet t :=
      ⟨subset_convexHull ℝ _ hv_τ_set, hv_t⟩
    rw [hOri.2.2.2.1 τ hτ t ht] at hv_inter
    let S : Set R3 := ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)
    have hS_sub : S ⊆ ({τ.1, τ.2.1, τ.2.2} : Set R3) := Set.inter_subset_left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_τ_set
    rcases hv_τ_set with rfl | rfl | rfl
    · have hmem : (1 : ℝ) • τ.1 + (0 : ℝ) • τ.2.1 + (0 : ℝ) • τ.2.2 ∈ convexHull ℝ S := by
        simpa using hv_inter
      exact ((hFaceSupport hNC_τ hS_sub (by norm_num) hmem).1 one_pos).2
    · have hmem : (0 : ℝ) • τ.1 + (1 : ℝ) • τ.2.1 + (0 : ℝ) • τ.2.2 ∈ convexHull ℝ S := by
        simpa using hv_inter
      exact ((hFaceSupport hNC_τ hS_sub (by norm_num) hmem).2.1 one_pos).2
    · have hmem : (0 : ℝ) • τ.1 + (0 : ℝ) • τ.2.1 + (1 : ℝ) • τ.2.2 ∈ convexHull ℝ S := by
        simpa using hv_inter
      exact ((hFaceSupport hNC_τ hS_sub (by norm_num) hmem).2.2 one_pos).2

  have hSurfStars : ∀ (K : List AnnTri3), IsOrientedTriSurf2 K →
      (∀ t₁ ∈ K, ∀ w₀ w₁ w₂ : ℝ,
        0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
        let v := w₀ • t₁.1 + w₁ • t₁.2.1 + w₂ • t₁.2.2
        v ∉ annBdryCarrier K ∧ ∀ t ∈ K, v ∈ annTriSet t → t = t₁) ∧
      (∀ t₁ ∈ K, ∀ e ∈ dirEdgesOf t₁, ∀ v ∈ openSegment ℝ e.1 e.2,
        ((e.2, e.1) ∉ annDirEdges K →
          v ∈ annBdryCarrier K ∧ ∀ t ∈ K, v ∈ annTriSet t → t = t₁) ∧
        ((e.2, e.1) ∈ annDirEdges K →
          v ∉ annBdryCarrier K ∧
          ∃ t₂ ∈ K, t₂ ≠ t₁ ∧
            annTriSet t₁ ∩ annTriSet t₂ = segment ℝ e.1 e.2 ∧
            ({e.1, e.2} : Set R3) ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            ∀ t ∈ K, v ∈ annTriSet t → t = t₁ ∨ t = t₂)) := by
    intro K hOri
    obtain ⟨hNodup_K, hNodup_E, hNC_K, hInter_K, hFan_K⟩ := hOri
    have hUniqE : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ e : R3 × R3,
        e ∈ dirEdgesOf t₁ → e ∈ dirEdgesOf t₂ → t₁ = t₂ :=
      hUniqueEdgeTri K hNodup_K hNodup_E
    have hLinkArrowsTri : ∀ t ∈ K,
        (t.2.1, t.2.2) ∈ annLinkArrows K t.1 ∧
        (t.2.2, t.1) ∈ annLinkArrows K t.2.1 ∧
        (t.1, t.2.1) ∈ annLinkArrows K t.2.2 := by
      intro t ht
      obtain ⟨hd12, hd23, hd31⟩ := hDistinct3 (hNC_K t ht)
      unfold annLinkArrows
      refine ⟨?_, ?_, ?_⟩
      · refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, ↓reduceIte]
      · refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, Ne.symm hd12, ↓reduceIte]
      · refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, hd31, Ne.symm hd23, ↓reduceIte]
    have hSameVertsEq : ∀ t₁ ∈ K, ∀ t₂ ∈ K,
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hSubV
      rcases t₁ with ⟨a, b, d⟩
      rcases t₂ with ⟨x₀, x₁, x₂⟩
      obtain ⟨hab, hbd, hda⟩ := hDistinct3 (hNC_K (a, b, d) ht₁)
      have ha_fan : IsValidVertexFan (annLinkArrows K a) a :=
        hFan_K a (hVertInSurfVerts K (a, b, d) ht₁).1
      have habd_arrow : (b, d) ∈ annLinkArrows K a := (hLinkArrowsTri (a, b, d) ht₁).1
      have ha_in : a ∈ ({x₀, x₁, x₂} : Set R3) := hSubV (by simp)
      have hb_in : b ∈ ({x₀, x₁, x₂} : Set R3) := hSubV (by simp)
      have hd_in : d ∈ ({x₀, x₁, x₂} : Set R3) := hSubV (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_in hb_in hd_in
      rcases ha_in with rfl | rfl | rfl <;>
        rcases hb_in with rfl | rfl | rfl <;>
        rcases hd_in with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · exact False.elim (hab rfl)
      · exact False.elim (hab rfl)
      · exact False.elim (hda rfl)
      · exact False.elim (hbd rfl)
      · rfl
      · exact False.elim (hda rfl)
      · exfalso
        have hdb_arrow : (d, b) ∈ annLinkArrows K a := (hLinkArrowsTri (a, d, b) ht₂).1
        exact hNoOppFan ha_fan habd_arrow hdb_arrow
      · exact False.elim (hbd rfl)
      · exact False.elim (hbd rfl)
      · exact False.elim (hda rfl)
      · exfalso
        have hdb_arrow : (d, b) ∈ annLinkArrows K a := (hLinkArrowsTri (b, a, d) ht₂).2.1
        exact hNoOppFan ha_fan habd_arrow hdb_arrow
      · exact False.elim (hab rfl)
      · exact False.elim (hab rfl)
      · exact False.elim (hab rfl)
      · exact hUniqE (a, b, d) ht₁ (d, a, b) ht₂ (a, b) (by simp [dirEdgesOf]) (by simp [dirEdgesOf])
      · exact False.elim (hda rfl)
      · exact False.elim (hbd rfl)
      · exact False.elim (hbd rfl)
      · exact hUniqE (a, b, d) ht₁ (b, d, a) ht₂ (a, b) (by simp [dirEdgesOf]) (by simp [dirEdgesOf])
      · exact False.elim (hda rfl)
      · exfalso
        have hdb_arrow : (d, b) ∈ annLinkArrows K a := (hLinkArrowsTri (d, b, a) ht₂).2.2
        exact hNoOppFan ha_fan habd_arrow hdb_arrow
      · exact False.elim (hbd rfl)
      · exact False.elim (hda rfl)
      · exact False.elim (hab rfl)
      · exact False.elim (hab rfl)
      · exact False.elim (hab rfl)
    have hDirEdgeProps : ∀ {t : AnnTri3} {e : R3 × R3}, t ∈ K → e ∈ dirEdgesOf t →
        e.1 ≠ e.2 ∧ ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        (∀ a_w b_w : ℝ, 0 < a_w → 0 < b_w → a_w + b_w = 1 →
          ∀ S ⊆ ({t.1, t.2.1, t.2.2} : Set R3),
            a_w • e.1 + b_w • e.2 ∈ convexHull ℝ S → e.1 ∈ S ∧ e.2 ∈ S) := by
      intro t e ht he
      have hNC_t := hNC_K t ht
      obtain ⟨hd12, hd23, hd31⟩ := hDistinct3 hNC_t
      simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨hd12, ?_, ?_⟩
        · intro z hz; simp at hz ⊢; tauto
        · intro a_w b_w ha hb hab S hS hmem
          have hmem' : a_w • t.1 + b_w • t.2.1 + (0 : ℝ) • t.2.2 ∈ convexHull ℝ S := by simpa using hmem
          have hf := hFaceSupport hNC_t hS (by linarith) hmem'
          exact ⟨hf.1 ha, hf.2.1 hb⟩
      · refine ⟨hd23, ?_, ?_⟩
        · intro z hz; simp at hz ⊢; tauto
        · intro a_w b_w ha hb hab S hS hmem
          have hmem' : (0 : ℝ) • t.1 + a_w • t.2.1 + b_w • t.2.2 ∈ convexHull ℝ S := by
            have hEq : (0 : ℝ) • t.1 + a_w • t.2.1 + b_w • t.2.2 = a_w • t.2.1 + b_w • t.2.2 := by module
            rwa [hEq]
          have hf := hFaceSupport hNC_t hS (by linarith) hmem'
          exact ⟨hf.2.1 ha, hf.2.2 hb⟩
      · refine ⟨hd31, ?_, ?_⟩
        · intro z hz; simp at hz ⊢; tauto
        · intro a_w b_w ha hb hab S hS hmem
          have hmem' : b_w • t.1 + (0 : ℝ) • t.2.1 + a_w • t.2.2 ∈ convexHull ℝ S := by
            have hEq : b_w • t.1 + (0 : ℝ) • t.2.1 + a_w • t.2.2 = a_w • t.2.2 + b_w • t.1 := by module
            rwa [hEq]
          have hf := hFaceSupport hNC_t hS (by linarith) hmem'
          exact ⟨hf.2.2 ha, hf.1 hb⟩
    have hTwoVertsEdge : ∀ {t : AnnTri3} {u w : R3},
        u ∈ ({t.1, t.2.1, t.2.2} : Set R3) → w ∈ ({t.1, t.2.1, t.2.2} : Set R3) → u ≠ w →
        (u, w) ∈ dirEdgesOf t ∨ (w, u) ∈ dirEdgesOf t := by
      intro t u w hu hw hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact Or.inl (by simp [dirEdgesOf])
      · exact Or.inr (by simp [dirEdgesOf])
      · exact Or.inr (by simp [dirEdgesOf])
      · exact False.elim (hne rfl)
      · exact Or.inl (by simp [dirEdgesOf])
      · exact Or.inl (by simp [dirEdgesOf])
      · exact Or.inr (by simp [dirEdgesOf])
      · exact False.elim (hne rfl)
    refine ⟨?_, ?_⟩
    · 
      intro t₁ ht₁ w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum v
      have hv_t₁ : v ∈ annTriSet t₁ :=
        (hTriBaryIff t₁.1 t₁.2.1 t₁.2.2 v).mpr
          ⟨w₀, w₁, w₂, le_of_lt hw₀, le_of_lt hw₁, le_of_lt hw₂, hw_sum, rfl⟩
      have hOnlyT1 : ∀ t ∈ K, v ∈ annTriSet t → t = t₁ := by
        intro t ht hv_t
        have hv_inter : v ∈ annTriSet t₁ ∩ annTriSet t := ⟨hv_t₁, hv_t⟩
        rw [hInter_K t₁ ht₁ t ht] at hv_inter
        let S : Set R3 := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)
        obtain ⟨hf0, hf1, hf2⟩ :=
          hFaceSupport (hNC_K t₁ ht₁) Set.inter_subset_left hw_sum hv_inter
        have hSubV : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hf0 hw₀).2
          · exact (hf1 hw₁).2
          · exact (hf2 hw₂).2
        exact (hSameVertsEq t₁ ht₁ t ht hSubV).symm
      refine ⟨?_, hOnlyT1⟩
      rintro ⟨e, he_bdry, hv_seg⟩
      unfold annBdryEdges at he_bdry
      obtain ⟨he_dir, _⟩ := List.mem_filter.mp he_bdry
      unfold annDirEdges at he_dir
      obtain ⟨t₂, ht₂, he_t₂⟩ := List.mem_flatMap.mp he_dir
      obtain ⟨_, he_sub₂, _⟩ := hDirEdgeProps ht₂ he_t₂
      have hv_t₂ : v ∈ annTriSet t₂ :=
        segment_subset_convexHull (he_sub₂ (by simp)) (he_sub₂ (by simp)) hv_seg
      have ht₂_eq : t₂ = t₁ := hOnlyT1 t₂ ht₂ hv_t₂
      subst ht₂_eq
      have hv_hull_e : v ∈ convexHull ℝ ({e.1, e.2} : Set R3) := by
        rwa [convexHull_pair]
      obtain ⟨hf0, hf1, hf2⟩ := hFaceSupport (hNC_K t₂ ht₁) he_sub₂ hw_sum hv_hull_e
      obtain ⟨hd12, hd23, hd31⟩ := hDistinct3 (hNC_K t₂ ht₁)
      exact hNoThreeInTwo hd12 hd23 hd31 (hf0 hw₀) (hf1 hw₁) (hf2 hw₂)
    · 
      intro t₁ ht₁ e he_t₁ v hv_open
      obtain ⟨a_w, b_w, ha_w, hb_w, hab_w, hv_eq⟩ := hMemOpenSeg2.mp hv_open
      obtain ⟨he_ne, he_sub₁, he_supp₁⟩ := hDirEdgeProps ht₁ he_t₁
      have hv_seg_e : v ∈ segment ℝ e.1 e.2 := openSegment_subset_segment ℝ e.1 e.2 hv_open
      have hv_t₁ : v ∈ annTriSet t₁ :=
        segment_subset_convexHull (he_sub₁ (by simp)) (he_sub₁ (by simp)) hv_seg_e
      have hhe_dir : e ∈ annDirEdges K := List.mem_flatMap.mpr ⟨t₁, ht₁, he_t₁⟩
      have hContainEdges : ∀ t ∈ K, v ∈ annTriSet t →
          e ∈ dirEdgesOf t ∨ (e.2, e.1) ∈ dirEdgesOf t := by
        intro t ht hv_t
        have hv_inter : a_w • e.1 + b_w • e.2 ∈ annTriSet t₁ ∩ annTriSet t := by
          rw [hv_eq]; exact ⟨hv_t₁, hv_t⟩
        rw [hInter_K t₁ ht₁ t ht] at hv_inter
        obtain ⟨he1_in, he2_in⟩ :=
          he_supp₁ a_w b_w ha_w hb_w hab_w _ Set.inter_subset_left hv_inter
        exact hTwoVertsEdge he1_in.2 he2_in.2 he_ne
      refine ⟨?_, ?_⟩
      · intro hNotOpp
        have he_bdry : e ∈ annBdryEdges K := by
          unfold annBdryEdges
          refine List.mem_filter.mpr ⟨hhe_dir, ?_⟩
          simp only [decide_eq_true_eq]
          exact hNotOpp
        refine ⟨⟨e, he_bdry, hv_seg_e⟩, ?_⟩
        intro t ht hv_t
        rcases hContainEdges t ht hv_t with he_t | hopp_t
        · exact hUniqE t ht t₁ ht₁ e he_t he_t₁
        · exact False.elim (hNotOpp (List.mem_flatMap.mpr ⟨t, ht, hopp_t⟩))
      · intro hOpp
        have hv_not_bdry : v ∉ annBdryCarrier K := by
          rintro ⟨e', he'_bdry, hv_seg'⟩
          unfold annBdryEdges at he'_bdry
          obtain ⟨he'_dir, hNotOpp'⟩ := List.mem_filter.mp he'_bdry
          simp only [decide_eq_true_eq] at hNotOpp'
          obtain ⟨t', ht', he'_t'⟩ := List.mem_flatMap.mp he'_dir
          obtain ⟨_, he'_sub, _⟩ := hDirEdgeProps ht' he'_t'
          have hv_t' : v ∈ annTriSet t' :=
            segment_subset_convexHull (he'_sub (by simp)) (he'_sub (by simp)) hv_seg'
          have he_in_t' : e ∈ dirEdgesOf t' ∨ (e.2, e.1) ∈ dirEdgesOf t' :=
            hContainEdges t' ht' hv_t'
          have hv_hull_e' : a_w • e.1 + b_w • e.2 ∈ convexHull ℝ ({e'.1, e'.2} : Set R3) := by
            rwa [hv_eq, convexHull_pair]
          have he_in_e' : e.1 ∈ ({e'.1, e'.2} : Set R3) ∧ e.2 ∈ ({e'.1, e'.2} : Set R3) := by
            rcases he_in_t' with he_f | he_r
            · exact (hDirEdgeProps ht' he_f).2.2 a_w b_w ha_w hb_w hab_w _ he'_sub hv_hull_e'
            · obtain ⟨he2, he1⟩ :=
                (hDirEdgeProps ht' he_r).2.2 b_w a_w hb_w ha_w (by linarith) _ he'_sub
                  (by
                    have hEq : b_w • e.2 + a_w • e.1 = a_w • e.1 + b_w • e.2 := by module
                    rwa [hEq])
              exact ⟨he1, he2⟩
          obtain ⟨he1_in, he2_in⟩ := he_in_e'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1_in he2_in
          rcases he1_in with h11 | h12 <;> rcases he2_in with h21 | h22
          · exact he_ne (h11.trans h21.symm)
          · have he'_eq : e' = e := Prod.ext h11.symm h22.symm
            rw [he'_eq] at hNotOpp'
            exact hNotOpp' hOpp
          · have hopp_eq : (e'.2, e'.1) = e := Prod.ext h12.symm h21.symm
            rw [hopp_eq] at hNotOpp'
            exact hNotOpp' hhe_dir
          · exact he_ne (h12.trans h22.symm)
        obtain ⟨t₂, ht₂, hopp_t₂⟩ := List.mem_flatMap.mp hOpp
        have ht₂_ne : t₂ ≠ t₁ := by
          intro hEq
          subst hEq
          obtain ⟨hd12, hd23, hd31⟩ := hDistinct3 (hNC_K t₂ ht₁)
          simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he_t₁ hopp_t₂
          rcases he_t₁ with rfl | rfl | rfl <;>
            rcases hopp_t₂ with hopp | hopp | hopp <;>
            (obtain ⟨hA, hB⟩ := Prod.mk.inj hopp; dsimp only at hA hB;
             first
             | exact hd12 hA | exact hd12 hB | exact hd12 hB.symm
             | exact hd23 hA | exact hd23 hB | exact hd23 hB.symm
             | exact hd31 hA | exact hd31 hB | exact hd31 hB.symm)
        obtain ⟨_, hopp_sub₂, _⟩ := hDirEdgeProps ht₂ hopp_t₂
        have he_sub₂ : ({e.1, e.2} : Set R3) ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact hopp_sub₂ (by simp)
          · exact hopp_sub₂ (by simp)
        have hV_inter : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) =
            {e.1, e.2} := by
          ext z
          constructor
          · rintro ⟨hz₁, hz₂⟩
            by_contra hz_not
            have hSubAll : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
              simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he_t₁
              rcases he_t₁ with rfl | rfl | rfl
              · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz₁ hz_not
                rcases hz₁ with rfl | rfl | rfl
                · exact False.elim (hz_not.1 rfl)
                · exact False.elim (hz_not.2 rfl)
                · intro w hw
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact he_sub₂ (by simp)
                  · exact he_sub₂ (by simp)
                  · exact hz₂
              · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz₁ hz_not
                rcases hz₁ with rfl | rfl | rfl
                · intro w hw
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact hz₂
                  · exact he_sub₂ (by simp)
                  · exact he_sub₂ (by simp)
                · exact False.elim (hz_not.1 rfl)
                · exact False.elim (hz_not.2 rfl)
              · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz₁ hz_not
                rcases hz₁ with rfl | rfl | rfl
                · exact False.elim (hz_not.2 rfl)
                · intro w hw
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact he_sub₂ (by simp)
                  · exact hz₂
                  · exact he_sub₂ (by simp)
                · exact False.elim (hz_not.1 rfl)
            exact ht₂_ne (hSameVertsEq t₁ ht₁ t₂ ht₂ hSubAll).symm
          · intro hz_e
            exact ⟨he_sub₁ hz_e, he_sub₂ hz_e⟩
        have hHullInter : annTriSet t₁ ∩ annTriSet t₂ = segment ℝ e.1 e.2 := by
          rw [hInter_K t₁ ht₁ t₂ ht₂, hV_inter, convexHull_pair]
        refine ⟨hv_not_bdry, t₂, ht₂, ht₂_ne, hHullInter, he_sub₂, ?_⟩
        intro t ht hv_t
        rcases hContainEdges t ht hv_t with he_t | hopp_t
        · exact Or.inl (hUniqE t ht t₁ ht₁ e he_t he_t₁)
        · exact Or.inr (hUniqE t ht t₂ ht₂ (e.2, e.1) hopp_t hopp_t₂)

  
  
  
  refine ⟨hConj1, hConj2, ?_⟩
  intro K ϕ t_star hOri hAff hAvoid v hv_car hϕv
  obtain ⟨hIntStar, hEdgeStar⟩ := hSurfStars K hOri
  obtain ⟨t₁, ht₁, hv_t₁⟩ := hv_car
  have hTriChordϕ : ∀ t ∈ K, ∀ v₀ ∈ annTriSet t, ϕ v₀ = t_star →
      ∃ (e_a e_b : R3 × R3) (q_a q_b : R3),
        e_a ∈ dirEdgesOf t ∧
        e_b ∈ dirEdgesOf t ∧
        q_a ∈ openSegment ℝ e_a.1 e_a.2 ∧
        q_b ∈ openSegment ℝ e_b.1 e_b.2 ∧
        q_a ≠ q_b ∧
        {y : R3 | y ∈ annTriSet t ∧ ϕ y = t_star} = segment ℝ q_a q_b ∧
        (∀ z ∈ openSegment ℝ q_a q_b,
          ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) ∧
        (∀ u ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3),
          ∀ x ∈ segment ℝ u w, ϕ x = t_star →
            (x = q_a ∧ q_b ∉ segment ℝ u w) ∨ (x = q_b ∧ q_a ∉ segment ℝ u w)) := by
    intro t ht v₀ hv₀_mem hv₀_ϕ
    obtain ⟨ℓ, hEq_ℓ⟩ := hAff t ht
    obtain ⟨hv1_S, hv2_S, hv3_S⟩ := hVertInSurfVerts K t ht
    have hℓ1 : ℓ t.1 ≠ t_star := by
      rw [← hEq_ℓ (subset_convexHull ℝ _ (by simp))]; exact hAvoid t.1 hv1_S
    have hℓ2 : ℓ t.2.1 ≠ t_star := by
      rw [← hEq_ℓ (subset_convexHull ℝ _ (by simp))]; exact hAvoid t.2.1 hv2_S
    have hℓ3 : ℓ t.2.2 ≠ t_star := by
      rw [← hEq_ℓ (subset_convexHull ℝ _ (by simp))]; exact hAvoid t.2.2 hv3_S
    have hℓ_v₀ : ℓ v₀ = t_star := (hEq_ℓ hv₀_mem).symm.trans hv₀_ϕ
    obtain ⟨e_a, e_b, q_a, q_b, hea, heb, hqa, hqb, hne, hseg, hint, hedge⟩ :=
      hTriLevelChord t ℓ t_star (hOri.2.2.1 t ht) hℓ1 hℓ2 hℓ3 v₀ hv₀_mem hℓ_v₀
    refine ⟨e_a, e_b, q_a, q_b, hea, heb, hqa, hqb, hne, ?_, hint, ?_⟩
    · ext y
      simp only [Set.mem_ofPred_eq]
      rw [← hseg]
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hy, hϕ⟩ => ⟨hy, (hEq_ℓ hy).symm.trans hϕ⟩,
             fun ⟨hy, hℓ⟩ => ⟨hy, (hEq_ℓ hy).trans hℓ⟩⟩
    · intro u hu w hw x hx_seg hx_ϕ
      have hx_tri : x ∈ annTriSet t := segment_subset_convexHull hu hw hx_seg
      exact hedge u hu w hw x hx_seg ((hEq_ℓ hx_tri).symm.trans hx_ϕ)

  obtain ⟨e_a, e_b, q_a, q_b, hea, heb, hqa_open, hqb_open, hq_ne, hChord₁, hIntPos₁, hEdgeDich₁⟩ :=
    hTriChordϕ t₁ ht₁ v hv_t₁ hϕv
  have hv_seg_q : v ∈ segment ℝ q_a q_b := by
    rw [← hChord₁]; exact ⟨hv_t₁, hϕv⟩
  obtain ⟨a_v, b_v, hav_nn, hbv_nn, hab_v, hv_q_eq⟩ := hMemSeg2.mp hv_seg_q
  by_cases hInt_v : 0 < a_v ∧ 0 < b_v
  · 
    obtain ⟨hav_pos, hbv_pos⟩ := hInt_v
    have hv_open_q : v ∈ openSegment ℝ q_a q_b :=
      hMemOpenSeg2.mpr ⟨a_v, b_v, hav_pos, hbv_pos, hab_v, hv_q_eq⟩
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hv_bary⟩ := hIntPos₁ v hv_open_q
    obtain ⟨hv_not_bdry, hOnlyT1⟩ := by
      have h := hIntStar t₁ ht₁ w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
      dsimp only at h
      rwa [← hv_bary] at h
    refine ⟨fun hvb => False.elim (hv_not_bdry hvb), fun _ => ?_⟩
    have hqa_ne_v : q_a ≠ v := by
      intro hEq
      have hzero : b_v • (q_a - q_b) = 0 := by
        calc b_v • (q_a - q_b)
            = (a_v + b_v) • q_a - (a_v • q_a + b_v • q_b) := by module
          _ = (1 : ℝ) • q_a - v := by rw [hab_v, hv_q_eq]
          _ = q_a - v := by simp
          _ = 0 := sub_eq_zero.mpr hEq
      rcases smul_eq_zero.mp hzero with hb0 | hdiff0
      · linarith
      · exact hq_ne (sub_eq_zero.mp hdiff0)
    have hqb_ne_v : q_b ≠ v := by
      intro hEq
      have hzero : a_v • (q_b - q_a) = 0 := by
        calc a_v • (q_b - q_a)
            = (a_v + b_v) • q_b - (a_v • q_a + b_v • q_b) := by module
          _ = (1 : ℝ) • q_b - v := by rw [hab_v, hv_q_eq]
          _ = q_b - v := by simp
          _ = 0 := sub_eq_zero.mpr hEq
      rcases smul_eq_zero.mp hzero with ha0 | hdiff0
      · linarith
      · exact hq_ne (sub_eq_zero.mp hdiff0).symm
    have hNotPosProp : ∀ c : ℝ, 0 < c → q_b - v ≠ c • (q_a - v) := by
      intro c hc hProp
      have hzero : (a_v + c * b_v) • (q_b - q_a) = 0 := by
        have hqb_v : q_b - v = a_v • (q_b - q_a) := by
          calc q_b - v = (1 : ℝ) • q_b - (a_v • q_a + b_v • q_b) := by rw [← hv_q_eq, one_smul]
            _ = (a_v + b_v) • q_b - (a_v • q_a + b_v • q_b) := by rw [hab_v]
            _ = a_v • (q_b - q_a) := by module
        have hqa_v : q_a - v = b_v • (q_a - q_b) := by
          calc q_a - v = (1 : ℝ) • q_a - (a_v • q_a + b_v • q_b) := by rw [← hv_q_eq, one_smul]
            _ = (a_v + b_v) • q_a - (a_v • q_a + b_v • q_b) := by rw [hab_v]
            _ = b_v • (q_a - q_b) := by module
        calc (a_v + c * b_v) • (q_b - q_a)
            = a_v • (q_b - q_a) - c • (b_v • (q_a - q_b)) := by module
          _ = (q_b - v) - c • (q_a - v) := by rw [hqb_v, hqa_v]
          _ = 0 := sub_eq_zero.mpr hProp
      have hpos_coeff : 0 < a_v + c * b_v := by nlinarith
      rcases smul_eq_zero.mp hzero with hc0 | hdiff0
      · linarith
      · exact hq_ne (sub_eq_zero.mp hdiff0).symm
    have hChordSubLvl : segment ℝ q_a q_b ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} := by
      intro y hy
      rw [← hChord₁] at hy
      exact ⟨⟨t₁, ht₁, hy.1⟩, hy.2⟩
    have hSeg1_sub : segment ℝ v q_a ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} :=
      Set.Subset.trans
        ((convex_segment q_a q_b).segment_subset hv_seg_q (left_mem_segment ℝ q_a q_b))
        hChordSubLvl
    have hSeg2_sub : segment ℝ v q_b ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} :=
      Set.Subset.trans
        ((convex_segment q_a q_b).segment_subset hv_seg_q (right_mem_segment ℝ q_a q_b))
        hChordSubLvl
    refine ⟨q_a, q_b, hqa_ne_v, hqb_ne_v, hNotPosProp, hSeg1_sub, hSeg2_sub, ?_⟩
    intro t ht hv_t y hy_t hy_ϕ
    have ht_eq : t = t₁ := hOnlyT1 t ht hv_t
    subst ht_eq
    have hy_seg : y ∈ segment ℝ q_a q_b := by
      rw [← hChord₁]; exact ⟨hy_t, hy_ϕ⟩
    obtain ⟨a_y, b_y, hay_nn, hby_nn, hab_y, hy_eq⟩ := hMemSeg2.mp hy_seg
    rcases le_total b_y b_v with hle | hge
    · left
      let s₁ : ℝ := b_y / b_v
      let s₂ : ℝ := 1 - s₁
      have hs₁_nn : 0 ≤ s₁ := div_nonneg hby_nn (le_of_lt hbv_pos)
      have hs₁_le1 : s₁ ≤ 1 := (div_le_one hbv_pos).mpr hle
      have hs₂_nn : 0 ≤ s₂ := by dsimp [s₂]; linarith
      have hs₁_mul : s₁ * b_v = b_y := div_mul_cancel₀ b_y (ne_of_gt hbv_pos)
      have hs_a : s₁ * a_v + s₂ = a_y := by
        dsimp only [s₂]
        have hav' : a_v = 1 - b_v := by linarith
        rw [hav']
        calc s₁ * (1 - b_v) + (1 - s₁) = 1 - s₁ * b_v := by ring
          _ = 1 - b_y := by rw [hs₁_mul]
          _ = a_y := by linarith
      refine hMemSeg2.mpr ⟨s₁, s₂, hs₁_nn, hs₂_nn, by dsimp [s₂]; ring, ?_⟩
      rw [← hv_q_eq, ← hy_eq]
      calc s₁ • (a_v • q_a + b_v • q_b) + s₂ • q_a
          = (s₁ * a_v + s₂) • q_a + (s₁ * b_v) • q_b := by module
        _ = a_y • q_a + b_y • q_b := by rw [hs_a, hs₁_mul]
    · right
      have hay_le : a_y ≤ a_v := by linarith
      let s₁ : ℝ := a_y / a_v
      let s₂ : ℝ := 1 - s₁
      have hs₁_nn : 0 ≤ s₁ := div_nonneg hay_nn (le_of_lt hav_pos)
      have hs₁_le1 : s₁ ≤ 1 := (div_le_one hav_pos).mpr hay_le
      have hs₂_nn : 0 ≤ s₂ := by dsimp [s₂]; linarith
      have hs₁_mul : s₁ * a_v = a_y := div_mul_cancel₀ a_y (ne_of_gt hav_pos)
      have hs_b : s₁ * b_v + s₂ = b_y := by
        dsimp only [s₂]
        have hbv' : b_v = 1 - a_v := by linarith
        rw [hbv']
        calc s₁ * (1 - a_v) + (1 - s₁) = 1 - s₁ * a_v := by ring
          _ = 1 - a_y := by rw [hs₁_mul]
          _ = b_y := by linarith
      refine hMemSeg2.mpr ⟨s₁, s₂, hs₁_nn, hs₂_nn, by dsimp [s₂]; ring, ?_⟩
      rw [← hv_q_eq, ← hy_eq]
      calc s₁ • (a_v • q_a + b_v • q_b) + s₂ • q_b
          = (s₁ * a_v) • q_a + (s₁ * b_v + s₂) • q_b := by module
        _ = a_y • q_a + b_y • q_b := by rw [hs₁_mul, hs_b]
  · 
    have hv_end : v = q_a ∨ v = q_b := by
      by_cases hav0 : a_v = 0
      · right
        have hbv1 : b_v = 1 := by linarith
        rw [← hv_q_eq, hav0, hbv1]; simp
      · left
        have hav_pos : 0 < a_v := lt_of_le_of_ne hav_nn (Ne.symm hav0)
        have hbv0 : b_v = 0 := by
          by_contra hbv_ne
          exact hInt_v ⟨hav_pos, lt_of_le_of_ne hbv_nn (Ne.symm hbv_ne)⟩
        have hav1 : a_v = 1 := by linarith
        rw [← hv_q_eq, hav1, hbv0]; simp
    have hDirEdgeInVerts : ∀ {e : R3 × R3}, e ∈ dirEdgesOf t₁ →
        e.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ e.2 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
      intro e he
      simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
    have hEndpointSetup : ∃ (e : R3 × R3) (q₁ : R3),
        e ∈ dirEdgesOf t₁ ∧
        v ∈ openSegment ℝ e.1 e.2 ∧
        q₁ ≠ v ∧
        {y : R3 | y ∈ annTriSet t₁ ∧ ϕ y = t_star} = segment ℝ v q₁ ∧
        q₁ ∉ segment ℝ e.1 e.2 := by
      rcases hv_end with rfl | rfl
      · obtain ⟨he1, he2⟩ := hDirEdgeInVerts hea
        have hv_seg_ea : v ∈ segment ℝ e_a.1 e_a.2 := openSegment_subset_segment ℝ _ _ hqa_open
        have hdich := hEdgeDich₁ e_a.1 he1 e_a.2 he2 v hv_seg_ea hϕv
        have hqb_not : q_b ∉ segment ℝ e_a.1 e_a.2 := by
          rcases hdich with ⟨_, hnot⟩ | ⟨hv_qb, _⟩
          · exact hnot
          · exact False.elim (hq_ne hv_qb)
        exact ⟨e_a, q_b, hea, hqa_open, Ne.symm hq_ne, hChord₁, hqb_not⟩
      · obtain ⟨he1, he2⟩ := hDirEdgeInVerts heb
        have hv_seg_eb : v ∈ segment ℝ e_b.1 e_b.2 := openSegment_subset_segment ℝ _ _ hqb_open
        have hdich := hEdgeDich₁ e_b.1 he1 e_b.2 he2 v hv_seg_eb hϕv
        have hqa_not : q_a ∉ segment ℝ e_b.1 e_b.2 := by
          rcases hdich with ⟨hv_qa, _⟩ | ⟨_, hnot⟩
          · exact False.elim (hq_ne hv_qa.symm)
          · exact hnot
        refine ⟨e_b, q_a, heb, hqb_open, hq_ne, ?_, hqa_not⟩
        rw [hChord₁, segment_symm]
    obtain ⟨e, q₁, he_t₁, hv_open_e, hq₁_ne_v, hChord₁_v, hq₁_not_e⟩ := hEndpointSetup
    have hSeg1_sub : segment ℝ v q₁ ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} := by
      intro y hy
      rw [← hChord₁_v] at hy
      exact ⟨⟨t₁, ht₁, hy.1⟩, hy.2⟩
    obtain ⟨hBdryCase, hIntCase⟩ := hEdgeStar t₁ ht₁ e he_t₁ v hv_open_e
    by_cases hOpp : (e.2, e.1) ∈ annDirEdges K
    · 
      obtain ⟨hv_not_bdry, t₂, ht₂, _, hInter12, he_sub₂, hOnly12⟩ := hIntCase hOpp
      refine ⟨fun hvb => False.elim (hv_not_bdry hvb), fun _ => ?_⟩
      have hv_t₂ : v ∈ annTriSet t₂ := by
        have hv_inter : v ∈ annTriSet t₁ ∩ annTriSet t₂ := by
          rw [hInter12]
          exact openSegment_subset_segment ℝ e.1 e.2 hv_open_e
        exact hv_inter.2
      obtain ⟨_, _, r_a, r_b, _, _, _, _, hr_ne, hChord₂, _, hEdgeDich₂⟩ :=
        hTriChordϕ t₂ ht₂ v hv_t₂ hϕv
      have hv_seg_e : v ∈ segment ℝ e.1 e.2 := openSegment_subset_segment ℝ e.1 e.2 hv_open_e
      have hdich₂ := hEdgeDich₂ e.1 (he_sub₂ (by simp)) e.2 (he_sub₂ (by simp)) v hv_seg_e hϕv
      have hSecondRay : ∃ q₂ : R3,
          q₂ ≠ v ∧
          {y : R3 | y ∈ annTriSet t₂ ∧ ϕ y = t_star} = segment ℝ v q₂ ∧
          q₂ ∉ segment ℝ e.1 e.2 := by
        rcases hdich₂ with ⟨rfl, hrb_not⟩ | ⟨rfl, hra_not⟩
        · exact ⟨r_b, Ne.symm hr_ne, hChord₂, hrb_not⟩
        · refine ⟨r_a, hr_ne, ?_, hra_not⟩
          rw [hChord₂, segment_symm]
      obtain ⟨q₂, hq₂_ne_v, hChord₂_v, hq₂_not_e⟩ := hSecondRay
      have hSeg2_sub : segment ℝ v q₂ ⊆ {y : R3 | y ∈ annSurfCarrier K ∧ ϕ y = t_star} := by
        intro y hy
        rw [← hChord₂_v] at hy
        exact ⟨⟨t₂, ht₂, hy.1⟩, hy.2⟩
      have hq₁_t₁ : q₁ ∈ annTriSet t₁ := by
        have hmem : q₁ ∈ {y : R3 | y ∈ annTriSet t₁ ∧ ϕ y = t_star} := by
          rw [hChord₁_v]; exact right_mem_segment ℝ v q₁
        exact hmem.1
      have hq₂_t₂ : q₂ ∈ annTriSet t₂ := by
        have hmem : q₂ ∈ {y : R3 | y ∈ annTriSet t₂ ∧ ϕ y = t_star} := by
          rw [hChord₂_v]; exact right_mem_segment ℝ v q₂
        exact hmem.1
      have hNotPosProp : ∀ c : ℝ, 0 < c → q₂ - v ≠ c • (q₁ - v) := by
        intro c hc hProp
        rcases le_total c 1 with hc_le1 | hc_ge1
        · have hq₂_seg1 : q₂ ∈ segment ℝ v q₁ := by
            refine hMemSeg2.mpr ⟨1 - c, c, by linarith, le_of_lt hc, by ring, ?_⟩
            calc (1 - c) • v + c • q₁ = v + c • (q₁ - v) := by module
              _ = v + (q₂ - v) := by rw [← hProp]
              _ = q₂ := by abel
          have hq₂_t₁ : q₂ ∈ annTriSet t₁ := by
            rw [← hChord₁_v] at hq₂_seg1; exact hq₂_seg1.1
          have hq₂_e : q₂ ∈ segment ℝ e.1 e.2 := by
            rw [← hInter12]; exact ⟨hq₂_t₁, hq₂_t₂⟩
          exact hq₂_not_e hq₂_e
        · let d : ℝ := 1 / c
          have hd_pos : 0 < d := one_div_pos.mpr hc
          have hd_le1 : d ≤ 1 := div_le_one_of_le₀ hc_ge1 (le_of_lt hc)
          have hdc : d * c = 1 := one_div_mul_cancel (ne_of_gt hc)
          have hq₁_seg2 : q₁ ∈ segment ℝ v q₂ := by
            refine hMemSeg2.mpr ⟨1 - d, d, by linarith, le_of_lt hd_pos, by ring, ?_⟩
            calc (1 - d) • v + d • q₂ = v + d • (q₂ - v) := by module
              _ = v + d • (c • (q₁ - v)) := by rw [hProp]
              _ = v + (d * c) • (q₁ - v) := by rw [smul_smul]
              _ = v + (1 : ℝ) • (q₁ - v) := by rw [hdc]
              _ = q₁ := by simp
          have hq₁_t₂ : q₁ ∈ annTriSet t₂ := by
            rw [← hChord₂_v] at hq₁_seg2; exact hq₁_seg2.1
          have hq₁_e : q₁ ∈ segment ℝ e.1 e.2 := by
            rw [← hInter12]; exact ⟨hq₁_t₁, hq₁_t₂⟩
          exact hq₁_not_e hq₁_e
      refine ⟨q₁, q₂, hq₁_ne_v, hq₂_ne_v, hNotPosProp, hSeg1_sub, hSeg2_sub, ?_⟩
      intro t ht hv_t y hy_t hy_ϕ
      rcases hOnly12 t ht hv_t with rfl | rfl
      · left; rw [← hChord₁_v]; exact ⟨hy_t, hy_ϕ⟩
      · right; rw [← hChord₂_v]; exact ⟨hy_t, hy_ϕ⟩
    · 
      obtain ⟨hv_bdry, hOnlyT1⟩ := hBdryCase hOpp
      refine ⟨fun _ => ⟨q₁, hq₁_ne_v, hSeg1_sub, ?_⟩, fun hnot => False.elim (hnot hv_bdry)⟩
      intro t ht hv_t y hy_t hy_ϕ
      have ht_eq : t = t₁ := hOnlyT1 t ht hv_t
      subst ht_eq
      rw [← hChord₁_v]
      exact ⟨hy_t, hy_ϕ⟩


theorem generic_slice_refinement_and_ray_germ_degrees (_hCut : CutSurfByPlanesProp)
    (_hTri : TriSurfConformityAndChordProp)
    (a_lo a_hi : ℝ) (ϕ_tan : R3 → ℝ) (K_core' : List AnnTri3)
    (ha_lt : a_lo < a_hi)
    (hKne : K_core' ≠ []) (hOri : IsOrientedTriSurf2 K_core')
    (hAff_ϕ : ∀ t ∈ K_core', ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn ϕ_tan ℓ (annTriSet t))
    (hBdryFinite : ∀ t_star ∈ Set.Ioo a_lo a_hi,
      ∃ b₀ b₁ b₂ b₃ : R3, ∀ z ∈ annBdryCarrier K_core', ϕ_tan z = t_star →
        z = b₀ ∨ z = b₁ ∨ z = b₂ ∨ z = b₃) :
    ∃ (t_star : ℝ) (K_core : List AnnTri3),
      let V_star := sliceVertFinset K_core ϕ_tan t_star
      t_star ∈ Set.Ioo a_lo a_hi ∧
      K_core ≠ [] ∧
      IsOrientedTriSurf2 K_core ∧
      annSurfCarrier K_core = annSurfCarrier K_core' ∧
      annBdryCarrier K_core = annBdryCarrier K_core' ∧
      annNegTwoChi K_core = annNegTwoChi K_core' ∧
      (∀ z ∈ annBdryCarrier K_core, ϕ_tan z = t_star → z ∈ V_star) ∧
      (∀ v ∈ V_star, ∀ w ∈ V_star, sliceAdjOn K_core v w →
        (v, w) ∈ annDirEdges K_core ∧ (w, v) ∈ annDirEdges K_core ∧
        segment ℝ v w ⊆ {z : R3 | z ∈ annSurfCarrier K_core ∧ ϕ_tan z = t_star}) ∧
      (∀ v ∈ V_star, v ∈ annBdryCarrier K_core →
        (sliceNbrFinset K_core V_star v).card = 1) ∧
      (∀ v ∈ V_star, v ∉ annBdryCarrier K_core →
        (sliceNbrFinset K_core V_star v).card = 2) :=
by
  classical
  
  let F_bad : Finset ℝ := (annSurfVerts K_core').toFinset.image ϕ_tan
  let N : ℕ := F_bad.card
  let g : Fin (N + 1) → ℝ := fun j =>
    a_lo + (((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * (a_hi - a_lo)
  have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (N + 1)
  have hdiff_pos : 0 < a_hi - a_lo := sub_pos.mpr ha_lt
  have hg_mem : ∀ j : Fin (N + 1), g j ∈ Set.Ioo a_lo a_hi := by
    intro j
    have hj1_pos : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
    have hj1_lt : ((j.val + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ j.isLt
    have hfrac_pos : 0 < ((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := div_pos hj1_pos hN2_pos
    have hfrac_lt : ((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) < 1 :=
      (div_lt_one hN2_pos).mpr hj1_lt
    have hmul_pos : 0 < (((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * (a_hi - a_lo) :=
      mul_pos hfrac_pos hdiff_pos
    have hmul_lt :
        (((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * (a_hi - a_lo) < 1 * (a_hi - a_lo) :=
      mul_lt_mul_of_pos_right hfrac_lt hdiff_pos
    dsimp only [g]
    exact ⟨by linarith, by linarith⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    have h1 :
        (((i.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * (a_hi - a_lo) =
          (((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * (a_hi - a_lo) := by linarith
    have h2 :
        ((i.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) =
          ((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hdiff_pos) h1
    have hN2_ne : ((N + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN2_pos
    have h3 : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
      calc ((i.val + 1 : ℕ) : ℝ)
          = (((i.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * ((N + 2 : ℕ) : ℝ) :=
            (div_mul_cancel₀ _ hN2_ne).symm
        _ = (((j.val + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) * ((N + 2 : ℕ) : ℝ) := by rw [h2]
        _ = ((j.val + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hN2_ne
    have h4 : i.val + 1 = j.val + 1 := Nat.cast_inj.mp h3
    exact Fin.ext (by omega)
  let S_cand : Finset ℝ := (Finset.univ : Finset (Fin (N + 1))).image g
  have hcard_lt : F_bad.card < S_cand.card := by
    dsimp only [S_cand]
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    dsimp only [N]
    omega
  obtain ⟨t_star, ht_cand, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have ht_star : t_star ∈ Set.Ioo a_lo a_hi := by
    rcases Finset.mem_image.mp ht_cand with ⟨j, _, rfl⟩
    exact hg_mem j
  have hAvoidVerts : ∀ w ∈ annSurfVerts K_core', ϕ_tan w ≠ t_star := by
    intro w hw hEq
    apply ht_not_bad
    rw [← hEq]
    exact Finset.mem_image_of_mem ϕ_tan (List.mem_toFinset.mpr hw)

  
  have hmem_verts : ∀ (K : List AnnTri3) (u : R3),
      u ∈ annSurfVerts K ↔ ∃ t ∈ K, u ∈ ([t.1, t.2.1, t.2.2] : List R3) :=
    fun K u => (@List.mem_dedup R3 (Classical.decEq R3) _ _).trans List.mem_flatMap
  have hAff_eval : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (y : R3), ℓ y = ℓ.linear y + ℓ 0 := by
    intro ℓ y
    simpa only [vadd_eq_add, add_zero] using ℓ.map_vadd (0 : R3) y
  have hAff_comb2 : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (p q : R3) (a b : ℝ),
      a + b = 1 → ℓ (a • p + b • q) = a * ℓ p + b * ℓ q := by
    intro ℓ p q a b hab
    rw [hAff_eval ℓ (a • p + b • q), hAff_eval ℓ p, hAff_eval ℓ q,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ.linear p + b * ℓ.linear q + ℓ 0
        = a * ℓ.linear p + b * ℓ.linear q + (a + b) * ℓ 0 := by rw [hab, one_mul]
      _ = a * (ℓ.linear p + ℓ 0) + b * (ℓ.linear q + ℓ 0) := by ring
  have hAff_comb3 : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (p q r : R3) (a b c : ℝ),
      a + b + c = 1 → ℓ (a • p + b • q + c • r) = a * ℓ p + b * ℓ q + c * ℓ r := by
    intro ℓ p q r a b c habc
    rw [hAff_eval ℓ (a • p + b • q + c • r), hAff_eval ℓ p, hAff_eval ℓ q, hAff_eval ℓ r,
      map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ.linear p + b * ℓ.linear q + c * ℓ.linear r + ℓ 0
        = a * ℓ.linear p + b * ℓ.linear q + c * ℓ.linear r + (a + b + c) * ℓ 0 := by
            rw [habc, one_mul]
      _ = a * (ℓ.linear p + ℓ 0) + b * (ℓ.linear q + ℓ 0) + c * (ℓ.linear r + ℓ 0) := by ring
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let w_of : (R3 →ᵃ[ℝ] ℝ) → R3 := fun ℓ =>
    BraidClosure.mkR3 (ℓ.linear e₀) (ℓ.linear e₁) (ℓ.linear e₂)
  have hRiesz : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (y : R3), ℓ y = inner ℝ (w_of ℓ) y + ℓ 0 := by
    intro ℓ y
    have hy_basis : y = y 0 • e₀ + y 1 • e₁ + y 2 • e₂ := by
      ext i
      fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hinner :
        inner ℝ (w_of ℓ) y = y 0 * ℓ.linear e₀ + y 1 * ℓ.linear e₁ + y 2 * ℓ.linear e₂ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w_of, BraidClosure.mkR3]
    have hlin_val :
        ℓ.linear y = y 0 * ℓ.linear e₀ + y 1 * ℓ.linear e₁ + y 2 * ℓ.linear e₂ := by
      conv_lhs => rw [hy_basis]
      simp only [map_add, map_smul, smul_eq_mul]
    linarith [hAff_eval ℓ y]

  
  let planes_slice : List (R3 × ℝ) :=
    K_core'.attach.map (fun ⟨t, ht⟩ =>
      let ℓ := Classical.choose (hAff_ϕ t ht)
      (w_of ℓ, t_star - ℓ 0))
  let K_core : List AnnTri3 := cutSurfByPlanes planes_slice K_core'
  obtain ⟨hKc_ne_imp, hKc_ori, hKc_car, hKc_bdry, hKc_chi, hKc_parent, hKc_planes⟩ :=
    _hCut planes_slice K_core' hOri
  have hKc_ne : K_core ≠ [] := hKc_ne_imp hKne
  have hTri_verts_mem : ∀ u : AnnTri3,
      u.1 ∈ annTriSet u ∧ u.2.1 ∈ annTriSet u ∧ u.2.2 ∈ annTriSet u := by
    intro u
    exact ⟨subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp)⟩
  have hKc_aff : ∀ σ ∈ K_core, ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn ϕ_tan ℓ (annTriSet σ) := by
    intro σ hσ
    obtain ⟨t, ht, hsub⟩ := hKc_parent σ hσ
    exact ⟨Classical.choose (hAff_ϕ t ht), (Classical.choose_spec (hAff_ϕ t ht)).mono hsub⟩
  have hKc_sign : ∀ σ ∈ K_core,
      (∀ y ∈ annTriSet σ, ϕ_tan y ≤ t_star) ∨
      (∀ y ∈ annTriSet σ, t_star ≤ ϕ_tan y) := by
    intro σ hσ
    obtain ⟨t, ht, hsub⟩ := hKc_parent σ hσ
    let ℓ := Classical.choose (hAff_ϕ t ht)
    have hEq : Set.EqOn ϕ_tan ℓ (annTriSet t) := Classical.choose_spec (hAff_ϕ t ht)
    have hpl_mem : (w_of ℓ, t_star - ℓ 0) ∈ planes_slice := by
      dsimp only [planes_slice]
      exact List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, rfl⟩
    rcases hKc_planes σ hσ (w_of ℓ, t_star - ℓ 0) hpl_mem with hle | hge
    · left
      intro y hy
      have h1 : inner ℝ (w_of ℓ) y ≤ t_star - ℓ 0 := hle y hy
      have h2 : ϕ_tan y = ℓ y := hEq (hsub hy)
      have h3 : ℓ y = inner ℝ (w_of ℓ) y + ℓ 0 := hRiesz ℓ y
      linarith
    · right
      intro y hy
      have h1 : t_star - ℓ 0 ≤ inner ℝ (w_of ℓ) y := hge y hy
      have h2 : ϕ_tan y = ℓ y := hEq (hsub hy)
      have h3 : ℓ y = inner ℝ (w_of ℓ) y + ℓ 0 := hRiesz ℓ y
      linarith
  have hKc_notAll : ∀ σ ∈ K_core,
      ¬ (ϕ_tan σ.1 = t_star ∧ ϕ_tan σ.2.1 = t_star ∧ ϕ_tan σ.2.2 = t_star) := by
    intro σ hσ ⟨h1, h2, h3⟩
    obtain ⟨t, ht, hsub⟩ := hKc_parent σ hσ
    let ℓ := Classical.choose (hAff_ϕ t ht)
    have hEq : Set.EqOn ϕ_tan ℓ (annTriSet t) := Classical.choose_spec (hAff_ϕ t ht)
    obtain ⟨hσ1, hσ2, hσ3⟩ := hTri_verts_mem σ
    have hℓ1 : ℓ σ.1 = t_star := (hEq (hsub hσ1)).symm.trans h1
    have hℓ2 : ℓ σ.2.1 = t_star := (hEq (hsub hσ2)).symm.trans h2
    have hℓ3 : ℓ σ.2.2 = t_star := (hEq (hsub hσ3)).symm.trans h3
    have hℓ_t1 : ℓ t.1 = t_star :=
      _hTri.2.1 σ t ℓ t_star (hKc_ori.2.2.1 σ hσ) hsub hℓ1 hℓ2 hℓ3
    have hϕ_t1 : ϕ_tan t.1 = t_star :=
      (hEq (hTri_verts_mem t).1).trans hℓ_t1
    have ht1_vert : t.1 ∈ annSurfVerts K_core' :=
      (hmem_verts K_core' t.1).mpr ⟨t, ht, by simp⟩
    exact hAvoidVerts t.1 ht1_vert hϕ_t1

  
  let V_star : Finset R3 := sliceVertFinset K_core ϕ_tan t_star
  have hmem_Vstar_iff : ∀ u : R3, u ∈ V_star ↔ u ∈ annSurfVerts K_core ∧ ϕ_tan u = t_star := by
    intro u
    simp only [V_star, sliceVertFinset, Finset.mem_filter, List.mem_toFinset]
  obtain ⟨b₀, b₁, b₂, b₃, hBdry4'⟩ := hBdryFinite t_star ht_star
  have hBdry4 : ∀ z ∈ annBdryCarrier K_core, ϕ_tan z = t_star →
      z = b₀ ∨ z = b₁ ∨ z = b₂ ∨ z = b₃ := by
    intro z hz hϕ
    exact hBdry4' z (hKc_bdry ▸ hz) hϕ
  have hNoBdrySeg : ∀ x y : R3, x ≠ y →
      ¬ (segment ℝ x y ⊆ {z : R3 | z ∈ annBdryCarrier K_core ∧ ϕ_tan z = t_star}) := by
    intro x y hxy hseg
    let B₄ : Finset R3 := {b₀, b₁, b₂, b₃}
    have hB4_card : B₄.card ≤ 4 := by
      dsimp only [B₄]
      calc ({b₀, b₁, b₂, b₃} : Finset R3).card
          ≤ ({b₁, b₂, b₃} : Finset R3).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b₂, b₃} : Finset R3).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({b₃} : Finset R3).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by rw [Finset.card_singleton]
    let p : Fin 5 → R3 := fun k =>
      (1 - (k.val : ℝ) / 4) • x + ((k.val : ℝ) / 4) • y
    have hp_in_B4 : ∀ k : Fin 5, p k ∈ B₄ := by
      intro k
      have hk_lo : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hk_hi : (k.val : ℝ) ≤ 4 := by
        have hk4 : k.val ≤ 4 := by omega
        exact_mod_cast hk4
      have hp_seg : p k ∈ segment ℝ x y := by
        refine ⟨1 - (k.val : ℝ) / 4, (k.val : ℝ) / 4, by linarith, by linarith, by ring, rfl⟩
      obtain ⟨hbdry_k, hϕ_k⟩ := hseg hp_seg
      rcases hBdry4 (p k) hbdry_k hϕ_k with h | h | h | h <;>
        simp [B₄, h]
    have hp_inj : Function.Injective p := by
      intro j k hjk
      have hp_rewrite : ∀ m : Fin 5, p m = x + ((m.val : ℝ) / 4) • (y - x) := by
        intro m
        dsimp only [p]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hp_rewrite j, hp_rewrite k] at hjk
      have hdiff_zero : (((j.val : ℝ) / 4) - ((k.val : ℝ) / 4)) • (y - x) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel hjk)
      have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
      rcases smul_eq_zero.mp hdiff_zero with hscal | hvec
      · have hjkeq : (j.val : ℝ) = (k.val : ℝ) := by linarith
        exact Fin.ext (Nat.cast_inj.mp hjkeq)
      · exact absurd hvec hyx_ne
    have hsub_B4 : (Finset.univ : Finset (Fin 5)).image p ⊆ B₄ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact hp_in_B4 k
    have h5_le : 5 ≤ B₄.card := by
      calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
        _ = ((Finset.univ : Finset (Fin 5)).image p).card :=
            (Finset.card_image_of_injective _ hp_inj).symm
        _ ≤ B₄.card := Finset.card_le_card hsub_B4
    omega

  have hEdgeInfo : ∀ e ∈ annDirEdges K_core,
      e.1 ≠ e.2 ∧
      e.1 ∈ annSurfVerts K_core ∧
      e.2 ∈ annSurfVerts K_core ∧
      ∃ σ ∈ K_core,
        e.1 ∈ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧
        e.2 ∈ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧
        segment ℝ e.1 e.2 ⊆ annTriSet σ := by
    intro e he
    dsimp only [annDirEdges] at he
    rcases List.mem_flatMap.mp he with ⟨σ, hσ, he_tri⟩
    have hnot_col : ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) := hKc_ori.2.2.1 σ hσ
    have hmk_vert : ∀ u ∈ ({σ.1, σ.2.1, σ.2.2} : Set R3), u ∈ annSurfVerts K_core := by
      intro u hu
      refine (hmem_verts K_core u).mpr ⟨σ, hσ, ?_⟩
      rcases hu with rfl | rfl | rfl <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_tri
    rcases he_tri with rfl | rfl | rfl
    · have hne : σ.1 ≠ σ.2.1 := by
        intro hEq
        apply hnot_col
        have hSub2 : ({σ.1, σ.2.1, σ.2.2} : Set R3) ⊆ {σ.2.1, σ.2.2} := by
          intro z hz; rcases hz with rfl | rfl | rfl <;> simp [hEq]
        exact (collinear_pair ℝ σ.2.1 σ.2.2).subset hSub2
      exact ⟨hne, hmk_vert σ.1 (by simp), hmk_vert σ.2.1 (by simp),
        σ, hσ, by simp, by simp,
        segment_subset_convexHull (by simp) (by simp)⟩
    · have hne : σ.2.1 ≠ σ.2.2 := by
        intro hEq
        apply hnot_col
        have hSub2 : ({σ.1, σ.2.1, σ.2.2} : Set R3) ⊆ {σ.1, σ.2.2} := by
          intro z hz; rcases hz with rfl | rfl | rfl <;> simp [hEq]
        exact (collinear_pair ℝ σ.1 σ.2.2).subset hSub2
      exact ⟨hne, hmk_vert σ.2.1 (by simp), hmk_vert σ.2.2 (by simp),
        σ, hσ, by simp, by simp,
        segment_subset_convexHull (by simp) (by simp)⟩
    · have hne : σ.2.2 ≠ σ.1 := by
        intro hEq
        apply hnot_col
        have hSub2 : ({σ.1, σ.2.1, σ.2.2} : Set R3) ⊆ {σ.1, σ.2.1} := by
          intro z hz; rcases hz with rfl | rfl | rfl <;> simp [hEq]
        exact (collinear_pair ℝ σ.1 σ.2.1).subset hSub2
      exact ⟨hne, hmk_vert σ.2.2 (by simp), hmk_vert σ.1 (by simp),
        σ, hσ, by simp, by simp,
        segment_subset_convexHull (by simp) (by simp)⟩

  have hBdryInV : ∀ z ∈ annBdryCarrier K_core, ϕ_tan z = t_star → z ∈ V_star := by
    intro z hz hϕz
    rcases hz with ⟨e, he_bdry, hz_seg⟩
    have he_dir : e ∈ annDirEdges K_core := (List.mem_filter.mp he_bdry).1
    obtain ⟨he_ne, he1_vert, he2_vert, σ, hσ, he1_tri, he2_tri, hseg_tri⟩ := hEdgeInfo e he_dir
    rcases hz_seg with ⟨a, b, ha0, hb0, hab, rfl⟩
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add] at hϕz ⊢
      exact (hmem_Vstar_iff e.2).mpr ⟨he2_vert, hϕz⟩
    · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp only [zero_smul, one_smul, add_zero] at hϕz ⊢
        exact (hmem_Vstar_iff e.1).mpr ⟨he1_vert, hϕz⟩
      · exfalso
        obtain ⟨ℓ, hEq⟩ := hKc_aff σ hσ
        have he1_set : e.1 ∈ annTriSet σ := subset_convexHull ℝ _ he1_tri
        have he2_set : e.2 ∈ annTriSet σ := subset_convexHull ℝ _ he2_tri
        have hz_set : a • e.1 + b • e.2 ∈ annTriSet σ :=
          hseg_tri ⟨a, b, le_of_lt ha_pos, le_of_lt hb_pos, hab, rfl⟩
        have hcomb : ϕ_tan (a • e.1 + b • e.2) = a * ϕ_tan e.1 + b * ϕ_tan e.2 := by
          rw [hEq hz_set, hEq he1_set, hEq he2_set]
          exact hAff_comb2 ℓ e.1 e.2 a b hab
        have hsum_zero : a * (ϕ_tan e.1 - t_star) + b * (ϕ_tan e.2 - t_star) = 0 := by
          calc a * (ϕ_tan e.1 - t_star) + b * (ϕ_tan e.2 - t_star)
              = (a * ϕ_tan e.1 + b * ϕ_tan e.2) - (a + b) * t_star := by ring
            _ = t_star - 1 * t_star := by rw [← hcomb, hϕz, hab]
            _ = 0 := by ring
        have he_vals : ϕ_tan e.1 = t_star ∧ ϕ_tan e.2 = t_star := by
          rcases hKc_sign σ hσ with hle | hge
          · have h1 := hle e.1 he1_set
            have h2 := hle e.2 he2_set
            exact ⟨by nlinarith, by nlinarith⟩
          · have h1 := hge e.1 he1_set
            have h2 := hge e.2 he2_set
            exact ⟨by nlinarith, by nlinarith⟩
        apply hNoBdrySeg e.1 e.2 he_ne
        intro y hy
        refine ⟨⟨e, he_bdry, hy⟩, ?_⟩
        have hy_set : y ∈ annTriSet σ := hseg_tri hy
        rcases hy with ⟨c, d, _, _, hcd, rfl⟩
        rw [hEq hy_set, hAff_comb2 ℓ e.1 e.2 c d hcd, ← hEq he1_set, ← hEq he2_set,
          he_vals.1, he_vals.2]
        calc c * t_star + d * t_star = (c + d) * t_star := by ring
          _ = t_star := by rw [hcd, one_mul]

  have hDirSliceEdge : ∀ p q : R3, (p, q) ∈ annDirEdges K_core →
      ϕ_tan p = t_star → ϕ_tan q = t_star →
      (q, p) ∈ annDirEdges K_core ∧
      segment ℝ p q ⊆ {z : R3 | z ∈ annSurfCarrier K_core ∧ ϕ_tan z = t_star} := by
    intro p q hpq hϕp hϕq
    obtain ⟨hpq_ne, _, _, σ, hσ, hp_tri, hq_tri, hseg_tri⟩ := hEdgeInfo (p, q) hpq
    obtain ⟨ℓ, hEq⟩ := hKc_aff σ hσ
    have hp_set : p ∈ annTriSet σ := subset_convexHull ℝ _ hp_tri
    have hq_set : q ∈ annTriSet σ := subset_convexHull ℝ _ hq_tri
    have hseg_level : segment ℝ p q ⊆ {z : R3 | z ∈ annSurfCarrier K_core ∧ ϕ_tan z = t_star} := by
      intro z hz
      have hz_set : z ∈ annTriSet σ := hseg_tri hz
      refine ⟨⟨σ, hσ, hz_set⟩, ?_⟩
      rcases hz with ⟨a, b, _, _, hab, rfl⟩
      rw [hEq hz_set, hAff_comb2 ℓ p q a b hab, ← hEq hp_set, ← hEq hq_set, hϕp, hϕq]
      calc a * t_star + b * t_star = (a + b) * t_star := by ring
        _ = t_star := by rw [hab, one_mul]
    have hqp_dir : (q, p) ∈ annDirEdges K_core := by
      by_contra hnot_qp
      have hpq_bdry : (p, q) ∈ annBdryEdges K_core := by
        unfold annBdryEdges
        rw [List.mem_filter]
        refine ⟨hpq, ?_⟩
        simp [hnot_qp]
      apply hNoBdrySeg p q hpq_ne
      intro z hz
      exact ⟨⟨(p, q), hpq_bdry, hz⟩, (hseg_level hz).2⟩
    exact ⟨hqp_dir, hseg_level⟩

  have hEdgeSeg : ∀ v ∈ V_star, ∀ w ∈ V_star, sliceAdjOn K_core v w →
      (v, w) ∈ annDirEdges K_core ∧ (w, v) ∈ annDirEdges K_core ∧
      segment ℝ v w ⊆ {z : R3 | z ∈ annSurfCarrier K_core ∧ ϕ_tan z = t_star} := by
    intro v hv w hw hadj
    have hϕv : ϕ_tan v = t_star := ((hmem_Vstar_iff v).mp hv).2
    have hϕw : ϕ_tan w = t_star := ((hmem_Vstar_iff w).mp hw).2
    rcases hadj.2 with hvw | hwv
    · obtain ⟨hwv, hseg⟩ := hDirSliceEdge v w hvw hϕv hϕw
      exact ⟨hvw, hwv, hseg⟩
    · obtain ⟨hvw, hseg⟩ := hDirSliceEdge w v hwv hϕw hϕv
      rw [segment_symm ℝ w v] at hseg
      exact ⟨hvw, hwv, hseg⟩

  
  have hVertInTri := _hTri.1 K_core hKc_ori
  have hBary3 : ∀ (a b d y : R3), y ∈ convexHull ℝ ({a, b, d} : Set R3) →
      ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        y = α₀ • a + α₁ • b + α₂ • d := by
    intro a b d
    let S : Set R3 := {y : R3 | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
      α₀ + α₁ + α₂ = 1 ∧ y = α₀ • a + α₁ • b + α₂ • d}
    have hSub : ({a, b, d} : Set R3) ⊆ S := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ S := by
      rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, rfl⟩
        z ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, rfl⟩ u w hu hw huw
      refine ⟨u * α₀ + w * β₀, u * α₁ + w * β₁, u * α₂ + w * β₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      simp only [smul_add, add_smul, mul_smul]
      abel
    exact convexHull_min hSub hConv

  have hRayUniqueBounded : ∀ v ∈ V_star,
      ∀ x₁ ∈ sliceNbrFinset K_core V_star v,
      ∀ x₂ ∈ sliceNbrFinset K_core V_star v,
      ∀ c : ℝ, 0 < c → c ≤ 1 → x₂ - v = c • (x₁ - v) → x₁ = x₂ := by
    intro v _ x₁ hx₁ x₂ hx₂ c hc0 hc1 hrel
    simp only [sliceNbrFinset, Finset.mem_filter] at hx₁ hx₂
    have hx₂_vert : x₂ ∈ annSurfVerts K_core := ((hmem_Vstar_iff x₂).mp hx₂.1).1
    have hvx₁_ne : v ≠ x₁ := hx₁.2.1
    have hvx₂_ne : v ≠ x₂ := hx₂.2.1
    have hcommon_σ : ∃ σ₁ ∈ K_core,
        v ∈ ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ∧
        x₁ ∈ ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) := by
      rcases hx₁.2.2 with hvw | hwv
      · obtain ⟨_, _, _, σ₁, hσ₁, hv_in, hx₁_in, _⟩ := hEdgeInfo (v, x₁) hvw
        exact ⟨σ₁, hσ₁, hv_in, hx₁_in⟩
      · obtain ⟨_, _, _, σ₁, hσ₁, hx₁_in, hv_in, _⟩ := hEdgeInfo (x₁, v) hwv
        exact ⟨σ₁, hσ₁, hv_in, hx₁_in⟩
    obtain ⟨σ₁, hσ₁, hv_in, hx₁_in⟩ := hcommon_σ
    have hx₂_seg : x₂ ∈ segment ℝ v x₁ := by
      refine ⟨1 - c, c, by linarith, le_of_lt hc0, by ring, ?_⟩
      calc (1 - c) • v + c • x₁
          = v + c • (x₁ - v) := by rw [sub_smul, one_smul, smul_sub]; abel
        _ = v + (x₂ - v) := by rw [← hrel]
        _ = x₂ := by abel
    have hx₂_tri : x₂ ∈ annTriSet σ₁ :=
      segment_subset_convexHull hv_in hx₁_in hx₂_seg
    have hx₂_in : x₂ ∈ ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) :=
      hVertInTri x₂ hx₂_vert σ₁ hσ₁ hx₂_tri
    by_contra hx₁₂_ne
    have hSub3 : ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ⊆ {x₂, v, x₁} := by
      rcases hv_in with rfl | rfl | rfl <;>
      rcases hx₁_in with rfl | rfl | rfl <;>
      rcases hx₂_in with rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl hvx₁_ne
        | exact absurd rfl hvx₂_ne
        | exact absurd rfl hx₁₂_ne
        | (intro z hz; rcases hz with rfl | rfl | rfl <;> simp)
    have hx₂_span : x₂ ∈ affineSpan ℝ ({v, x₁} : Set R3) :=
      convexHull_subset_affineSpan ({v, x₁} : Set R3)
        (segment_subset_convexHull (by simp) (by simp) hx₂_seg)
    have hCol3 : Collinear ℝ ({x₂, v, x₁} : Set R3) :=
      collinear_insert_of_mem_affineSpan_pair hx₂_span
    exact hKc_ori.2.2.1 σ₁ hσ₁ (hCol3.subset hSub3)

  have hRayUnique : ∀ v ∈ V_star,
      ∀ x₁ ∈ sliceNbrFinset K_core V_star v,
      ∀ x₂ ∈ sliceNbrFinset K_core V_star v,
      ∀ c : ℝ, 0 < c → x₂ - v = c • (x₁ - v) → x₁ = x₂ := by
    intro v hv x₁ hx₁ x₂ hx₂ c hc0 hrel
    rcases le_total c 1 with hc_le | hc_ge
    · exact hRayUniqueBounded v hv x₁ hx₁ x₂ hx₂ c hc0 hc_le hrel
    · have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
      have hcinv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc_ge
      have hrel' : x₁ - v = c⁻¹ • (x₂ - v) := by
        rw [hrel, smul_smul, inv_mul_cancel₀ (ne_of_gt hc0), one_smul]
      exact (hRayUniqueBounded v hv x₂ hx₂ x₁ hx₁ c⁻¹ hcinv_pos hcinv_le hrel').symm

  have hTriClosed : ∀ σ : AnnTri3, IsClosed (annTriSet σ) := by
    intro σ
    let K_Δ : Set (ℝ × ℝ × ℝ) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
        {p | p.1 + p.2.1 + p.2.2 = 1}
    let f_σ : ℝ × ℝ × ℝ → R3 := fun p => p.1 • σ.1 + p.2.1 • σ.2.1 + p.2.2 • σ.2.2
    have hComp_Δ : IsCompact K_Δ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_eq
          ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd))
          continuous_const)
    have hCont_f : Continuous f_σ :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hEqImg : annTriSet σ = f_σ '' K_Δ := by
      ext y
      constructor
      · intro hy
        obtain ⟨α₀, α₁, α₂, h0, h1, h2, hsum, rfl⟩ := hBary3 σ.1 σ.2.1 σ.2.2 y hy
        exact ⟨(α₀, α₁, α₂),
          ⟨⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, hsum⟩, rfl⟩
      · rintro ⟨⟨α₀, α₁, α₂⟩, ⟨⟨⟨h0, _⟩, ⟨h1, _⟩, ⟨h2, _⟩⟩, hsum⟩, rfl⟩
        have hsum' : α₀ + α₁ + α₂ = 1 := hsum
        dsimp only [f_σ] at *
        obtain ⟨hm1, hm2, hm3⟩ := hTri_verts_mem σ
        have h12_nonneg : 0 ≤ α₁ + α₂ := by linarith
        rcases eq_or_lt_of_le h12_nonneg with h12_zero | h12_pos
        · have ha1 : α₁ = 0 := by linarith
          have ha2 : α₂ = 0 := by linarith
          have ha0 : α₀ = 1 := by linarith
          rw [ha0, ha1, ha2]
          simpa using hm1
        · have hne12 : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
          let q : R3 := (α₁ / (α₁ + α₂)) • σ.2.1 + (α₂ / (α₁ + α₂)) • σ.2.2
          have hq_mem : q ∈ annTriSet σ :=
            (convex_convexHull ℝ _) hm2 hm3
              (div_nonneg h1 (le_of_lt h12_pos))
              (div_nonneg h2 (le_of_lt h12_pos))
              (by field_simp [hne12])
          have hcomb_mem : α₀ • σ.1 + (α₁ + α₂) • q ∈ annTriSet σ :=
            (convex_convexHull ℝ _) hm1 hq_mem h0 (le_of_lt h12_pos) (by linarith)
          have hcomb_eq : α₀ • σ.1 + (α₁ + α₂) • q = α₀ • σ.1 + α₁ • σ.2.1 + α₂ • σ.2.2 := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ α₁ hne12, mul_div_cancel₀ α₂ hne12, add_assoc]
          rwa [← hcomb_eq]
    rw [hEqImg]
    exact (hComp_Δ.image hCont_f).isClosed

  have hRayHit : ∀ v ∈ V_star, ∀ q : R3, q ≠ v →
      segment ℝ v q ⊆ {z : R3 | z ∈ annSurfCarrier K_core ∧ ϕ_tan z = t_star} →
      ∃ x ∈ sliceNbrFinset K_core V_star v, ∃ c : ℝ, 0 < c ∧ x - v = c • (q - v) := by
    intro v hv q hqv hseg_vq
    obtain ⟨hv_vert, hv_ϕ⟩ := (hmem_Vstar_iff v).mp hv
    have hClosedList : ∀ L : List AnnTri3,
        IsClosed {y : R3 | ∃ σ ∈ L,
          v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ} := by
      intro L
      induction L with
      | nil =>
        have hEqEmpty : {y : R3 | ∃ σ ∈ ([] : List AnnTri3),
            v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ} = ∅ := by
          ext y; simp
        rw [hEqEmpty]
        exact isClosed_empty
      | cons σ₀ L' ih =>
        by_cases hmem₀ : v ∈ ({σ₀.1, σ₀.2.1, σ₀.2.2} : Set R3)
        · have hEqTail : {y : R3 | ∃ σ ∈ σ₀ :: L',
              v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ} =
            {y : R3 | ∃ σ ∈ L',
              v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ} := by
            ext y
            simp only [Set.mem_ofPred_eq, List.mem_cons]
            constructor
            · rintro ⟨σ, rfl | hL', hnv, hy⟩
              · exact absurd hmem₀ hnv
              · exact ⟨σ, hL', hnv, hy⟩
            · rintro ⟨σ, hL', hnv, hy⟩
              exact ⟨σ, Or.inr hL', hnv, hy⟩
          rw [hEqTail]
          exact ih
        · have hEqUnion : {y : R3 | ∃ σ ∈ σ₀ :: L',
              v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ} =
            annTriSet σ₀ ∪ {y : R3 | ∃ σ ∈ L',
              v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ} := by
            ext y
            simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
            constructor
            · rintro ⟨σ, rfl | hL', hnv, hy⟩
              · exact Or.inl hy
              · exact Or.inr ⟨σ, hL', hnv, hy⟩
            · rintro (hy₀ | ⟨σ, hL', hnv, hy⟩)
              · exact ⟨σ₀, Or.inl rfl, hmem₀, hy₀⟩
              · exact ⟨σ, Or.inr hL', hnv, hy⟩
          rw [hEqUnion]
          exact (hTriClosed σ₀).union ih
    let C_nv : Set R3 := {y : R3 | ∃ σ ∈ K_core,
      v ∉ ({σ.1, σ.2.1, σ.2.2} : Set R3) ∧ y ∈ annTriSet σ}
    have hv_compl : v ∈ C_nvᶜ := by
      rintro ⟨σ, hσ, hnv, hv_tri⟩
      exact hnv (hVertInTri v hv_vert σ hσ hv_tri)
    obtain ⟨ε, hε_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp (hClosedList K_core).isOpen_compl v hv_compl
    have hnorm_pos : 0 < ‖q - v‖ := norm_sub_pos_iff.mpr hqv
    let τ₀ : ℝ := min (1 / 2) (ε / (2 * ‖q - v‖))
    have hτ₀_pos : 0 < τ₀ := lt_min (by norm_num) (div_pos hε_pos (mul_pos two_pos hnorm_pos))
    have hτ₀_le_half : τ₀ ≤ 1 / 2 := min_le_left _ _
    have hτ₀_le_eps : τ₀ ≤ ε / (2 * ‖q - v‖) := min_le_right _ _
    let y₀ : R3 := (1 - τ₀) • v + τ₀ • q
    have hy₀_sub : y₀ - v = τ₀ • (q - v) := by
      dsimp only [y₀]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hy₀_ball : y₀ ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm, hy₀_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hτ₀_pos)]
      have hbound : τ₀ * ‖q - v‖ ≤ ε / 2 := by
        calc τ₀ * ‖q - v‖
            ≤ (ε / (2 * ‖q - v‖)) * ‖q - v‖ :=
              mul_le_mul_of_nonneg_right hτ₀_le_eps (le_of_lt hnorm_pos)
          _ = ε / 2 := by
              have hne : ‖q - v‖ ≠ 0 := ne_of_gt hnorm_pos
              field_simp [hne]
      linarith
    have hy₀_not_Cnv : y₀ ∉ C_nv := hball_sub hy₀_ball
    have hy₀_seg : y₀ ∈ segment ℝ v q :=
      ⟨1 - τ₀, τ₀, by linarith, le_of_lt hτ₀_pos, by ring, rfl⟩
    obtain ⟨⟨σ, hσ, hy₀_tri⟩, hy₀_ϕ⟩ := hseg_vq hy₀_seg
    have hv_in_σ : v ∈ ({σ.1, σ.2.1, σ.2.2} : Set R3) := by
      by_contra hnv
      exact hy₀_not_Cnv ⟨σ, hσ, hnv, hy₀_tri⟩
    have hRot : ∃ w₁ w₂ : R3,
        ({σ.1, σ.2.1, σ.2.2} : Set R3) = {v, w₁, w₂} ∧
        (v, w₁) ∈ annDirEdges K_core ∧
        (w₂, v) ∈ annDirEdges K_core := by
      rcases hv_in_σ with rfl | rfl | rfl
      · refine ⟨σ.2.1, σ.2.2, rfl, ?_, ?_⟩ <;>
        (dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨σ, hσ, by simp⟩)
      · refine ⟨σ.2.2, σ.1, ?_, ?_, ?_⟩
        · ext z; simp; tauto
        · dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨σ, hσ, by simp⟩
        · dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨σ, hσ, by simp⟩
      · refine ⟨σ.1, σ.2.1, ?_, ?_, ?_⟩
        · ext z; simp; tauto
        · dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨σ, hσ, by simp⟩
        · dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨σ, hσ, by simp⟩
    obtain ⟨w₁, w₂, hSet_σ, hvw₁_dir, hw₂v_dir⟩ := hRot
    obtain ⟨hvw₁_ne, _, hw₁_vert, _⟩ := hEdgeInfo (v, w₁) hvw₁_dir
    obtain ⟨hw₂v_ne, hw₂_vert, _, _⟩ := hEdgeInfo (w₂, v) hw₂v_dir
    have hy₀_hull : y₀ ∈ convexHull ℝ ({v, w₁, w₂} : Set R3) := by
      simpa only [annTriSet, hSet_σ] using hy₀_tri
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hy₀_bary⟩ := hBary3 v w₁ w₂ y₀ hy₀_hull
    have hvec_rel : τ₀ • (q - v) = α₁ • (w₁ - v) + α₂ • (w₂ - v) := by
      rw [← hy₀_sub, hy₀_bary]
      have hα₀_eq : α₀ = 1 - α₁ - α₂ := by linarith
      rw [hα₀_eq]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hnot_both_zero : ¬ (α₁ = 0 ∧ α₂ = 0) := by
      rintro ⟨rfl, rfl⟩
      simp only [zero_smul, add_zero] at hvec_rel
      rcases smul_eq_zero.mp hvec_rel with hτ0 | hqv0
      · linarith
      · exact hqv (sub_eq_zero.mp hqv0)
    obtain ⟨ℓ, hEq⟩ := hKc_aff σ hσ
    have hv_set : v ∈ annTriSet σ := by
      rw [annTriSet, hSet_σ]; exact subset_convexHull ℝ _ (by simp)
    have hw₁_set : w₁ ∈ annTriSet σ := by
      rw [annTriSet, hSet_σ]; exact subset_convexHull ℝ _ (by simp)
    have hw₂_set : w₂ ∈ annTriSet σ := by
      rw [annTriSet, hSet_σ]; exact subset_convexHull ℝ _ (by simp)
    have hϕ_bary : ϕ_tan y₀ = α₀ * ϕ_tan v + α₁ * ϕ_tan w₁ + α₂ * ϕ_tan w₂ := by
      rw [hEq hy₀_tri, hy₀_bary, hAff_comb3 ℓ v w₁ w₂ α₀ α₁ α₂ hα_sum,
        ← hEq hv_set, ← hEq hw₁_set, ← hEq hw₂_set]
    have hsum_diff : α₁ * (ϕ_tan w₁ - t_star) + α₂ * (ϕ_tan w₂ - t_star) = 0 := by
      calc α₁ * (ϕ_tan w₁ - t_star) + α₂ * (ϕ_tan w₂ - t_star)
          = (α₀ * t_star + α₁ * ϕ_tan w₁ + α₂ * ϕ_tan w₂) - (α₀ + α₁ + α₂) * t_star := by ring
        _ = (α₀ * ϕ_tan v + α₁ * ϕ_tan w₁ + α₂ * ϕ_tan w₂) - 1 * t_star := by
            rw [hv_ϕ, hα_sum]
        _ = t_star - 1 * t_star := by rw [← hϕ_bary, hy₀_ϕ]
        _ = 0 := by ring
    have hprod_zeros : α₁ * (ϕ_tan w₁ - t_star) = 0 ∧ α₂ * (ϕ_tan w₂ - t_star) = 0 := by
      rcases hKc_sign σ hσ with hle | hge
      · have h1 := hle w₁ hw₁_set
        have h2 := hle w₂ hw₂_set
        exact ⟨by nlinarith, by nlinarith⟩
      · have h1 := hge w₁ hw₁_set
        have h2 := hge w₂ hw₂_set
        exact ⟨by nlinarith, by nlinarith⟩
    have hnot_both_pos : ¬ (0 < α₁ ∧ 0 < α₂) := by
      rintro ⟨hα₁_pos, hα₂_pos⟩
      have hϕw₁ : ϕ_tan w₁ = t_star := by
        rcases mul_eq_zero.mp hprod_zeros.1 with h0 | hd
        · linarith
        · linarith
      have hϕw₂ : ϕ_tan w₂ = t_star := by
        rcases mul_eq_zero.mp hprod_zeros.2 with h0 | hd
        · linarith
        · linarith
      have hAll3 : ∀ z ∈ ({σ.1, σ.2.1, σ.2.2} : Set R3), ϕ_tan z = t_star := by
        rw [hSet_σ]
        rintro z (rfl | rfl | rfl)
        · exact hv_ϕ
        · exact hϕw₁
        · exact hϕw₂
      exact hKc_notAll σ hσ ⟨hAll3 σ.1 (by simp), hAll3 σ.2.1 (by simp), hAll3 σ.2.2 (by simp)⟩
    rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
    · have hα₂_pos : 0 < α₂ := by
        rcases eq_or_lt_of_le hα₂ with rfl | hpos
        · exact absurd ⟨rfl, rfl⟩ hnot_both_zero
        · exact hpos
      have hϕw₂ : ϕ_tan w₂ = t_star := by
        rcases mul_eq_zero.mp hprod_zeros.2 with h0 | hd
        · linarith
        · linarith
      have hw₂_nbr : w₂ ∈ sliceNbrFinset K_core V_star v := by
        simp only [sliceNbrFinset, Finset.mem_filter]
        exact ⟨(hmem_Vstar_iff w₂).mpr ⟨hw₂_vert, hϕw₂⟩, hw₂v_ne.symm, Or.inr hw₂v_dir⟩
      simp only [zero_smul, zero_add] at hvec_rel
      refine ⟨w₂, hw₂_nbr, α₂⁻¹ * τ₀, mul_pos (inv_pos.mpr hα₂_pos) hτ₀_pos, ?_⟩
      calc w₂ - v
          = α₂⁻¹ • (α₂ • (w₂ - v)) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hα₂_pos), one_smul]
        _ = α₂⁻¹ • (τ₀ • (q - v)) := by rw [← hvec_rel]
        _ = (α₂⁻¹ * τ₀) • (q - v) := smul_smul _ _ _
    · have hα₂_zero : α₂ = 0 := by
        rcases eq_or_lt_of_le hα₂ with rfl | hpos
        · rfl
        · exact absurd ⟨hα₁_pos, hpos⟩ hnot_both_pos
      subst hα₂_zero
      have hϕw₁ : ϕ_tan w₁ = t_star := by
        rcases mul_eq_zero.mp hprod_zeros.1 with h0 | hd
        · linarith
        · linarith
      have hw₁_nbr : w₁ ∈ sliceNbrFinset K_core V_star v := by
        simp only [sliceNbrFinset, Finset.mem_filter]
        exact ⟨(hmem_Vstar_iff w₁).mpr ⟨hw₁_vert, hϕw₁⟩, hvw₁_ne, Or.inl hvw₁_dir⟩
      simp only [zero_smul, add_zero] at hvec_rel
      refine ⟨w₁, hw₁_nbr, α₁⁻¹ * τ₀, mul_pos (inv_pos.mpr hα₁_pos) hτ₀_pos, ?_⟩
      calc w₁ - v
          = α₁⁻¹ • (α₁ • (w₁ - v)) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hα₁_pos), one_smul]
        _ = α₁⁻¹ • (τ₀ • (q - v)) := by rw [← hvec_rel]
        _ = (α₁⁻¹ * τ₀) • (q - v) := smul_smul _ _ _

  
  have hVstar_car' : ∀ v ∈ V_star, v ∈ annSurfCarrier K_core' := by
    intro v hv
    have hv_vert : v ∈ annSurfVerts K_core := ((hmem_Vstar_iff v).mp hv).1
    rcases (hmem_verts K_core v).mp hv_vert with ⟨σ, hσ, hv_list⟩
    have hv_tri : v ∈ annTriSet σ := by
      refine subset_convexHull ℝ _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_list
      rcases hv_list with rfl | rfl | rfl <;> simp
    rw [← hKc_car]
    exact ⟨σ, hσ, hv_tri⟩

  have hNbr_parent : ∀ v ∈ V_star, ∀ x ∈ sliceNbrFinset K_core V_star v,
      x ≠ v ∧ ϕ_tan x = t_star ∧ ∃ t ∈ K_core', v ∈ annTriSet t ∧ x ∈ annTriSet t := by
    intro v _ x hx
    simp only [sliceNbrFinset, Finset.mem_filter] at hx
    have hx_ϕ : ϕ_tan x = t_star := ((hmem_Vstar_iff x).mp hx.1).2
    have hx_ne : x ≠ v := hx.2.1.symm
    have hσ_ex : ∃ σ ∈ K_core, v ∈ annTriSet σ ∧ x ∈ annTriSet σ := by
      rcases hx.2.2 with hvw | hwv
      · obtain ⟨_, _, _, σ, hσ, hv_in, hx_in, _⟩ := hEdgeInfo (v, x) hvw
        exact ⟨σ, hσ, subset_convexHull ℝ _ hv_in, subset_convexHull ℝ _ hx_in⟩
      · obtain ⟨_, _, _, σ, hσ, hx_in, hv_in, _⟩ := hEdgeInfo (x, v) hwv
        exact ⟨σ, hσ, subset_convexHull ℝ _ hv_in, subset_convexHull ℝ _ hx_in⟩
    obtain ⟨σ, hσ, hv_σ, hx_σ⟩ := hσ_ex
    obtain ⟨t, ht, hsub⟩ := hKc_parent σ hσ
    exact ⟨hx_ne, hx_ϕ, t, ht, hsub hv_σ, hsub hx_σ⟩

  have hSeg_pos_ray : ∀ v q x : R3, x ≠ v → x ∈ segment ℝ v q →
      ∃ b : ℝ, 0 < b ∧ x - v = b • (q - v) := by
    intro v q x hxv hx_seg
    rcases hx_seg with ⟨a, b, _, hb0, hab, rfl⟩
    have ha_eq : a = 1 - b := by linarith
    have hdiff : (a • v + b • q) - v = b • (q - v) := by
      rw [ha_eq, sub_smul, one_smul, smul_sub]
      abel
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · simp only [zero_smul] at hdiff hxv
      exact absurd (sub_eq_zero.mp hdiff) hxv
    · exact ⟨b, hb_pos, hdiff⟩

  have hDegBdry : ∀ v ∈ V_star, v ∈ annBdryCarrier K_core →
      (sliceNbrFinset K_core V_star v).card = 1 := by
    intro v hv hvb
    have hv_ϕ : ϕ_tan v = t_star := ((hmem_Vstar_iff v).mp hv).2
    have hvb' : v ∈ annBdryCarrier K_core' := hKc_bdry ▸ hvb
    obtain ⟨q₁, hq₁_ne, hq₁_seg', hq₁_catch⟩ :=
      (_hTri.2.2 K_core' ϕ_tan t_star hOri hAff_ϕ hAvoidVerts v (hVstar_car' v hv) hv_ϕ).1 hvb'
    have hq₁_seg : segment ℝ v q₁ ⊆ {y : R3 | y ∈ annSurfCarrier K_core ∧ ϕ_tan y = t_star} := by
      intro y hy
      obtain ⟨hy_car', hy_ϕ⟩ := hq₁_seg' hy
      exact ⟨hKc_car.symm ▸ hy_car', hy_ϕ⟩
    obtain ⟨x₁, hx₁_nbr, c₁, hc₁_pos, hx₁_rel⟩ := hRayHit v hv q₁ hq₁_ne hq₁_seg
    have hq₁_inv : q₁ - v = c₁⁻¹ • (x₁ - v) := by
      rw [hx₁_rel, smul_smul, inv_mul_cancel₀ (ne_of_gt hc₁_pos), one_smul]
    have hSetEq : sliceNbrFinset K_core V_star v = {x₁} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨hx_ne, hx_ϕ, t, ht, hv_t, hx_t⟩ := hNbr_parent v hv x hx
        have hx_seg : x ∈ segment ℝ v q₁ := hq₁_catch t ht hv_t x hx_t hx_ϕ
        obtain ⟨b, hb_pos, hx_ray⟩ := hSeg_pos_ray v q₁ x hx_ne hx_seg
        have hx_rel_x₁ : x - v = (b * c₁⁻¹) • (x₁ - v) := by
          rw [hx_ray, hq₁_inv, smul_smul]
        exact (hRayUnique v hv x₁ hx₁_nbr x hx (b * c₁⁻¹)
          (mul_pos hb_pos (inv_pos.mpr hc₁_pos)) hx_rel_x₁).symm
      · rintro rfl
        exact hx₁_nbr
    rw [hSetEq, Finset.card_singleton]

  have hDegInt : ∀ v ∈ V_star, v ∉ annBdryCarrier K_core →
      (sliceNbrFinset K_core V_star v).card = 2 := by
    intro v hv hvnb
    have hv_ϕ : ϕ_tan v = t_star := ((hmem_Vstar_iff v).mp hv).2
    have hvnb' : v ∉ annBdryCarrier K_core' := fun h => hvnb (hKc_bdry.symm ▸ h)
    obtain ⟨q₁, q₂, hq₁_ne, hq₂_ne, hNotPos, hq₁_seg', hq₂_seg', hq_catch⟩ :=
      (_hTri.2.2 K_core' ϕ_tan t_star hOri hAff_ϕ hAvoidVerts v (hVstar_car' v hv) hv_ϕ).2 hvnb'
    have hq₁_seg : segment ℝ v q₁ ⊆ {y : R3 | y ∈ annSurfCarrier K_core ∧ ϕ_tan y = t_star} := by
      intro y hy
      obtain ⟨hy_car', hy_ϕ⟩ := hq₁_seg' hy
      exact ⟨hKc_car.symm ▸ hy_car', hy_ϕ⟩
    have hq₂_seg : segment ℝ v q₂ ⊆ {y : R3 | y ∈ annSurfCarrier K_core ∧ ϕ_tan y = t_star} := by
      intro y hy
      obtain ⟨hy_car', hy_ϕ⟩ := hq₂_seg' hy
      exact ⟨hKc_car.symm ▸ hy_car', hy_ϕ⟩
    obtain ⟨x₁, hx₁_nbr, c₁, hc₁_pos, hx₁_rel⟩ := hRayHit v hv q₁ hq₁_ne hq₁_seg
    obtain ⟨x₂, hx₂_nbr, c₂, hc₂_pos, hx₂_rel⟩ := hRayHit v hv q₂ hq₂_ne hq₂_seg
    have hq₁_inv : q₁ - v = c₁⁻¹ • (x₁ - v) := by
      rw [hx₁_rel, smul_smul, inv_mul_cancel₀ (ne_of_gt hc₁_pos), one_smul]
    have hq₂_inv : q₂ - v = c₂⁻¹ • (x₂ - v) := by
      rw [hx₂_rel, smul_smul, inv_mul_cancel₀ (ne_of_gt hc₂_pos), one_smul]
    have hx₁₂_ne : x₁ ≠ x₂ := by
      intro hEq
      have hrel_q : q₂ - v = (c₂⁻¹ * c₁) • (q₁ - v) := by
        rw [hq₂_inv, ← hEq, hx₁_rel, smul_smul]
      exact hNotPos (c₂⁻¹ * c₁) (mul_pos (inv_pos.mpr hc₂_pos) hc₁_pos) hrel_q
    have hSetEq : sliceNbrFinset K_core V_star v = {x₁, x₂} := by
      ext x
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨hx_ne, hx_ϕ, t, ht, hv_t, hx_t⟩ := hNbr_parent v hv x hx
        rcases hq_catch t ht hv_t x hx_t hx_ϕ with hx_seg₁ | hx_seg₂
        · left
          obtain ⟨b, hb_pos, hx_ray⟩ := hSeg_pos_ray v q₁ x hx_ne hx_seg₁
          have hx_rel_x₁ : x - v = (b * c₁⁻¹) • (x₁ - v) := by
            rw [hx_ray, hq₁_inv, smul_smul]
          exact (hRayUnique v hv x₁ hx₁_nbr x hx (b * c₁⁻¹)
            (mul_pos hb_pos (inv_pos.mpr hc₁_pos)) hx_rel_x₁).symm
        · right
          obtain ⟨b, hb_pos, hx_ray⟩ := hSeg_pos_ray v q₂ x hx_ne hx_seg₂
          have hx_rel_x₂ : x - v = (b * c₂⁻¹) • (x₂ - v) := by
            rw [hx_ray, hq₂_inv, smul_smul]
          exact (hRayUnique v hv x₂ hx₂_nbr x hx (b * c₂⁻¹)
            (mul_pos hb_pos (inv_pos.mpr hc₂_pos)) hx_rel_x₂).symm
      · rintro (rfl | rfl)
        · exact hx₁_nbr
        · exact hx₂_nbr
    rw [hSetEq]
    exact Finset.card_pair hx₁₂_ne

  exact ⟨t_star, K_core, ht_star, hKc_ne, hKc_ori, hKc_car, hKc_bdry, hKc_chi,
    hBdryInV, hEdgeSeg, hDegBdry, hDegInt⟩


theorem deg_one_two_slice_walk_chordless_arc (K : List AnnTri3) (B_bot B_top : Set R3)
    (V_sub : Finset R3) (q_bot q_top : R3)
    (hq_ne : q_bot ≠ q_top)
    (hq_bot_mem : q_bot ∈ V_sub)
    (hq_top_mem : q_top ∈ V_sub)
    (hq_bot_B : q_bot ∈ B_bot)
    (hq_top_B : q_top ∈ B_top)
    (hSubVerts : ∀ v ∈ V_sub, v ∈ annSurfVerts K)
    (hBdrySub : ∀ v ∈ V_sub, v ∈ annBdryCarrier K → v = q_bot ∨ v = q_top)
    (hTwoSided : ∀ v ∈ V_sub, ∀ w ∈ V_sub, sliceAdjOn K v w →
      (v, w) ∈ annDirEdges K ∧ (w, v) ∈ annDirEdges K)
    (hDeg_bot : (sliceNbrFinset K V_sub q_bot).card = 1)
    (hDeg_top : (sliceNbrFinset K V_sub q_top).card = 1)
    (hDeg_int : ∀ v ∈ V_sub, v ≠ q_bot → v ≠ q_top →
      (sliceNbrFinset K V_sub v).card = 2) :
    ∃ γ : List R3,
      IsChordlessSpanningArc K B_bot B_top γ ∧
      (∀ v ∈ γ, v ∈ V_sub) ∧
      (∀ h0 : 0 < γ.length, γ[0]'h0 = q_bot) ∧
      (∀ hL : γ.length - 1 < γ.length, γ[γ.length - 1]'hL = q_top) :=
by
  have _ := hq_ne
  have _ := hq_bot_mem
  have hAdjSymm : ∀ {u v : R3}, sliceAdjOn K u v → sliceAdjOn K v u := by
    rintro u v ⟨hne, hdir⟩
    exact ⟨hne.symm, hdir.symm⟩
  have hNbr_iff : ∀ {v w : R3},
      w ∈ sliceNbrFinset K V_sub v ↔ w ∈ V_sub ∧ sliceAdjOn K v w := by
    intro v w
    simp only [sliceNbrFinset, Finset.mem_filter]
  have hNbr_ne : ∀ {v w : R3}, w ∈ sliceNbrFinset K V_sub v → v ≠ w := by
    intro v w hw
    exact (hNbr_iff.mp hw).2.1
  have hNbr_symm : ∀ {v w : R3}, v ∈ V_sub →
      w ∈ sliceNbrFinset K V_sub v → v ∈ sliceNbrFinset K V_sub w := by
    intro v w hv hw
    exact hNbr_iff.mpr ⟨hv, hAdjSymm (hNbr_iff.mp hw).2⟩
  have hMaxWalk : ∀ (fuel : ℕ) (cur : R3) (rest : List R3),
      (cur :: rest).Nodup →
      (∀ v ∈ cur :: rest, v ∈ V_sub) →
      (∀ (i : ℕ) (hi : i < rest.length),
        sliceAdjOn K ((cur :: rest)[i]'(Nat.lt_succ_of_lt hi))
          ((cur :: rest)[i + 1]'(Nat.succ_lt_succ hi))) →
      (cur :: rest)[rest.length]'(Nat.lt_succ_self _) = q_top →
      V_sub.card < (cur :: rest).length + fuel →
      ∃ (head : R3) (tail : List R3),
        (head :: tail).Nodup ∧
        (∀ v ∈ head :: tail, v ∈ V_sub) ∧
        (∀ (i : ℕ) (hi : i < tail.length),
          sliceAdjOn K ((head :: tail)[i]'(Nat.lt_succ_of_lt hi))
            ((head :: tail)[i + 1]'(Nat.succ_lt_succ hi))) ∧
        (head :: tail)[tail.length]'(Nat.lt_succ_self _) = q_top ∧
        (∀ w ∈ sliceNbrFinset K V_sub head, w ∈ head :: tail) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur rest hNodup hSub _ _ hFuel
      exfalso
      classical
      have hCardEq : (cur :: rest).toFinset.card = (cur :: rest).length :=
        List.toFinset_card_of_nodup hNodup
      have hSubFin : (cur :: rest).toFinset ⊆ V_sub := by
        intro v hv
        exact hSub v (List.mem_toFinset.mp hv)
      have hLe : (cur :: rest).length ≤ V_sub.card := by
        rw [← hCardEq]
        exact Finset.card_le_card hSubFin
      omega
    | succ n ih =>
      intro cur rest hNodup hSub hChain hLast hFuel
      by_cases hStuck : ∀ w ∈ sliceNbrFinset K V_sub cur, w ∈ cur :: rest
      · exact ⟨cur, rest, hNodup, hSub, hChain, hLast, hStuck⟩
      · rcases Classical.not_forall.mp hStuck with ⟨w, hw_imp⟩
        rcases not_imp.mp hw_imp with ⟨hw_nbr, hw_not_mem⟩
        obtain ⟨hw_sub, hadj_cw⟩ := hNbr_iff.mp hw_nbr
        have hadj_wc : sliceAdjOn K w cur := hAdjSymm hadj_cw
        refine ih w (cur :: rest)
          (List.nodup_cons.mpr ⟨hw_not_mem, hNodup⟩)
          (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hw_sub
            · exact hSub v hv')
          (fun i hi => by
            cases i with
            | zero =>
              simpa using hadj_wc
            | succ m =>
              have hm : m < rest.length := Nat.lt_of_succ_lt_succ hi
              simpa using hChain m hm)
          (by simpa using hLast)
          (by simp only [List.length_cons] at hFuel ⊢; omega)
  obtain ⟨head, tail, hNodup, hSub, hChain, hLast, hStuck⟩ :=
    hMaxWalk V_sub.card q_top []
      (List.nodup_singleton q_top)
      (fun v hv => by
        rcases List.mem_singleton.mp hv with rfl
        exact hq_top_mem)
      (fun i hi => by simp at hi)
      rfl
      (by simp)
  set γ : List R3 := head :: tail
  have hStepAdj : ∀ (a b : ℕ) (ha : a < γ.length) (hb : b < γ.length),
      a + 1 = b → sliceAdjOn K (γ[a]'ha) (γ[b]'hb) := by
    rintro a _ ha hb rfl
    have ha_tail : a < tail.length := by
      simp only [γ, List.length_cons] at hb
      omega
    exact hChain a ha_tail
  have hEnd_top : ∀ hL : γ.length - 1 < γ.length, γ[γ.length - 1]'hL = q_top := by
    intro hL
    have hidx : γ.length - 1 = tail.length := by simp [γ]
    simpa [γ, hidx] using hLast
  have hLen2 : 2 ≤ γ.length := by
    cases tail with
    | nil =>
      exfalso
      have hhead_top : head = q_top := by simpa using hLast
      rw [hhead_top] at hStuck
      obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hDeg_top
      have hw₀_mem : w₀ ∈ sliceNbrFinset K V_sub q_top := by
        rw [hw₀_eq]
        exact Finset.mem_singleton_self w₀
      have hne_top : q_top ≠ w₀ := hNbr_ne hw₀_mem
      have hγ_eq : γ = [q_top] := by simp [γ, hhead_top]
      have hw₀_in : w₀ ∈ [q_top] := hγ_eq ▸ hStuck w₀ hw₀_mem
      exact hne_top (List.mem_singleton.mp hw₀_in).symm
    | cons v₁ tail' =>
      simp [γ]
  have h0 : 0 < γ.length := by omega
  have h1 : 1 < γ.length := by omega
  have hL1 : γ.length - 1 < γ.length := by omega
  have hL2 : γ.length - 2 < γ.length := by omega
  have hNbr_last : ∀ w ∈ sliceNbrFinset K V_sub (γ[γ.length - 1]'hL1),
      w = γ[γ.length - 2]'hL2 := by
    intro w hw
    have hadj_prev : sliceAdjOn K (γ[γ.length - 1]'hL1) (γ[γ.length - 2]'hL2) :=
      hAdjSymm (hStepAdj (γ.length - 2) (γ.length - 1) hL2 hL1 (by omega))
    have hprev_mem : γ[γ.length - 2]'hL2 ∈ sliceNbrFinset K V_sub (γ[γ.length - 1]'hL1) :=
      hNbr_iff.mpr ⟨hSub _ (List.getElem_mem hL2), hadj_prev⟩
    have hCard1 : (sliceNbrFinset K V_sub (γ[γ.length - 1]'hL1)).card = 1 := by
      rw [hEnd_top hL1]
      exact hDeg_top
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hCard1
    rw [hz] at hw hprev_mem
    exact (Finset.mem_singleton.mp hw).trans (Finset.mem_singleton.mp hprev_mem).symm
  have hInt_props : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < γ.length),
      let hk : k < γ.length := Nat.lt_of_succ_lt hk1
      let hprev : k - 1 < γ.length := by omega
      γ[k]'hk ∉ annBdryCarrier K ∧
      ∀ w ∈ sliceNbrFinset K V_sub (γ[k]'hk),
        w = γ[k - 1]'hprev ∨ w = γ[k + 1]'hk1 := by
    intro k hk0 hk1 hk hprev
    set u_prev : R3 := γ[k - 1]'hprev
    set v_k : R3 := γ[k]'hk
    set u_next : R3 := γ[k + 1]'hk1
    have hu_prev : u_prev ∈ sliceNbrFinset K V_sub v_k :=
      hNbr_iff.mpr ⟨hSub _ (List.getElem_mem hprev),
        hAdjSymm (hStepAdj (k - 1) k hprev hk (by omega))⟩
    have hu_next : u_next ∈ sliceNbrFinset K V_sub v_k :=
      hNbr_iff.mpr ⟨hSub _ (List.getElem_mem hk1),
        hStepAdj k (k + 1) hk hk1 rfl⟩
    have hprev_ne_next : u_prev ≠ u_next := by
      intro hEq
      have hidx : k - 1 = k + 1 := (hNodup.getElem_inj_iff).mp hEq
      omega
    have hOneLt : 1 < (sliceNbrFinset K V_sub v_k).card :=
      Finset.one_lt_card_iff.mpr ⟨u_prev, u_next, hu_prev, hu_next, hprev_ne_next⟩
    have hvk_ne_bot : v_k ≠ q_bot := by
      intro hEq
      rw [hEq, hDeg_bot] at hOneLt
      omega
    have hvk_ne_top : v_k ≠ q_top := by
      intro hEq
      rw [hEq, hDeg_top] at hOneLt
      omega
    refine ⟨?_, ?_⟩
    · intro hvb
      rcases hBdrySub v_k (hSub _ (List.getElem_mem hk)) hvb with hEq | hEq
      · exact hvk_ne_bot hEq
      · exact hvk_ne_top hEq
    · intro w hw
      by_contra hnot
      rcases not_or.mp hnot with ⟨hne_prev, hne_next⟩
      have hCard2 : (sliceNbrFinset K V_sub v_k).card = 2 :=
        hDeg_int v_k (hSub _ (List.getElem_mem hk)) hvk_ne_bot hvk_ne_top
      have hTwoLt : 2 < (sliceNbrFinset K V_sub v_k).card :=
        Finset.two_lt_card_iff.mpr
          ⟨u_prev, u_next, w, hu_prev, hu_next, hw,
            hprev_ne_next, fun h => hne_prev h.symm, fun h => hne_next h.symm⟩
      omega
  have hNbr_zero : ∀ w ∈ sliceNbrFinset K V_sub (γ[0]'h0), w = γ[1]'h1 := by
    intro w hw
    have hne_0w : γ[0]'h0 ≠ w := hNbr_ne hw
    have h0_in_w : γ[0]'h0 ∈ sliceNbrFinset K V_sub w :=
      hNbr_symm (hSub _ (List.getElem_mem h0)) hw
    have hw_mem_γ : w ∈ γ := hStuck w hw
    rcases List.mem_iff_getElem.mp hw_mem_γ with ⟨j, hj, hγj_eq⟩
    rw [← hγj_eq] at hne_0w h0_in_w
    have hj_ne0 : j ≠ 0 := by
      rintro rfl
      exact hne_0w rfl
    have hj_lt2 : ¬ (2 ≤ j) := by
      intro hj2
      by_cases hj1 : j + 1 < γ.length
      · rcases (hInt_props j (by omega) hj1).2 (γ[0]'h0) h0_in_w with hEq | hEq
        · have := (hNodup.getElem_inj_iff).mp hEq
          omega
        · have := (hNodup.getElem_inj_iff).mp hEq
          omega
      · have hj_last : j = γ.length - 1 := by omega
        subst hj_last
        have hEq := hNbr_last (γ[0]'h0) h0_in_w
        have := (hNodup.getElem_inj_iff).mp hEq
        omega
    have hj_eq1 : j = 1 := by omega
    subst hj_eq1
    exact hγj_eq.symm
  have hStart_bot : ∀ h0' : 0 < γ.length, γ[0]'h0' = q_bot := by
    intro h0'
    have h1_in_0 : γ[1]'h1 ∈ sliceNbrFinset K V_sub (γ[0]'h0) :=
      hNbr_iff.mpr ⟨hSub _ (List.getElem_mem h1), hStepAdj 0 1 h0 h1 rfl⟩
    have hEqSing : sliceNbrFinset K V_sub (γ[0]'h0) = {γ[1]'h1} := by
      ext w
      rw [Finset.mem_singleton]
      exact ⟨hNbr_zero w, fun hw => hw ▸ h1_in_0⟩
    have hCard0 : (sliceNbrFinset K V_sub (γ[0]'h0)).card = 1 := by
      rw [hEqSing, Finset.card_singleton]
    have h0_ne_top : γ[0]'h0 ≠ q_top := by
      intro hEq
      rw [← hEnd_top hL1] at hEq
      have := (hNodup.getElem_inj_iff).mp hEq
      omega
    by_contra h0_ne_bot
    have hCard2 : (sliceNbrFinset K V_sub (γ[0]'h0)).card = 2 :=
      hDeg_int (γ[0]'h0) (hSub _ (List.getElem_mem h0)) h0_ne_bot h0_ne_top
    omega
  have hNotAdj_chord : ∀ (i j : Fin γ.length), i.val + 2 ≤ j.val →
      ¬ sliceAdjOn K (γ[i.val]'i.isLt) (γ[j.val]'j.isLt) := by
    intro i j hij hadj
    have hj_nbr : γ[j.val]'j.isLt ∈ sliceNbrFinset K V_sub (γ[i.val]'i.isLt) :=
      hNbr_iff.mpr ⟨hSub _ (List.getElem_mem j.isLt), hadj⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : γ[i.val]'i.isLt = γ[0]'h0 := by
        rcases i with ⟨iv, hiv⟩
        dsimp only at hi0 ⊢
        subst hi0
        rfl
      rw [hi_eq] at hj_nbr
      have hEq := hNbr_zero (γ[j.val]'j.isLt) hj_nbr
      have := (hNodup.getElem_inj_iff).mp hEq
      omega
    · have hi_pos : 0 < i.val := by omega
      have hi1_lt : i.val + 1 < γ.length := by omega
      rcases (hInt_props i.val hi_pos hi1_lt).2 (γ[j.val]'j.isLt) hj_nbr with hEq | hEq
      · have := (hNodup.getElem_inj_iff).mp hEq
        omega
      · have := (hNodup.getElem_inj_iff).mp hEq
        omega
  refine ⟨γ, ⟨hLen2, hNodup, fun v hv => hSubVerts v (hSub v hv), ?_, ?_,
    fun h0' => (hStart_bot h0') ▸ hq_bot_B,
    fun hL' => (hEnd_top hL') ▸ hq_top_B,
    fun k hk0 hk1 => (hInt_props k.val hk0 hk1).1⟩, hSub, hStart_bot, hEnd_top⟩
  · intro i
    have hi0 : i.val < γ.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hi1 : i.val + 1 < γ.length := Nat.add_lt_of_lt_sub i.isLt
    exact hTwoSided (γ[i.val]'hi0) (hSub _ (List.getElem_mem hi0))
      (γ[i.val + 1]'hi1) (hSub _ (List.getElem_mem hi1))
      (hStepAdj i.val (i.val + 1) hi0 hi1 rfl)
  · intro i j hij
    have hne_ij : γ[i.val]'i.isLt ≠ γ[j.val]'j.isLt := by
      intro hEq
      have := (hNodup.getElem_inj_iff).mp hEq
      omega
    have hna := hNotAdj_chord i j hij
    exact ⟨fun hdir => hna ⟨hne_ij, Or.inl hdir⟩,
      fun hdir => hna ⟨hne_ij, Or.inr hdir⟩⟩


theorem neck_slice_bdry_pts_and_clopen_radial_bounds (c_cut R_m s_k : ℝ) (side : Fin 4)
    (h_tilde h_tilde_inv : R3 → R3) (ϕ_tan : R3 → ℝ)
    (X_car X_bdry : Set R3)
    (hc_pos : 0 < c_cut) (hRm : 4 ≤ R_m) (hsk : |s_k| ≤ R_m - 1 / 16)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hSub : X_car ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧
        7 / 1024 < max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) ∧
        max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) < 9 / 1024})
    (hBdry : X_bdry =
      h_tilde '' {u : R3 | |u 0| = c_cut ∧
        max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) = 1 / 128})
    (hBdry_ϕ : ∀ u : R3, |u 0| = c_cut →
      max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) = 1 / 128 →
      ϕ_tan (h_tilde u) = u (if side.val = 0 ∨ side.val = 2 then 2 else 1))
    (hClose_ϕ : ∀ z ∈ X_car,
      |ϕ_tan z - h_tilde_inv z (if side.val = 0 ∨ side.val = 2 then 2 else 1)| < 1 / 4096) :
    ∀ t_star ∈ Set.Ioo (s_k - 1 / 4096) (s_k + 1 / 4096),
      let p := neckCenter R_m side s_k
      let B_bot := h_tilde '' {u : R3 | u 0 = -c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128}
      let B_top := h_tilde '' {u : R3 | u 0 = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128}
      let i_rad : Fin 3 := if side.val = 0 ∨ side.val = 2 then 1 else 2
      let p_rad : ℝ := if side.val = 0 ∨ side.val = 2 then p.1 else p.2
      let ρ_rad : R3 → ℝ := fun z => h_tilde_inv z i_rad - p_rad
      let q₀_bot := h_tilde (neckSliceBdryPt p side (-c_cut) 1 t_star)
      let q₀_top := h_tilde (neckSliceBdryPt p side c_cut 1 t_star)
      let q₁_bot := h_tilde (neckSliceBdryPt p side (-c_cut) (-1) t_star)
      let q₁_top := h_tilde (neckSliceBdryPt p side c_cut (-1) t_star)
      (q₀_bot ≠ q₀_top ∧ q₁_bot ≠ q₁_top) ∧
      (q₀_bot ∈ B_bot ∧ q₀_top ∈ B_top ∧ q₁_bot ∈ B_bot ∧ q₁_top ∈ B_top) ∧
      (∀ z : R3, z ∈ X_bdry ∧ ϕ_tan z = t_star ↔
        z = q₀_bot ∨ z = q₀_top ∨ z = q₁_bot ∨ z = q₁_top) ∧
      (7 / 1024 < ρ_rad q₀_bot ∧ 7 / 1024 < ρ_rad q₀_top ∧
        ρ_rad q₁_bot < -(7 / 1024 : ℝ) ∧ ρ_rad q₁_top < -(7 / 1024 : ℝ)) ∧
      (∀ z ∈ X_car, ϕ_tan z = t_star →
        7 / 1024 < ρ_rad z ∨ ρ_rad z < -(7 / 1024 : ℝ)) ∧
      (∀ a b : R3, segment ℝ a b ⊆ {z : R3 | z ∈ X_car ∧ ϕ_tan z = t_star} →
        (7 / 1024 < ρ_rad a → ∀ y ∈ segment ℝ a b, 7 / 1024 < ρ_rad y) ∧
        (ρ_rad a < -(7 / 1024 : ℝ) → ∀ y ∈ segment ℝ a b, ρ_rad y < -(7 / 1024 : ℝ))) ∧
      (∀ y ∈ X_car, ϕ_tan y = t_star →
        ((if side.val = 0 ∨ side.val = 1 then ρ_rad y < -(7 / 1024 : ℝ) else 7 / 1024 < ρ_rad y) →
          max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) < R_m - 7 / 1024) ∧
        ((if side.val = 0 ∨ side.val = 1 then 7 / 1024 < ρ_rad y else ρ_rad y < -(7 / 1024 : ℝ)) →
          R_m + 7 / 1024 < max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|))) :=
by
  intro t_star ht_star p B_bot B_top i_rad p_rad ρ_rad q₀_bot q₀_top q₁_bot q₁_top
  let i_tan : Fin 3 := if side.val = 0 ∨ side.val = 2 then 2 else 1
  have ht_lo : s_k - 1 / 4096 < t_star := ht_star.1
  have ht_hi : t_star < s_k + 1 / 4096 := ht_star.2
  have ht_diff : |t_star - s_k| < 1 / 4096 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht_lt_128 : |t_star - s_k| < 1 / 128 := by linarith
  have hc_neg_ne_pos : -c_cut ≠ c_cut := by linarith
  have habs_pos_c : |c_cut| = c_cut := abs_of_pos hc_pos
  have habs_neg_c : |-c_cut| = c_cut := by rw [abs_neg, abs_of_pos hc_pos]
  have hSideCases : side.val = 0 ∨ side.val = 1 ∨ side.val = 2 ∨ side.val = 3 := by
    have := side.isLt; omega
  have hp_tan : (if side.val = 0 ∨ side.val = 2 then p.2 else p.1) = s_k := by
    rcases hSideCases with hs | hs | hs | hs
    · rw [if_pos (Or.inl hs)]; simp only [p, neckCenter, hs]
    · rw [if_neg (by omega)]; simp only [p, neckCenter, hs]
    · rw [if_pos (Or.inr hs)]; simp only [p, neckCenter, hs]
    · rw [if_neg (by omega)]; simp only [p, neckCenter, hs]
  have hp_rad_val : p_rad = if side.val = 0 ∨ side.val = 1 then R_m else -R_m := by
    rcases hSideCases with hs | hs | hs | hs
    · dsimp only [p_rad]
      rw [if_pos (Or.inl hs), if_pos (Or.inl hs)]
      simp only [p, neckCenter, hs]
    · dsimp only [p_rad]
      rw [if_neg (by omega), if_pos (Or.inr hs)]
      simp only [p, neckCenter, hs]
    · dsimp only [p_rad]
      rw [if_pos (Or.inr hs), if_neg (by omega)]
      simp only [p, neckCenter, hs]
    · dsimp only [p_rad]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [p, neckCenter, hs]
  have hMax_decomp : ∀ u : R3,
      max (|u 1 - p.1|) (|u 2 - p.2|) = max (|u i_rad - p_rad|) (|u i_tan - s_k|) := by
    intro u
    by_cases hs02 : side.val = 0 ∨ side.val = 2
    · have hp2 : p.2 = s_k := by rwa [if_pos hs02] at hp_tan
      dsimp only [i_rad, i_tan, p_rad]
      simp only [if_pos hs02]
      rw [hp2]
    · have hp1 : p.1 = s_k := by rwa [if_neg hs02] at hp_tan
      dsimp only [i_rad, i_tan, p_rad]
      simp only [if_neg hs02]
      rw [hp1, max_comm]
  have hMax12_decomp : ∀ u : R3,
      max (|u 1|) (|u 2|) = max (|u i_rad|) (|u i_tan|) := by
    intro u
    by_cases hs02 : side.val = 0 ∨ side.val = 2
    · dsimp only [i_rad, i_tan]
      simp only [if_pos hs02]
    · dsimp only [i_rad, i_tan]
      simp only [if_neg hs02]
      exact max_comm _ _
  have hBdryPt_0 : ∀ x₀ sgn : ℝ, (neckSliceBdryPt p side x₀ sgn t_star) 0 = x₀ := by
    intro x₀ sgn
    unfold neckSliceBdryPt
    by_cases hs02 : side.val = 0 ∨ side.val = 2
    · simp only [if_pos hs02]; rfl
    · simp only [if_neg hs02]; rfl
  have hBdryPt_rad : ∀ x₀ sgn : ℝ,
      (neckSliceBdryPt p side x₀ sgn t_star) i_rad = p_rad + sgn * (1 / 128) := by
    intro x₀ sgn
    dsimp only [i_rad, p_rad]
    unfold neckSliceBdryPt
    by_cases hs02 : side.val = 0 ∨ side.val = 2
    · simp only [if_pos hs02]; rfl
    · simp only [if_neg hs02]; rfl
  have hBdryPt_tan : ∀ x₀ sgn : ℝ,
      (neckSliceBdryPt p side x₀ sgn t_star) i_tan = t_star := by
    intro x₀ sgn
    dsimp only [i_tan]
    unfold neckSliceBdryPt
    by_cases hs02 : side.val = 0 ∨ side.val = 2
    · simp only [if_pos hs02]; rfl
    · simp only [if_neg hs02]; rfl
  have hBdryPt_max : ∀ x₀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      max (|(neckSliceBdryPt p side x₀ sgn t_star) 1 - p.1|)
          (|(neckSliceBdryPt p side x₀ sgn t_star) 2 - p.2|) = 1 / 128 := by
    intro x₀ sgn hsgn
    rw [hMax_decomp, hBdryPt_rad, hBdryPt_tan, add_sub_cancel_left]
    have hsgn_abs : |sgn * (1 / 128 : ℝ)| = 1 / 128 := by
      rcases hsgn with rfl | rfl <;> norm_num
    rw [hsgn_abs]
    exact max_eq_left (le_of_lt ht_lt_128)
  have hEq_bdryPt : ∀ (u : R3) (x₀ sgn : ℝ),
      u 0 = x₀ →
      u i_rad = p_rad + sgn * (1 / 128) →
      u i_tan = t_star →
      u = neckSliceBdryPt p side x₀ sgn t_star := by
    intro u x₀ sgn hu0 hurad hutan
    apply PiLp.ext
    intro j
    fin_cases j
    · change u 0 = (neckSliceBdryPt p side x₀ sgn t_star) 0
      rw [hu0, hBdryPt_0]
    · change u 1 = (neckSliceBdryPt p side x₀ sgn t_star) 1
      by_cases hs02 : side.val = 0 ∨ side.val = 2
      · have hi : i_rad = 1 := if_pos hs02
        rw [← hi, hurad, hBdryPt_rad]
      · have hi : i_tan = 1 := if_neg hs02
        rw [← hi, hutan, hBdryPt_tan]
    · change u 2 = (neckSliceBdryPt p side x₀ sgn t_star) 2
      by_cases hs02 : side.val = 0 ∨ side.val = 2
      · have hi : i_tan = 2 := if_pos hs02
        rw [← hi, hutan, hBdryPt_tan]
      · have hi : i_rad = 2 := if_neg hs02
        rw [← hi, hurad, hBdryPt_rad]
  have hBot_ne_top : ∀ sgn : ℝ,
      h_tilde (neckSliceBdryPt p side (-c_cut) sgn t_star) ≠
        h_tilde (neckSliceBdryPt p side c_cut sgn t_star) := by
    intro sgn hEq
    have h0 : h_tilde_inv (h_tilde (neckSliceBdryPt p side (-c_cut) sgn t_star)) 0 =
        h_tilde_inv (h_tilde (neckSliceBdryPt p side c_cut sgn t_star)) 0 :=
      congrArg (fun z : R3 => h_tilde_inv z 0) hEq
    rw [hLeft_ht, hLeft_ht, hBdryPt_0, hBdryPt_0] at h0
    exact hc_neg_ne_pos h0
  have hConj1 : q₀_bot ≠ q₀_top ∧ q₁_bot ≠ q₁_top :=
    ⟨hBot_ne_top 1, hBot_ne_top (-1)⟩
  have hConj2 : q₀_bot ∈ B_bot ∧ q₀_top ∈ B_top ∧ q₁_bot ∈ B_bot ∧ q₁_top ∈ B_top :=
    ⟨⟨neckSliceBdryPt p side (-c_cut) 1 t_star,
        ⟨hBdryPt_0 (-c_cut) 1, hBdryPt_max (-c_cut) 1 (Or.inl rfl)⟩, rfl⟩,
     ⟨neckSliceBdryPt p side c_cut 1 t_star,
        ⟨hBdryPt_0 c_cut 1, hBdryPt_max c_cut 1 (Or.inl rfl)⟩, rfl⟩,
     ⟨neckSliceBdryPt p side (-c_cut) (-1) t_star,
        ⟨hBdryPt_0 (-c_cut) (-1), hBdryPt_max (-c_cut) (-1) (Or.inr rfl)⟩, rfl⟩,
     ⟨neckSliceBdryPt p side c_cut (-1) t_star,
        ⟨hBdryPt_0 c_cut (-1), hBdryPt_max c_cut (-1) (Or.inr rfl)⟩, rfl⟩⟩
  have hBdryPt_in_slice : ∀ x₀ sgn : ℝ, |x₀| = c_cut → (sgn = 1 ∨ sgn = -1) →
      h_tilde (neckSliceBdryPt p side x₀ sgn t_star) ∈ X_bdry ∧
      ϕ_tan (h_tilde (neckSliceBdryPt p side x₀ sgn t_star)) = t_star := by
    intro x₀ sgn hx₀ hsgn
    let w := neckSliceBdryPt p side x₀ sgn t_star
    have hw0 : |w 0| = c_cut := by dsimp only [w]; rw [hBdryPt_0, hx₀]
    have hwmax : max (|w 1 - p.1|) (|w 2 - p.2|) = 1 / 128 := hBdryPt_max x₀ sgn hsgn
    refine ⟨?_, ?_⟩
    · rw [hBdry]
      exact ⟨w, ⟨hw0, hwmax⟩, rfl⟩
    · change ϕ_tan (h_tilde w) = t_star
      rw [hBdry_ϕ w hw0 hwmax]
      exact hBdryPt_tan x₀ sgn
  have hConj3 : ∀ z : R3, z ∈ X_bdry ∧ ϕ_tan z = t_star ↔
      z = q₀_bot ∨ z = q₀_top ∨ z = q₁_bot ∨ z = q₁_top := by
    intro z
    constructor
    · rintro ⟨hz_bdry, hϕ⟩
      rw [hBdry] at hz_bdry
      rcases hz_bdry with ⟨u, ⟨hu0_abs, humax⟩, rfl⟩
      have hu_tan : u i_tan = t_star := by
        have h := hBdry_ϕ u hu0_abs humax
        change ϕ_tan (h_tilde u) = u i_tan at h
        linarith
      have humax' : max (|u i_rad - p_rad|) (|t_star - s_k|) = 1 / 128 := by
        have h := humax
        change max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128 at h
        rwa [hMax_decomp u, hu_tan] at h
      have hurad_le : |u i_rad - p_rad| ≤ 1 / 128 := by
        rw [← humax']
        exact le_max_left _ _
      have hurad_ge : 1 / 128 ≤ |u i_rad - p_rad| := by
        by_contra hlt
        have hlt' : |u i_rad - p_rad| < 1 / 128 := not_le.mp hlt
        have hmax_lt : max (|u i_rad - p_rad|) (|t_star - s_k|) < 1 / 128 :=
          max_lt hlt' ht_lt_128
        linarith
      have hurad_abs : |u i_rad - p_rad| = 1 / 128 := le_antisymm hurad_le hurad_ge
      rcases (abs_eq (le_of_lt hc_pos)).mp hu0_abs with hu0_pos | hu0_neg
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 128)).mp hurad_abs with hurad_pos | hurad_neg
        · right; left
          exact congrArg h_tilde (hEq_bdryPt u c_cut 1 hu0_pos (by linarith) hu_tan)
        · right; right; right
          exact congrArg h_tilde (hEq_bdryPt u c_cut (-1) hu0_pos (by linarith) hu_tan)
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 128)).mp hurad_abs with hurad_pos | hurad_neg
        · left
          exact congrArg h_tilde (hEq_bdryPt u (-c_cut) 1 hu0_neg (by linarith) hu_tan)
        · right; right; left
          exact congrArg h_tilde (hEq_bdryPt u (-c_cut) (-1) hu0_neg (by linarith) hu_tan)
    · rintro (rfl | rfl | rfl | rfl)
      · exact hBdryPt_in_slice (-c_cut) 1 habs_neg_c (Or.inl rfl)
      · exact hBdryPt_in_slice c_cut 1 habs_pos_c (Or.inl rfl)
      · exact hBdryPt_in_slice (-c_cut) (-1) habs_neg_c (Or.inr rfl)
      · exact hBdryPt_in_slice c_cut (-1) habs_pos_c (Or.inr rfl)
  have hRho_bdryPt : ∀ x₀ sgn : ℝ,
      ρ_rad (h_tilde (neckSliceBdryPt p side x₀ sgn t_star)) = sgn * (1 / 128) := by
    intro x₀ sgn
    dsimp only [ρ_rad]
    rw [hLeft_ht, hBdryPt_rad]
    ring
  have hConj4 : 7 / 1024 < ρ_rad q₀_bot ∧ 7 / 1024 < ρ_rad q₀_top ∧
      ρ_rad q₁_bot < -(7 / 1024 : ℝ) ∧ ρ_rad q₁_top < -(7 / 1024 : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [q₀_bot]; rw [hRho_bdryPt]; norm_num
    · dsimp only [q₀_top]; rw [hRho_bdryPt]; norm_num
    · dsimp only [q₁_bot]; rw [hRho_bdryPt]; norm_num
    · dsimp only [q₁_top]; rw [hRho_bdryPt]; norm_num
  have hCarSliceBounds : ∀ z ∈ X_car, ϕ_tan z = t_star →
      7 / 1024 < |ρ_rad z| ∧ |ρ_rad z| < 9 / 1024 ∧ |h_tilde_inv z i_tan| < R_m - 7 / 1024 := by
    intro z hz hϕ
    have hz_close : |ϕ_tan z - h_tilde_inv z i_tan| < 1 / 4096 := hClose_ϕ z hz
    rcases hSub hz with ⟨u, ⟨_, hlo, hhi⟩, rfl⟩
    rw [hLeft_ht] at hz_close ⊢
    rw [hϕ] at hz_close
    have hu_tan_t : |u i_tan - t_star| < 1 / 4096 := by
      rwa [abs_sub_comm] at hz_close
    have hu_tan_sk : |u i_tan - s_k| < 1 / 2048 := by
      have htri : |u i_tan - s_k| ≤ |u i_tan - t_star| + |t_star - s_k| := by
        calc |u i_tan - s_k| = |(u i_tan - t_star) + (t_star - s_k)| := by ring_nf
          _ ≤ |u i_tan - t_star| + |t_star - s_k| := abs_add_le _ _
      linarith [ht_diff]
    change 7 / 1024 < max (|u 1 - p.1|) (|u 2 - p.2|) at hlo
    change max (|u 1 - p.1|) (|u 2 - p.2|) < 9 / 1024 at hhi
    rw [hMax_decomp u] at hlo hhi
    have hρ_eq : ρ_rad (h_tilde u) = u i_rad - p_rad := by
      dsimp only [ρ_rad]
      rw [hLeft_ht]
    rw [hρ_eq]
    have hρ_gt : 7 / 1024 < |u i_rad - p_rad| := by
      rcases lt_max_iff.mp hlo with hrad | htan
      · exact hrad
      · exfalso; linarith
    have hρ_lt : |u i_rad - p_rad| < 9 / 1024 :=
      lt_of_le_of_lt (le_max_left _ _) hhi
    have hu_tan_abs : |u i_tan| < R_m - 7 / 1024 := by
      have htri : |u i_tan| ≤ |s_k| + |u i_tan - s_k| := by
        calc |u i_tan| = |s_k + (u i_tan - s_k)| := by ring_nf
          _ ≤ |s_k| + |u i_tan - s_k| := abs_add_le _ _
      linarith [hsk]
    exact ⟨hρ_gt, hρ_lt, hu_tan_abs⟩
  have hConj5 : ∀ z ∈ X_car, ϕ_tan z = t_star →
      7 / 1024 < ρ_rad z ∨ ρ_rad z < -(7 / 1024 : ℝ) := by
    intro z hz hϕ
    rcases lt_abs.mp (hCarSliceBounds z hz hϕ).1 with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linarith)
  have hConj6 : ∀ a b : R3, segment ℝ a b ⊆ {z : R3 | z ∈ X_car ∧ ϕ_tan z = t_star} →
      (7 / 1024 < ρ_rad a → ∀ y ∈ segment ℝ a b, 7 / 1024 < ρ_rad y) ∧
      (ρ_rad a < -(7 / 1024 : ℝ) → ∀ y ∈ segment ℝ a b, ρ_rad y < -(7 / 1024 : ℝ)) := by
    intro a b hSeg
    have hSeg_univ : segment ℝ a b ⊆ h_tilde '' Set.univ := by
      intro z hz
      rcases hSub (hSeg hz).1 with ⟨u, _, rfl⟩
      exact ⟨u, Set.mem_univ u, rfl⟩
    have hCont_coord : Continuous (fun u : R3 => u i_rad) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i_rad
    have hCont_ρ : ContinuousOn ρ_rad (segment ℝ a b) :=
      (hCont_coord.comp_continuousOn (hCont_inv.mono hSeg_univ)).sub continuousOn_const
    let U_pos : Set ℝ := Set.Ioi (7 / 1024 : ℝ)
    let U_neg : Set ℝ := Set.Iio (-(7 / 1024 : ℝ))
    let S_img : Set ℝ := ρ_rad '' segment ℝ a b
    have hDisj_rays : Disjoint U_pos U_neg := by
      rw [Set.disjoint_left]
      intro r hr1 hr2
      change 7 / 1024 < r at hr1
      change r < -(7 / 1024 : ℝ) at hr2
      linarith
    have hPre_img : IsPreconnected S_img :=
      (Convex.isPreconnected (convex_segment a b)).image ρ_rad hCont_ρ
    have hSub_union : S_img ⊆ U_pos ∪ U_neg := by
      rintro _ ⟨y, hy, rfl⟩
      exact hConj5 y (hSeg hy).1 (hSeg hy).2
    have ha_mem_img : ρ_rad a ∈ S_img :=
      Set.mem_image_of_mem ρ_rad (left_mem_segment ℝ a b)
    refine ⟨?_, ?_⟩
    · intro ha_pos y hy
      have hInter : (S_img ∩ U_pos).Nonempty := ⟨ρ_rad a, ha_mem_img, ha_pos⟩
      have hSub_pos : S_img ⊆ U_pos :=
        hPre_img.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hDisj_rays hSub_union hInter
      exact hSub_pos (Set.mem_image_of_mem ρ_rad hy)
    · intro ha_neg y hy
      have hInter : (S_img ∩ U_neg).Nonempty := ⟨ρ_rad a, ha_mem_img, ha_neg⟩
      have hSub_neg : S_img ⊆ U_neg :=
        hPre_img.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hDisj_rays hSub_union hInter
      exact hSub_neg (Set.mem_image_of_mem ρ_rad hy)
  have hConj7 : ∀ y ∈ X_car, ϕ_tan y = t_star →
      ((if side.val = 0 ∨ side.val = 1 then ρ_rad y < -(7 / 1024 : ℝ) else 7 / 1024 < ρ_rad y) →
        max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) < R_m - 7 / 1024) ∧
      ((if side.val = 0 ∨ side.val = 1 then 7 / 1024 < ρ_rad y else ρ_rad y < -(7 / 1024 : ℝ)) →
        R_m + 7 / 1024 < max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|)) := by
    intro y hy hϕ
    obtain ⟨_, hρ_abs_lt, hu_tan⟩ := hCarSliceBounds y hy hϕ
    rcases abs_lt.mp hρ_abs_lt with ⟨hρ_gt_neg9, hρ_lt_pos9⟩
    have hu_rad_eq : h_tilde_inv y i_rad = p_rad + ρ_rad y := by
      dsimp only [ρ_rad]
      ring
    rw [hMax12_decomp (h_tilde_inv y)]
    by_cases hs01 : side.val = 0 ∨ side.val = 1
    · simp only [if_pos hs01]
      have hp_eq : p_rad = R_m := by rwa [if_pos hs01] at hp_rad_val
      rw [hp_eq] at hu_rad_eq
      refine ⟨?_, ?_⟩
      · intro h_in
        have hurad_pos : 0 < h_tilde_inv y i_rad := by linarith
        have hurad_abs : |h_tilde_inv y i_rad| < R_m - 7 / 1024 := by
          rw [abs_of_pos hurad_pos]
          linarith
        exact max_lt hurad_abs hu_tan
      · intro h_out
        have hurad_pos : 0 < h_tilde_inv y i_rad := by linarith
        have hurad_abs : R_m + 7 / 1024 < |h_tilde_inv y i_rad| := by
          rw [abs_of_pos hurad_pos]
          linarith
        exact lt_of_lt_of_le hurad_abs (le_max_left _ _)
    · simp only [if_neg hs01]
      have hp_eq : p_rad = -R_m := by rwa [if_neg hs01] at hp_rad_val
      rw [hp_eq] at hu_rad_eq
      refine ⟨?_, ?_⟩
      · intro h_in
        have hurad_neg : h_tilde_inv y i_rad < 0 := by linarith
        have hurad_abs : |h_tilde_inv y i_rad| < R_m - 7 / 1024 := by
          rw [abs_of_neg hurad_neg]
          linarith
        exact max_lt hurad_abs hu_tan
      · intro h_out
        have hurad_neg : h_tilde_inv y i_rad < 0 := by linarith
        have hurad_abs : R_m + 7 / 1024 < |h_tilde_inv y i_rad| := by
          rw [abs_of_neg hurad_neg]
          linarith
        exact lt_of_lt_of_le hurad_abs (le_max_left _ _)
  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩


theorem clopen_level_slice_two_chordless_arcs (_hCut : CutSurfByPlanesProp)
    (c_cut R_m s_k : ℝ) (side : Fin 4)
    (h_tilde h_tilde_inv : R3 → R3) (ϕ_tan : R3 → ℝ)
    (K_core' : List AnnTri3)
    (hc_pos : 0 < c_cut) (hRm : 4 ≤ R_m) (hsk : |s_k| ≤ R_m - 1 / 16)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hGPA_ϕ : IsGlobalPA ϕ_tan)
    (hKne : K_core' ≠ []) (hOri : IsOrientedTriSurf2 K_core')
    (hSub : annSurfCarrier K_core' ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧
        7 / 1024 < max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) ∧
        max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) < 9 / 1024})
    (hBdry : annBdryCarrier K_core' =
      h_tilde '' {u : R3 | |u 0| = c_cut ∧
        max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) = 1 / 128})
    (hAff_ϕ : ∀ t ∈ K_core', ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn ϕ_tan ℓ (annTriSet t))
    (hBdry_ϕ : ∀ u : R3, |u 0| = c_cut →
      max (|u 1 - (neckCenter R_m side s_k).1|) (|u 2 - (neckCenter R_m side s_k).2|) = 1 / 128 →
      ϕ_tan (h_tilde u) = u (if side.val = 0 ∨ side.val = 2 then 2 else 1))
    (hClose_ϕ : ∀ z ∈ annSurfCarrier K_core',
      |ϕ_tan z - h_tilde_inv z (if side.val = 0 ∨ side.val = 2 then 2 else 1)| < 1 / 4096) :
    let p := neckCenter R_m side s_k
    let B_bot := h_tilde '' {u : R3 | u 0 = -c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128}
    let B_top := h_tilde '' {u : R3 | u 0 = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128}
    ∃ (t_star : ℝ) (K_core : List AnnTri3) (γ₀ γ₁ : List R3),
      t_star ∈ Set.Ioo (s_k - 1 / 4096) (s_k + 1 / 4096) ∧
      K_core ≠ [] ∧
      IsOrientedTriSurf2 K_core ∧
      annSurfCarrier K_core = annSurfCarrier K_core' ∧
      annBdryCarrier K_core = annBdryCarrier K_core' ∧
      annNegTwoChi K_core = annNegTwoChi K_core' ∧
      IsChordlessSpanningArc K_core B_bot B_top γ₀ ∧
      IsChordlessSpanningArc K_core B_bot B_top γ₁ ∧
      Disjoint (polyChain3D γ₀) (polyChain3D γ₁) ∧
      (∀ h0 : 0 < γ₀.length, γ₀[0]'h0 = h_tilde (neckSliceBdryPt p side (-c_cut) 1 t_star)) ∧
      (∀ hL : γ₀.length - 1 < γ₀.length,
        γ₀[γ₀.length - 1]'hL = h_tilde (neckSliceBdryPt p side c_cut 1 t_star)) ∧
      (∀ h0 : 0 < γ₁.length, γ₁[0]'h0 = h_tilde (neckSliceBdryPt p side (-c_cut) (-1) t_star)) ∧
      (∀ hL : γ₁.length - 1 < γ₁.length,
        γ₁[γ₁.length - 1]'hL = h_tilde (neckSliceBdryPt p side c_cut (-1) t_star)) ∧
      (let γ_in := if side.val = 0 ∨ side.val = 1 then γ₁ else γ₀
       let γ_out := if side.val = 0 ∨ side.val = 1 then γ₀ else γ₁
       (∀ y ∈ polyChain3D γ_in, max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) < R_m - 7 / 1024) ∧
       (∀ y ∈ polyChain3D γ_out, R_m + 7 / 1024 < max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|))) :=
by
  classical
  intro p B_bot B_top
  have hS4 := neck_slice_bdry_pts_and_clopen_radial_bounds
    c_cut R_m s_k side h_tilde h_tilde_inv ϕ_tan
    (annSurfCarrier K_core') (annBdryCarrier K_core')
    hc_pos hRm hsk hCont_inv hLeft_ht hSub hBdry hBdry_ϕ hClose_ϕ
  have hBdryFinite : ∀ t_star ∈ Set.Ioo (s_k - 1 / 4096) (s_k + 1 / 4096),
      ∃ b₀ b₁ b₂ b₃ : R3, ∀ z ∈ annBdryCarrier K_core', ϕ_tan z = t_star →
        z = b₀ ∨ z = b₁ ∨ z = b₂ ∨ z = b₃ := by
    intro t_star ht
    refine ⟨h_tilde (neckSliceBdryPt p side (-c_cut) 1 t_star),
      h_tilde (neckSliceBdryPt p side c_cut 1 t_star),
      h_tilde (neckSliceBdryPt p side (-c_cut) (-1) t_star),
      h_tilde (neckSliceBdryPt p side c_cut (-1) t_star), ?_⟩
    intro z hz hϕ
    exact ((hS4 t_star ht).2.2.1 z).mp ⟨hz, hϕ⟩
  obtain ⟨t_star, K_core, hS2⟩ :=
    generic_slice_refinement_and_ray_germ_degrees _hCut
      tri_surf_conformity_and_generic_level_rays
      (s_k - 1 / 4096) (s_k + 1 / 4096) ϕ_tan K_core'
      (by linarith) hKne hOri hAff_ϕ hBdryFinite
  let V_star : Finset R3 := sliceVertFinset K_core ϕ_tan t_star
  rcases hS2 with ⟨ht_star, hKc_ne, hKc_ori, hKc_car, hKc_bdry, hKc_chi,
    hBdryInV, hEdgeSeg, hDegBdry, hDegInt⟩
  let i_rad : Fin 3 := if side.val = 0 ∨ side.val = 2 then 1 else 2
  let p_rad : ℝ := if side.val = 0 ∨ side.val = 2 then p.1 else p.2
  let ρ_rad : R3 → ℝ := fun z => h_tilde_inv z i_rad - p_rad
  let q₀_bot : R3 := h_tilde (neckSliceBdryPt p side (-c_cut) 1 t_star)
  let q₀_top : R3 := h_tilde (neckSliceBdryPt p side c_cut 1 t_star)
  let q₁_bot : R3 := h_tilde (neckSliceBdryPt p side (-c_cut) (-1) t_star)
  let q₁_top : R3 := h_tilde (neckSliceBdryPt p side c_cut (-1) t_star)
  rcases hS4 t_star ht_star with ⟨hq_ne, hq_B, hBdryIff, hq_rho, _hGap, hSegSign, hInOut⟩
  let V_pos : Finset R3 := V_star.filter (fun v => 7 / 1024 < ρ_rad v)
  let V_neg : Finset R3 := V_star.filter (fun v => ρ_rad v < -(7 / 1024 : ℝ))
  have hVstar_unpack : ∀ v ∈ V_star, v ∈ annSurfVerts K_core ∧ ϕ_tan v = t_star := by
    intro v hv
    dsimp only [V_star, sliceVertFinset] at hv
    rw [Finset.mem_filter, List.mem_toFinset] at hv
    exact hv
  have hSeg_sub' : ∀ v ∈ V_star, ∀ w ∈ V_star, sliceAdjOn K_core v w →
      segment ℝ v w ⊆ {z : R3 | z ∈ annSurfCarrier K_core' ∧ ϕ_tan z = t_star} := by
    intro v hv w hw hadj z hz
    have hz' := (hEdgeSeg v hv w hw hadj).2.2 hz
    exact ⟨hKc_car ▸ hz'.1, hz'.2⟩
  have hNbr_pos : ∀ v ∈ V_pos,
      sliceNbrFinset K_core V_pos v = sliceNbrFinset K_core V_star v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_star, hv_rho⟩
    ext w
    simp only [sliceNbrFinset, V_pos, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw_star, _⟩, hadj⟩
      exact ⟨hw_star, hadj⟩
    · rintro ⟨hw_star, hadj⟩
      have hseg := hSeg_sub' v hv_star w hw_star hadj
      exact ⟨⟨hw_star, (hSegSign v w hseg).1 hv_rho w (right_mem_segment ℝ v w)⟩, hadj⟩
  have hNbr_neg : ∀ v ∈ V_neg,
      sliceNbrFinset K_core V_neg v = sliceNbrFinset K_core V_star v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_star, hv_rho⟩
    ext w
    simp only [sliceNbrFinset, V_neg, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw_star, _⟩, hadj⟩
      exact ⟨hw_star, hadj⟩
    · rintro ⟨hw_star, hadj⟩
      have hseg := hSeg_sub' v hv_star w hw_star hadj
      exact ⟨⟨hw_star, (hSegSign v w hseg).2 hv_rho w (right_mem_segment ℝ v w)⟩, hadj⟩
  have hq0_bot_bdry : q₀_bot ∈ annBdryCarrier K_core ∧ ϕ_tan q₀_bot = t_star := by
    rw [hKc_bdry]
    exact (hBdryIff q₀_bot).mpr (Or.inl rfl)
  have hq0_top_bdry : q₀_top ∈ annBdryCarrier K_core ∧ ϕ_tan q₀_top = t_star := by
    rw [hKc_bdry]
    exact (hBdryIff q₀_top).mpr (Or.inr (Or.inl rfl))
  have hq1_bot_bdry : q₁_bot ∈ annBdryCarrier K_core ∧ ϕ_tan q₁_bot = t_star := by
    rw [hKc_bdry]
    exact (hBdryIff q₁_bot).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hq1_top_bdry : q₁_top ∈ annBdryCarrier K_core ∧ ϕ_tan q₁_top = t_star := by
    rw [hKc_bdry]
    exact (hBdryIff q₁_top).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hq0_bot_pos : q₀_bot ∈ V_pos :=
    Finset.mem_filter.mpr ⟨hBdryInV q₀_bot hq0_bot_bdry.1 hq0_bot_bdry.2, hq_rho.1⟩
  have hq0_top_pos : q₀_top ∈ V_pos :=
    Finset.mem_filter.mpr ⟨hBdryInV q₀_top hq0_top_bdry.1 hq0_top_bdry.2, hq_rho.2.1⟩
  have hq1_bot_neg : q₁_bot ∈ V_neg :=
    Finset.mem_filter.mpr ⟨hBdryInV q₁_bot hq1_bot_bdry.1 hq1_bot_bdry.2, hq_rho.2.2.1⟩
  have hq1_top_neg : q₁_top ∈ V_neg :=
    Finset.mem_filter.mpr ⟨hBdryInV q₁_top hq1_top_bdry.1 hq1_top_bdry.2, hq_rho.2.2.2⟩
  have hBdry_pos : ∀ v ∈ V_pos, v ∈ annBdryCarrier K_core → v = q₀_bot ∨ v = q₀_top := by
    intro v hv hvb
    rcases Finset.mem_filter.mp hv with ⟨hv_star, hv_rho⟩
    have hv_ϕ := (hVstar_unpack v hv_star).2
    have hv_4 : v = q₀_bot ∨ v = q₀_top ∨ v = q₁_bot ∨ v = q₁_top :=
      (hBdryIff v).mp ⟨hKc_bdry ▸ hvb, hv_ϕ⟩
    rcases hv_4 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; linarith [hq_rho.2.2.1]
    · exfalso; linarith [hq_rho.2.2.2]
  have hBdry_neg : ∀ v ∈ V_neg, v ∈ annBdryCarrier K_core → v = q₁_bot ∨ v = q₁_top := by
    intro v hv hvb
    rcases Finset.mem_filter.mp hv with ⟨hv_star, hv_rho⟩
    have hv_ϕ := (hVstar_unpack v hv_star).2
    have hv_4 : v = q₀_bot ∨ v = q₀_top ∨ v = q₁_bot ∨ v = q₁_top :=
      (hBdryIff v).mp ⟨hKc_bdry ▸ hvb, hv_ϕ⟩
    rcases hv_4 with rfl | rfl | rfl | rfl
    · exfalso; linarith [hq_rho.1]
    · exfalso; linarith [hq_rho.2.1]
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨γ₀, hArc0, hγ0_sub, hγ0_0, hγ0_L⟩ :=
    deg_one_two_slice_walk_chordless_arc K_core B_bot B_top V_pos q₀_bot q₀_top
      hq_ne.1 hq0_bot_pos hq0_top_pos hq_B.1 hq_B.2.1
      (fun v hv => (hVstar_unpack v (Finset.mem_filter.mp hv).1).1)
      hBdry_pos
      (fun v hv w hw hadj =>
        let h := hEdgeSeg v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hadj
        ⟨h.1, h.2.1⟩)
      (by rw [hNbr_pos q₀_bot hq0_bot_pos]; exact hDegBdry q₀_bot (Finset.mem_filter.mp hq0_bot_pos).1 hq0_bot_bdry.1)
      (by rw [hNbr_pos q₀_top hq0_top_pos]; exact hDegBdry q₀_top (Finset.mem_filter.mp hq0_top_pos).1 hq0_top_bdry.1)
      (by
        intro v hv hne_bot hne_top
        rw [hNbr_pos v hv]
        refine hDegInt v (Finset.mem_filter.mp hv).1 ?_
        intro hvb
        rcases hBdry_pos v hv hvb with rfl | rfl
        · exact hne_bot rfl
        · exact hne_top rfl)
  obtain ⟨γ₁, hArc1, hγ1_sub, hγ1_0, hγ1_L⟩ :=
    deg_one_two_slice_walk_chordless_arc K_core B_bot B_top V_neg q₁_bot q₁_top
      hq_ne.2 hq1_bot_neg hq1_top_neg hq_B.2.2.1 hq_B.2.2.2
      (fun v hv => (hVstar_unpack v (Finset.mem_filter.mp hv).1).1)
      hBdry_neg
      (fun v hv w hw hadj =>
        let h := hEdgeSeg v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hadj
        ⟨h.1, h.2.1⟩)
      (by rw [hNbr_neg q₁_bot hq1_bot_neg]; exact hDegBdry q₁_bot (Finset.mem_filter.mp hq1_bot_neg).1 hq1_bot_bdry.1)
      (by rw [hNbr_neg q₁_top hq1_top_neg]; exact hDegBdry q₁_top (Finset.mem_filter.mp hq1_top_neg).1 hq1_top_bdry.1)
      (by
        intro v hv hne_bot hne_top
        rw [hNbr_neg v hv]
        refine hDegInt v (Finset.mem_filter.mp hv).1 ?_
        intro hvb
        rcases hBdry_neg v hv hvb with rfl | rfl
        · exact hne_bot rfl
        · exact hne_top rfl)
  have hChain0 : ∀ y ∈ polyChain3D γ₀,
      y ∈ annSurfCarrier K_core' ∧ ϕ_tan y = t_star ∧ 7 / 1024 < ρ_rad y := by
    rintro y ⟨i, hy_seg⟩
    have hi0 : i.val < γ₀.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hi1 : i.val + 1 < γ₀.length := Nat.add_lt_of_lt_sub i.isLt
    let a : R3 := γ₀[i.val]'hi0
    let b : R3 := γ₀[i.val + 1]'hi1
    have hab_ne : a ≠ b := by
      intro hEq
      have := (hArc0.2.1.getElem_inj_iff (hi := hi0) (hj := hi1)).mp hEq
      omega
    have hadj : sliceAdjOn K_core a b := ⟨hab_ne, Or.inl (hArc0.2.2.2.1 i).1⟩
    rcases Finset.mem_filter.mp (hγ0_sub a (List.getElem_mem hi0)) with ⟨ha_star, ha_rho⟩
    rcases Finset.mem_filter.mp (hγ0_sub b (List.getElem_mem hi1)) with ⟨hb_star, _⟩
    have hseg := hSeg_sub' a ha_star b hb_star hadj
    exact ⟨(hseg hy_seg).1, (hseg hy_seg).2, (hSegSign a b hseg).1 ha_rho y hy_seg⟩
  have hChain1 : ∀ y ∈ polyChain3D γ₁,
      y ∈ annSurfCarrier K_core' ∧ ϕ_tan y = t_star ∧ ρ_rad y < -(7 / 1024 : ℝ) := by
    rintro y ⟨i, hy_seg⟩
    have hi0 : i.val < γ₁.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
    have hi1 : i.val + 1 < γ₁.length := Nat.add_lt_of_lt_sub i.isLt
    let a : R3 := γ₁[i.val]'hi0
    let b : R3 := γ₁[i.val + 1]'hi1
    have hab_ne : a ≠ b := by
      intro hEq
      have := (hArc1.2.1.getElem_inj_iff (hi := hi0) (hj := hi1)).mp hEq
      omega
    have hadj : sliceAdjOn K_core a b := ⟨hab_ne, Or.inl (hArc1.2.2.2.1 i).1⟩
    rcases Finset.mem_filter.mp (hγ1_sub a (List.getElem_mem hi0)) with ⟨ha_star, ha_rho⟩
    rcases Finset.mem_filter.mp (hγ1_sub b (List.getElem_mem hi1)) with ⟨hb_star, _⟩
    have hseg := hSeg_sub' a ha_star b hb_star hadj
    exact ⟨(hseg hy_seg).1, (hseg hy_seg).2, (hSegSign a b hseg).2 ha_rho y hy_seg⟩
  have hDisj01 : Disjoint (polyChain3D γ₀) (polyChain3D γ₁) := by
    rw [Set.disjoint_left]
    intro y hy0 hy1
    linarith [(hChain0 y hy0).2.2, (hChain1 y hy1).2.2]
  refine ⟨t_star, K_core, γ₀, γ₁,
    ht_star, hKc_ne, hKc_ori, hKc_car, hKc_bdry, hKc_chi,
    hArc0, hArc1, hDisj01,
    hγ0_0, hγ0_L, hγ1_0, hγ1_L, ?_⟩
  by_cases h01 : side.val = 0 ∨ side.val = 1
  · simp only [if_pos h01]
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨hy_car, hy_ϕ, hy_rho⟩ := hChain1 y hy
      have hcond : (if side.val = 0 ∨ side.val = 1 then ρ_rad y < -(7 / 1024 : ℝ) else 7 / 1024 < ρ_rad y) := by
        rwa [if_pos h01]
      exact (hInOut y hy_car hy_ϕ).1 hcond
    · intro y hy
      obtain ⟨hy_car, hy_ϕ, hy_rho⟩ := hChain0 y hy
      have hcond : (if side.val = 0 ∨ side.val = 1 then 7 / 1024 < ρ_rad y else ρ_rad y < -(7 / 1024 : ℝ)) := by
        rwa [if_pos h01]
      exact (hInOut y hy_car hy_ϕ).2 hcond
  · simp only [if_neg h01]
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨hy_car, hy_ϕ, hy_rho⟩ := hChain0 y hy
      have hcond : (if side.val = 0 ∨ side.val = 1 then ρ_rad y < -(7 / 1024 : ℝ) else 7 / 1024 < ρ_rad y) := by
        rwa [if_neg h01]
      exact (hInOut y hy_car hy_ϕ).1 hcond
    · intro y hy
      obtain ⟨hy_car, hy_ϕ, hy_rho⟩ := hChain1 y hy
      have hcond : (if side.val = 0 ∨ side.val = 1 then 7 / 1024 < ρ_rad y else ρ_rad y < -(7 / 1024 : ℝ)) := by
        rwa [if_neg h01]
      exact (hInOut y hy_car hy_ϕ).2 hcond


theorem collar_bilinear_free_shear_pa_tri_surf (_hCut : CutSurfByPlanesProp)
    (_hLat : GlobalPALatticeProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m)
    (c_cut c_b c₁ s_k t_star : ℝ) (side : Fin 4)
    (h_tilde h_tilde_inv : R3 → R3) (T_col₀ : List AnnTri3)
    (hc_lo : 1 - η < c_cut) (hccb : c_cut < c_b) (hcb1 : c_b < c₁) (hc1_hi : c₁ < 1)
    (hsk : |s_k| ≤ (4 * m : ℝ) - 1 / 16)
    (ht_star : t_star ∈ Set.Ioo (s_k - 1 / 4096) (s_k + 1 / 4096))
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hOri_T0 : IsOrientedTriSurf2 T_col₀)
    (hCar_T0 : annSurfCarrier T_col₀ =
      {x : R3 | x ∈ sqTubeDom c₁ (neckCenter (4 * m : ℝ) side s_k) (1 / 128) ∧ c_cut ≤ |x 0|}) :
    let R_m : ℝ := (4 * m : ℝ)
    let p := neckCenter R_m side s_k
    let s_0 : ℝ := if side.val = 0 ∨ side.val = 2 then 1 / 128 else 3 / 128
    let s_1 : ℝ := if side.val = 0 ∨ side.val = 2 then 5 / 128 else 7 / 128
    let D_col := {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ c_cut ≤ |x 0|}
    ∃ (domTris_col : List AnnTri3) (g_col : R3 → R3),
      IsPAOnTriSurf domTris_col D_col g_col ∧
      Set.InjOn g_col D_col ∧
      g_col '' D_col = h_tilde '' D_col ∧
      g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ |x 0| = c_cut} =
        h_tilde '' {u : R3 | |u 0| = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128} ∧
      g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = -c_cut} =
        h_tilde '' {u : R3 | u 0 = -c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128} ∧
      g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = c_cut} =
        h_tilde '' {u : R3 | u 0 = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128} ∧
      (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_b ≤ |x 0| → g_col x = h_tilde x) ∧
      (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
        g_col x ∈ h_tilde '' {u : R3 | u 0 = x 0 ∧
          |u 1 - x 1| < (1 / 128 : ℝ) / 2 ∧ |u 2 - x 2| < (1 / 128 : ℝ) / 2}) ∧
      g_col (sqTubePerimPt (-c_cut) p (1 / 128) s_0) =
        h_tilde (neckSliceBdryPt p side (-c_cut) 1 t_star) ∧
      g_col (sqTubePerimPt c_cut p (1 / 128) s_0) =
        h_tilde (neckSliceBdryPt p side c_cut 1 t_star) ∧
      g_col (sqTubePerimPt (-c_cut) p (1 / 128) s_1) =
        h_tilde (neckSliceBdryPt p side (-c_cut) (-1) t_star) ∧
      g_col (sqTubePerimPt c_cut p (1 / 128) s_1) =
        h_tilde (neckSliceBdryPt p side c_cut (-1) t_star) ∧
      (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
        (match side.val with
         | 0 => x 2 = s_k ∧ x 1 = R_m - 1 / 128
         | 1 => x 1 = s_k ∧ x 2 = R_m - 1 / 128
         | 2 => x 2 = s_k ∧ x 1 = -R_m + 1 / 128
         | _ => x 1 = s_k ∧ x 2 = -R_m + 1 / 128) →
        max (|h_tilde_inv (g_col x) 1|) (|h_tilde_inv (g_col x) 2|) < R_m - 7 / 1024) ∧
      (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
        (match side.val with
         | 0 => x 2 = s_k ∧ x 1 = R_m + 1 / 128
         | 1 => x 1 = s_k ∧ x 2 = R_m + 1 / 128
         | 2 => x 2 = s_k ∧ x 1 = -R_m - 1 / 128
         | _ => x 1 = s_k ∧ x 2 = -R_m - 1 / 128) →
        R_m + 7 / 1024 < max (|h_tilde_inv (g_col x) 1|) (|h_tilde_inv (g_col x) 2|)) :=
by
  intro R_m p s_0 s_1 D_col
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hc_pos : 0 < c_cut := by linarith
  have hcb_sub_pos : 0 < c_b - c_cut := by linarith
  have hcb_sub_ne : c_b - c_cut ≠ 0 := ne_of_gt hcb_sub_pos
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hRm_in_pos_abs : |R_m - 1 / 128| < R_m - 7 / 1024 := by
    dsimp only [R_m]
    rw [abs_of_pos (by linarith [hm_real])]
    linarith [hm_real]
  have hRm_in_neg_abs : |-R_m + 1 / 128| < R_m - 7 / 1024 := by
    dsimp only [R_m]
    rw [abs_of_neg (by linarith [hm_real])]
    linarith [hm_real]
  have hRm_out_pos_abs : R_m + 7 / 1024 < |R_m + 1 / 128| := by
    dsimp only [R_m]
    rw [abs_of_pos (by linarith [hm_real])]
    linarith [hm_real]
  have hRm_out_neg_abs : R_m + 7 / 1024 < |-R_m - 1 / 128| := by
    dsimp only [R_m]
    rw [abs_of_neg (by linarith [hm_real])]
    linarith [hm_real]
  have hSideCases : side.val = 0 ∨ side.val = 1 ∨ side.val = 2 ∨ side.val = 3 := by
    have := side.isLt; omega
  have hsk_Rm : |s_k| ≤ R_m - 1 / 16 := hsk
  have hp_abs : |p.1| ≤ R_m ∧ |p.2| ≤ R_m := by
    rcases abs_le.mp hsk_Rm with ⟨hsk_lo, hsk_hi⟩
    rcases hSideCases with hs | hs | hs | hs <;> simp only [p, neckCenter, hs] <;>
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hp_tan02 : side.val = 0 ∨ side.val = 2 → p.2 = s_k := by
    rintro (hs | hs) <;> simp [p, neckCenter, hs]
  have hp_tan13 : ¬ (side.val = 0 ∨ side.val = 2) → p.1 = s_k := by
    intro hns
    rcases hSideCases with hs | hs | hs | hs
    · exact False.elim (hns (Or.inl hs))
    · simp [p, neckCenter, hs]
    · exact False.elim (hns (Or.inr hs))
    · simp [p, neckCenter, hs]
  have hδ_lt : |t_star - s_k| < 1 / 4096 :=
    abs_lt.mpr ⟨by linarith [ht_star.1], by linarith [ht_star.2]⟩
  have hδ_half : |t_star - s_k| ≤ (1 / 128 : ℝ) / 2 := by
    linarith

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkSelf : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  have hInnerEq : ∀ w y : R3, inner ℝ w y = w 0 * y 0 + w 1 * y 1 + w 2 * y 2 := by
    intro w y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hInnerMk : ∀ (a b c : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
    intro a b c y
    rw [hInnerEq, hMk0, hMk1, hMk2]
  have hHalfConv : ∀ (w : R3) (b : ℝ), Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
    intro w b x hx y hy a c ha hc hac
    change inner ℝ w (a • x + c • y) ≤ b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ w x ≤ b := hx
    have hy' : inner ℝ w y ≤ b := hy
    calc a * inner ℝ w x + c * inner ℝ w y
        ≤ a * b + c * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hc)
      _ = (a + c) * b := by ring
      _ = b := by rw [hac, one_mul]
  have hTriLe : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      inner ℝ w t.1 ≤ b → inner ℝ w t.2.1 ≤ b → inner ℝ w t.2.2 ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    intro t w b h1 h2 h3 y hy
    refine convexHull_min ?_ (hHalfConv w b) hy
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hCentroidMem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    have hv1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hmid : (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 ∈ annTriSet t :=
      hconv hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
    have hcent := hconv hmid hv3 (a := (2 / 3 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hEq : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1) + (1 / 3 : ℝ) • t.2.2 =
        triCentroid t := by
      unfold triCentroid
      ext i
      simp
      ring
    rwa [hEq] at hcent
  have hSignAtCentroid : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      inner ℝ w (triCentroid t) ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    intro t w b hOr hc
    rcases hOr with hLe | hGe
    · exact hLe
    · have hg1 : b ≤ inner ℝ w t.1 := hGe t.1 (subset_convexHull ℝ _ (by simp))
      have hg2 : b ≤ inner ℝ w t.2.1 := hGe t.2.1 (subset_convexHull ℝ _ (by simp))
      have hg3 : b ≤ inner ℝ w t.2.2 := hGe t.2.2 (subset_convexHull ℝ _ (by simp))
      have hc_eq : inner ℝ w (triCentroid t) =
          (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
        unfold triCentroid
        rw [inner_smul_right, inner_add_right, inner_add_right]
      rw [hc_eq] at hc
      exact hTriLe t w b (by linarith) (by linarith) (by linarith)

  let L_sh : ℝ → ℝ := fun v => max (2 * v - 1 / 128) ((v - 1 / 128) / 2)
  let U_sh : ℝ → ℝ := fun v => min (2 * v + 1 / 128) ((v + 1 / 128) / 2)
  let S_sh : ℝ → ℝ → ℝ := fun d v => max (L_sh v) (min (U_sh v) (v + d))
  have hLU_chain : ∀ v : ℝ, |v| ≤ 1 / 128 →
      -(1 / 128 : ℝ) ≤ L_sh v ∧ L_sh v ≤ v ∧ v ≤ U_sh v ∧ U_sh v ≤ 1 / 128 := by
    intro v hv
    rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_trans (by linarith : -(1 / 128 : ℝ) ≤ (v - 1 / 128) / 2) (le_max_right _ _)
    · exact max_le (by linarith) (by linarith)
    · exact le_min (by linarith) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  have hS_lu : ∀ d v : ℝ, |v| ≤ 1 / 128 → L_sh v ≤ S_sh d v ∧ S_sh d v ≤ U_sh v := by
    intro d v hv
    have hc := hLU_chain v hv
    exact ⟨le_max_left _ _, max_le (le_trans hc.2.1 hc.2.2.1) (min_le_left _ _)⟩
  have hS_abs : ∀ d v : ℝ, |v| ≤ 1 / 128 → |S_sh d v| ≤ 1 / 128 := by
    intro d v hv
    have hc := hLU_chain v hv
    have hlu := hS_lu d v hv
    exact abs_le.mpr ⟨le_trans hc.1 hlu.1, le_trans hlu.2 hc.2.2.2⟩
  have hS_end_neg : ∀ d : ℝ, S_sh d (-(1 / 128)) = -(1 / 128) := by
    intro d
    have hv : |-(1 / 128 : ℝ)| ≤ 1 / 128 := by norm_num
    have hlu := hS_lu d (-(1 / 128)) hv
    have hL : L_sh (-(1 / 128)) = -(1 / 128) := by
      dsimp only [L_sh]; rw [max_eq_right (by norm_num)]; norm_num
    have hU : U_sh (-(1 / 128)) = -(1 / 128) := by
      dsimp only [U_sh]; rw [min_eq_left (by norm_num)]; norm_num
    linarith
  have hS_end_pos : ∀ d : ℝ, S_sh d (1 / 128) = 1 / 128 := by
    intro d
    have hv : |(1 / 128 : ℝ)| ≤ 1 / 128 := by norm_num
    have hlu := hS_lu d (1 / 128) hv
    have hL : L_sh (1 / 128) = 1 / 128 := by
      dsimp only [L_sh]; rw [max_eq_left (by norm_num)]; norm_num
    have hU : U_sh (1 / 128) = 1 / 128 := by
      dsimp only [U_sh]; rw [min_eq_right (by norm_num)]; norm_num
    linarith
  have hS_zero_d : ∀ v : ℝ, |v| ≤ 1 / 128 → S_sh 0 v = v := by
    intro v hv
    have hc := hLU_chain v hv
    dsimp only [S_sh]
    rw [add_zero, min_eq_right hc.2.2.1, max_eq_right hc.2.1]
  have hS_zero_v : ∀ d : ℝ, |d| ≤ (1 / 128 : ℝ) / 2 → S_sh d 0 = d := by
    intro d hd
    rcases abs_le.mp hd with ⟨hd_lo, hd_hi⟩
    have hL0 : L_sh 0 = -((1 / 128 : ℝ) / 2) := by
      dsimp only [L_sh]; rw [max_eq_right (by norm_num)]; norm_num
    have hU0 : U_sh 0 = (1 / 128 : ℝ) / 2 := by
      dsimp only [U_sh]; rw [min_eq_right (by norm_num)]; norm_num
    dsimp only [S_sh]
    rw [hL0, hU0, zero_add, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hS_drift : ∀ d v : ℝ, |v| ≤ 1 / 128 → |S_sh d v - v| ≤ |d| := by
    intro d v hv
    have hc := hLU_chain v hv
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hmin : v - |d| ≤ min (U_sh v) (v + d) :=
        le_min (by linarith [abs_nonneg d]) (by linarith [neg_abs_le d])
      have hmax : v - |d| ≤ S_sh d v := le_trans hmin (le_max_right _ _)
      linarith
    · have hmin : min (U_sh v) (v + d) ≤ v + |d| :=
        le_trans (min_le_right _ _) (by linarith [le_abs_self d])
      have hmax : S_sh d v ≤ v + |d| :=
        max_le (by linarith [abs_nonneg d]) hmin
      linarith
  have hL_mono : ∀ {a b : ℝ}, a ≤ b → L_sh a ≤ L_sh b := by
    intro a b hab
    exact max_le
      (le_trans (by linarith : 2 * a - 1 / 128 ≤ 2 * b - 1 / 128) (le_max_left _ _))
      (le_trans (by linarith : (a - 1 / 128) / 2 ≤ (b - 1 / 128) / 2) (le_max_right _ _))
  have hLU_inv : ∀ v : ℝ, L_sh (U_sh v) = v := by
    intro v
    rcases le_total (2 * v + 1 / 128) ((v + 1 / 128) / 2) with hle | hge
    · have hU : U_sh v = 2 * v + 1 / 128 := min_eq_left hle
      rw [hU]
      dsimp only [L_sh]
      rw [max_eq_right (by linarith)]
      ring
    · have hU : U_sh v = (v + 1 / 128) / 2 := min_eq_right hge
      rw [hU]
      dsimp only [L_sh]
      rw [max_eq_left (by linarith)]
      ring
  have hL_neg : ∀ v : ℝ, L_sh (-v) = -U_sh v := by
    intro v
    dsimp only [L_sh, U_sh]
    rw [show 2 * (-v) - 1 / 128 = -(2 * v + 1 / 128) by ring,
        show (-v - 1 / 128) / 2 = -((v + 1 / 128) / 2) by ring,
        max_neg_neg]
  have hU_neg : ∀ v : ℝ, U_sh (-v) = -L_sh v := by
    intro v
    dsimp only [L_sh, U_sh]
    rw [show 2 * (-v) + 1 / 128 = -(2 * v - 1 / 128) by ring,
        show (-v + 1 / 128) / 2 = -((v - 1 / 128) / 2) by ring,
        min_neg_neg]
  have hS_odd : ∀ d v : ℝ, |v| ≤ 1 / 128 → S_sh d v = -S_sh (-d) (-v) := by
    intro d v hv
    have hc := hLU_chain v hv
    have hLU : L_sh v ≤ U_sh v := le_trans hc.2.1 hc.2.2.1
    dsimp only [S_sh]
    rw [hL_neg, hU_neg, show -v + -d = -(v + d) by ring,
        min_neg_neg, max_neg_neg, neg_neg,
        max_min_distrib_left, max_eq_right hLU]
  have hS_inv_nonneg : ∀ d v : ℝ, 0 ≤ d → |v| ≤ 1 / 128 → S_sh (-d) (S_sh d v) = v := by
    intro d v hd hv
    have hc := hLU_chain v hv
    set w := S_sh d v
    have hw_abs : |w| ≤ 1 / 128 := hS_abs d v hv
    have hcw := hLU_chain w hw_abs
    have hw_eq : w = min (U_sh v) (v + d) :=
      max_eq_right (le_min (le_trans hc.2.1 hc.2.2.1) (by linarith))
    have hSw_eq : S_sh (-d) w = max (L_sh w) (w - d) := by
      dsimp only [S_sh]
      rw [show w + -d = w - d by ring, min_eq_right (by linarith [hcw.2.2.1])]
    rw [hSw_eq]
    rcases le_total (U_sh v) (v + d) with h1 | h2
    · have hw1 : w = U_sh v := hw_eq.trans (min_eq_left h1)
      rw [hw1, hLU_inv v, max_eq_left (by linarith)]
    · have hw2 : w = v + d := hw_eq.trans (min_eq_right h2)
      have hLw : L_sh (v + d) ≤ v := (hL_mono h2).trans_eq (hLU_inv v)
      rw [hw2, show v + d - d = v by ring, max_eq_right hLw]
  have hS_inv : ∀ d v : ℝ, |v| ≤ 1 / 128 → S_sh (-d) (S_sh d v) = v := by
    intro d v hv
    rcases le_total 0 d with hd_pos | hd_neg
    · exact hS_inv_nonneg d v hd_pos hv
    · have hnd : 0 ≤ -d := by linarith
      have hnv : |-v| ≤ 1 / 128 := by rwa [abs_neg]
      have hu_abs : |S_sh (-d) (-v)| ≤ 1 / 128 := hS_abs (-d) (-v) hnv
      have hnu_abs : |-S_sh (-d) (-v)| ≤ 1 / 128 := by rwa [abs_neg]
      calc S_sh (-d) (S_sh d v)
          = S_sh (-d) (-S_sh (-d) (-v)) := by rw [hS_odd d v hv]
        _ = -S_sh (-(-d)) (-(-S_sh (-d) (-v))) := hS_odd (-d) (-S_sh (-d) (-v)) hnu_abs
        _ = -S_sh (-(-d)) (S_sh (-d) (-v)) := by rw [neg_neg (S_sh (-d) (-v))]
        _ = -(-v) := by rw [hS_inv_nonneg (-d) (-v) hnd hnv]
        _ = v := neg_neg v

  let α_col : R3 → ℝ := fun x =>
    max 0 (min 1 ((c_b - max (x 0) (-(x 0))) * (c_b - c_cut)⁻¹))
  let d_fn : ℝ → R3 → ℝ := fun ε x => (ε * (t_star - s_k)) * α_col x
  let j_tan : Fin 3 := if side.val = 0 ∨ side.val = 2 then 2 else 1
  let ψ_fn : ℝ → R3 → ℝ := fun ε x => s_k + S_sh (d_fn ε x) (x j_tan - s_k)
  let Ψ_fn : ℝ → R3 → R3 := fun ε x =>
    if side.val = 0 ∨ side.val = 2 then
      BraidClosure.mkR3 (x 0) (x 1) (ψ_fn ε x)
    else
      BraidClosure.mkR3 (x 0) (ψ_fn ε x) (x 2)
  let Ψ_pos : R3 → R3 := Ψ_fn 1
  let Ψ_neg : R3 → R3 := Ψ_fn (-1)
  let g_col : R3 → R3 := fun x => h_tilde (Ψ_pos x)

  have hΨ_if_pos : ∀ (ε : ℝ) (x : R3), side.val = 0 ∨ side.val = 2 →
      Ψ_fn ε x = BraidClosure.mkR3 (x 0) (x 1) (ψ_fn ε x) :=
    fun _ _ hs => if_pos hs
  have hΨ_if_neg : ∀ (ε : ℝ) (x : R3), ¬ (side.val = 0 ∨ side.val = 2) →
      Ψ_fn ε x = BraidClosure.mkR3 (x 0) (ψ_fn ε x) (x 2) :=
    fun _ _ hs => if_neg hs
  have hΨ_pos_1 : ∀ (ε : ℝ) (x : R3), side.val = 0 ∨ side.val = 2 → (Ψ_fn ε x) 1 = x 1 := by
    intro ε x hs; rw [hΨ_if_pos ε x hs, hMk1]
  have hΨ_pos_2 : ∀ (ε : ℝ) (x : R3), side.val = 0 ∨ side.val = 2 → (Ψ_fn ε x) 2 = ψ_fn ε x := by
    intro ε x hs; rw [hΨ_if_pos ε x hs, hMk2]
  have hΨ_neg_1 : ∀ (ε : ℝ) (x : R3), ¬ (side.val = 0 ∨ side.val = 2) → (Ψ_fn ε x) 1 = ψ_fn ε x := by
    intro ε x hs; rw [hΨ_if_neg ε x hs, hMk1]
  have hΨ_neg_2 : ∀ (ε : ℝ) (x : R3), ¬ (side.val = 0 ∨ side.val = 2) → (Ψ_fn ε x) 2 = x 2 := by
    intro ε x hs; rw [hΨ_if_neg ε x hs, hMk2]

  obtain ⟨hGPA_aff, hGPA_smul, hGPA_lat⟩ := _hLat
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · simpa [hInnerMk] using hGPA_aff (BraidClosure.mkR3 1 0 0) 0
    · simpa [hInnerMk] using hGPA_aff (BraidClosure.mkR3 0 1 0) 0
    · simpa [hInnerMk] using hGPA_aff (BraidClosure.mkR3 0 0 1) 0
  have hGPA_α : IsGlobalPA α_col := by
    have hneg0 : IsGlobalPA (fun x : R3 => -(x 0)) := by
      simpa only [neg_one_mul] using hGPA_smul (-1) (fun x => x 0) (hGPA_coord 0)
    have hmax0 : IsGlobalPA (fun x : R3 => max (x 0) (-(x 0))) :=
      (hGPA_lat _ _ (hGPA_coord 0) hneg0).2.2.1
    have hsub : IsGlobalPA (fun x : R3 => c_b - max (x 0) (-(x 0))) :=
      (hGPA_lat _ _ (hGPA_const c_b) hmax0).2.1
    have hsc : IsGlobalPA (fun x : R3 => (c_b - max (x 0) (-(x 0))) * (c_b - c_cut)⁻¹) := by
      have h1 := hGPA_smul (c_b - c_cut)⁻¹ _ hsub
      simpa only [mul_comm] using h1
    have hmin1 : IsGlobalPA (fun x : R3 => min 1 ((c_b - max (x 0) (-(x 0))) * (c_b - c_cut)⁻¹)) :=
      (hGPA_lat _ _ (hGPA_const 1) hsc).2.2.2
    exact (hGPA_lat _ _ (hGPA_const 0) hmin1).2.2.1
  have hGPA_d1 : IsGlobalPA (d_fn 1) :=
    hGPA_smul (1 * (t_star - s_k)) α_col hGPA_α
  have hGPA_ψ : IsGlobalPA (ψ_fn 1) := by
    have hv : IsGlobalPA (fun x : R3 => x j_tan - s_k) :=
      (hGPA_lat _ _ (hGPA_coord j_tan) (hGPA_const s_k)).2.1
    have h2v : IsGlobalPA (fun x : R3 => 2 * (x j_tan - s_k)) :=
      hGPA_smul 2 _ hv
    have hL1 : IsGlobalPA (fun x : R3 => 2 * (x j_tan - s_k) - 1 / 128) :=
      (hGPA_lat _ _ h2v (hGPA_const (1 / 128))).2.1
    have hL2 : IsGlobalPA (fun x : R3 => (x j_tan - s_k - 1 / 128) / 2) := by
      have hsub := (hGPA_lat _ _ hv (hGPA_const (1 / 128))).2.1
      have hsc := hGPA_smul (1 / 2 : ℝ) _ hsub
      have hEq : (fun x : R3 => (1 / 2 : ℝ) * (x j_tan - s_k - 1 / 128)) =
          (fun x : R3 => (x j_tan - s_k - 1 / 128) / 2) := by ext x; ring
      rwa [hEq] at hsc
    have hL : IsGlobalPA (fun x : R3 => L_sh (x j_tan - s_k)) :=
      (hGPA_lat _ _ hL1 hL2).2.2.1
    have hU1 : IsGlobalPA (fun x : R3 => 2 * (x j_tan - s_k) + 1 / 128) :=
      (hGPA_lat _ _ h2v (hGPA_const (1 / 128))).1
    have hU2 : IsGlobalPA (fun x : R3 => (x j_tan - s_k + 1 / 128) / 2) := by
      have hadd := (hGPA_lat _ _ hv (hGPA_const (1 / 128))).1
      have hsc := hGPA_smul (1 / 2 : ℝ) _ hadd
      have hEq : (fun x : R3 => (1 / 2 : ℝ) * (x j_tan - s_k + 1 / 128)) =
          (fun x : R3 => (x j_tan - s_k + 1 / 128) / 2) := by ext x; ring
      rwa [hEq] at hsc
    have hU : IsGlobalPA (fun x : R3 => U_sh (x j_tan - s_k)) :=
      (hGPA_lat _ _ hU1 hU2).2.2.2
    have hvd : IsGlobalPA (fun x : R3 => (x j_tan - s_k) + d_fn 1 x) :=
      (hGPA_lat _ _ hv hGPA_d1).1
    have hminU : IsGlobalPA (fun x : R3 => min (U_sh (x j_tan - s_k)) ((x j_tan - s_k) + d_fn 1 x)) :=
      (hGPA_lat _ _ hU hvd).2.2.2
    have hS : IsGlobalPA (fun x : R3 => S_sh (d_fn 1 x) (x j_tan - s_k)) :=
      (hGPA_lat _ _ hL hminU).2.2.1
    exact (hGPA_lat _ _ (hGPA_const s_k) hS).1
  have hCont_Ψ : Continuous Ψ_pos := by
    by_cases hs : side.val = 0 ∨ side.val = 2
    · have hEq : Ψ_pos = fun x : R3 =>
          WithLp.toLp 2 (fun i : Fin 3 =>
            if i.val = 0 then x 0 else if i.val = 1 then x 1 else ψ_fn 1 x) := by
        ext x i
        dsimp only [Ψ_pos, Ψ_fn]
        rw [if_pos hs]
        rfl
      rw [hEq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · simpa using PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)
      · simpa using PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)
      · simpa using hGPA_ψ.1
    · have hEq : Ψ_pos = fun x : R3 =>
          WithLp.toLp 2 (fun i : Fin 3 =>
            if i.val = 0 then x 0 else if i.val = 1 then ψ_fn 1 x else x 2) := by
        ext x i
        dsimp only [Ψ_pos, Ψ_fn]
        rw [if_neg hs]
        rfl
      rw [hEq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · simpa using PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)
      · simpa using hGPA_ψ.1
      · simpa using PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hContOn_g : ContinuousOn g_col D_col := (hCont_ht.comp hCont_Ψ).continuousOn

  have hα_eq : ∀ x : R3, α_col x = max 0 (min 1 ((c_b - |x 0|) * (c_b - c_cut)⁻¹)) := by
    intro x
    dsimp only [α_col]
    rw [← abs_eq_max_neg]
  have hα_bounds : ∀ x : R3, 0 ≤ α_col x ∧ α_col x ≤ 1 := by
    intro x
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hα_cut : ∀ x : R3, |x 0| = c_cut → α_col x = 1 := by
    intro x hx0
    rw [hα_eq x, hx0, mul_inv_cancel₀ hcb_sub_ne, min_self, max_eq_right (by norm_num)]
  have hα_cb : ∀ x : R3, c_b ≤ |x 0| → α_col x = 0 := by
    intro x hx0
    have hnp : (c_b - |x 0|) * (c_b - c_cut)⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr (le_of_lt hcb_sub_pos))
    rw [hα_eq x, min_eq_right (by linarith), max_eq_left hnp]
  have hd_abs_le : ∀ x : R3, |d_fn 1 x| ≤ |t_star - s_k| := by
    intro x
    dsimp only [d_fn]
    rw [one_mul, abs_mul, abs_of_nonneg (hα_bounds x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hα_bounds x).2
  have hd_lt : ∀ x : R3, |d_fn 1 x| < 1 / 4096 :=
    fun x => lt_of_le_of_lt (hd_abs_le x) hδ_lt
  have hd_half : ∀ x : R3, |d_fn 1 x| ≤ (1 / 128 : ℝ) / 2 :=
    fun x => le_trans (hd_abs_le x) hδ_half

  have hΨ_coord0 : ∀ (ε : ℝ) (x : R3), (Ψ_fn ε x) 0 = x 0 := by
    intro ε x
    by_cases hs : side.val = 0 ∨ side.val = 2
    · rw [hΨ_if_pos ε x hs, hMk0]
    · rw [hΨ_if_neg ε x hs, hMk0]
  have hTan_abs : ∀ x : R3, max (|x 1 - p.1|) (|x 2 - p.2|) = 1 / 128 → |x j_tan - s_k| ≤ 1 / 128 := by
    intro x hmax
    by_cases hs : side.val = 0 ∨ side.val = 2
    · have hj : j_tan = 2 := if_pos hs
      rw [hj, ← hp_tan02 hs, ← hmax]
      exact le_max_right _ _
    · have hj : j_tan = 1 := if_neg hs
      rw [hj, ← hp_tan13 hs, ← hmax]
      exact le_max_left _ _
  have hΨ_inv_slice : ∀ (ε : ℝ) (x : R3),
      max (|x 1 - p.1|) (|x 2 - p.2|) = 1 / 128 → Ψ_fn (-ε) (Ψ_fn ε x) = x := by
    intro ε x hmax
    have hv : |x j_tan - s_k| ≤ 1 / 128 := hTan_abs x hmax
    have hα_pres : α_col (Ψ_fn ε x) = α_col x := by
      rw [hα_eq, hα_eq, hΨ_coord0]
    have hd_neg : d_fn (-ε) (Ψ_fn ε x) = -d_fn ε x := by
      dsimp only [d_fn]
      rw [hα_pres]
      ring
    have htan_eval : (Ψ_fn ε x) j_tan = ψ_fn ε x := by
      by_cases hs : side.val = 0 ∨ side.val = 2
      · have hj : j_tan = 2 := if_pos hs
        rw [hj, hΨ_pos_2 ε x hs]
      · have hj : j_tan = 1 := if_neg hs
        rw [hj, hΨ_neg_1 ε x hs]
    have hψ_back : ψ_fn (-ε) (Ψ_fn ε x) = x j_tan := by
      dsimp only [ψ_fn]
      rw [hd_neg, htan_eval]
      dsimp only [ψ_fn]
      rw [add_sub_cancel_left, hS_inv (d_fn ε x) (x j_tan - s_k) hv]
      ring
    by_cases hs : side.val = 0 ∨ side.val = 2
    · have hj : j_tan = 2 := if_pos hs
      rw [hj] at hψ_back
      rw [hΨ_if_pos (-ε) _ hs, hΨ_coord0, hΨ_pos_1 ε x hs, hψ_back, hMkSelf]
    · have hj : j_tan = 1 := if_neg hs
      rw [hj] at hψ_back
      rw [hΨ_if_neg (-ε) _ hs, hΨ_coord0, hψ_back, hΨ_neg_2 ε x hs, hMkSelf]
  have hΨ_max_slice : ∀ (ε : ℝ) (x : R3),
      max (|x 1 - p.1|) (|x 2 - p.2|) = 1 / 128 →
      max (|(Ψ_fn ε x) 1 - p.1|) (|(Ψ_fn ε x) 2 - p.2|) = 1 / 128 := by
    intro ε x hmax
    have hv : |x j_tan - s_k| ≤ 1 / 128 := hTan_abs x hmax
    have hmax_ge : (1 / 128 : ℝ) ≤ max (|x 1 - p.1|) (|x 2 - p.2|) := le_of_eq hmax.symm
    by_cases hs : side.val = 0 ∨ side.val = 2
    · have hp2 : p.2 = s_k := hp_tan02 hs
      have hj : j_tan = 2 := if_pos hs
      rw [hj] at hv
      have hu1 : (Ψ_fn ε x) 1 = x 1 := hΨ_pos_1 ε x hs
      have hu2 : (Ψ_fn ε x) 2 - p.2 = S_sh (d_fn ε x) (x 2 - s_k) := by
        rw [hΨ_pos_2 ε x hs, hp2]
        dsimp only [ψ_fn]
        rw [hj]
        ring
      rw [hu1, hu2]
      have h1_le : |x 1 - p.1| ≤ 1 / 128 := by rw [← hmax]; exact le_max_left _ _
      have h2_le : |S_sh (d_fn ε x) (x 2 - s_k)| ≤ 1 / 128 := hS_abs _ _ hv
      refine le_antisymm (max_le h1_le h2_le) ?_
      rcases lt_or_eq_of_le h1_le with h1_lt | h1_eq
      · have h2_ge : (1 / 128 : ℝ) ≤ |x 2 - s_k| := by
          rw [← hp2]
          rcases le_max_iff.mp hmax_ge with hm1 | hm2
          · linarith
          · exact hm2
        rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
        have hS_eq : |S_sh (d_fn ε x) (x 2 - s_k)| = 1 / 128 := by
          rcases le_abs.mp h2_ge with hpos | hneg
          · rw [show x 2 - s_k = 1 / 128 by linarith, hS_end_pos, abs_of_pos (by norm_num)]
          · rw [show x 2 - s_k = -(1 / 128) by linarith, hS_end_neg, abs_neg, abs_of_pos (by norm_num)]
        rw [hS_eq]
        exact le_max_right _ _
      · rw [h1_eq]
        exact le_max_left _ _
    · have hp1 : p.1 = s_k := hp_tan13 hs
      have hj : j_tan = 1 := if_neg hs
      rw [hj] at hv
      have hu2 : (Ψ_fn ε x) 2 = x 2 := hΨ_neg_2 ε x hs
      have hu1 : (Ψ_fn ε x) 1 - p.1 = S_sh (d_fn ε x) (x 1 - s_k) := by
        rw [hΨ_neg_1 ε x hs, hp1]
        dsimp only [ψ_fn]
        rw [hj]
        ring
      rw [hu1, hu2]
      have h2_le : |x 2 - p.2| ≤ 1 / 128 := by rw [← hmax]; exact le_max_right _ _
      have h1_le : |S_sh (d_fn ε x) (x 1 - s_k)| ≤ 1 / 128 := hS_abs _ _ hv
      refine le_antisymm (max_le h1_le h2_le) ?_
      rcases lt_or_eq_of_le h2_le with h2_lt | h2_eq
      · have h1_ge : (1 / 128 : ℝ) ≤ |x 1 - s_k| := by
          rw [← hp1]
          rcases le_max_iff.mp hmax_ge with hm1 | hm2
          · exact hm1
          · linarith
        rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
        have hS_eq : |S_sh (d_fn ε x) (x 1 - s_k)| = 1 / 128 := by
          rcases le_abs.mp h1_ge with hpos | hneg
          · rw [show x 1 - s_k = 1 / 128 by linarith, hS_end_pos, abs_of_pos (by norm_num)]
          · rw [show x 1 - s_k = -(1 / 128) by linarith, hS_end_neg, abs_neg, abs_of_pos (by norm_num)]
        rw [hS_eq]
        exact le_max_left _ _
      · rw [h2_eq]
        exact le_max_right _ _

  have hSliceImg : ∀ P : ℝ → Prop,
      g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ P (x 0)} =
        h_tilde '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ P (x 0)} := by
    intro P
    have hΨ_bij : Ψ_pos '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ P (x 0)} =
        {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ P (x 0)} := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, ⟨⟨hx0, hxmax⟩, hPx⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simpa only [Ψ_pos, hΨ_coord0] using hx0
        · exact hΨ_max_slice 1 x hxmax
        · simpa only [Ψ_pos, hΨ_coord0] using hPx
      · intro u ⟨⟨hu0, humax⟩, hPu⟩
        refine ⟨Ψ_neg u, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simpa only [Ψ_neg, hΨ_coord0] using hu0
        · exact hΨ_max_slice (-1) u humax
        · simpa only [Ψ_neg, hΨ_coord0] using hPu
        · have h := hΨ_inv_slice (-1) u humax
          simpa only [Ψ_pos, Ψ_neg, neg_neg] using h
    change (h_tilde ∘ Ψ_pos) '' _ = _
    rw [Set.image_comp, hΨ_bij]
  have hImg_abs : g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ |x 0| = c_cut} =
      h_tilde '' {u : R3 | |u 0| = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128} := by
    rw [hSliceImg (fun t => |t| = c_cut)]
    congr 1
    ext u
    simp only [sqTubeDom, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨_, hm⟩, hc⟩; exact ⟨hc, hm⟩
    · rintro ⟨hc, hm⟩; exact ⟨⟨by linarith, hm⟩, hc⟩
  have hImg_neg : g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = -c_cut} =
      h_tilde '' {u : R3 | u 0 = -c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128} := by
    rw [hSliceImg (fun t => t = -c_cut)]
    congr 1
    ext u
    simp only [sqTubeDom, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨_, hm⟩, hc⟩; exact ⟨hc, hm⟩
    · rintro ⟨hc, hm⟩
      refine ⟨⟨?_, hm⟩, hc⟩
      rw [hc, abs_neg, abs_of_pos hc_pos]
      linarith
  have hImg_pos : g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = c_cut} =
      h_tilde '' {u : R3 | u 0 = c_cut ∧ max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128} := by
    rw [hSliceImg (fun t => t = c_cut)]
    congr 1
    ext u
    simp only [sqTubeDom, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨_, hm⟩, hc⟩; exact ⟨hc, hm⟩
    · rintro ⟨hc, hm⟩
      refine ⟨⟨?_, hm⟩, hc⟩
      rw [hc, abs_of_pos hc_pos]
      linarith
  have hInj_col : Set.InjOn g_col D_col := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hΨ_eq : Ψ_pos x₁ = Ψ_pos x₂ :=
      Function.LeftInverse.injective hLeft_ht hEq
    have h1 := hΨ_inv_slice 1 x₁ hx₁.1.2
    have h2 := hΨ_inv_slice 1 x₂ hx₂.1.2
    calc x₁ = Ψ_neg (Ψ_pos x₁) := h1.symm
      _ = Ψ_neg (Ψ_pos x₂) := by rw [hΨ_eq]
      _ = x₂ := h2
  have hCol_cb : ∀ x ∈ sqTubeDom c₁ p (1 / 128), c_b ≤ |x 0| → g_col x = h_tilde x := by
    intro x hx hcb_x
    have hv : |x j_tan - s_k| ≤ 1 / 128 := hTan_abs x hx.2
    have hd0 : d_fn 1 x = 0 := by
      dsimp only [d_fn]
      rw [hα_cb x hcb_x, mul_zero]
    have hψ_id : ψ_fn 1 x = x j_tan := by
      dsimp only [ψ_fn]
      rw [hd0, hS_zero_d _ hv]
      ring
    have hΨ_id : Ψ_pos x = x := by
      dsimp only [Ψ_pos]
      by_cases hs : side.val = 0 ∨ side.val = 2
      · have hj : j_tan = 2 := if_pos hs
        rw [hj] at hψ_id
        rw [hΨ_if_pos 1 x hs, hψ_id, hMkSelf]
      · have hj : j_tan = 1 := if_neg hs
        rw [hj] at hψ_id
        rw [hΨ_if_neg 1 x hs, hψ_id, hMkSelf]
    dsimp only [g_col]
    rw [hΨ_id]
  have hCol_drift : ∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
      g_col x ∈ h_tilde '' {u : R3 | u 0 = x 0 ∧
        |u 1 - x 1| < (1 / 128 : ℝ) / 2 ∧ |u 2 - x 2| < (1 / 128 : ℝ) / 2} := by
    intro x hx _
    have hv : |x j_tan - s_k| ≤ 1 / 128 := hTan_abs x hx.2
    refine ⟨Ψ_pos x, ⟨hΨ_coord0 1 x, ?_, ?_⟩, rfl⟩
    · by_cases hs : side.val = 0 ∨ side.val = 2
      · have h1 : (Ψ_pos x) 1 = x 1 := hΨ_pos_1 1 x hs
        rw [h1, sub_self, abs_zero]
        norm_num
      · have hj : j_tan = 1 := if_neg hs
        rw [hj] at hv
        have h1 : (Ψ_pos x) 1 - x 1 =
            S_sh (d_fn 1 x) (x 1 - s_k) - (x 1 - s_k) := by
          have h1' : (Ψ_pos x) 1 = ψ_fn 1 x := hΨ_neg_1 1 x hs
          rw [h1']
          dsimp only [ψ_fn]
          rw [hj]
          ring
        rw [h1]
        have hdr := hS_drift (d_fn 1 x) (x 1 - s_k) hv
        have hdl := hd_lt x
        linarith
    · by_cases hs : side.val = 0 ∨ side.val = 2
      · have hj : j_tan = 2 := if_pos hs
        rw [hj] at hv
        have h2 : (Ψ_pos x) 2 - x 2 =
            S_sh (d_fn 1 x) (x 2 - s_k) - (x 2 - s_k) := by
          have h2' : (Ψ_pos x) 2 = ψ_fn 1 x := hΨ_pos_2 1 x hs
          rw [h2']
          dsimp only [ψ_fn]
          rw [hj]
          ring
        rw [h2]
        have hdr := hS_drift (d_fn 1 x) (x 2 - s_k) hv
        have hdl := hd_lt x
        linarith
      · have h2 : (Ψ_pos x) 2 = x 2 := hΨ_neg_2 1 x hs
        rw [h2, sub_self, abs_zero]
        norm_num

  have hPerim_base : ∀ s : ℝ, 0 ≤ s → s < 8 * (1 / 128 : ℝ) →
      sqPerimParam (1 / 128) s =
        if s < 2 * (1 / 128 : ℝ) then ((1 / 128 : ℝ), -(1 / 128 : ℝ) + s)
        else if s < 4 * (1 / 128 : ℝ) then (3 * (1 / 128 : ℝ) - s, (1 / 128 : ℝ))
        else if s < 6 * (1 / 128 : ℝ) then (-(1 / 128 : ℝ), 5 * (1 / 128 : ℝ) - s)
        else (-7 * (1 / 128 : ℝ) + s, -(1 / 128 : ℝ)) := by
    intro s hs0 hs8
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 / 128 : ℝ) ≤ 0))]
    have hfl : Int.floor (s / (8 * (1 / 128 : ℝ))) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
    dsimp only
    rw [hfl]
    simp only [Int.cast_zero, mul_zero, sub_zero]
  have hPerim1 : sqPerimParam (1 / 128) (1 / 128) = (1 / 128, 0) := by
    rw [hPerim_base (1 / 128) (by norm_num) (by norm_num), if_pos (by norm_num)]
    ext <;> norm_num
  have hPerim3 : sqPerimParam (1 / 128) (3 / 128) = (0, 1 / 128) := by
    rw [hPerim_base (3 / 128) (by norm_num) (by norm_num),
        if_neg (by norm_num), if_pos (by norm_num)]
    ext <;> norm_num
  have hPerim5 : sqPerimParam (1 / 128) (5 / 128) = (-(1 / 128), 0) := by
    rw [hPerim_base (5 / 128) (by norm_num) (by norm_num),
        if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    ext <;> norm_num
  have hPerim7 : sqPerimParam (1 / 128) (7 / 128) = (0, -(1 / 128)) := by
    rw [hPerim_base (7 / 128) (by norm_num) (by norm_num),
        if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
    ext <;> norm_num
  have hEnd_s0 : ∀ x₀ : ℝ, |x₀| = c_cut →
      g_col (sqTubePerimPt x₀ p (1 / 128) s_0) = h_tilde (neckSliceBdryPt p side x₀ 1 t_star) := by
    intro x₀ hx₀
    dsimp only [g_col, Ψ_pos]
    apply congrArg h_tilde
    by_cases hs : side.val = 0 ∨ side.val = 2
    · have hs0_eq : s_0 = 1 / 128 := if_pos hs
      have hp2 : p.2 = s_k := hp_tan02 hs
      have hq : sqTubePerimPt x₀ p (1 / 128) s_0 =
          BraidClosure.mkR3 x₀ (p.1 + 1 / 128) s_k := by
        rw [hs0_eq]
        unfold sqTubePerimPt
        rw [hPerim1, hp2]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      rw [hq]
      have hd_q : d_fn 1 (BraidClosure.mkR3 x₀ (p.1 + 1 / 128) s_k) = t_star - s_k := by
        dsimp only [d_fn]
        rw [hα_cut _ (by rwa [hMk0]), one_mul, mul_one]
      have hψ_q : ψ_fn 1 (BraidClosure.mkR3 x₀ (p.1 + 1 / 128) s_k) = t_star := by
        dsimp only [ψ_fn, j_tan]
        rw [if_pos hs, hMk2, sub_self, hd_q, hS_zero_v _ hδ_half]
        ring
      rw [hΨ_if_pos 1 _ hs, hMk0, hMk1, hψ_q]
      unfold neckSliceBdryPt
      rw [if_pos hs]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    · have hs0_eq : s_0 = 3 / 128 := if_neg hs
      have hp1 : p.1 = s_k := hp_tan13 hs
      have hq : sqTubePerimPt x₀ p (1 / 128) s_0 =
          BraidClosure.mkR3 x₀ s_k (p.2 + 1 / 128) := by
        rw [hs0_eq]
        unfold sqTubePerimPt
        rw [hPerim3, hp1]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      rw [hq]
      have hd_q : d_fn 1 (BraidClosure.mkR3 x₀ s_k (p.2 + 1 / 128)) = t_star - s_k := by
        dsimp only [d_fn]
        rw [hα_cut _ (by rwa [hMk0]), one_mul, mul_one]
      have hψ_q : ψ_fn 1 (BraidClosure.mkR3 x₀ s_k (p.2 + 1 / 128)) = t_star := by
        dsimp only [ψ_fn, j_tan]
        rw [if_neg hs, hMk1, sub_self, hd_q, hS_zero_v _ hδ_half]
        ring
      rw [hΨ_if_neg 1 _ hs, hMk0, hMk2, hψ_q]
      unfold neckSliceBdryPt
      rw [if_neg hs]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
  have hEnd_s1 : ∀ x₀ : ℝ, |x₀| = c_cut →
      g_col (sqTubePerimPt x₀ p (1 / 128) s_1) =
        h_tilde (neckSliceBdryPt p side x₀ (-1) t_star) := by
    intro x₀ hx₀
    dsimp only [g_col, Ψ_pos]
    apply congrArg h_tilde
    by_cases hs : side.val = 0 ∨ side.val = 2
    · have hs1_eq : s_1 = 5 / 128 := if_pos hs
      have hp2 : p.2 = s_k := hp_tan02 hs
      have hq : sqTubePerimPt x₀ p (1 / 128) s_1 =
          BraidClosure.mkR3 x₀ (p.1 + -(1 / 128)) s_k := by
        rw [hs1_eq]
        unfold sqTubePerimPt
        rw [hPerim5, hp2]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      rw [hq]
      have hd_q : d_fn 1 (BraidClosure.mkR3 x₀ (p.1 + -(1 / 128)) s_k) = t_star - s_k := by
        dsimp only [d_fn]
        rw [hα_cut _ (by rwa [hMk0]), one_mul, mul_one]
      have hψ_q : ψ_fn 1 (BraidClosure.mkR3 x₀ (p.1 + -(1 / 128)) s_k) = t_star := by
        dsimp only [ψ_fn, j_tan]
        rw [if_pos hs, hMk2, sub_self, hd_q, hS_zero_v _ hδ_half]
        ring
      rw [hΨ_if_pos 1 _ hs, hMk0, hMk1, hψ_q]
      unfold neckSliceBdryPt
      rw [if_pos hs]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    · have hs1_eq : s_1 = 7 / 128 := if_neg hs
      have hp1 : p.1 = s_k := hp_tan13 hs
      have hq : sqTubePerimPt x₀ p (1 / 128) s_1 =
          BraidClosure.mkR3 x₀ s_k (p.2 + -(1 / 128)) := by
        rw [hs1_eq]
        unfold sqTubePerimPt
        rw [hPerim7, hp1]
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      rw [hq]
      have hd_q : d_fn 1 (BraidClosure.mkR3 x₀ s_k (p.2 + -(1 / 128))) = t_star - s_k := by
        dsimp only [d_fn]
        rw [hα_cut _ (by rwa [hMk0]), one_mul, mul_one]
      have hψ_q : ψ_fn 1 (BraidClosure.mkR3 x₀ s_k (p.2 + -(1 / 128))) = t_star := by
        dsimp only [ψ_fn, j_tan]
        rw [if_neg hs, hMk1, sub_self, hd_q, hS_zero_v _ hδ_half]
        ring
      rw [hΨ_if_neg 1 _ hs, hMk0, hMk2, hψ_q]
      unfold neckSliceBdryPt
      rw [if_neg hs]
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

  have hψ_at_sk : ∀ x : R3, x j_tan = s_k → |ψ_fn 1 x| < R_m - 7 / 1024 := by
    intro x hx_tan
    have hψ_eq : ψ_fn 1 x = s_k + d_fn 1 x := by
      dsimp only [ψ_fn]
      rw [hx_tan, sub_self, hS_zero_v _ (hd_half x)]
    rw [hψ_eq]
    have htri : |s_k + d_fn 1 x| ≤ |s_k| + |d_fn 1 x| := abs_add_le _ _
    have hdl := hd_lt x
    linarith [hsk_Rm]
  have hFoot_in : ∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
      (match side.val with
       | 0 => x 2 = s_k ∧ x 1 = R_m - 1 / 128
       | 1 => x 1 = s_k ∧ x 2 = R_m - 1 / 128
       | 2 => x 2 = s_k ∧ x 1 = -R_m + 1 / 128
       | _ => x 1 = s_k ∧ x 2 = -R_m + 1 / 128) →
      max (|h_tilde_inv (g_col x) 1|) (|h_tilde_inv (g_col x) 2|) < R_m - 7 / 1024 := by
    intro x _ _ hmatch
    dsimp only [g_col]
    rw [hLeft_ht]
    rcases hSideCases with hs0 | hs1 | hs2 | hs3
    · rw [hs0] at hmatch
      rcases hmatch with ⟨hx2, hx1⟩
      have hs02 : side.val = 0 ∨ side.val = 2 := Or.inl hs0
      have hj : j_tan = 2 := if_pos hs02
      have hψ_lt : |ψ_fn 1 x| < R_m - 7 / 1024 := hψ_at_sk x (hj ▸ hx2)
      have hu1 : (Ψ_pos x) 1 = R_m - 1 / 128 := (hΨ_pos_1 1 x hs02).trans hx1
      have hu2 : (Ψ_pos x) 2 = ψ_fn 1 x := hΨ_pos_2 1 x hs02
      rw [hu1, hu2]
      exact max_lt hRm_in_pos_abs hψ_lt
    · rw [hs1] at hmatch
      rcases hmatch with ⟨hx1, hx2⟩
      have hns02 : ¬ (side.val = 0 ∨ side.val = 2) := by omega
      have hj : j_tan = 1 := if_neg hns02
      have hψ_lt : |ψ_fn 1 x| < R_m - 7 / 1024 := hψ_at_sk x (hj ▸ hx1)
      have hu1 : (Ψ_pos x) 1 = ψ_fn 1 x := hΨ_neg_1 1 x hns02
      have hu2 : (Ψ_pos x) 2 = R_m - 1 / 128 := (hΨ_neg_2 1 x hns02).trans hx2
      rw [hu1, hu2]
      exact max_lt hψ_lt hRm_in_pos_abs
    · rw [hs2] at hmatch
      rcases hmatch with ⟨hx2, hx1⟩
      have hs02 : side.val = 0 ∨ side.val = 2 := Or.inr hs2
      have hj : j_tan = 2 := if_pos hs02
      have hψ_lt : |ψ_fn 1 x| < R_m - 7 / 1024 := hψ_at_sk x (hj ▸ hx2)
      have hu1 : (Ψ_pos x) 1 = -R_m + 1 / 128 := (hΨ_pos_1 1 x hs02).trans hx1
      have hu2 : (Ψ_pos x) 2 = ψ_fn 1 x := hΨ_pos_2 1 x hs02
      rw [hu1, hu2]
      exact max_lt hRm_in_neg_abs hψ_lt
    · rw [hs3] at hmatch
      rcases hmatch with ⟨hx1, hx2⟩
      have hns02 : ¬ (side.val = 0 ∨ side.val = 2) := by omega
      have hj : j_tan = 1 := if_neg hns02
      have hψ_lt : |ψ_fn 1 x| < R_m - 7 / 1024 := hψ_at_sk x (hj ▸ hx1)
      have hu1 : (Ψ_pos x) 1 = ψ_fn 1 x := hΨ_neg_1 1 x hns02
      have hu2 : (Ψ_pos x) 2 = -R_m + 1 / 128 := (hΨ_neg_2 1 x hns02).trans hx2
      rw [hu1, hu2]
      exact max_lt hψ_lt hRm_in_neg_abs
  have hFoot_out : ∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
      (match side.val with
       | 0 => x 2 = s_k ∧ x 1 = R_m + 1 / 128
       | 1 => x 1 = s_k ∧ x 2 = R_m + 1 / 128
       | 2 => x 2 = s_k ∧ x 1 = -R_m - 1 / 128
       | _ => x 1 = s_k ∧ x 2 = -R_m - 1 / 128) →
      R_m + 7 / 1024 < max (|h_tilde_inv (g_col x) 1|) (|h_tilde_inv (g_col x) 2|) := by
    intro x _ _ hmatch
    dsimp only [g_col]
    rw [hLeft_ht]
    rcases hSideCases with hs0 | hs1 | hs2 | hs3
    · rw [hs0] at hmatch
      rcases hmatch with ⟨_, hx1⟩
      have hs02 : side.val = 0 ∨ side.val = 2 := Or.inl hs0
      have hu1 : (Ψ_pos x) 1 = R_m + 1 / 128 := (hΨ_pos_1 1 x hs02).trans hx1
      rw [hu1]
      exact lt_of_lt_of_le hRm_out_pos_abs (le_max_left _ _)
    · rw [hs1] at hmatch
      rcases hmatch with ⟨_, hx2⟩
      have hns02 : ¬ (side.val = 0 ∨ side.val = 2) := by omega
      have hu2 : (Ψ_pos x) 2 = R_m + 1 / 128 := (hΨ_neg_2 1 x hns02).trans hx2
      rw [hu2]
      exact lt_of_lt_of_le hRm_out_pos_abs (le_max_right _ _)
    · rw [hs2] at hmatch
      rcases hmatch with ⟨_, hx1⟩
      have hs02 : side.val = 0 ∨ side.val = 2 := Or.inr hs2
      have hu1 : (Ψ_pos x) 1 = -R_m - 1 / 128 := (hΨ_pos_1 1 x hs02).trans hx1
      rw [hu1]
      exact lt_of_lt_of_le hRm_out_neg_abs (le_max_left _ _)
    · rw [hs3] at hmatch
      rcases hmatch with ⟨_, hx2⟩
      have hns02 : ¬ (side.val = 0 ∨ side.val = 2) := by omega
      have hu2 : (Ψ_pos x) 2 = -R_m - 1 / 128 := (hΨ_neg_2 1 x hns02).trans hx2
      rw [hu2]
      exact lt_of_lt_of_le hRm_out_neg_abs (le_max_right _ _)

  obtain ⟨_, cells_ψ, hPart_ψ, hAff_ψ⟩ := hGPA_ψ
  let wOfCell : PolyCell3 → R3 := fun H =>
    if h : H ∈ cells_ψ then Classical.choose (hAff_ψ H h) else 0
  let cOfCell : PolyCell3 → ℝ := fun H =>
    if h : H ∈ cells_ψ then Classical.choose (Classical.choose_spec (hAff_ψ H h)) else 0
  have hCell_ψ_eval : ∀ H ∈ cells_ψ, ∀ y ∈ polyCellSet H,
      ψ_fn 1 y = inner ℝ (wOfCell H) y + cOfCell H := by
    intro H hH y hy
    have hspec := Classical.choose_spec (Classical.choose_spec (hAff_ψ H hH)) y hy
    simpa only [wOfCell, cOfCell, dif_pos hH] using hspec
  let linBranch : R3 → (R3 →ₗ[ℝ] R3) := fun w =>
    { toFun := fun y =>
        if side.val = 0 ∨ side.val = 2 then
          BraidClosure.mkR3 (y 0) (y 1) (inner ℝ w y)
        else
          BraidClosure.mkR3 (y 0) (inner ℝ w y) (y 2)
      map_add' := fun x y => by
        by_cases hs : side.val = 0 ∨ side.val = 2
        · rw [if_pos hs, if_pos hs, if_pos hs]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
        · rw [if_neg hs, if_neg hs, if_neg hs]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r x => by
        by_cases hs : side.val = 0 ∨ side.val = 2
        · rw [if_pos hs, if_pos hs]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right]
        · rw [if_neg hs, if_neg hs]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] }
  have hLinBranch_eval : ∀ (w : R3) (y : R3),
      linBranch w y =
        if side.val = 0 ∨ side.val = 2 then
          BraidClosure.mkR3 (y 0) (y 1) (inner ℝ w y)
        else
          BraidClosure.mkR3 (y 0) (inner ℝ w y) (y 2) :=
    fun _ _ => rfl
  let affBranch : R3 → ℝ → (R3 →ᵃ[ℝ] R3) := fun w c =>
    { toFun := fun y =>
        if side.val = 0 ∨ side.val = 2 then
          BraidClosure.mkR3 (y 0) (y 1) (inner ℝ w y + c)
        else
          BraidClosure.mkR3 (y 0) (inner ℝ w y + c) (y 2)
      linear := linBranch w
      map_vadd' := fun q v => by
        rw [hLinBranch_eval]
        by_cases hs : side.val = 0 ∨ side.val = 2
        · rw [if_pos hs, if_pos hs, if_pos hs]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right] <;> ring
        · rw [if_neg hs, if_neg hs, if_neg hs]
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right] <;> ring }
  have hAffBranch_eval : ∀ (w : R3) (c : ℝ) (y : R3),
      affBranch w c y =
        if side.val = 0 ∨ side.val = 2 then
          BraidClosure.mkR3 (y 0) (y 1) (inner ℝ w y + c)
        else
          BraidClosure.mkR3 (y 0) (inner ℝ w y + c) (y 2) :=
    fun _ _ _ => rfl

  let N_box : ℕ := 4 * m + 1
  have hN_ge : 1 ≤ N_box := by dsimp [N_box]; omega
  let B_end : Set R3 :=
    {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_box : ℝ) ∧ |x 2| ≤ (N_box : ℝ)}
  have hPA_Bend : IsPiecewiseAffineMapOn B_end h_tilde := hPA_ht N_box hN_ge
  obtain ⟨_, cells_ht, hPart_ht, hAff_ht⟩ := hPA_Bend
  have hDcol_sub_Bend : D_col ⊆ B_end := by
    rintro u ⟨⟨hu0_hi, humax⟩, hu0_lo⟩
    have hN_eq : (N_box : ℝ) = R_m + 1 := by
      dsimp [N_box, R_m]
      push_cast
      ring
    have hu1_sub : |u 1 - p.1| ≤ 1 / 128 := by rw [← humax]; exact le_max_left _ _
    have hu2_sub : |u 2 - p.2| ≤ 1 / 128 := by rw [← humax]; exact le_max_right _ _
    rcases abs_le.mp hu1_sub with ⟨hu1a, hu1b⟩
    rcases abs_le.mp hu2_sub with ⟨hu2a, hu2b⟩
    rcases abs_le.mp hp_abs.1 with ⟨hp1a, hp1b⟩
    rcases abs_le.mp hp_abs.2 with ⟨hp2a, hp2b⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [hN_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hN_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩

  let pbBranchPlane : R3 → ℝ → R3 × ℝ → R3 × ℝ := fun w c q =>
    if side.val = 0 ∨ side.val = 2 then
      (BraidClosure.mkR3 (q.1 0 + q.1 2 * w 0) (q.1 1 + q.1 2 * w 1) (q.1 2 * w 2),
       q.2 - q.1 2 * c)
    else
      (BraidClosure.mkR3 (q.1 0 + q.1 1 * w 0) (q.1 1 * w 1) (q.1 2 + q.1 1 * w 2),
       q.2 - q.1 1 * c)
  have hPbEval : ∀ (w : R3) (c : ℝ) (q : R3 × ℝ) (y : R3),
      inner ℝ (pbBranchPlane w c q).1 y - (pbBranchPlane w c q).2 =
        inner ℝ q.1 (affBranch w c y) - q.2 := by
    intro w c q y
    rw [hAffBranch_eval]
    dsimp only [pbBranchPlane]
    by_cases hs : side.val = 0 ∨ side.val = 2
    · rw [if_pos hs, if_pos hs]
      dsimp only
      rw [hInnerMk, hInnerEq q.1, hInnerEq w, hMk0, hMk1, hMk2]
      ring
    · rw [if_neg hs, if_neg hs]
      dsimp only
      rw [hInnerMk, hInnerEq q.1, hInnerEq w, hMk0, hMk1, hMk2]
      ring

  let planes_all : List (R3 × ℝ) :=
    cells_ψ.flatten ++
      cells_ψ.flatMap (fun H_ψ => cells_ht.flatten.map (pbBranchPlane (wOfCell H_ψ) (cOfCell H_ψ)))
  let domTris_col : List AnnTri3 := cutSurfByPlanes planes_all T_col₀
  obtain ⟨_, hDom_ori, hDom_car₀, _, _, _, hDom_sign⟩ := _hCut planes_all T_col₀ hOri_T0
  have hDom_car : annSurfCarrier domTris_col = D_col := hDom_car₀.trans hCar_T0
  have hDom_aff : ∀ d ∈ domTris_col, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn g_col A (annTriSet d) := by
    intro d hd
    have hc_univ : triCentroid d ∈ (Set.univ : Set R3) := Set.mem_univ _
    rw [hPart_ψ.2.2] at hc_univ
    rcases hc_univ with ⟨H_ψ, hH_ψ, hc_in_Hψ⟩
    have hTri_in_Hψ : ∀ y ∈ annTriSet d, y ∈ polyCellSet H_ψ := by
      intro y hy p_ψ hp_ψ
      have hp_mem : p_ψ ∈ planes_all :=
        List.mem_append.mpr (Or.inl (List.mem_flatten.mpr ⟨H_ψ, hH_ψ, hp_ψ⟩))
      exact hSignAtCentroid d p_ψ.1 p_ψ.2 (hDom_sign d hd p_ψ hp_mem) (hc_in_Hψ p_ψ hp_ψ) y hy
    have hΨ_eq_aff : ∀ y ∈ annTriSet d,
        Ψ_pos y = affBranch (wOfCell H_ψ) (cOfCell H_ψ) y := by
      intro y hy
      have hψ_y := hCell_ψ_eval H_ψ hH_ψ y (hTri_in_Hψ y hy)
      dsimp only [Ψ_pos]
      rw [hAffBranch_eval]
      by_cases hs : side.val = 0 ∨ side.val = 2
      · rw [hΨ_if_pos 1 y hs, if_pos hs, hψ_y]
      · rw [hΨ_if_neg 1 y hs, if_neg hs, hψ_y]
    have hc_Dcol : triCentroid d ∈ D_col := by
      rw [← hDom_car]
      exact ⟨d, hd, hCentroidMem d⟩
    have hΨc_Dcol : Ψ_pos (triCentroid d) ∈ D_col := by
      rcases hc_Dcol with ⟨⟨hc0_hi, hcmax⟩, hc0_lo⟩
      refine ⟨⟨?_, hΨ_max_slice 1 (triCentroid d) hcmax⟩, ?_⟩
      · simpa only [Ψ_pos, hΨ_coord0] using hc0_hi
      · simpa only [Ψ_pos, hΨ_coord0] using hc0_lo
    have hΨc_Bend : Ψ_pos (triCentroid d) ∈ B_end := hDcol_sub_Bend hΨc_Dcol
    rw [hPart_ht.2.2] at hΨc_Bend
    rcases hΨc_Bend with ⟨H_ht, hH_ht, hΨc_in_Hht⟩
    have hTri_in_Hht : ∀ y ∈ annTriSet d, Ψ_pos y ∈ polyCellSet H_ht := by
      intro y hy q hq
      let p_pb := pbBranchPlane (wOfCell H_ψ) (cOfCell H_ψ) q
      have hp_pb_mem : p_pb ∈ planes_all := by
        refine List.mem_append.mpr (Or.inr ?_)
        refine List.mem_flatMap.mpr ⟨H_ψ, hH_ψ, List.mem_map.mpr ⟨q, ?_, rfl⟩⟩
        exact List.mem_flatten.mpr ⟨H_ht, hH_ht, hq⟩
      have hc_pb : inner ℝ p_pb.1 (triCentroid d) ≤ p_pb.2 := by
        have h1 := hPbEval (wOfCell H_ψ) (cOfCell H_ψ) q (triCentroid d)
        have h2 : inner ℝ q.1 (Ψ_pos (triCentroid d)) ≤ q.2 := hΨc_in_Hht q hq
        rw [← hΨ_eq_aff (triCentroid d) (hCentroidMem d)] at h1
        dsimp only [p_pb]
        linarith
      have hy_pb : inner ℝ p_pb.1 y ≤ p_pb.2 :=
        hSignAtCentroid d p_pb.1 p_pb.2 (hDom_sign d hd p_pb hp_pb_mem) hc_pb y hy
      dsimp only [p_pb] at hy_pb
      have h3 := hPbEval (wOfCell H_ψ) (cOfCell H_ψ) q y
      rw [← hΨ_eq_aff y hy] at h3
      linarith
    obtain ⟨A_ht, hA_ht⟩ := hAff_ht H_ht hH_ht
    refine ⟨A_ht.comp (affBranch (wOfCell H_ψ) (cOfCell H_ψ)), ?_⟩
    intro y hy
    dsimp only [g_col]
    rw [AffineMap.comp_apply, hA_ht (hTri_in_Hht y hy), hΨ_eq_aff y hy]

  refine ⟨domTris_col, g_col,
    ⟨hDom_ori, hDom_car, hContOn_g, hDom_aff⟩,
    hInj_col,
    hSliceImg (fun t => c_cut ≤ |t|),
    hImg_abs,
    hImg_neg,
    hImg_pos,
    hCol_cb,
    hCol_drift,
    hEnd_s0 (-c_cut) (by rw [abs_neg, abs_of_pos hc_pos]),
    hEnd_s0 c_cut (abs_of_pos hc_pos),
    hEnd_s1 (-c_cut) (by rw [abs_neg, abs_of_pos hc_pos]),
    hEnd_s1 c_cut (abs_of_pos hc_pos),
    hFoot_in,
    hFoot_out⟩


theorem neck_annulus_clopen_slice_and_collar_shear_bound (_hTK : PAOrientedToolkitProp)
    (_hCut : CutSurfByPlanesProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_m : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (m : ℕ) (hm : 1 ≤ m)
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
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_m z i))
    (hY_props :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧ max (|x 1|) (|x 2|) ≤ R_m + 1} ⊆ interior Y_m ∧
      (∀ x : R3, c₁ - 2 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x → max (|x 1|) (|x 2|) ≤ R_m + 1 →
        Φ_m (h_tilde x) = x) ∧
      (∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_m z i - h_tilde_inv z i| < min (η / 64) (1 / 4096)))
    (side : Fin 4) (k : Fin (128 * m - 1)) (K_neck : List AnnTri3)
    (hK_neck :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let R_m : ℝ := (4 * m : ℝ)
      let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
      let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
      let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
      let p := neckCenter R_m side s_k
      IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_a c_b p (1 / 128) (1 / 1024) K_neck) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let R_m : ℝ := (4 * m : ℝ)
    let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
    let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
    let c_cut : ℝ := (c_a + c_b) / 2
    let s_k : ℝ := -R_m + ((k.val + 1 : ℕ) : ℝ) / 16
    let p := neckCenter R_m side s_k
    let s_0 : ℝ := if side.val = 0 ∨ side.val = 2 then 1 / 128 else 3 / 128
    let s_1 : ℝ := if side.val = 0 ∨ side.val = 2 then 5 / 128 else 7 / 128
    ∃ (K_core domTris_col : List AnnTri3) (g_col : R3 → R3) (γ₀ γ₁ : List R3),
      K_core ≠ [] ∧
      IsOrientedTriSurf2 K_core ∧
      IsPreconnected (annSurfCarrier K_core) ∧
      annNegTwoChi K_core = 0 ∧
      annSurfCarrier K_core ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧ (1 / 128 : ℝ) / 2 < max (|u 1 - p.1|) (|u 2 - p.2|)} ∧
      IsPAOnTriSurf domTris_col
        {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ c_cut ≤ |x 0|} g_col ∧
      Set.InjOn g_col {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ c_cut ≤ |x 0|} ∧
      annSurfCarrier K_core ∪
        g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ c_cut ≤ |x 0|} =
          annSurfCarrier K_neck ∧
      (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_b ≤ |x 0| → g_col x = h_tilde x) ∧
      (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
        g_col x ∈ h_tilde '' {u : R3 | u 0 = x 0 ∧
          |u 1 - x 1| < (1 / 128 : ℝ) / 2 ∧ |u 2 - x 2| < (1 / 128 : ℝ) / 2}) ∧
      annBdryCarrier K_core =
        g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ |x 0| = c_cut} ∧
      IsChordlessSpanningArc K_core
        (g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = -c_cut})
        (g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = c_cut}) γ₀ ∧
      IsChordlessSpanningArc K_core
        (g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = -c_cut})
        (g_col '' {x : R3 | x ∈ sqTubeDom c₁ p (1 / 128) ∧ x 0 = c_cut}) γ₁ ∧
      Disjoint (polyChain3D γ₀) (polyChain3D γ₁) ∧
      (∀ h0 : 0 < γ₀.length, γ₀[0]'h0 = g_col (sqTubePerimPt (-c_cut) p (1 / 128) s_0)) ∧
      (∀ hL : γ₀.length - 1 < γ₀.length,
        γ₀[γ₀.length - 1]'hL = g_col (sqTubePerimPt c_cut p (1 / 128) s_0)) ∧
      (∀ h0 : 0 < γ₁.length, γ₁[0]'h0 = g_col (sqTubePerimPt (-c_cut) p (1 / 128) s_1)) ∧
      (∀ hL : γ₁.length - 1 < γ₁.length,
        γ₁[γ₁.length - 1]'hL = g_col (sqTubePerimPt c_cut p (1 / 128) s_1)) ∧
      (let γ_in := if side.val = 0 ∨ side.val = 1 then γ₁ else γ₀
       let γ_out := if side.val = 0 ∨ side.val = 1 then γ₀ else γ₁
       (∀ y ∈ polyChain3D γ_in, max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) < R_m - 7 / 1024) ∧
       (∀ y ∈ polyChain3D γ_out, R_m + 7 / 1024 < max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|)) ∧
       (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
         (match side.val with
          | 0 => x 2 = s_k ∧ x 1 = R_m - 1 / 128
          | 1 => x 1 = s_k ∧ x 2 = R_m - 1 / 128
          | 2 => x 2 = s_k ∧ x 1 = -R_m + 1 / 128
          | _ => x 1 = s_k ∧ x 2 = -R_m + 1 / 128) →
         max (|h_tilde_inv (g_col x) 1|) (|h_tilde_inv (g_col x) 2|) < R_m - 7 / 1024) ∧
       (∀ x ∈ sqTubeDom c₁ p (1 / 128), c_cut ≤ |x 0| →
         (match side.val with
          | 0 => x 2 = s_k ∧ x 1 = R_m + 1 / 128
          | 1 => x 1 = s_k ∧ x 2 = R_m + 1 / 128
          | 2 => x 2 = s_k ∧ x 1 = -R_m - 1 / 128
          | _ => x 1 = s_k ∧ x 2 = -R_m - 1 / 128) →
         R_m + 7 / 1024 < max (|h_tilde_inv (g_col x) 1|) (|h_tilde_inv (g_col x) 2|))) :=
by
  intro c₁ δ_x R_m c_a c_b c_cut s_k p s_0 s_1
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδ_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc_a_pos : 0 < c_a := by dsimp [c_a, c₁, δ_x]; linarith
  have hcab : c_a < c_b := by dsimp [c_a, c_b]; linarith
  have hcb1 : c_b < c₁ := by dsimp [c_b]; linarith
  have hc1_hi : c₁ < 1 := by dsimp [c₁]; linarith
  have hc_lo : 1 - η < c_cut := by dsimp [c_cut, c_a, c_b, c₁, δ_x]; linarith
  have hc_pos : 0 < c_cut := by dsimp [c_cut]; linarith
  have hca_lt_ccut : c_a < c_cut := by dsimp [c_cut]; linarith
  have hccb : c_cut < c_b := by dsimp [c_cut]; linarith
  have hccut_lt_c1 : c_cut < c₁ := by linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm : (4 : ℝ) ≤ R_m := by dsimp [R_m]; linarith
  have hk_lo_real : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k.val + 1)
  have hk_hi_real : ((k.val + 1 : ℕ) : ℝ) + 1 ≤ 128 * (m : ℝ) := by
    have hc : (((k.val + 1 : ℕ) + 1 : ℕ) : ℝ) ≤ ((128 * m : ℕ) : ℝ) := by
      exact_mod_cast (by have := k.isLt; omega : (k.val + 1) + 1 ≤ 128 * m)
    push_cast at hc ⊢
    linarith
  have hsk : |s_k| ≤ R_m - 1 / 16 := by
    rw [abs_le]
    dsimp only [s_k, R_m]
    exact ⟨by linarith, by linarith⟩
  have hSideCases : side.val = 0 ∨ side.val = 1 ∨ side.val = 2 ∨ side.val = 3 := by
    have := side.isLt; omega
  have hp_abs : |p.1| ≤ R_m ∧ |p.2| ≤ R_m := by
    rcases abs_le.mp hsk with ⟨hsk_lo, hsk_hi⟩
    rcases hSideCases with hs | hs | hs | hs <;> simp only [p, neckCenter, hs] <;>
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hu_max_Rm1 : ∀ u : R3,
      max (|u 1 - p.1|) (|u 2 - p.2|) ≤ 9 / 1024 → max (|u 1|) (|u 2|) ≤ R_m + 1 := by
    intro u hmax
    rcases max_le_iff.mp hmax with ⟨hu1, hu2⟩
    rcases abs_le.mp hu1 with ⟨hu1a, hu1b⟩
    rcases abs_le.mp hu2 with ⟨hu2a, hu2b⟩
    rcases abs_le.mp hp_abs.1 with ⟨hp1a, hp1b⟩
    rcases abs_le.mp hp_abs.2 with ⟨hp2a, hp2b⟩
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨hY_cov, hY_id, hY_approx⟩ := hY_props
  have hΦ_col : ∀ x : R3, c_a ≤ |x 0| → |x 0| ≤ c₁ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = 1 / 128 → Φ_m (h_tilde x) = x := by
    intro x hxa hx1 hxmax
    refine hY_id x ?_ ?_ (hu_max_Rm1 x (by linarith))
    · dsimp [c_a, c₁, δ_x] at hxa ⊢; linarith
    · dsimp [c₁, δ_x] at hx1 ⊢; linarith
  have hKneck_u : ∀ z ∈ annSurfCarrier K_neck,
      z ∈ Y_m ∧
      |h_tilde_inv z 0| ≤ c₁ ∧
      7 / 1024 < max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) ∧
      max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) < 9 / 1024 ∧
      h_tilde (h_tilde_inv z) = z := by
    intro z hz
    rcases hK_neck.2.2.2.2.1 hz with ⟨u, ⟨hu0, hlo, hhi⟩, rfl⟩
    rw [hLeft_ht]
    have hu_in_int : h_tilde u ∈ interior Y_m := by
      apply hY_cov
      exact ⟨u, ⟨by dsimp [c₁, δ_x] at hu0 ⊢; linarith, hu_max_Rm1 u (le_of_lt (by linarith))⟩, rfl⟩
    exact ⟨interior_subset hu_in_int, hu0, by linarith, by linarith, rfl⟩
  have hΦ_mid : ∀ z ∈ annSurfCarrier K_neck,
      |h_tilde_inv z 0| < c_a → |Φ_m z 0| < (3 * c_a + c_b) / 4 := by
    intro z hz hlt_ca
    obtain ⟨hz_Y, _, _, hhi_u, hht_z⟩ := hKneck_u z hz
    set u := h_tilde_inv z
    have hc_a_lt_buf : c_a < (3 * c_a + c_b) / 4 := by linarith
    by_cases hge_col : c₁ - 2 * δ_x ≤ |u 0|
    · have hEq : Φ_m z = u := by
        rw [← hht_z]
        exact hY_id u hge_col (by dsimp [c_a, c₁, δ_x] at hlt_ca ⊢; linarith)
          (hu_max_Rm1 u (le_of_lt hhi_u))
      rw [hEq]
      linarith
    · have hlt_col : |u 0| < c₁ - 2 * δ_x := not_le.mp hge_col
      have herr : |Φ_m z 0 - u 0| < η / 64 :=
        lt_of_lt_of_le (hY_approx z hz_Y 0) (min_le_left _ _)
      have htri : |Φ_m z 0| ≤ |u 0| + |Φ_m z 0 - u 0| := by
        calc |Φ_m z 0| = |u 0 + (Φ_m z 0 - u 0)| := by ring_nf
          _ ≤ |u 0| + |Φ_m z 0 - u 0| := abs_add_le _ _
      dsimp [c_a, c_b, c₁, δ_x] at hlt_col hc_a_lt_buf ⊢
      linarith
  obtain ⟨hCylChi, hColSeed⟩ :=
    sq_tube_cyl_tri_surf_zero_chi_and_seed _hCut
      inj_affine_map_preserves_tri_surf_and_chi
      planar_square_frame_tri_surf_zero_chi
  obtain ⟨K_core', hKc'_ne, hKc'_ori, hKc'_conn, hKc'_chi, hKc'_car, hKc'_bdry, hKc'_aff⟩ :=
    sq_tube_annulus_buffered_core_trim _hCut
      tri_surf_partition_valid_fans_and_chi_add
      inj_affine_map_preserves_tri_surf_and_chi
      hCylChi c₁ c_a c_b p (1 / 128) (1 / 1024)
      h_tilde h_tilde_inv Φ_m K_neck
      hc_a_pos hcab hcb1 (by norm_num) (by norm_num)
      hCont_ht hCont_inv hLeft_ht hGPA_Φ hK_neck hΦ_col hΦ_mid
  let i_tan : Fin 3 := if side.val = 0 ∨ side.val = 2 then 2 else 1
  let ϕ_tan : R3 → ℝ := fun z => Φ_m z i_tan
  have hKc'_sub : annSurfCarrier K_core' ⊆
      h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧
        7 / 1024 < max (|u 1 - p.1|) (|u 2 - p.2|) ∧
        max (|u 1 - p.1|) (|u 2 - p.2|) < 9 / 1024} := by
    intro z hz
    have hz_mem : z ∈ annSurfCarrier K_neck ∧ |h_tilde_inv z 0| ≤ c_cut := by
      rwa [hKc'_car] at hz
    obtain ⟨_, _, hlo, hhi, hht_z⟩ := hKneck_u z hz_mem.1
    exact ⟨h_tilde_inv z, ⟨hz_mem.2, hlo, hhi⟩, hht_z⟩
  have hAff_ϕ : ∀ t ∈ K_core', ∃ ℓ : R3 →ᵃ[ℝ] ℝ, Set.EqOn ϕ_tan ℓ (annTriSet t) := by
    intro t ht
    obtain ⟨A, hA⟩ := hKc'_aff t ht
    refine ⟨(EuclideanSpace.projₗ (𝕜 := ℝ) i_tan).toAffineMap.comp A, ?_⟩
    intro z hz
    dsimp only [ϕ_tan]
    rw [hA hz]
    rfl
  have hBdry_ϕ : ∀ u : R3, |u 0| = c_cut →
      max (|u 1 - p.1|) (|u 2 - p.2|) = 1 / 128 →
      ϕ_tan (h_tilde u) = u i_tan := by
    intro u hu0 humax
    dsimp only [ϕ_tan]
    rw [hΦ_col u (by linarith) (by linarith) humax]
  have hClose_ϕ : ∀ z ∈ annSurfCarrier K_core',
      |ϕ_tan z - h_tilde_inv z i_tan| < 1 / 4096 := by
    intro z hz
    have hz_neck : z ∈ annSurfCarrier K_neck := by
      rw [hKc'_car] at hz; exact hz.1
    exact lt_of_lt_of_le (hY_approx z (hKneck_u z hz_neck).1 i_tan) (min_le_right _ _)
  obtain ⟨t_star, K_core, γ₀, γ₁,
      ht_star, hKc_ne, hKc_ori, hKc_car, hKc_bdry, hKc_chi,
      hArc0, hArc1, hDisj01,
      hγ0_0, hγ0_L, hγ1_0, hγ1_L, hArc_in_out⟩ :=
    clopen_level_slice_two_chordless_arcs _hCut
      c_cut R_m s_k side h_tilde h_tilde_inv ϕ_tan K_core'
      hc_pos hRm hsk hCont_ht hCont_inv hLeft_ht
      (hGPA_Φ i_tan) hKc'_ne hKc'_ori hKc'_sub hKc'_bdry
      hAff_ϕ hBdry_ϕ hClose_ϕ
  obtain ⟨T_col₀, hOri_T0, hCar_T0⟩ :=
    hColSeed c_cut c₁ p (1 / 128) hc_pos hccut_lt_c1 (by norm_num)
  have hLat : GlobalPALatticeProp :=
    ⟨global_pa_lattice_and_mcshane_approx.1,
     global_pa_lattice_and_mcshane_approx.2.1,
     global_pa_lattice_and_mcshane_approx.2.2.1⟩
  obtain ⟨domTris_col, g_col,
      hPA_col, hInj_col, hImg_Dcol, hImg_abs, hImg_neg, hImg_pos,
      hCol_cb, hCol_drift,
      hEnd0_bot, hEnd0_top, hEnd1_bot, hEnd1_top,
      hFoot_in, hFoot_out⟩ :=
    collar_bilinear_free_shear_pa_tri_surf _hCut hLat
      η hη m hm c_cut c_b c₁ s_k t_star side h_tilde h_tilde_inv T_col₀
      hc_lo hccb hcb1 hc1_hi hsk ht_star hCont_ht hLeft_ht hPA_ht hOri_T0 hCar_T0
  refine ⟨K_core, domTris_col, g_col, γ₀, γ₁,
    hKc_ne,
    hKc_ori,
    hKc_car ▸ hKc'_conn,
    hKc_chi.trans hKc'_chi,
    ?_,
    hPA_col,
    hInj_col,
    ?_,
    hCol_cb,
    hCol_drift,
    by rw [hKc_bdry, hKc'_bdry, hImg_abs],
    by rw [hImg_neg, hImg_pos]; exact hArc0,
    by rw [hImg_neg, hImg_pos]; exact hArc1,
    hDisj01,
    fun h0 => (hγ0_0 h0).trans hEnd0_bot.symm,
    fun hL => (hγ0_L hL).trans hEnd0_top.symm,
    fun h0 => (hγ1_0 h0).trans hEnd1_bot.symm,
    fun hL => (hγ1_L hL).trans hEnd1_top.symm,
    ⟨hArc_in_out.1, hArc_in_out.2, hFoot_in, hFoot_out⟩⟩
  · rw [hKc_car]
    refine Set.Subset.trans hKc'_sub (Set.image_mono ?_)
    rintro u ⟨hu0, hlo, _⟩
    exact ⟨hu0, by linarith⟩
  · rw [hKc_car, hKc'_car, hImg_Dcol]
    ext z
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hz_K, _⟩ | ⟨x, ⟨⟨hx0_c1, hxmax⟩, hx0_cut⟩, rfl⟩)
      · exact hz_K
      · have hz_col : h_tilde x ∈ {z' : R3 | z' ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv z' 0|} := by
          rw [hK_neck.2.2.2.2.2.2.1]
          exact ⟨x, ⟨le_trans (le_of_lt hca_lt_ccut) hx0_cut, hx0_c1, hxmax⟩, rfl⟩
        exact hz_col.1
    · intro hz_K
      rcases le_total (|h_tilde_inv z 0|) c_cut with hle | hge
      · exact Or.inl ⟨hz_K, hle⟩
      · right
        have hz_col : z ∈ {z' : R3 | z' ∈ annSurfCarrier K_neck ∧ c_a ≤ |h_tilde_inv z' 0|} :=
          ⟨hz_K, le_trans (le_of_lt hca_lt_ccut) hge⟩
        rw [hK_neck.2.2.2.2.2.2.1] at hz_col
        rcases hz_col with ⟨x, ⟨_, hx0_c1, hxmax⟩, rfl⟩
        rw [hLeft_ht] at hge
        exact ⟨x, ⟨⟨hx0_c1, hxmax⟩, hge⟩, rfl⟩

