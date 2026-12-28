import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part073
import Submission.ConwayDiagram.ZeroHandle.Part120

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ad_usurg_blend_seam_and_proper_slice : ∀ (W₁₁ M₁_ext : ZHCombMan3)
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
      Cut2AD1LinksAndBdrySpec K₁ X₀₁ E_box₁ K' T_K'_m T_K'_p ι_ref →
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K'
        (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref)
        (cut2adPsiPrime c₁ σ_attach ψ_K₁ E_box₁ u_box ι_ref)
        (y₂_K₁ ∘ ι_ref) :=
by
  classical
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    hSlice₁ hIso₁ hScale hArrSpec hCF hLinks

  obtain ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
      hFC1_K1, _u01, _u02, hCarr_K1,
      _u03, _u04, _u05, _u06, _u07, _u08, _u09,
      hImg_Tm1, hImg_Tp1, _u10, hParTet_K1, _u11,
      hCont_ψ1, hCont_y21, hy21_φ1,
      ⟨G_K₁, hCont_GK1, hGK1_0, hGK1_1, hGK1_bdry⟩,
      hSlab_m1, hSlab_p1, hψ1_r3, hAffLift_K1, hRefl_K1,
      _u12, hLevel_K1, _u13, _u14, _u15, _u16, _u17,
      ⟨h_K₁, hh1_X01, hh1_tet, hh1_two⟩, _u18⟩ := hSlice₁

  obtain ⟨_u19, _u20, hSafeH, hPart_E1, _u21, hCont_ubox, hψ1_ubox,
      hubox_eq, hubox_in, hubox_out⟩ := hIso₁

  obtain ⟨_u22, _u23, hσ_cases, hα_lo, hα_hi, hDisj_X1_α, _u24,
      hCont_E, hInj_E, hSub_E_int, _u25, _u26, _u27, hE_Sall, _u28⟩ := hSafeH

  obtain ⟨_u29, hCellInv, hFull_Sall, _u30, hOpen_E1516, hDisj_E_r3, _u31,
      hDist_sh, _u32, hDist_deep, hLip_USurg⟩ := hScale

  obtain ⟨hFC1_K', hPre_K', hInj_ιK', _u33, _u34, _u35,
      hComp_ι, hInj_ref, hCarr_ref, hBdryCarr_ref,
      hCl_m', hCl_p', hCl_s', hDisj_mp', hDisj_ms', hDisj_ps', hBdry_K',
      hImg_Tm_ref, hImg_Tp_ref, _u36, hShell_K', _u37, hParTet_ref, _u38, _u39⟩ := hArrSpec

  obtain ⟨_u40, _u41, _u42, _u43, _u44, hCF_tris', _u45, _u46,
      hCF_verts', hCF_no4', hCF_chord', hCF_carr',
      hCF_diam_X, hCF_inter1516, hCF_dich, hCF_two⟩ := hCF

  obtain ⟨_u47, _u48, hLinks_v, hLinks_e, hLinks_bdryC, hLinks_lk⟩ := hLinks

  clear _u01 _u02 _u03 _u04 _u05 _u06 _u07 _u08 _u09 _u10 _u11 _u12 _u13 _u14 _u15 _u16
    _u17 _u18 _u19 _u20 _u21 _u22 _u23 _u24 _u25 _u26 _u27 _u28 _u29 _u30 _u31 _u32
    _u33 _u34 _u35 _u36 _u37 _u38 _u39 _u40 _u41 _u42 _u43 _u44 _u45 _u46 _u47 _u48

  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}
  let D_neg : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
  let D_pos : Set (Fin K₁.n → ℝ) :=
    E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
  let X₀_ref : Finset (Fin K'.n) := cut2adX0Ref K₁ X₀₁ K' ι_ref
  let X₀' : Finset (Fin K'.n) := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
  let tris' : List (Finset (Fin K'.n)) := fc1SurfTris K' X₀'
  let ψ_K' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ) :=
    cut2adPsiPrime c₁ σ_attach ψ_K₁ E_box₁ u_box ι_ref

  have hComp_fn : (ι_K' : (Fin K'.n → ℝ) → (Fin W₁₁.n → ℝ)) = ι_K₁ ∘ ι_ref :=
    funext hComp_ι

  
  have hMod1_eq : ∀ {a b : ℝ},
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b →
      |a - b| < 1 → a = b := by
    intro a b h_eq h_lt
    have h0 : (QuotientAddGroup.mk (a - b) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact h_eq
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    rw [zsmul_one] at hk
    have hk_abs : |(k : ℝ)| < 1 := by simpa [← hk] using h_lt
    have hk_int : |k| < 1 := by exact_mod_cast hk_abs
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_int
    have hab0 : a - b = 0 := by simpa [hk0] using hk.symm
    linarith

  have hAff_sum : ∀ {E₁ E₂ : Type} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
      (F : E₁ →ᵃ[ℝ] E₂) {ι : Type} (s : Finset ι) (w : ι → ℝ) (x : ι → E₁),
      ∑ i ∈ s, w i = 1 → F (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i • F (x i) := by
    intro E₁ E₂ _ _ _ _ F ι s w x hsum
    have hF : ∀ z : E₁, F z = F.linear z + F 0 := fun z => by
      simpa [vadd_eq_add] using F.map_vadd 0 z
    rw [hF, map_sum]
    have h0 : F 0 = ∑ i ∈ s, w i • F 0 := by
      rw [← Finset.sum_smul, hsum, one_smul]
    conv_lhs => rw [h0]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.linear.map_smul, hF (x i), smul_add]

  have hSingle_in_simp : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · intro i hi
      refine Pi.single_eq_of_ne ?_ 1
      rintro rfl
      exact hi hv

  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩

  have hSimp_decomp : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ zhSimplexCarrier n s →
      (∑ i ∈ s, w i = 1) ∧ w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
    intro n s w hw
    have hsum : ∑ i ∈ s, w i = 1 := by
      have heq : ∑ i ∈ s, w i = ∑ i : Fin n, w i :=
        Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw.2.2 i hi)
      rw [heq, hw.2.1]
    refine ⟨hsum, ?_⟩
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hns; exact False.elim (hns hj)
    · rw [hw.2.2 j hj]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      simp [Pi.single_eq_of_ne hij]

  have hCube_mono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → closedCube3 r₁ ⊆ closedCube3 r₂ := by
    intro _ _ hle _ hx i
    exact le_trans (hx i) hle

  have hOpen_sub_closed : ∀ {r : ℝ}, openCube3 r ⊆ closedCube3 r := by
    intro _ _ hx i
    exact le_of_lt (hx i)

  have hSub_1516_1 : closedCube3 (15 / 16) ⊆ closedCube3 1 :=
    hCube_mono (by norm_num)

  have hCell_sub_cube1 : ∀ {H : PolyCell3}, H ∈ cells_E₁ → polyCellSet H ⊆ closedCube3 1 := by
    intro H hH q hq
    rw [hPart_E1.2.2]
    exact ⟨H, hH, hq⟩

  have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by fin_cases i <;> decide

  have hSub_ADP_open1516 : A_open ∪ D_neg ∪ D_pos ⊆ E_box₁ '' openCube3 (15 / 16) := by
    rintro z ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · refine ⟨q, fun i => ?_, rfl⟩
      have h01 : max (|q 0|) (|q 1|) = 3 / 4 := hq.2.1
      have h2 : |q 2| < 3 / 4 := hq.2.2
      rcases hFin3 i with rfl | rfl | rfl
      · exact lt_of_le_of_lt ((le_max_left (|q 0|) (|q 1|)).trans_eq h01) (by norm_num)
      · exact lt_of_le_of_lt ((le_max_right (|q 0|) (|q 1|)).trans_eq h01) (by norm_num)
      · exact lt_trans h2 (by norm_num)
    · refine ⟨q, fun i => ?_, rfl⟩
      have h01 : max (|q 0|) (|q 1|) ≤ 3 / 4 := hq.2.1
      have h2 : q 2 = -(3 / 4 : ℝ) := hq.2.2
      rcases hFin3 i with rfl | rfl | rfl
      · exact lt_of_le_of_lt (le_trans (le_max_left (|q 0|) (|q 1|)) h01) (by norm_num)
      · exact lt_of_le_of_lt (le_trans (le_max_right (|q 0|) (|q 1|)) h01) (by norm_num)
      · change |q 2| < 15 / 16; rw [h2]; norm_num
    · refine ⟨q, fun i => ?_, rfl⟩
      have h01 : max (|q 0|) (|q 1|) ≤ 3 / 4 := hq.2.1
      have h2 : q 2 = (3 / 4 : ℝ) := hq.2.2
      rcases hFin3 i with rfl | rfl | rfl
      · exact lt_of_le_of_lt (le_trans (le_max_left (|q 0|) (|q 1|)) h01) (by norm_num)
      · exact lt_of_le_of_lt (le_trans (le_max_right (|q 0|) (|q 1|)) h01) (by norm_num)
      · change |q 2| < 15 / 16; rw [h2]; norm_num

  
  have hVertU_eq : ∀ (v' : Fin K'.n) (q : R3),
      q ∈ closedCube3 1 →
      E_box₁ q = ι_ref (Pi.single v' 1) →
      cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' =
        cut2adUSurg c₁ σ_attach u_box q := by
    intro v' q hq hEq
    have hex : ∃ q' ∈ closedCube3 1, E_box₁ q' = ι_ref (Pi.single v' 1) := ⟨q, hq, hEq⟩
    dsimp only [cut2adVertU]
    rw [dif_pos hex]
    have hSpec := Classical.choose_spec hex
    have hq_eq : Classical.choose hex = q := hInj_E hSpec.1 hq (hSpec.2.trans hEq.symm)
    rw [hq_eq]

  have hUSurg_at_1516 : ∀ q : R3, cubeNorm3 q = 15 / 16 →
      cut2adUSurg c₁ σ_attach u_box q = u_box q := by
    intro q hcn
    have hlam : cut2adLam q = 1 := by
      dsimp only [cut2adLam]
      rw [hcn]
      norm_num
    dsimp only [cut2adUSurg]
    rw [hlam]
    ring

  
  have hConvIoo : ∀ {lam a b lo hi : ℝ},
      0 ≤ lam → lam ≤ 1 → (lo < a ∧ a < hi) → (lo < b ∧ b < hi) →
      lo < (1 - lam) * a + lam * b ∧ (1 - lam) * a + lam * b < hi := by
    intro lam a b lo hi h0 h1 ha hb
    rcases eq_or_lt_of_le h0 with rfl | h0_pos
    · simp [ha]
    · have h1m : 0 ≤ 1 - lam := by linarith
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (le_of_lt ha.1) h1m,
                          mul_lt_mul_of_pos_left hb.1 h0_pos],
             by linarith [mul_le_mul_of_nonneg_left (le_of_lt ha.2) h1m,
                          mul_lt_mul_of_pos_left hb.2 h0_pos]⟩

  have hX0Prime_iff_m0 : ∀ (v' : Fin K'.n) (q : R3),
      q ∈ closedCube3 1 →
      E_box₁ q = ι_ref (Pi.single v' 1) →
      (v' ∈ X₀' ↔ min (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4) = 0) := by
    intro v' q hq hEq
    have hMem_iff : ∀ P : R3 → Prop,
        (E_box₁ q ∈ E_box₁ '' {x : R3 | x ∈ closedCube3 1 ∧ P x}) ↔ P q := by
      intro P
      constructor
      · rintro ⟨x, ⟨hx1, hPx⟩, hxEq⟩
        have hxq : x = q := hInj_E hx1 hq hxEq
        rwa [← hxq]
      · intro hPq
        exact ⟨q, ⟨hq, hPq⟩, rfl⟩
    have hMem_Sall : E_box₁ q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4 := hE_Sall q hq
    have hv_iff : v' ∈ X₀' ↔
        ((E_box₁ q ∈ S_all ∧
          E_box₁ q ∉ E_box₁ '' {x : R3 | x ∈ closedCube3 1 ∧
            max (|x 0|) (|x 1|) = 3 / 4 ∧ |x 2| < 3 / 4}) ∨
         E_box₁ q ∈ E_box₁ '' {x : R3 | x ∈ closedCube3 1 ∧
            max (|x 0|) (|x 1|) ≤ 3 / 4 ∧ (x 2 = -(3 / 4 : ℝ) ∨ x 2 = (3 / 4 : ℝ))}) := by
      dsimp only [X₀', cut2adX0Prime, S_all]
      rw [Finset.mem_filter, ← hEq]
      simp only [Finset.mem_univ, true_and]
    rw [hv_iff, hMem_Sall,
        hMem_iff (fun x => max (|x 0|) (|x 1|) = 3 / 4 ∧ |x 2| < 3 / 4),
        hMem_iff (fun x => max (|x 0|) (|x 1|) ≤ 3 / 4 ∧ (x 2 = -(3 / 4 : ℝ) ∨ x 2 = (3 / 4 : ℝ)))]
    have hAbs2 : (q 2 = -(3 / 4 : ℝ) ∨ q 2 = (3 / 4 : ℝ)) ↔ |q 2| = 3 / 4 := by
      rw [or_comm]
      exact (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4)).symm
    rw [hAbs2]
    let r_xy := max (|q 0|) (|q 1|)
    change ((r_xy = 3 / 4 ∧ ¬ (r_xy = 3 / 4 ∧ |q 2| < 3 / 4)) ∨ (r_xy ≤ 3 / 4 ∧ |q 2| = 3 / 4)) ↔
      min (3 / 4 - r_xy) (|q 2| - 3 / 4) = 0
    constructor
    · rintro (⟨hr, hnot⟩ | ⟨hr, hz⟩)
      · have hz_ge : 3 / 4 ≤ |q 2| := not_lt.mp (fun hlt => hnot ⟨hr, hlt⟩)
        rw [hr, sub_self]
        exact min_eq_left (by linarith)
      · rw [hz, sub_self]
        exact min_eq_right (by linarith)
    · intro hm0
      rcases le_total (3 / 4 - r_xy) (|q 2| - 3 / 4) with hle | hle
      · have h1 : 3 / 4 - r_xy = 0 := by linarith [min_eq_left hle]
        have hr : r_xy = 3 / 4 := by linarith
        exact Or.inl ⟨hr, fun ⟨_, hlt⟩ => by linarith⟩
      · have h1 : |q 2| - 3 / 4 = 0 := by linarith [min_eq_right hle]
        exact Or.inr ⟨by linarith, by linarith⟩

  have hUSurg_law : ∀ q ∈ closedCube3 1,
      let m := min (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4)
      (m = 0 → cut2adUSurg c₁ σ_attach u_box q = c₁) ∧
      (m < 0 → -(1 / 8 : ℝ) < σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) ∧
        σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) < 0) ∧
      (0 < m → 0 < σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) ∧
        σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) < 1) := by
    intro q hq m
    have hσ_sq : σ_attach * σ_attach = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
    let lam := cut2adLam q
    have hlam0 : 0 ≤ lam := le_max_left _ _
    have hlam1 : lam ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hlam_zero : cubeNorm3 q ≤ 7 / 8 → lam = 0 := by
      intro hcn
      dsimp only [lam, cut2adLam]
      have hmin : min 1 (16 * (cubeNorm3 q - 7 / 8)) = 16 * (cubeNorm3 q - 7 / 8) :=
        min_eq_right (by linarith)
      rw [hmin]
      exact max_eq_left (by linarith)
    have hdiff : σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) =
        (1 - lam) * (m / 32) + lam * (σ_attach * (u_box q - c₁)) := by
      change σ_attach * (((1 - lam) * (c₁ + σ_attach * (1 / 32 : ℝ) * m) + lam * u_box q) - c₁) = _
      calc σ_attach * (((1 - lam) * (c₁ + σ_attach * (1 / 32 : ℝ) * m) + lam * u_box q) - c₁)
          = (1 - lam) * ((σ_attach * σ_attach) * (m / 32)) + lam * (σ_attach * (u_box q - c₁)) := by ring
        _ = (1 - lam) * (m / 32) + lam * (σ_attach * (u_box q - c₁)) := by rw [hσ_sq, one_mul]
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2
    have hr_le1 : max (|q 0|) (|q 1|) ≤ 1 := max_le hq0 hq1
    have hz_nonneg : 0 ≤ |q 2| := abs_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · intro hm0
      rcases le_total (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4) with hle | hle
      · have h1 : 3 / 4 - max (|q 0|) (|q 1|) = 0 := by
          have := min_eq_left hle; dsimp only [m] at hm0; linarith
        have hu := hubox_eq q hq (by linarith)
        have hprod : σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) = 0 := by
          rw [hdiff, hm0, hu]; ring
        have hsub0 : cut2adUSurg c₁ σ_attach u_box q - c₁ = 0 := by
          calc cut2adUSurg c₁ σ_attach u_box q - c₁
              = (σ_attach * σ_attach) * (cut2adUSurg c₁ σ_attach u_box q - c₁) := by rw [hσ_sq, one_mul]
            _ = σ_attach * (σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁)) := by ring
            _ = 0 := by rw [hprod, mul_zero]
        linarith
      · have h1 : |q 2| - 3 / 4 = 0 := by
          have := min_eq_right hle; dsimp only [m] at hm0; linarith
        have hcn : cubeNorm3 q ≤ 7 / 8 := by
          dsimp only [cubeNorm3]
          exact max_le (by linarith) (by linarith)
        have hl0 := hlam_zero hcn
        have hprod : σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁) = 0 := by
          rw [hdiff, hl0, hm0]; ring
        have hsub0 : cut2adUSurg c₁ σ_attach u_box q - c₁ = 0 := by
          calc cut2adUSurg c₁ σ_attach u_box q - c₁
              = (σ_attach * σ_attach) * (cut2adUSurg c₁ σ_attach u_box q - c₁) := by rw [hσ_sq, one_mul]
            _ = σ_attach * (σ_attach * (cut2adUSurg c₁ σ_attach u_box q - c₁)) := by ring
            _ = 0 := by rw [hprod, mul_zero]
        linarith
    · intro hm_neg
      have hm_lo : -(3 / 4 : ℝ) ≤ m := le_min (by linarith) (by linarith)
      rcases le_or_gt (max (|q 0|) (|q 1|)) (3 / 4) with hr_le | hr_gt
      · have hz_lt : |q 2| < 3 / 4 := by
          by_contra hge
          have hm_nonneg : 0 ≤ m := le_min (by linarith) (by linarith)
          linarith
        have hcn : cubeNorm3 q ≤ 7 / 8 := by
          dsimp only [cubeNorm3]
          exact max_le (by linarith) (by linarith)
        rw [hdiff, hlam_zero hcn]
        exact ⟨by linarith, by linarith⟩
      · rw [hdiff]
        exact hConvIoo hlam0 hlam1 ⟨by linarith, by linarith⟩ (hubox_out q hq hr_gt)
    · intro hm_pos
      have h1 : 0 < 3 / 4 - max (|q 0|) (|q 1|) := lt_of_lt_of_le hm_pos (min_le_left _ _)
      have hm_hi : m ≤ 1 / 4 := le_trans (min_le_right _ _) (by linarith)
      rw [hdiff]
      exact hConvIoo hlam0 hlam1 ⟨by linarith, by linarith⟩ (hubox_in q hq (by linarith))

  
  have hSeam_sum : ∀ (s' : Finset (Fin K'.n)) (w : Fin K'.n → ℝ) (H : PolyCell3),
      w ∈ zhSimplexCarrier K'.n s' →
      H ∈ cells_E₁ →
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      B_H (ι_ref w) ∈ polyCellSet H →
      (∀ v' ∈ s',
        B_H (ι_ref (Pi.single v' 1)) ∈ polyCellSet H ∧
        cubeNorm3 (B_H (ι_ref (Pi.single v' 1))) = 15 / 16 ∧
        E_box₁ (B_H (ι_ref (Pi.single v' 1))) = ι_ref (Pi.single v' 1)) →
      (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') =
        u_box (B_H (ι_ref w)) := by
    intro s' w H hw_s' hH B_H hBw_H hv'_props
    obtain ⟨hsum_s', hw_eq_s'⟩ := hSimp_decomp hw_s'
    obtain ⟨U_H, hUH_eq⟩ := (hCellInv H hH).2.2.2
    have hsum_restrict : (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') =
        ∑ v' ∈ s', w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s') fun v' _ hv' => ?_
      rw [hw_s'.2.2 v' hv', zero_mul]
    rw [hsum_restrict]
    have hterm_eq : ∀ v' ∈ s',
        w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' =
          w v' • U_H (B_H (ι_ref (Pi.single v' 1))) := by
      intro v' hv'
      obtain ⟨hq_H, hq_cn, hq_E⟩ := hv'_props v' hv'
      have hq_1 : B_H (ι_ref (Pi.single v' 1)) ∈ closedCube3 1 := hCell_sub_cube1 hH hq_H
      rw [hVertU_eq v' _ hq_1 hq_E, hUSurg_at_1516 _ hq_cn, hUH_eq hq_H, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm_eq]
    let F_aff : (Fin K'.n → ℝ) →ᵃ[ℝ] ℝ := U_H.comp (B_H.comp ι_ref.toAffineMap)
    have hF_sum := hAff_sum F_aff s' w (fun v' => Pi.single v' (1 : ℝ)) hsum_s'
    change ∑ v' ∈ s', w v' • F_aff (Pi.single v' 1) = u_box (B_H (ι_ref w))
    rw [← hF_sum, ← hw_eq_s']
    exact (hUH_eq hBw_H).symm

  
  have hPsi_Aout : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t' ∈ K'.tets →
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z ∈ E_box₁ '' closedCube3 (15 / 16) →
        ∃ s' ⊆ zhTetFinset t', z ∈ zhSimplexCarrier K'.n s' ∧
          ∃ H ∈ cells_E₁,
            let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
            ∀ w ∈ zhSimplexCarrier K'.n s',
              B_H (ι_ref w) ∈ polyCellSet H ∧
              cubeNorm3 (B_H (ι_ref w)) = 15 / 16 ∧
              E_box₁ (B_H (ι_ref w)) = ι_ref w) →
      ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), ψ_K' z = ψ_K₁ (ι_ref z) := by
    intro t' _ hAout z hz
    dsimp only [ψ_K', cut2adPsiPrime]
    by_cases hz_in : ι_ref z ∈ E_box₁ '' closedCube3 (15 / 16)
    · rw [if_pos hz_in]
      obtain ⟨s', _, hz_s', H, hH, hH_props⟩ := hAout z hz hz_in
      have hz_p := hH_props z hz_s'
      have hSum := hSeam_sum s' z H hz_s' hH hz_p.1
        (fun v' hv' => hH_props (Pi.single v' 1) (hSingle_in_simp hv'))
      rw [hSum, ← hψ1_ubox _ (hCell_sub_cube1 hH hz_p.1), hz_p.2.2]
    · rw [if_neg hz_in]

  
  
  
  have hCarr_K' : ι_K' '' K'.carrier = ι₁_ext '' M₁_ext.carrier := by
    rw [hComp_fn, Set.image_comp, hCarr_ref, hCarr_K1]

  have hImg_Tm' : ι_K' '' T_K'_m = ι₁_ext '' T'_minus := by
    rw [hComp_fn, Set.image_comp, hImg_Tm_ref, hImg_Tm1]

  have hImg_Tp' : ι_K' '' T_K'_p = ι₁_ext '' T'_plus := by
    rw [hComp_fn, Set.image_comp, hImg_Tp_ref, hImg_Tp1]

  have hParTet_K' : ∀ t' ∈ K'.tets, ∃ t₁ ∈ M₁_ext.tets,
      ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁) := by
    intro t' ht'
    obtain ⟨t, ht, hSub_ref⟩ := hParTet_ref t' ht'
    obtain ⟨t₁, ht₁, hSub_K1⟩ := hParTet_K1 t ht
    refine ⟨t₁, ht₁, ?_⟩
    rw [hComp_fn, Set.image_comp]
    exact Set.Subset.trans (Set.image_mono hSub_ref) hSub_K1

  have hSafe_K' : ∃ α_safe : ℝ,
      r₃ < α_safe ∧ α_safe < 1 / 2 ∧
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) ∧
      ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
        Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe) := by
    refine ⟨α_mid, hα_lo, hα_hi, hDisj_X1_α, ?_⟩
    intro t' ht' ⟨v₀, hv₀⟩
    rcases Finset.mem_inter.mp hv₀ with ⟨hv₀_t', hv₀_X0'⟩
    have hv₀_union : (zhTetFinset t' ∩ (X₀_ref ∪ X₀')).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t', Finset.mem_union_right _ hv₀_X0'⟩⟩
    have hDiam := hCF_diam_X t' ht' hv₀_union
    have hw_act_mem : ι_ref (Pi.single v₀ 1) ∈ S_all ∪ (E_box₁ '' closedCube3 1) := by
      have hv_f := (Finset.mem_filter.mp hv₀_X0').2
      rcases hv_f with ⟨hS, _⟩ | ⟨q, ⟨hq1, _⟩, hEq⟩
      · exact Or.inl hS
      · exact Or.inr ⟨q, hq1, hEq⟩
    rw [Set.disjoint_left]
    rintro z_sh ⟨w, hw, rfl⟩ hz_sh
    obtain ⟨hsum_w, hw_eq⟩ := hSimp_decomp hw
    have hw_dist : dist (ι_K' w) (ι_K' (Pi.single v₀ 1)) < δ_surg := by
      have hex_pos : ∃ u₁ ∈ zhTetFinset t', 0 < w u₁ := by
        by_contra hAll
        push_neg at hAll
        have h0 : ∑ u ∈ zhTetFinset t', w u = 0 :=
          Finset.sum_eq_zero fun u hu => le_antisymm (hAll u hu) (hw.1 u)
        linarith
      obtain ⟨u₁, hu₁_s, hu₁_pos⟩ := hex_pos
      have hdiff : ι_K' w - ι_K' (Pi.single v₀ 1) =
          ∑ u ∈ zhTetFinset t', w u • (ι_K' (Pi.single u 1) - ι_K' (Pi.single v₀ 1)) := by
        conv_lhs => rw [hw_eq, map_sum]
        have hz : ι_K' (Pi.single v₀ 1) = ∑ u ∈ zhTetFinset t', w u • ι_K' (Pi.single v₀ 1) := by
          rw [← Finset.sum_smul, hsum_w, one_smul]
        conv_lhs => rhs; rw [hz]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [ι_K'.map_smul, smul_sub]
      rw [dist_eq_norm, hdiff]
      calc ‖∑ u ∈ zhTetFinset t', w u • (ι_K' (Pi.single u 1) - ι_K' (Pi.single v₀ 1))‖
          ≤ ∑ u ∈ zhTetFinset t', ‖w u • (ι_K' (Pi.single u 1) - ι_K' (Pi.single v₀ 1))‖ :=
            norm_sum_le _ _
        _ = ∑ u ∈ zhTetFinset t', w u * dist (ι_K' (Pi.single u 1)) (ι_K' (Pi.single v₀ 1)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hw.1 u), dist_eq_norm]
        _ < ∑ u ∈ zhTetFinset t', w u * δ_surg := by
            refine Finset.sum_lt_sum (fun u hu => ?_) ⟨u₁, hu₁_s, ?_⟩
            · exact mul_le_mul_of_nonneg_left (le_of_lt (hDiam u hu v₀ hv₀_t').2) (hw.1 u)
            · exact mul_lt_mul_of_pos_left (hDiam u₁ hu₁_s v₀ hv₀_t').2 hu₁_pos
        _ = δ_surg := by rw [← Finset.sum_mul, hsum_w, one_mul]
    have hge := hDist_sh (ι_ref (Pi.single v₀ 1)) hw_act_mem (ι_K' w) hz_sh
    rw [← hComp_ι (Pi.single v₀ 1), dist_comm] at hge
    linarith

  have hCont_ref : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
  have hMaps_ref : Set.MapsTo ι_ref K'.carrier K₁.carrier := by
    intro w hw; rw [← hCarr_ref]; exact ⟨w, hw, rfl⟩

  have hCont_y2' : ContinuousOn (y₂_K₁ ∘ ι_ref) K'.carrier :=
    hCont_y21.comp hCont_ref.continuousOn hMaps_ref

  have hy2'_φ1 : ∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier,
      ι_K' w = ι₁_ext w₁ → (y₂_K₁ ∘ ι_ref) w = (φ₁ w₁).2.2 := by
    intro w hw w₁ hw₁ hEq
    refine hy21_φ1 (ι_ref w) (hMaps_ref hw) w₁ hw₁ ?_
    rwa [← hComp_ι w]

  have hNotIn1516_of_bdry : ∀ w ∈ T_K'_m ∪ T_K'_p,
      ι_ref w ∉ E_box₁ '' closedCube3 (15 / 16) := by
    intro w hw hIn
    have hw_bdry : w ∈ K'.bdryCarrier := by rw [hBdry_K']; exact Or.inl hw
    have href_bdry : ι_ref w ∈ K₁.bdryCarrier := by
      rw [← hBdryCarr_ref]; exact ⟨w, hw_bdry, rfl⟩
    have href_in1 : ι_ref w ∈ E_box₁ '' closedCube3 1 := Set.image_mono hSub_1516_1 hIn
    exact (hSub_E_int href_in1).2 href_bdry

  have hSlab_m' : ∀ w ∈ T_K'_m,
      (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ_K' w, (y₂_K₁ ∘ ι_ref) w)) = g'₁_slab (ι_K' w) := by
    intro w hw
    have hnot := hNotIn1516_of_bdry w (Or.inl hw)
    have hψ : ψ_K' w = ψ_K₁ (ι_ref w) := if_neg hnot
    have href_m : ι_ref w ∈ T_K₁_m := by rw [← hImg_Tm_ref]; exact ⟨w, hw, rfl⟩
    rw [hψ, hComp_ι w]
    exact hSlab_m1 (ι_ref w) href_m

  have hSlab_p' : ∀ w ∈ T_K'_p,
      (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ_K' w, (y₂_K₁ ∘ ι_ref) w)) = g'₁_slab (ι_K' w) := by
    intro w hw
    have hnot := hNotIn1516_of_bdry w (Or.inr hw)
    have hψ : ψ_K' w = ψ_K₁ (ι_ref w) := if_neg hnot
    have href_p : ι_ref w ∈ T_K₁_p := by rw [← hImg_Tp_ref]; exact ⟨w, hw, rfl⟩
    rw [hψ, hComp_ι w]
    exact hSlab_p1 (ι_ref w) href_p

  have hψ'_r3 : ∀ w ∈ K'.carrier,
      ι_K' w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → ψ_K' w = 0 := by
    intro w hw hIn_r3
    have hnot : ι_ref w ∉ E_box₁ '' closedCube3 (15 / 16) := by
      intro hIn
      have hIn1 : ι_K₁ (ι_ref w) ∈ ι_K₁ '' (E_box₁ '' closedCube3 1) :=
        ⟨ι_ref w, Set.image_mono hSub_1516_1 hIn, rfl⟩
      rw [← hComp_ι w] at hIn1
      exact Set.disjoint_left.mp hDisj_E_r3 hIn1 hIn_r3
    have hψ : ψ_K' w = ψ_K₁ (ι_ref w) := if_neg hnot
    rw [hψ]
    exact hψ1_r3 (ι_ref w) (hMaps_ref hw) (by rwa [← hComp_ι w])

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hComp_cube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    have hCl : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) hCl ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := fun i => by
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
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hComp_man : ∀ M : ZHCombMan3, IsCompact M.carrier := by
    intro M
    have hComp_simp : ∀ s : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin M.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier M.n s) := by
        have hEq_s : zhSimplexCarrier M.n s =
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M.n → ℝ | (∑ i : Fin M.n, w i) = 1} ∩
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq_i]; exact isClosed_univ
        · have hEq_i : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s fun w hw i _ => ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M.n, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : M.carrier =
        ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  
  let Img_E : Set (Fin K₁.n → ℝ) := E_box₁ '' closedCube3 1
  haveI : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp (hComp_cube 1)
  let e_E : ↥(closedCube3 1) ≃ ↥Img_E :=
    Equiv.ofBijective
      (fun q => ⟨E_box₁ q.1, ⟨q.1, q.2, rfl⟩⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInj_E q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, q, hq, hEq⟩ => ⟨⟨q, hq⟩, Subtype.ext hEq⟩⟩
  have hCont_eE : Continuous ⇑e_E :=
    (continuousOn_iff_continuous_domRestrict.mp hCont_E).subtype_mk (fun q => ⟨q.1, q.2, rfl⟩)
  have hCont_eE_symm : Continuous ⇑e_E.symm :=
    hCont_eE.continuous_symm_of_equiv_compact_to_t2
  let E_inv : (Fin K₁.n → ℝ) → R3 := fun z =>
    if hz : z ∈ Img_E then (e_E.symm ⟨z, hz⟩).1 else 0
  have hCont_Einv : ContinuousOn E_inv Img_E := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : Img_E.domRestrict E_inv = fun z : ↥Img_E => (e_E.symm z).1 := by
      funext ⟨z, hz⟩
      change (if hz' : z ∈ Img_E then (e_E.symm ⟨z, hz'⟩).1 else 0) = (e_E.symm ⟨z, hz⟩).1
      exact dif_pos hz
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eE_symm
  have hMaps_Einv : Set.MapsTo E_inv Img_E (closedCube3 1) := by
    intro z hz; dsimp only [E_inv]; rw [dif_pos hz]; exact (e_E.symm ⟨z, hz⟩).2
  have hRight_Einv : ∀ z ∈ Img_E, E_box₁ (E_inv z) = z := by
    intro z hz; dsimp only [E_inv]; rw [dif_pos hz]
    exact Subtype.ext_iff.mp (e_E.apply_symm_apply ⟨z, hz⟩)
  have hLeft_Einv : ∀ q ∈ closedCube3 1, E_inv (E_box₁ q) = q := by
    intro q hq
    have hz : E_box₁ q ∈ Img_E := ⟨q, hq, rfl⟩
    exact hInj_E (hMaps_Einv hz) hq (hRight_Einv (E_box₁ q) hz)

  
  haveI : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp (hComp_man K')
  let e_ref : ↥K'.carrier ≃ ↥K₁.carrier :=
    Equiv.ofBijective
      (fun w => ⟨ι_ref w.1, hMaps_ref w.2⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ref w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨z, hz⟩ => by
         rw [← hCarr_ref] at hz
         rcases hz with ⟨w, hw, rfl⟩
         exact ⟨⟨w, hw⟩, rfl⟩⟩
  have hCont_eref : Continuous ⇑e_ref :=
    (hCont_ref.comp continuous_subtype_val).subtype_mk (fun w => hMaps_ref w.2)
  have hCont_eref_symm : Continuous ⇑e_ref.symm :=
    hCont_eref.continuous_symm_of_equiv_compact_to_t2
  let j_ref_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
    if hz : z ∈ K₁.carrier then (e_ref.symm ⟨z, hz⟩).1 else 0
  have hCont_jref : ContinuousOn j_ref_inv K₁.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K₁.carrier.domRestrict j_ref_inv = fun z : ↥K₁.carrier => (e_ref.symm z).1 := by
      funext ⟨z, hz⟩
      change (if hz' : z ∈ K₁.carrier then (e_ref.symm ⟨z, hz'⟩).1 else 0) = (e_ref.symm ⟨z, hz⟩).1
      exact dif_pos hz
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eref_symm
  have hMaps_jref : Set.MapsTo j_ref_inv K₁.carrier K'.carrier := by
    intro z hz; dsimp only [j_ref_inv]; rw [dif_pos hz]; exact (e_ref.symm ⟨z, hz⟩).2
  have hRight_jref : ∀ z ∈ K₁.carrier, ι_ref (j_ref_inv z) = z := by
    intro z hz; dsimp only [j_ref_inv]; rw [dif_pos hz]
    exact Subtype.ext_iff.mp (e_ref.apply_symm_apply ⟨z, hz⟩)
  have hLeft_jref : ∀ w ∈ K'.carrier, j_ref_inv (ι_ref w) = w := by
    intro w hw
    have hz : ι_ref w ∈ K₁.carrier := hMaps_ref hw
    exact hInj_ref (hMaps_jref hz) hw (hRight_jref (ι_ref w) hz)

  
  let C_in : Set (Fin K'.n → ℝ) := K'.carrier ∩ ι_ref ⁻¹' (E_box₁ '' closedCube3 (15 / 16))
  let F_out₁ : Set (Fin K₁.n → ℝ) := K₁.carrier \ (E_box₁ '' openCube3 (15 / 16))
  let C_out : Set (Fin K'.n → ℝ) := K'.carrier ∩ ι_ref ⁻¹' F_out₁

  have hCl_K' : IsClosed K'.carrier := (hComp_man K').isClosed
  have hCl_K1 : IsClosed K₁.carrier := (hComp_man K₁).isClosed

  have hCl_Cin : IsClosed C_in := by
    have hComp_img : IsCompact (E_box₁ '' closedCube3 (15 / 16)) :=
      (hComp_cube (15 / 16)).image_of_continuousOn (hCont_E.mono hSub_1516_1)
    exact hCl_K'.inter (hComp_img.isClosed.preimage hCont_ref)

  have hCl_Fout1 : IsClosed F_out₁ := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro w₀ hw₀
    by_cases hw_K1 : w₀ ∈ K₁.carrier
    · have hw_in_open : w₀ ∈ E_box₁ '' openCube3 (15 / 16) := by
        by_contra hnot
        exact hw₀ ⟨hw_K1, hnot⟩
      obtain ⟨r, hr, hBall⟩ := hOpen_E1516 w₀ hw_in_open
      refine ⟨r, hr, fun w hw hF => ?_⟩
      rw [Metric.mem_ball] at hw
      exact hF.2 (hBall w hF.1 hw)
    · obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hCl_K1.isOpen_compl w₀ hw_K1
      exact ⟨r, hr, fun w hw hF => hBall hw hF.1⟩

  have hCl_Cout : IsClosed C_out := hCl_K'.inter (hCl_Fout1.preimage hCont_ref)

  have hUnion_Cin_Cout : C_in ∪ C_out = K'.carrier := by
    ext w
    constructor
    · rintro (hw | hw) <;> exact hw.1
    · intro hw
      by_cases ho : ι_ref w ∈ E_box₁ '' openCube3 (15 / 16)
      · exact Or.inl ⟨hw, Set.image_mono hOpen_sub_closed ho⟩
      · exact Or.inr ⟨hw, hMaps_ref hw, ho⟩

  
  have hSeam_Cin_Cout : ∀ w ∈ C_in ∩ C_out,
      (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') =
        u_box (E_inv (ι_ref w)) := by
    rintro w ⟨⟨hw_carr, hw_in1516⟩, ⟨_, _, hw_not_open⟩⟩
    rcases hw_carr with ⟨t', ht', hw_t'⟩
    rcases hCF_dich t' ht' with ⟨_, H, hH, hH_in, _⟩ | ⟨_, hAout⟩
    · let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      obtain ⟨⟨hqw_H, hqw_cl⟩, hqw_E⟩ := hH_in w hw_t'
      have hqw_not_open : B_H (ι_ref w) ∉ openCube3 (15 / 16) :=
        fun ho => hw_not_open ⟨B_H (ι_ref w), ho, hqw_E⟩
      have hex_i0 : ∃ i₀ : Fin 3, |B_H (ι_ref w) i₀| = 15 / 16 := by
        simp only [openCube3, Set.mem_setOf_eq, not_forall, not_lt] at hqw_not_open
        obtain ⟨i₀, hi₀_ge⟩ := hqw_not_open
        exact ⟨i₀, le_antisymm (hqw_cl i₀) hi₀_ge⟩
      obtain ⟨i₀, hi₀_eq⟩ := hex_i0
      let s' : Finset (Fin K'.n) := (zhTetFinset t').filter (fun v' => 0 < w v')
      have hs'_sub : s' ⊆ zhTetFinset t' := Finset.filter_subset _ _
      have hw_s' : w ∈ zhSimplexCarrier K'.n s' := by
        refine ⟨hw_t'.1, hw_t'.2.1, fun v' hv' => ?_⟩
        by_cases hv'_t : v' ∈ zhTetFinset t'
        · have hnot_pos : ¬ (0 < w v') := fun hp => hv' (Finset.mem_filter.mpr ⟨hv'_t, hp⟩)
          linarith [hw_t'.1 v']
        · exact hw_t'.2.2 v' hv'_t
      obtain ⟨hsum_s', hw_eq_s'⟩ := hSimp_decomp hw_s'
      have hqw_comb : B_H (ι_ref w) = ∑ v' ∈ s', w v' • B_H (ι_ref (Pi.single v' 1)) := by
        let G_aff : (Fin K'.n → ℝ) →ᵃ[ℝ] R3 := B_H.comp ι_ref.toAffineMap
        have hG := hAff_sum G_aff s' w (fun v' => Pi.single v' (1 : ℝ)) hsum_s'
        simpa only [G_aff, AffineMap.comp_apply, LinearMap.coe_toAffineMap, ← hw_eq_s'] using hG
      have hqw_coord : B_H (ι_ref w) i₀ = ∑ v' ∈ s', w v' * (B_H (ι_ref (Pi.single v' 1)) i₀) := by
        rw [hqw_comb]
        have hsum_lp : ∀ (g : Fin K'.n → R3), (∑ v' ∈ s', g v') i₀ = ∑ v' ∈ s', g v' i₀ := by
          intro g
          induction s' using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
        rw [hsum_lp]
        refine Finset.sum_congr rfl fun v' _ => ?_
        simp [PiLp.smul_apply, smul_eq_mul]
      have hv'_cn : ∀ v' ∈ s', cubeNorm3 (B_H (ι_ref (Pi.single v' 1))) = 15 / 16 := by
        intro v' hv'
        have hv'_t : v' ∈ zhTetFinset t' := hs'_sub hv'
        have hv'_pos : 0 < w v' := (Finset.mem_filter.mp hv').2
        have hqv'_cl : B_H (ι_ref (Pi.single v' 1)) ∈ closedCube3 (15 / 16) :=
          (hH_in (Pi.single v' 1) (hSingle_in_simp hv'_t)).1.2
        have hcn_le : cubeNorm3 (B_H (ι_ref (Pi.single v' 1))) ≤ 15 / 16 :=
          max_le (max_le (hqv'_cl 0) (hqv'_cl 1)) (hqv'_cl 2)
        have habs_eq : |B_H (ι_ref (Pi.single v' 1)) i₀| = 15 / 16 := by
          by_contra hne
          have hlt : |B_H (ι_ref (Pi.single v' 1)) i₀| < 15 / 16 :=
            lt_of_le_of_ne (hqv'_cl i₀) hne
          have h1 : (15 / 16 : ℝ) ≤ ∑ u ∈ s', w u * |B_H (ι_ref (Pi.single u 1)) i₀| := by
            calc (15 / 16 : ℝ) = |B_H (ι_ref w) i₀| := hi₀_eq.symm
              _ = |∑ u ∈ s', w u * (B_H (ι_ref (Pi.single u 1)) i₀)| := by rw [hqw_coord]
              _ ≤ ∑ u ∈ s', |w u * (B_H (ι_ref (Pi.single u 1)) i₀)| :=
                  Finset.abs_sum_le_sum_abs _ s'
              _ = ∑ u ∈ s', w u * |B_H (ι_ref (Pi.single u 1)) i₀| := by
                  refine Finset.sum_congr rfl fun u hu => ?_
                  rw [abs_mul, abs_of_nonneg (hw_s'.1 u)]
          have h2 : ∑ u ∈ s', w u * |B_H (ι_ref (Pi.single u 1)) i₀| <
              ∑ u ∈ s', w u * (15 / 16 : ℝ) := by
            refine Finset.sum_lt_sum (fun u hu => ?_) ⟨v', hv', ?_⟩
            · exact mul_le_mul_of_nonneg_left
                ((hH_in (Pi.single u 1) (hSingle_in_simp (hs'_sub hu))).1.2 i₀) (hw_s'.1 u)
            · exact mul_lt_mul_of_pos_left hlt hv'_pos
          rw [← Finset.sum_mul, hsum_s', one_mul] at h2
          linarith
        have hcn_ge : 15 / 16 ≤ cubeNorm3 (B_H (ι_ref (Pi.single v' 1))) := by
          let qv := B_H (ι_ref (Pi.single v' 1))
          change 15 / 16 ≤ max (max (|qv 0|) (|qv 1|)) (|qv 2|)
          rcases hFin3 i₀ with rfl | rfl | rfl
          · rw [← habs_eq]; exact (le_max_left (|qv 0|) (|qv 1|)).trans (le_max_left _ _)
          · rw [← habs_eq]; exact (le_max_right (|qv 0|) (|qv 1|)).trans (le_max_left _ _)
          · rw [← habs_eq]; exact le_max_right _ _
        exact le_antisymm hcn_le hcn_ge
      have hSum := hSeam_sum s' w H hw_s' hH hqw_H fun v' hv' => by
        have hv'_p := hH_in (Pi.single v' 1) (hSingle_in_simp (hs'_sub hv'))
        exact ⟨hv'_p.1.1, hv'_cn v' hv', hv'_p.2⟩
      have hEinv_eq : E_inv (ι_ref w) = B_H (ι_ref w) := by
        conv_lhs => rw [← hqw_E]
        exact hLeft_Einv _ (hCell_sub_cube1 hH hqw_H)
      rw [hSum, hEinv_eq]
    · obtain ⟨s', _, hw_s', H, hH, hH_props⟩ := hAout w hw_t' hw_in1516
      have hw_p := hH_props w hw_s'
      have hSum := hSeam_sum s' w H hw_s' hH hw_p.1
        (fun v' hv' => hH_props (Pi.single v' 1) (hSingle_in_simp hv'))
      have hEinv_eq : E_inv (ι_ref w) = cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref w) := by
        conv_lhs => rw [← hw_p.2.2]
        exact hLeft_Einv _ (hCell_sub_cube1 hH hw_p.1)
      rw [hSum, hEinv_eq]

  
  let H_ψ : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := fun p =>
    if ι_ref p.2 ∈ E_box₁ '' closedCube3 (15 / 16) then
      QuotientAddGroup.mk
        ((1 - p.1) * u_box (E_inv (ι_ref p.2)) +
          p.1 * (∑ v' : Fin K'.n, p.2 v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v'))
    else
      ψ_K₁ (ι_ref p.2)

  have hCont_Hψ : ContinuousOn H_ψ (Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier) := by
    have hDomEq : Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier =
        (Set.Icc (0 : ℝ) 1 ×ˢ C_in) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ C_out) := by
      rw [← Set.prod_union, hUnion_Cin_Cout]
    rw [hDomEq]
    have hCl1 : IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ C_in) := isClosed_Icc.prod hCl_Cin
    have hCl2 : IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ C_out) := isClosed_Icc.prod hCl_Cout
    let f_in : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := fun p =>
      QuotientAddGroup.mk
        ((1 - p.1) * u_box (E_inv (ι_ref p.2)) +
          p.1 * (∑ v' : Fin K'.n, p.2 v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v'))
    let f_out : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := fun p => ψ_K₁ (ι_ref p.2)
    have hCont_fin : ContinuousOn f_in (Set.Icc (0 : ℝ) 1 ×ˢ C_in) := by
      have hCont_ub_comp : ContinuousOn (fun p : ℝ × (Fin K'.n → ℝ) => u_box (E_inv (ι_ref p.2)))
          (Set.Icc (0 : ℝ) 1 ×ˢ C_in) := by
        refine hCont_ubox.comp (hCont_Einv.comp (hCont_ref.comp continuous_snd).continuousOn ?_) ?_
        · intro p hp; exact Set.image_mono hSub_1516_1 hp.2.2
        · intro p hp; exact hMaps_Einv (Set.image_mono hSub_1516_1 hp.2.2)
      have hCont_sum : Continuous (fun p : ℝ × (Fin K'.n → ℝ) =>
          ∑ v' : Fin K'.n, p.2 v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') :=
        continuous_finset_sum _ fun v' _ =>
          ((continuous_apply v').comp continuous_snd).mul continuous_const
      refine QuotientAddGroup.continuous_mk.comp_continuousOn ?_
      exact (((continuous_const.sub continuous_fst).continuousOn.mul hCont_ub_comp).add
        (continuous_fst.mul hCont_sum).continuousOn)
    have hEq_in : Set.EqOn H_ψ f_in (Set.Icc (0 : ℝ) 1 ×ˢ C_in) :=
      fun p hp => if_pos hp.2.2
    have hCont_fout : ContinuousOn f_out (Set.Icc (0 : ℝ) 1 ×ˢ C_out) :=
      hCont_ψ1.comp (hCont_ref.comp continuous_snd).continuousOn (fun p hp => hp.2.2.1)
    have hEq_out : Set.EqOn H_ψ f_out (Set.Icc (0 : ℝ) 1 ×ˢ C_out) := by
      intro p hp
      dsimp only [H_ψ, f_out]
      by_cases hIn : ι_ref p.2 ∈ E_box₁ '' closedCube3 (15 / 16)
      · rw [if_pos hIn]
        have hp_inter : p.2 ∈ C_in ∩ C_out := ⟨⟨hp.2.1, hIn⟩, hp.2⟩
        rw [hSeam_Cin_Cout p.2 hp_inter]
        have hcomb : (1 - p.1) * u_box (E_inv (ι_ref p.2)) +
            p.1 * u_box (E_inv (ι_ref p.2)) = u_box (E_inv (ι_ref p.2)) := by ring
        rw [hcomb]
        have hImg : ι_ref p.2 ∈ Img_E := Set.image_mono hSub_1516_1 hIn
        rw [← hψ1_ubox (E_inv (ι_ref p.2)) (hMaps_Einv hImg), hRight_Einv (ι_ref p.2) hImg]
      · rw [if_neg hIn]
    exact (hCont_fin.congr hEq_in).union_of_isClosed (hCont_fout.congr hEq_out) hCl1 hCl2

  have hHψ_0 : ∀ w : Fin K'.n → ℝ, H_ψ (0, w) = ψ_K₁ (ι_ref w) := by
    intro w
    dsimp only [H_ψ]
    by_cases hIn : ι_ref w ∈ E_box₁ '' closedCube3 (15 / 16)
    · rw [if_pos hIn]
      have hImg : ι_ref w ∈ Img_E := Set.image_mono hSub_1516_1 hIn
      have h0 : (1 - (0 : ℝ)) * u_box (E_inv (ι_ref w)) +
          (0 : ℝ) * (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') =
          u_box (E_inv (ι_ref w)) := by ring
      rw [h0, ← hψ1_ubox (E_inv (ι_ref w)) (hMaps_Einv hImg), hRight_Einv (ι_ref w) hImg]
    · rw [if_neg hIn]

  have hHψ_1 : ∀ w : Fin K'.n → ℝ, H_ψ (1, w) = ψ_K' w := by
    intro w
    dsimp only [H_ψ, ψ_K', cut2adPsiPrime]
    by_cases hIn : ι_ref w ∈ E_box₁ '' closedCube3 (15 / 16)
    · rw [if_pos hIn, if_pos hIn]
      congr 1; ring
    · rw [if_neg hIn, if_neg hIn]

  have hHψ_bdry : ∀ (s : ℝ), ∀ w ∈ T_K'_m ∪ T_K'_p, H_ψ (s, w) = ψ_K₁ (ι_ref w) :=
    fun _ w hw => if_neg (hNotIn1516_of_bdry w hw)

  
  have hCont_ψ' : ContinuousOn ψ_K' K'.carrier := by
    have hEq : ψ_K' = fun w => H_ψ (1, w) := funext fun w => (hHψ_1 w).symm
    rw [hEq]
    exact hCont_Hψ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨⟨by norm_num, by norm_num⟩, hw⟩)

  
  have hEx_GK' : ∃ G_K' : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ),
      ContinuousOn G_K' (Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier) ∧
      (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → G_K' (0, w) = (φ₁ w₁).2.1) ∧
      (∀ w ∈ K'.carrier, G_K' (1, w) = ψ_K' w) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ T_K'_m ∪ T_K'_p, G_K' (s, w) = ψ_K' w) := by
    let G_K' : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := fun p =>
      if p.1 ≤ 1 / 2 then G_K₁ (2 * p.1, ι_ref p.2) else H_ψ (2 * p.1 - 1, p.2)
    refine ⟨G_K', ?_, ?_, ?_, ?_⟩
    · have hSplit : Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier =
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ K'.carrier) ∪ (Set.Icc (1 / 2 : ℝ) 1 ×ˢ K'.carrier) := by
        rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
      rw [hSplit]
      have hCont1 : ContinuousOn G_K' (Set.Icc (0 : ℝ) (1 / 2) ×ˢ K'.carrier) := by
        let g₁ : ℝ × (Fin K'.n → ℝ) → ℝ × (Fin K₁.n → ℝ) := fun p => (2 * p.1, ι_ref p.2)
        have hCg₁ : Continuous g₁ :=
          (continuous_const.mul continuous_fst).prodMk (hCont_ref.comp continuous_snd)
        refine (hCont_GK1.comp hCg₁.continuousOn ?_).congr ?_
        · intro p hp
          exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hMaps_ref hp.2⟩
        · intro p hp; exact if_pos hp.1.2
      have hCont2 : ContinuousOn G_K' (Set.Icc (1 / 2 : ℝ) 1 ×ˢ K'.carrier) := by
        let g₂ : ℝ × (Fin K'.n → ℝ) → ℝ × (Fin K'.n → ℝ) := fun p => (2 * p.1 - 1, p.2)
        have hCg₂ : Continuous g₂ :=
          ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
        refine (hCont_Hψ.comp hCg₂.continuousOn ?_).congr ?_
        · intro p hp
          exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
        · intro p hp
          dsimp only [G_K', g₂, Function.comp_apply]
          by_cases hle : p.1 ≤ 1 / 2
          · have heq : p.1 = 1 / 2 := le_antisymm hle hp.1.1
            rw [if_pos hle, heq]
            norm_num
            rw [hGK1_1 (ι_ref p.2) (hMaps_ref hp.2), hHψ_0 p.2]
          · exact if_neg hle
      exact hCont1.union_of_isClosed hCont2
        (isClosed_Icc.prod hCl_K') (isClosed_Icc.prod hCl_K')
    · intro w hw w₁ hw₁ hEq
      dsimp only [G_K']
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
      exact hGK1_0 (ι_ref w) (hMaps_ref hw) w₁ hw₁ (by rwa [← hComp_ι w])
    · intro w _
      dsimp only [G_K']
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
      norm_num
      exact hHψ_1 w
    · intro s hs w hw
      have hψw : ψ_K' w = ψ_K₁ (ι_ref w) := if_neg (hNotIn1516_of_bdry w hw)
      dsimp only [G_K']
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle, hψw]
        have href_bdry : ι_ref w ∈ T_K₁_m ∪ T_K₁_p := by
          rcases hw with hm | hp
          · left; rw [← hImg_Tm_ref]; exact ⟨w, hm, rfl⟩
          · right; rw [← hImg_Tp_ref]; exact ⟨w, hp, rfl⟩
        exact hGK1_bdry (2 * s) ⟨by linarith [hs.1], by linarith⟩ (ι_ref w) href_bdry
      · rw [if_neg hle, hHψ_bdry _ w hw, hψw]

  
  have hRefl_K' : ∀ γ : ℝ → (Fin K'.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K'.carrier →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (ψ_K' (γ t), (y₂_K₁ ∘ ι_ref) (γ t))) →
      IsZHNullhomotopicLoopIn K'.carrier γ := by
    intro γ hCont_γ hClosed_γ hMaps_γ ⟨H_tor, p_tor, _, hCont_Htor, _, hPer_Htor, hEnds_Htor⟩
    have hNull_K1_tor : IsZHNullhomotopicLoopIn Set.univ
        (fun t => (ψ_K₁ ((ι_ref ∘ γ) t), y₂_K₁ ((ι_ref ∘ γ) t))) := by
      let H_tor₁ : ℝ × ℝ → wtTorus2 := fun p =>
        if p.1 ≤ 1 / 2 then (H_ψ (2 * p.1, γ p.2), y₂_K₁ (ι_ref (γ p.2)))
        else H_tor (2 * p.1 - 1, p.2)
      refine ⟨H_tor₁, p_tor, trivial, ?_, fun _ _ _ _ => trivial, ?_, ?_⟩
      · have hSplit : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
            (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) ∪
            (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
        rw [hSplit]
        have hCont1 : ContinuousOn H_tor₁ (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
          have hCont_fst_br : ContinuousOn (fun p : ℝ × ℝ => H_ψ (2 * p.1, γ p.2))
              (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
            refine hCont_Hψ.comp
              ((continuous_const.mul continuous_fst).continuousOn.prodMk
                (hCont_γ.comp continuous_snd.continuousOn (fun _ hp => hp.2))) ?_
            intro p hp
            exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hMaps_γ hp.2⟩
          have hCont_snd_br : ContinuousOn (fun p : ℝ × ℝ => y₂_K₁ (ι_ref (γ p.2)))
              (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
            hCont_y2'.comp (hCont_γ.comp continuous_snd.continuousOn (fun _ hp => hp.2))
              (fun _ hp => hMaps_γ hp.2)
          exact (hCont_fst_br.prodMk hCont_snd_br).congr fun p hp => if_pos hp.1.2
        have hCont2 : ContinuousOn H_tor₁ (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          let g₂_t : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1 - 1, p.2)
          have hCg₂_t : Continuous g₂_t :=
            ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
          refine (hCont_Htor.comp hCg₂_t.continuousOn ?_).congr ?_
          · intro p hp
            exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
          · intro p hp
            dsimp only [H_tor₁, g₂_t, Function.comp_apply]
            by_cases hle : p.1 ≤ 1 / 2
            · have heq : p.1 = 1 / 2 := le_antisymm hle hp.1.1
              rw [if_pos hle, heq]
              norm_num
              rw [hHψ_1 (γ p.2), (hEnds_Htor p.2 hp.2).1]
              rfl
            · exact if_neg hle
        exact hCont1.union_of_isClosed hCont2
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      · intro s hs
        dsimp only [H_tor₁]
        by_cases hle : s ≤ 1 / 2
        · rw [if_pos hle, if_pos hle, hClosed_γ]
        · rw [if_neg hle, if_neg hle]
          exact hPer_Htor (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      · intro t ht
        refine ⟨?_, ?_⟩
        · dsimp only [H_tor₁]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
          rw [hHψ_0 (γ t)]
        · dsimp only [H_tor₁]
          rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          norm_num
          exact (hEnds_Htor t ht).2
    obtain ⟨H_K₁, p₁, hp₁, hCont_HK1, hMaps_HK1, hPer_HK1, hEnds_HK1⟩ :=
      hRefl_K1 (ι_ref ∘ γ) (hCont_ref.comp_continuousOn hCont_γ)
        (by simp [hClosed_γ]) (hMaps_ref.comp hMaps_γ) hNull_K1_tor
    refine ⟨fun p => j_ref_inv (H_K₁ p), j_ref_inv p₁, hMaps_jref hp₁,
      hCont_jref.comp hCont_HK1 (fun p hp => hMaps_HK1 p.1 hp.1 p.2 hp.2),
      fun s hs t ht => hMaps_jref (hMaps_HK1 s hs t ht),
      fun s hs => congrArg j_ref_inv (hPer_HK1 s hs),
      fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := hEnds_HK1 t ht
    refine ⟨?_, congrArg j_ref_inv h1⟩
    dsimp only
    rw [h0]
    exact hLeft_jref (γ t) (hMaps_γ ht)

  
  
  
  have hStdTet_in_simp : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      ∀ u ∈ stdTetSet3, zhStdTetEmbed n t u ∈ zhSimplexCarrier n (zhTetFinset t) := by
    intro n t u ⟨hu0, hu1, hu2, husum⟩
    have hu_c : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · dsimp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : 0 ≤ (Pi.single t.1 (1 : ℝ) : Fin n → ℝ) j := by by_cases h : j = t.1 <;> simp [h]
      have h1 : 0 ≤ (Pi.single t.2.1 (1 : ℝ) : Fin n → ℝ) j := by by_cases h : j = t.2.1 <;> simp [h]
      have h2 : 0 ≤ (Pi.single t.2.2.1 (1 : ℝ) : Fin n → ℝ) j := by by_cases h : j = t.2.2.1 <;> simp [h]
      have h3 : 0 ≤ (Pi.single t.2.2.2 (1 : ℝ) : Fin n → ℝ) j := by by_cases h : j = t.2.2.2 <;> simp [h]
      nlinarith
    · dsimp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte, mul_one]
      ring
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      dsimp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2.1,
            Pi.single_eq_of_ne hj.2.2.1, Pi.single_eq_of_ne hj.2.2.2]

  have hCard4_nodup : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c, d} : Finset α).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro α _ a b c d h
    have hle3 : ∀ x y z : α, ({x, y, z} : Finset α).card ≤ 3 := fun x y z =>
      (Finset.card_insert_le x {y, z}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le y {z}).trans (by simp)) 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have hEq : ({a, a, c, d} : Finset α) = {a, c, d} := by ext; simp
      rw [hEq] at h; have := hle3 a c d; omega
    · rintro rfl; have hEq : ({a, b, a, d} : Finset α) = {a, b, d} := by ext; simp; tauto
      rw [hEq] at h; have := hle3 a b d; omega
    · rintro rfl; have hEq : ({a, b, c, a} : Finset α) = {a, b, c} := by ext; simp; tauto
      rw [hEq] at h; have := hle3 a b c; omega
    · rintro rfl; have hEq : ({a, b, b, d} : Finset α) = {a, b, d} := by ext; simp
      rw [hEq] at h; have := hle3 a b d; omega
    · rintro rfl; have hEq : ({a, b, c, b} : Finset α) = {a, b, c} := by ext; simp; tauto
      rw [hEq] at h; have := hle3 a b c; omega
    · rintro rfl; have hEq : ({a, b, c, c} : Finset α) = {a, b, c} := by ext; simp
      rw [hEq] at h; have := hle3 a b c; omega

  have hAffLift_K' : ∀ t' ∈ K'.tets,
      ∃ (ℓ_t' m_t' : R3 →ᵃ[ℝ] ℝ),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t' u - ℓ_t' v| < 1 / 8 ∧ |m_t' u - m_t' v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3,
          ψ_K' (zhStdTetEmbed K'.n t' u) = QuotientAddGroup.mk (ℓ_t' u) ∧
          (y₂_K₁ ∘ ι_ref) (zhStdTetEmbed K'.n t' u) = QuotientAddGroup.mk (m_t' u)) := by
    intro t' ht'
    let L_emb : R3 →ₗ[ℝ] (Fin K'.n → ℝ) :=
      { toFun := fun u =>
          u 0 • (Pi.single t'.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
          u 1 • (Pi.single t'.2.2.1 (1 : ℝ) - Pi.single t'.1 (1 : ℝ)) +
          u 2 • (Pi.single t'.2.2.2 (1 : ℝ) - Pi.single t'.1 (1 : ℝ))
        map_add' := fun x y => by
          ext j; simp only [PiLp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun r x => by
          ext j; simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
    let p_base : Fin K'.n → ℝ := Pi.single t'.1 (1 : ℝ)
    let E_aff : R3 →ᵃ[ℝ] (Fin K'.n → ℝ) :=
      L_emb.toAffineMap + AffineMap.const ℝ R3 p_base
    have hEaff_eq : ∀ u : R3, E_aff u = zhStdTetEmbed K'.n t' u := by
      intro u; ext j
      change (L_emb u + p_base) j = zhStdTetEmbed K'.n t' u j
      dsimp only [p_base, L_emb, zhStdTetEmbed, zhTetBaryComb, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨t, ht, hSub_ref⟩ := hParTet_ref t' ht'
    obtain ⟨ℓ_t, m_t, hOsc_t, hLift_t⟩ := hAffLift_K1 t ht
    have hCard4 : (zhTetFinset t).card = 4 := hFC1_K1.2.2.1 t ht
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hCard4_nodup t.1 t.2.1 t.2.2.1 t.2.2.2 hCard4
    have hProj_inv : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        c2aTetCoordProj t w ∈ stdTetSet3 ∧
        zhStdTetEmbed K₁.n t (c2aTetCoordProj t w) = w := by
      intro w hw
      obtain ⟨hw_sum, _⟩ := hSimp_decomp hw
      have hw4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
        dsimp only [zhTetFinset] at hw_sum
        rw [Finset.sum_insert (by simp [h12, h13, h14]),
            Finset.sum_insert (by simp [h23, h24]),
            Finset.sum_insert (by simp [h34]),
            Finset.sum_singleton] at hw_sum
        linarith
      have hproj_in : c2aTetCoordProj t w ∈ stdTetSet3 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · change 0 ≤ w t.2.1; exact hw.1 _
        · change 0 ≤ w t.2.2.1; exact hw.1 _
        · change 0 ≤ w t.2.2.2; exact hw.1 _
        · change w t.2.1 + w t.2.2.1 + w t.2.2.2 ≤ 1; linarith [hw.1 t.1]
      refine ⟨hproj_in, ?_⟩
      ext j
      change (1 - w t.2.1 - w t.2.2.1 - w t.2.2.2) * (Pi.single t.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
        w t.2.1 * (Pi.single t.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
        w t.2.2.1 * (Pi.single t.2.2.1 (1 : ℝ) : Fin K₁.n → ℝ) j +
        w t.2.2.2 * (Pi.single t.2.2.2 (1 : ℝ) : Fin K₁.n → ℝ) j = w j
      by_cases hj1 : j = t.1
      · subst hj1
        simp [Pi.single_eq_same, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13,
              Pi.single_eq_of_ne h14]
        linarith
      · by_cases hj2 : j = t.2.1
        · subst hj2
          simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h12),
                Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h24]
        · by_cases hj3 : j = t.2.2.1
          · subst hj3
            simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h13),
                  Pi.single_eq_of_ne (Ne.symm h23), Pi.single_eq_of_ne h34]
          · by_cases hj4 : j = t.2.2.2
            · subst hj4
              simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h14),
                    Pi.single_eq_of_ne (Ne.symm h24), Pi.single_eq_of_ne (Ne.symm h34)]
            · have hnot : j ∉ zhTetFinset t := by simp [zhTetFinset, hj1, hj2, hj3, hj4]
              rw [hw.2.2 j hnot]
              simp [Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2,
                    Pi.single_eq_of_ne hj3, Pi.single_eq_of_ne hj4]
    let Φ_aff : R3 →ᵃ[ℝ] R3 := (c2aTetCoordProj t).toAffineMap.comp (ι_ref.toAffineMap.comp E_aff)
    have hΦ_props : ∀ u ∈ stdTetSet3,
        Φ_aff u ∈ stdTetSet3 ∧
        zhStdTetEmbed K₁.n t (Φ_aff u) = ι_ref (zhStdTetEmbed K'.n t' u) := by
      intro u hu
      have hw_in : ι_ref (zhStdTetEmbed K'.n t' u) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hSub_ref ⟨zhStdTetEmbed K'.n t' u, hStdTet_in_simp t' u hu, rfl⟩
      change c2aTetCoordProj t (ι_ref (E_aff u)) ∈ stdTetSet3 ∧
        zhStdTetEmbed K₁.n t (c2aTetCoordProj t (ι_ref (E_aff u))) = _
      rw [hEaff_eq u]
      exact hProj_inv _ hw_in
    let m_t' : R3 →ᵃ[ℝ] ℝ := m_t.comp Φ_aff
    have hm_osc : ∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t' u - m_t' v| < 1 / 8 :=
      fun u hu v hv => (hOsc_t (Φ_aff u) (hΦ_props u hu).1 (Φ_aff v) (hΦ_props v hv).1).2
    have hm_lift : ∀ u ∈ stdTetSet3,
        (y₂_K₁ ∘ ι_ref) (zhStdTetEmbed K'.n t' u) = QuotientAddGroup.mk (m_t' u) := by
      intro u hu
      obtain ⟨hΦ_in, hΦ_eq⟩ := hΦ_props u hu
      change y₂_K₁ (ι_ref (zhStdTetEmbed K'.n t' u)) = QuotientAddGroup.mk (m_t (Φ_aff u))
      rw [← hΦ_eq]
      exact (hLift_t (Φ_aff u) hΦ_in).2
    rcases hCF_dich t' ht' with ⟨hSub1516, H, hH, hH_in, _⟩ | ⟨_, hAout⟩
    · 
      let L_vert : (Fin K'.n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun w' => ∑ v' : Fin K'.n, w' v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v'
          map_add' := fun x y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
      let ℓ_t' : R3 →ᵃ[ℝ] ℝ := L_vert.toAffineMap.comp E_aff
      have hInter_ne : (ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ∩
          (E_box₁ '' closedCube3 (15 / 16))).Nonempty := by
        have hv0_mem : Pi.single t'.1 (1 : ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
          hSingle_in_simp (by simp [zhTetFinset])
        exact ⟨ι_ref (Pi.single t'.1 1), ⟨Pi.single t'.1 1, hv0_mem, rfl⟩,
          hSub1516 ⟨Pi.single t'.1 1, hv0_mem, rfl⟩⟩
      have hDiam_ref := (hCF_inter1516 t' ht' hInter_ne).1
      let c_of : Fin K'.n → ℝ := cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref
      have hc_diff : ∀ v' ∈ zhTetFinset t', |c_of v' - c_of t'.1| < 1 / 16 := by
        intro v' hv'
        have hv0 : t'.1 ∈ zhTetFinset t' := by simp [zhTetFinset]
        obtain ⟨⟨hq_v'_H, _⟩, hq_v'_E⟩ := hH_in (Pi.single v' 1) (hSingle_in_simp hv')
        obtain ⟨⟨hq_0_H, _⟩, hq_0_E⟩ := hH_in (Pi.single t'.1 1) (hSingle_in_simp hv0)
        have hq_v'_1 := hCell_sub_cube1 hH hq_v'_H
        have hq_0_1 := hCell_sub_cube1 hH hq_0_H
        have hdist : dist (E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref (Pi.single v' 1))))
            (E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref (Pi.single t'.1 1)))) < δ_surg := by
          rw [hq_v'_E, hq_0_E]
          exact hDiam_ref v' hv' t'.1 hv0
        dsimp only [c_of]
        rw [hVertU_eq v' _ hq_v'_1 hq_v'_E, hVertU_eq t'.1 _ hq_0_1 hq_0_E]
        exact (hLip_USurg _ hq_v'_1 _ hq_0_1 hdist).2
      have hd1 : |c_of t'.2.1 - c_of t'.1| < 1 / 16 := hc_diff _ (by simp [zhTetFinset])
      have hd2 : |c_of t'.2.2.1 - c_of t'.1| < 1 / 16 := hc_diff _ (by simp [zhTetFinset])
      have hd3 : |c_of t'.2.2.2 - c_of t'.1| < 1 / 16 := hc_diff _ (by simp [zhTetFinset])
      have hSum_single_mul : ∀ (a : Fin K'.n),
          ∑ v' : Fin K'.n, (Pi.single a (1 : ℝ) : Fin K'.n → ℝ) v' * c_of v' = c_of a := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · intro hna; exact False.elim (hna (Finset.mem_univ a))
      have hℓ_dev : ∀ u ∈ stdTetSet3, |ℓ_t' u - c_of t'.1| < 1 / 16 := by
        intro u ⟨hu0, hu1, hu2, husum⟩
        have hval : ℓ_t' u - c_of t'.1 =
            u 0 * (c_of t'.2.1 - c_of t'.1) +
            u 1 * (c_of t'.2.2.1 - c_of t'.1) +
            u 2 * (c_of t'.2.2.2 - c_of t'.1) := by
          change (∑ v' : Fin K'.n, E_aff u v' * c_of v') - c_of t'.1 = _
          rw [hEaff_eq u]
          dsimp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hSum_single_mul]
          ring
        rw [hval]
        have htri : |u 0 * (c_of t'.2.1 - c_of t'.1) + u 1 * (c_of t'.2.2.1 - c_of t'.1) +
            u 2 * (c_of t'.2.2.2 - c_of t'.1)| ≤
            u 0 * |c_of t'.2.1 - c_of t'.1| + u 1 * |c_of t'.2.2.1 - c_of t'.1| +
            u 2 * |c_of t'.2.2.2 - c_of t'.1| := by
          calc |u 0 * (c_of t'.2.1 - c_of t'.1) + u 1 * (c_of t'.2.2.1 - c_of t'.1) +
                u 2 * (c_of t'.2.2.2 - c_of t'.1)|
              ≤ |u 0 * (c_of t'.2.1 - c_of t'.1) + u 1 * (c_of t'.2.2.1 - c_of t'.1)| +
                |u 2 * (c_of t'.2.2.2 - c_of t'.1)| := abs_add_le _ _
            _ ≤ |u 0 * (c_of t'.2.1 - c_of t'.1)| + |u 1 * (c_of t'.2.2.1 - c_of t'.1)| +
                |u 2 * (c_of t'.2.2.2 - c_of t'.1)| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ = u 0 * |c_of t'.2.1 - c_of t'.1| + u 1 * |c_of t'.2.2.1 - c_of t'.1| +
                u 2 * |c_of t'.2.2.2 - c_of t'.1| := by
                rw [abs_mul, abs_mul, abs_mul,
                    abs_of_nonneg hu0, abs_of_nonneg hu1, abs_of_nonneg hu2]
        refine lt_of_le_of_lt htri ?_
        rcases eq_or_lt_of_le hu0 with h0 | h0
        · rcases eq_or_lt_of_le hu1 with h1 | h1
          · rcases eq_or_lt_of_le hu2 with h2 | h2
            · rw [← h0, ← h1, ← h2]; norm_num
            · have := mul_lt_mul_of_pos_left hd3 h2
              rw [← h0, ← h1] at husum ⊢; linarith
          · have := mul_lt_mul_of_pos_left hd2 h1
            have := mul_le_mul_of_nonneg_left (le_of_lt hd3) hu2
            rw [← h0] at husum ⊢; linarith
        · have := mul_lt_mul_of_pos_left hd1 h0
          have := mul_le_mul_of_nonneg_left (le_of_lt hd2) hu1
          have := mul_le_mul_of_nonneg_left (le_of_lt hd3) hu2
          linarith
      refine ⟨ℓ_t', m_t', fun u hu v hv => ⟨?_, hm_osc u hu v hv⟩, fun u hu => ⟨?_, hm_lift u hu⟩⟩
      · have hdu := hℓ_dev u hu
        have hdv := hℓ_dev v hv
        have htri := abs_sub_le (ℓ_t' u) (c_of t'.1) (ℓ_t' v)
        rw [abs_sub_comm (c_of t'.1) (ℓ_t' v)] at htri
        linarith
      · have hw_in : ι_ref (zhStdTetEmbed K'.n t' u) ∈ E_box₁ '' closedCube3 (15 / 16) :=
          hSub1516 ⟨zhStdTetEmbed K'.n t' u, hStdTet_in_simp t' u hu, rfl⟩
        dsimp only [ψ_K', cut2adPsiPrime]
        rw [if_pos hw_in]
        change _ = QuotientAddGroup.mk (L_vert (E_aff u))
        rw [hEaff_eq u]
        rfl
    · 
      let ℓ_t' : R3 →ᵃ[ℝ] ℝ := ℓ_t.comp Φ_aff
      refine ⟨ℓ_t', m_t', fun u hu v hv =>
        ⟨(hOsc_t (Φ_aff u) (hΦ_props u hu).1 (Φ_aff v) (hΦ_props v hv).1).1, hm_osc u hu v hv⟩,
        fun u hu => ⟨?_, hm_lift u hu⟩⟩
      obtain ⟨hΦ_in, hΦ_eq⟩ := hΦ_props u hu
      rw [hPsi_Aout t' ht' hAout _ (hStdTet_in_simp t' u hu), ← hΦ_eq]
      exact (hLift_t (Φ_aff u) hΦ_in).1

  
  have hSurfCarr_sub_K' : surf2Carrier K'.n tris' ⊆ K'.carrier := by
    rintro w ⟨f', hf', hw_f'⟩
    obtain ⟨_, ⟨t', ht', hf'_sub⟩, _⟩ := (hCF_tris' f').mp hf'
    exact ⟨t', ht', hSimp_mono hf'_sub hw_f'⟩

  have hFull_X0' : ∀ t' ∈ K'.tets, ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
      (w ∈ surf2Carrier K'.n tris' ↔ ∀ v' ∈ zhTetFinset t', v' ∉ X₀' → w v' = 0) := by
    intro t' ht' w hw
    constructor
    · rintro ⟨f', hf', hw_f'⟩ v' _ hv'_not
      have hf'_sub : f' ⊆ X₀' := by
        dsimp only [tris', fc1SurfTris] at hf'
        exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf').1)).1
      exact hw_f'.2.2 v' (fun hv'_in => hv'_not (hf'_sub hv'_in))
    · intro hw_zero
      let s : Finset (Fin K'.n) := zhTetFinset t' ∩ X₀'
      have hw_s : w ∈ zhSimplexCarrier K'.n s := by
        refine ⟨hw.1, hw.2.1, fun i hi => ?_⟩
        by_cases hi_t : i ∈ zhTetFinset t'
        · exact hw_zero i hi_t (fun hi_X => hi (Finset.mem_inter.mpr ⟨hi_t, hi_X⟩))
        · exact hw.2.2 i hi_t
      obtain ⟨hsum_s, _⟩ := hSimp_decomp hw_s
      have hs_ne : s.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, Finset.sum_empty] at hsum_s
        norm_num at hsum_s
      have hs_sub_t : s ⊆ zhTetFinset t' := Finset.inter_subset_left
      have hs_sub_X : s ⊆ X₀' := Finset.inter_subset_right
      have hcard_t : (zhTetFinset t').card = 4 := hFC1_K'.2.2.1 t' ht'
      have hcard_le : s.card ≤ 4 := hcard_t ▸ Finset.card_le_card hs_sub_t
      have hcard_ne4 : s.card ≠ 4 := by
        intro hc4
        have hs_eq : s = zhTetFinset t' :=
          Finset.eq_of_subset_of_card_le hs_sub_t (by omega)
        exact hCF_no4' t' ht' (hs_eq ▸ hs_sub_X)
      have hcard_pos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
      have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · obtain ⟨v₀, hs_eq⟩ := Finset.card_eq_one.mp hc1
        have hv₀_X : v₀ ∈ X₀' := hs_sub_X (hs_eq ▸ Finset.mem_singleton_self v₀)
        dsimp only [X₀'] at hv₀_X
        rw [← hCF_verts'] at hv₀_X
        obtain ⟨f', hf', hv₀_f'⟩ := (Finset.mem_filter.mp hv₀_X).2
        have hw_v₀ : w ∈ zhSimplexCarrier K'.n {v₀} := hs_eq ▸ hw_s
        exact ⟨f', hf', hSimp_mono (Finset.singleton_subset_iff.mpr hv₀_f') hw_v₀⟩
      · have hs_edge : s ∈ surf2Edges K'.n tris' :=
          hCF_chord' s hc2 hs_sub_X ⟨t', ht', hs_sub_t⟩
        obtain ⟨_, f', hf', hs_f'⟩ := (Finset.mem_filter.mp hs_edge).2
        exact ⟨f', hf', hSimp_mono hs_f' hw_s⟩
      · have hs_tri : s ∈ tris' := by
          dsimp only [tris', fc1SurfTris]
          exact List.mem_filter.mpr
            ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hs_sub_X, hc3⟩),
             decide_eq_true ⟨t', ht', hs_sub_t⟩⟩
        exact ⟨s, hs_tri, hw_s⟩

  
  have hAin_sign_dich : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (H : PolyCell3),
      t' ∈ K'.tets →
      H ∈ cells_E₁ →
      let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        B_H (ι_ref z) ∈ polyCellSet H ∩ closedCube3 (15 / 16) ∧
        E_box₁ (B_H (ι_ref z)) = ι_ref z) →
      (((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          3 / 4 ≤ max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|)) ∧
        ((∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
         (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'), 3 / 4 ≤ |B_H (ι_ref z) 2|))) ∨
       (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 ∧ |B_H (ι_ref z) 2| ≤ 3 / 4) ∨
       (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
          max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) ≤ 3 / 4 ∧ 3 / 4 ≤ |B_H (ι_ref z) 2|)) →
      (∀ v' ∈ zhTetFinset t' ∩ X₀',
        cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' = c₁) ∧
      ((∀ v' ∈ zhTetFinset t' \ X₀',
          -1 < σ_attach * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁) ∧
          σ_attach * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁) < 0) ∨
       (∀ v' ∈ zhTetFinset t' \ X₀',
          0 < σ_attach * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁) ∧
          σ_attach * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁) < 1)) := by
    intro t' H _ hH B_H hH_in hBoxes
    refine ⟨?_, ?_⟩
    · intro v' hv'
      rcases Finset.mem_inter.mp hv' with ⟨hv'_t, hv'_X⟩
      obtain ⟨⟨hq_H, _⟩, hq_E⟩ := hH_in (Pi.single v' 1) (hSingle_in_simp hv'_t)
      have hq_1 := hCell_sub_cube1 hH hq_H
      have hm0 := (hX0Prime_iff_m0 v' _ hq_1 hq_E).mp hv'_X
      rw [hVertU_eq v' _ hq_1 hq_E]
      exact (hUSurg_law _ hq_1).1 hm0
    · rcases hBoxes with ⟨hBox1, _⟩ | hBox2 | hBox3
      · left
        intro v' hv'
        rcases Finset.mem_sdiff.mp hv' with ⟨hv'_t, hv'_notX⟩
        have hz_mem := hSingle_in_simp hv'_t
        obtain ⟨⟨hq_H, _⟩, hq_E⟩ := hH_in (Pi.single v' 1) hz_mem
        have hq_1 := hCell_sub_cube1 hH hq_H
        have hm_ne0 : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
            (|B_H (ι_ref (Pi.single v' 1)) 1|))
            (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) ≠ 0 :=
          fun hm0 => hv'_notX ((hX0Prime_iff_m0 v' _ hq_1 hq_E).mpr hm0)
        have hm_le0 : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
            (|B_H (ι_ref (Pi.single v' 1)) 1|))
            (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) ≤ 0 :=
          le_trans (min_le_left _ _) (by linarith [hBox1 _ hz_mem])
        obtain ⟨hlo, hhi⟩ := (hUSurg_law _ hq_1).2.1 (lt_of_le_of_ne hm_le0 hm_ne0)
        rw [hVertU_eq v' _ hq_1 hq_E]
        exact ⟨by linarith, hhi⟩
      · left
        intro v' hv'
        rcases Finset.mem_sdiff.mp hv' with ⟨hv'_t, hv'_notX⟩
        have hz_mem := hSingle_in_simp hv'_t
        obtain ⟨⟨hq_H, _⟩, hq_E⟩ := hH_in (Pi.single v' 1) hz_mem
        have hq_1 := hCell_sub_cube1 hH hq_H
        have hm_ne0 : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
            (|B_H (ι_ref (Pi.single v' 1)) 1|))
            (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) ≠ 0 :=
          fun hm0 => hv'_notX ((hX0Prime_iff_m0 v' _ hq_1 hq_E).mpr hm0)
        have hm_le0 : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
            (|B_H (ι_ref (Pi.single v' 1)) 1|))
            (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) ≤ 0 :=
          le_trans (min_le_right _ _) (by linarith [(hBox2 _ hz_mem).2])
        obtain ⟨hlo, hhi⟩ := (hUSurg_law _ hq_1).2.1 (lt_of_le_of_ne hm_le0 hm_ne0)
        rw [hVertU_eq v' _ hq_1 hq_E]
        exact ⟨by linarith, hhi⟩
      · right
        intro v' hv'
        rcases Finset.mem_sdiff.mp hv' with ⟨hv'_t, hv'_notX⟩
        have hz_mem := hSingle_in_simp hv'_t
        obtain ⟨⟨hq_H, _⟩, hq_E⟩ := hH_in (Pi.single v' 1) hz_mem
        have hq_1 := hCell_sub_cube1 hH hq_H
        have hm_ne0 : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
            (|B_H (ι_ref (Pi.single v' 1)) 1|))
            (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) ≠ 0 :=
          fun hm0 => hv'_notX ((hX0Prime_iff_m0 v' _ hq_1 hq_E).mpr hm0)
        obtain ⟨hb1, hb2⟩ := hBox3 _ hz_mem
        have hm_ge0 : 0 ≤ min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
            (|B_H (ι_ref (Pi.single v' 1)) 1|))
            (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) :=
          le_min (by linarith) (by linarith)
        rw [hVertU_eq v' _ hq_1 hq_E]
        exact (hUSurg_law _ hq_1).2.2 (lt_of_le_of_ne hm_ge0 (Ne.symm hm_ne0))

  
  have hLevel_K' : ∀ w ∈ K'.carrier,
      ψ_K' w = QuotientAddGroup.mk c₁ ↔ w ∈ surf2Carrier K'.n tris' := by
    intro w ⟨t', ht', hw_t'⟩
    rcases hCF_dich t' ht' with ⟨hSub1516, H, hH, hH_in, hBoxes⟩ | ⟨hSubOut, hAout⟩
    · 
      obtain ⟨hOnX, hOffDich⟩ := hAin_sign_dich t' H ht' hH hH_in hBoxes
      have hw_in1516 : ι_ref w ∈ E_box₁ '' closedCube3 (15 / 16) := hSub1516 ⟨w, hw_t', rfl⟩
      have hψ_eq : ψ_K' w = QuotientAddGroup.mk
          (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') :=
        if_pos hw_in1516
      let Δ : ℝ := ∑ v' ∈ zhTetFinset t' \ X₀',
        w v' * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁)
      have hSum_eq : (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') =
          c₁ + Δ := by
        have hsub : (∑ v' : Fin K'.n, w v' * cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v') - c₁ =
            ∑ v' : Fin K'.n, w v' * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_t'.2.1, one_mul]
        have hrest1 : (∑ v' : Fin K'.n, w v' *
            (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁)) =
            ∑ v' ∈ zhTetFinset t', w v' *
              (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun v' _ hv' => ?_
          rw [hw_t'.2.2 v' hv', zero_mul]
        have hrest2 : (∑ v' ∈ zhTetFinset t', w v' *
            (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' - c₁)) = Δ := by
          symm
          refine Finset.sum_subset Finset.sdiff_subset fun v' hv'_t hv'_not => ?_
          have hv'_X : v' ∈ zhTetFinset t' ∩ X₀' := by
            rw [Finset.mem_sdiff, not_and_or, not_not] at hv'_not
            rcases hv'_not with hno | hX
            · exact False.elim (hno hv'_t)
            · exact Finset.mem_inter.mpr ⟨hv'_t, hX⟩
          rw [hOnX v' hv'_X, sub_self, mul_zero]
        linarith
      rw [hψ_eq, hSum_eq, hFull_X0' t' ht' w hw_t']
      constructor
      · intro hmk v' hv'_t hv'_notX
        by_contra hne0
        have hv'_pos : 0 < w v' := lt_of_le_of_ne (hw_t'.1 v') (Ne.symm hne0)
        have hv'_sdiff : v' ∈ zhTetFinset t' \ X₀' := Finset.mem_sdiff.mpr ⟨hv'_t, hv'_notX⟩
        have hS_le1 : ∑ u ∈ zhTetFinset t' \ X₀', w u ≤ 1 := by
          calc ∑ u ∈ zhTetFinset t' \ X₀', w u
              ≤ ∑ u : Fin K'.n, w u :=
                Finset.sum_le_univ_sum_of_nonneg (fun u => hw_t'.1 u)
            _ = 1 := hw_t'.2.1
        have hσ_Δ : σ_attach * Δ = ∑ u ∈ zhTetFinset t' \ X₀',
            w u * (σ_attach * (cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref u - c₁)) := by
          dsimp only [Δ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        have hBounds : 0 < |σ_attach * Δ| ∧ |σ_attach * Δ| < 1 := by
          rcases hOffDich with hNeg | hPos
          · have hlt0 : σ_attach * Δ < 0 := by
              rw [hσ_Δ]
              refine lt_of_lt_of_le ?_ (Finset.sum_const_zero (s := zhTetFinset t' \ X₀')).le
              refine Finset.sum_lt_sum (fun u hu => ?_) ⟨v', hv'_sdiff, ?_⟩
              · exact mul_nonpos_of_nonneg_of_nonpos (hw_t'.1 u) (le_of_lt (hNeg u hu).2)
              · exact mul_neg_of_pos_of_neg hv'_pos (hNeg v' hv'_sdiff).2
            have hgt_m1 : -1 < σ_attach * Δ := by
              have hgt_S : -(∑ u ∈ zhTetFinset t' \ X₀', w u) < σ_attach * Δ := by
                rw [hσ_Δ, ← Finset.sum_neg_distrib]
                refine Finset.sum_lt_sum (fun u hu => ?_) ⟨v', hv'_sdiff, ?_⟩
                · have h1 := mul_le_mul_of_nonneg_left (le_of_lt (hNeg u hu).1) (hw_t'.1 u)
                  linarith
                · have h1 := mul_lt_mul_of_pos_left (hNeg v' hv'_sdiff).1 hv'_pos
                  linarith
              linarith
            rw [abs_of_neg hlt0]
            exact ⟨by linarith, by linarith⟩
          · have hgt0 : 0 < σ_attach * Δ := by
              rw [hσ_Δ]
              refine lt_of_le_of_lt (Finset.sum_const_zero (s := zhTetFinset t' \ X₀')).symm.le ?_
              refine Finset.sum_lt_sum (fun u hu => ?_) ⟨v', hv'_sdiff, ?_⟩
              · exact mul_nonneg (hw_t'.1 u) (le_of_lt (hPos u hu).1)
              · exact mul_pos hv'_pos (hPos v' hv'_sdiff).1
            have hlt1 : σ_attach * Δ < 1 := by
              have hlt_S : σ_attach * Δ < ∑ u ∈ zhTetFinset t' \ X₀', w u := by
                rw [hσ_Δ]
                refine Finset.sum_lt_sum (fun u hu => ?_) ⟨v', hv'_sdiff, ?_⟩
                · have h1 := mul_le_mul_of_nonneg_left (le_of_lt (hPos u hu).2) (hw_t'.1 u)
                  linarith
                · have h1 := mul_lt_mul_of_pos_left (hPos v' hv'_sdiff).2 hv'_pos
                  linarith
              linarith
            rw [abs_of_pos hgt0]
            exact ⟨hgt0, hlt1⟩
        have habs_σ : |σ_attach| = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
        have habs_Δ : |σ_attach * Δ| = |Δ| := by rw [abs_mul, habs_σ, one_mul]
        rw [habs_Δ] at hBounds
        have hEq_c : c₁ + Δ = c₁ := hMod1_eq hmk (by simpa using hBounds.2)
        have hΔ0 : Δ = 0 := by linarith
        rw [hΔ0, abs_zero] at hBounds
        linarith
      · intro hzero
        have hΔ0 : Δ = 0 := Finset.sum_eq_zero fun v' hv' => by
          rcases Finset.mem_sdiff.mp hv' with ⟨hv'_t, hv'_notX⟩
          rw [hzero v' hv'_t hv'_notX, zero_mul]
        rw [hΔ0, add_zero]
    · 
      have hw_K' : w ∈ K'.carrier := ⟨t', ht', hw_t'⟩
      have href_out : ι_ref w ∈ K₁.carrier \ (E_box₁ '' openCube3 (15 / 16)) :=
        hSubOut ⟨w, hw_t', rfl⟩
      rw [hPsi_Aout t' ht' hAout w hw_t', hLevel_K1 (ι_ref w) href_out.1]
      have hSall_iff : ι_ref w ∈ S_all ↔ ι_ref w ∈ (S_all \ A_open) ∪ D_neg ∪ D_pos := by
        constructor
        · intro hS
          have hnotA : ι_ref w ∉ A_open :=
            fun hA => href_out.2 (hSub_ADP_open1516 (Or.inl (Or.inl hA)))
          exact Or.inl (Or.inl ⟨hS, hnotA⟩)
        · rintro ((⟨hS, _⟩ | hDn) | hDp)
          · exact hS
          · exact False.elim (href_out.2 (hSub_ADP_open1516 (Or.inl (Or.inr hDn))))
          · exact False.elim (href_out.2 (hSub_ADP_open1516 (Or.inr hDp)))
      rw [hSall_iff, ← hCF_carr']
      constructor
      · rintro ⟨w', hw'_surf, hEq⟩
        have hw'_eq : w' = w := hInj_ref (hSurfCarr_sub_K' hw'_surf) hw_K' hEq
        rwa [← hw'_eq]
      · intro hw_surf
        exact ⟨w, hw_surf, rfl⟩

  
  
  
  let H_lin₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i : Fin K₁.n, z i * h_K₁ i
      map_add' := fun x y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }

  let h_K' : Fin K'.n → ℝ := fun v' =>
    if ι_ref (Pi.single v' 1) ∈ E_box₁ '' closedCube3 (15 / 16) then
      cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v'
    else
      H_lin₁ (ι_ref (Pi.single v' 1))

  have hHlin1_on_Sall : ∀ z ∈ K₁.carrier, z ∈ S_all → H_lin₁ z = c₁ := by
    intro z hz_K1 hz_S
    have hzero := (hFull_Sall z hz_K1).mp hz_S
    rcases hz_K1 with ⟨t, _, hz_t⟩
    change ∑ i : Fin K₁.n, z i * h_K₁ i = c₁
    have hcongr : ∀ i ∈ Finset.univ, z i * h_K₁ i = z i * c₁ := by
      intro i _
      by_cases hi : i ∈ X₀₁
      · rw [hh1_X01 i hi]
      · rw [hzero i hi, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hz_t.2.1, one_mul]

  have hh'_X0' : ∀ v' ∈ X₀', h_K' v' = c₁ := by
    intro v' hv'
    obtain ⟨t', ht', hv'_t'⟩ := hFC1_K'.2.2.2.1 v'
    have hv'_K' : Pi.single v' (1 : ℝ) ∈ K'.carrier := ⟨t', ht', hSingle_in_simp hv'_t'⟩
    have hz_K1 : ι_ref (Pi.single v' 1) ∈ K₁.carrier := hMaps_ref hv'_K'
    dsimp only [h_K']
    by_cases hIn : ι_ref (Pi.single v' 1) ∈ E_box₁ '' closedCube3 (15 / 16)
    · rw [if_pos hIn]
      rcases hIn with ⟨q, hq15, hq_E⟩
      have hq1 := hSub_1516_1 hq15
      rw [hVertU_eq v' q hq1 hq_E]
      exact (hUSurg_law q hq1).1 ((hX0Prime_iff_m0 v' q hq1 hq_E).mp hv')
    · rw [if_neg hIn]
      have hv_f := (Finset.mem_filter.mp hv').2
      rcases hv_f with ⟨hz_S, _⟩ | ⟨q, ⟨hq1, hq_r, hq_z⟩, hEq⟩
      · exact hHlin1_on_Sall _ hz_K1 hz_S
      · exfalso
        have hDnDp : ι_ref (Pi.single v' 1) ∈ A_open ∪ D_neg ∪ D_pos := by
          rcases hq_z with hzn | hzp
          · exact Or.inl (Or.inr ⟨q, ⟨hq1, hq_r, hzn⟩, hEq⟩)
          · exact Or.inr ⟨q, ⟨hq1, hq_r, hzp⟩, hEq⟩
        exact hIn (Set.image_mono hOpen_sub_closed (hSub_ADP_open1516 hDnDp))

  
  have hHlin1_tet : ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀₁).Nonempty →
      (∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        |H_lin₁ z - c₁| < 1 / 8 ∧
        ψ_K₁ z = QuotientAddGroup.mk (H_lin₁ z) ∧
        (H_lin₁ z = c₁ ↔ z ∈ S_all)) ∧
      ((∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t), z ∉ S_all → H_lin₁ z < c₁) ∨
       (∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t), z ∉ S_all → c₁ < H_lin₁ z)) := by
    intro t ht hNe
    obtain ⟨hVerts_t, hΨ_t, hSign_t⟩ := hh1_tet t ht hNe
    have hDev : ∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
        H_lin₁ z - c₁ = ∑ i ∈ zhTetFinset t \ X₀₁, z i * (h_K₁ i - c₁) := by
      intro z hz
      change (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = _
      have h1 : (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = ∑ i : Fin K₁.n, z i * (h_K₁ i - c₁) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2.1, one_mul]
      rw [h1]
      have h2 : (∑ i : Fin K₁.n, z i * (h_K₁ i - c₁)) =
          ∑ i ∈ zhTetFinset t, z i * (h_K₁ i - c₁) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [hz.2.2 i hi, zero_mul]
      rw [h2]
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun i hi_t hi_not => ?_
      rw [Finset.mem_sdiff, not_and_or, not_not] at hi_not
      rcases hi_not with hno | hi_X
      · exact False.elim (hno hi_t)
      · rw [hh1_X01 i hi_X, sub_self, mul_zero]
    have hSign_z : (∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t), z ∉ S_all → H_lin₁ z < c₁) ∨
        (∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t), z ∉ S_all → c₁ < H_lin₁ z) := by
      rcases hSign_t with hNeg | hPos
      · left
        intro z hz hz_notS
        have hz_K1 : z ∈ K₁.carrier := ⟨t, ht, hz⟩
        have hex_j : ∃ j : Fin K₁.n, j ∉ X₀₁ ∧ z j ≠ 0 := by
          by_contra hAll
          push_neg at hAll
          exact hz_notS ((hFull_Sall z hz_K1).mpr hAll)
        obtain ⟨j₀, hj₀_notX, hj₀_ne⟩ := hex_j
        have hj₀_t : j₀ ∈ zhTetFinset t := by
          by_contra hnot; exact hj₀_ne (hz.2.2 j₀ hnot)
        have hj₀_pos : 0 < z j₀ := lt_of_le_of_ne (hz.1 j₀) (Ne.symm hj₀_ne)
        have hj₀_sdiff : j₀ ∈ zhTetFinset t \ X₀₁ := Finset.mem_sdiff.mpr ⟨hj₀_t, hj₀_notX⟩
        have hlt0 : H_lin₁ z - c₁ < 0 := by
          rw [hDev z hz]
          refine lt_of_lt_of_le ?_ (Finset.sum_const_zero (s := zhTetFinset t \ X₀₁)).le
          refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j₀, hj₀_sdiff, ?_⟩
          · exact mul_nonpos_of_nonneg_of_nonpos (hz.1 i) (by linarith [hNeg i hi])
          · exact mul_neg_of_pos_of_neg hj₀_pos (by linarith [hNeg j₀ hj₀_sdiff])
        linarith
      · right
        intro z hz hz_notS
        have hz_K1 : z ∈ K₁.carrier := ⟨t, ht, hz⟩
        have hex_j : ∃ j : Fin K₁.n, j ∉ X₀₁ ∧ z j ≠ 0 := by
          by_contra hAll
          push_neg at hAll
          exact hz_notS ((hFull_Sall z hz_K1).mpr hAll)
        obtain ⟨j₀, hj₀_notX, hj₀_ne⟩ := hex_j
        have hj₀_t : j₀ ∈ zhTetFinset t := by
          by_contra hnot; exact hj₀_ne (hz.2.2 j₀ hnot)
        have hj₀_pos : 0 < z j₀ := lt_of_le_of_ne (hz.1 j₀) (Ne.symm hj₀_ne)
        have hj₀_sdiff : j₀ ∈ zhTetFinset t \ X₀₁ := Finset.mem_sdiff.mpr ⟨hj₀_t, hj₀_notX⟩
        have hgt0 : 0 < H_lin₁ z - c₁ := by
          rw [hDev z hz]
          refine lt_of_le_of_lt (Finset.sum_const_zero (s := zhTetFinset t \ X₀₁)).symm.le ?_
          refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j₀, hj₀_sdiff, ?_⟩
          · exact mul_nonneg (hz.1 i) (by linarith [hPos i hi])
          · exact mul_pos hj₀_pos (by linarith [hPos j₀ hj₀_sdiff])
        linarith
    refine ⟨fun z hz => ⟨?_, hΨ_t z hz, ?_⟩, hSign_z⟩
    · obtain ⟨hsum_t, _⟩ := hSimp_decomp hz
      have hex_pos : ∃ i₀ ∈ zhTetFinset t, 0 < z i₀ := by
        by_contra hAll
        push_neg at hAll
        have h0 : ∑ i ∈ zhTetFinset t, z i = 0 :=
          Finset.sum_eq_zero fun i hi => le_antisymm (hAll i hi) (hz.1 i)
        linarith
      obtain ⟨i₀, hi₀_t, hi₀_pos⟩ := hex_pos
      have h1 : H_lin₁ z - c₁ = ∑ i ∈ zhTetFinset t, z i * (h_K₁ i - c₁) := by
        change (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = _
        have hsub : (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = ∑ i : Fin K₁.n, z i * (h_K₁ i - c₁) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2.1, one_mul]
        rw [hsub]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [hz.2.2 i hi, zero_mul]
      rw [h1]
      calc |∑ i ∈ zhTetFinset t, z i * (h_K₁ i - c₁)|
          ≤ ∑ i ∈ zhTetFinset t, |z i * (h_K₁ i - c₁)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ zhTetFinset t, z i * |h_K₁ i - c₁| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (hz.1 i)]
        _ < ∑ i ∈ zhTetFinset t, z i * (1 / 8 : ℝ) := by
            refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀_t, ?_⟩
            · exact mul_le_mul_of_nonneg_left (le_of_lt (hVerts_t i hi).1) (hz.1 i)
            · exact mul_lt_mul_of_pos_left (hVerts_t i₀ hi₀_t).1 hi₀_pos
        _ = 1 / 8 := by rw [← Finset.sum_mul, hsum_t, one_mul]
    · constructor
      · intro hEq
        by_contra hz_notS
        rcases hSign_z with hNeg | hPos
        · linarith [hNeg z hz hz_notS]
        · linarith [hPos z hz hz_notS]
      · exact hHlin1_on_Sall z ⟨t, ht, hz⟩

  
  have hAout_height_eq : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (u₀' : Fin K'.n),
      t' ∈ K'.tets →
      u₀' ∈ zhTetFinset t' →
      ι_ref (Pi.single u₀' 1) ∈ S_all →
      ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        K₁.carrier \ (E_box₁ '' openCube3 (15 / 16)) →
      (∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref z ∈ E_box₁ '' closedCube3 (15 / 16) →
        ∃ s' ⊆ zhTetFinset t', z ∈ zhSimplexCarrier K'.n s' ∧
          ∃ H ∈ cells_E₁,
            let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
            ∀ w ∈ zhSimplexCarrier K'.n s',
              B_H (ι_ref w) ∈ polyCellSet H ∧
              cubeNorm3 (B_H (ι_ref w)) = 15 / 16 ∧
              E_box₁ (B_H (ι_ref w)) = ι_ref w) →
      (∀ v' ∈ zhTetFinset t', h_K' v' = H_lin₁ (ι_ref (Pi.single v' 1))) ∧
      (∃ t ∈ K₁.tets,
        (zhTetFinset t ∩ X₀₁).Nonempty ∧
        ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t)) := by
    intro t' u₀' ht' hu₀'_t hu₀'_S hSubOut hAout
    obtain ⟨t, ht, hSub_ref⟩ := hParTet_ref t' ht'
    have hz₀_t : ι_ref (Pi.single u₀' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
      hSub_ref ⟨Pi.single u₀' 1, hSingle_in_simp hu₀'_t, rfl⟩
    have ht_ne : (zhTetFinset t ∩ X₀₁).Nonempty := by
      have hz₀_K1 : ι_ref (Pi.single u₀' 1) ∈ K₁.carrier := ⟨t, ht, hz₀_t⟩
      have hzero := (hFull_Sall _ hz₀_K1).mp hu₀'_S
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hsum0 : ∑ j : Fin K₁.n, ι_ref (Pi.single u₀' 1) j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj_t : j ∈ zhTetFinset t
        · have hj_notX : j ∉ X₀₁ := fun hj_X => by
            have hmem : j ∈ zhTetFinset t ∩ X₀₁ := Finset.mem_inter.mpr ⟨hj_t, hj_X⟩
            rw [hEmp] at hmem; exact Finset.notMem_empty j hmem
          exact hzero j hj_notX
        · exact hz₀_t.2.2 j hj_t
      linarith [hz₀_t.2.1]
    obtain ⟨hHlin_props, _⟩ := hHlin1_tet t ht ht_ne
    have hu₀'_Xref : u₀' ∈ X₀_ref :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₀', hu₀'_S⟩
    have hDiam := hCF_diam_X t' ht'
      ⟨u₀', Finset.mem_inter.mpr ⟨hu₀'_t, Finset.mem_union_left _ hu₀'_Xref⟩⟩
    refine ⟨?_, t, ht, ht_ne, hSub_ref⟩
    intro v' hv'_t
    dsimp only [h_K']
    by_cases hIn : ι_ref (Pi.single v' 1) ∈ E_box₁ '' closedCube3 (15 / 16)
    · rw [if_pos hIn]
      obtain ⟨s', _, hv'_s', H, hH, hH_props⟩ :=
        hAout (Pi.single v' 1) (hSingle_in_simp hv'_t) hIn
      obtain ⟨hq_H, hq_cn, hq_E⟩ := hH_props (Pi.single v' 1) hv'_s'
      have hq_1 := hCell_sub_cube1 hH hq_H
      rw [hVertU_eq v' _ hq_1 hq_E, hUSurg_at_1516 _ hq_cn]
      have hdist_lt : dist (E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          (ι_ref (Pi.single v' 1)))) (ι_ref (Pi.single u₀' 1)) < δ_surg := by
        rw [hq_E]
        exact (hDiam v' hv'_t u₀' hu₀'_t).1
      have hub_lt : |u_box (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          (ι_ref (Pi.single v' 1))) - c₁| < 1 / 16 := by
        by_contra hge
        have h1 := hDist_deep _ hq_1 (not_lt.mp hge) _ hu₀'_S
        linarith
      have hzv'_t : ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hSub_ref ⟨Pi.single v' 1, hSingle_in_simp hv'_t, rfl⟩
      obtain ⟨hHl_lt, hHl_ψ, _⟩ := hHlin_props _ hzv'_t
      have hmk_eq : (QuotientAddGroup.mk
          (u_box (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref (Pi.single v' 1)))) :
          AddCircle (1 : ℝ)) = QuotientAddGroup.mk (H_lin₁ (ι_ref (Pi.single v' 1))) := by
        rw [← hψ1_ubox _ hq_1, hq_E, hHl_ψ]
      have hdiff_lt : |u_box (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          (ι_ref (Pi.single v' 1))) - H_lin₁ (ι_ref (Pi.single v' 1))| < 1 := by
        have htri := abs_sub_le
          (u_box (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref (Pi.single v' 1))))
          c₁ (H_lin₁ (ι_ref (Pi.single v' 1)))
        rw [abs_sub_comm c₁] at htri
        linarith
      exact hMod1_eq hmk_eq hdiff_lt
    · rw [if_neg hIn]

  
  have hh'_tet : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ X₀').Nonempty →
      (∀ v' ∈ zhTetFinset t', |h_K' v' - c₁| < 1 / 8 ∧ (h_K' v' = c₁ ↔ v' ∈ X₀')) ∧
      (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ψ_K' w = QuotientAddGroup.mk (∑ i : Fin K'.n, w i * h_K' i)) ∧
      ((∀ v' ∈ zhTetFinset t' \ X₀', h_K' v' < c₁) ∨
       (∀ v' ∈ zhTetFinset t' \ X₀', c₁ < h_K' v')) := by
    intro t' ht' ⟨v₀', hv₀'⟩
    rcases Finset.mem_inter.mp hv₀' with ⟨hv₀'_t, hv₀'_X⟩
    rcases hCF_dich t' ht' with ⟨hSub1516, H, hH, hH_in, hBoxes⟩ | ⟨hSubOut, hAout⟩
    · 
      obtain ⟨_, hOffDich⟩ := hAin_sign_dich t' H ht' hH hH_in hBoxes
      have hh'_eq_vertU : ∀ v' ∈ zhTetFinset t',
          h_K' v' = cut2adVertU c₁ σ_attach E_box₁ u_box ι_ref v' := by
        intro v' hv'_t
        exact if_pos (hSub1516 ⟨Pi.single v' 1, hSingle_in_simp hv'_t, rfl⟩)
      have hDiam := hCF_diam_X t' ht'
        ⟨v₀', Finset.mem_inter.mpr ⟨hv₀'_t, Finset.mem_union_right _ hv₀'_X⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v' hv'_t
        refine ⟨?_, ?_⟩
        · obtain ⟨⟨hq_v'_H, _⟩, hq_v'_E⟩ := hH_in (Pi.single v' 1) (hSingle_in_simp hv'_t)
          obtain ⟨⟨hq_0_H, _⟩, hq_0_E⟩ := hH_in (Pi.single v₀' 1) (hSingle_in_simp hv₀'_t)
          have hq_v'_1 := hCell_sub_cube1 hH hq_v'_H
          have hq_0_1 := hCell_sub_cube1 hH hq_0_H
          have hdist : dist (E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
              (ι_ref (Pi.single v' 1))))
              (E_box₁ (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
              (ι_ref (Pi.single v₀' 1)))) < δ_surg := by
            rw [hq_v'_E, hq_0_E]
            exact (hDiam v' hv'_t v₀' hv₀'_t).1
          have hlt16 := (hLip_USurg _ hq_v'_1 _ hq_0_1 hdist).2
          have hv0_c1 : cut2adUSurg c₁ σ_attach u_box
              (cut2adCellInvAff E_box₁ (t_of_cell₁ H) H (ι_ref (Pi.single v₀' 1))) = c₁ := by
            rw [← hVertU_eq v₀' _ hq_0_1 hq_0_E, ← hh'_eq_vertU v₀' hv₀'_t, hh'_X0' v₀' hv₀'_X]
          rw [hv0_c1] at hlt16
          rw [hh'_eq_vertU v' hv'_t, hVertU_eq v' _ hq_v'_1 hq_v'_E]
          linarith
        · constructor
          · intro hEq
            by_contra hv'_notX
            have hv'_sdiff : v' ∈ zhTetFinset t' \ X₀' := Finset.mem_sdiff.mpr ⟨hv'_t, hv'_notX⟩
            rw [hh'_eq_vertU v' hv'_t] at hEq
            rcases hOffDich with hNeg | hPos
            · have := (hNeg v' hv'_sdiff).2; rw [hEq] at this; linarith
            · have := (hPos v' hv'_sdiff).1; rw [hEq] at this; linarith
          · exact hh'_X0' v'
      · intro w hw
        have hw_in : ι_ref w ∈ E_box₁ '' closedCube3 (15 / 16) := hSub1516 ⟨w, hw, rfl⟩
        dsimp only [ψ_K', cut2adPsiPrime]
        rw [if_pos hw_in]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ zhTetFinset t'
        · rw [hh'_eq_vertU i hi]
        · rw [hw.2.2 i hi, zero_mul, zero_mul]
      · rcases hOffDich with hNeg | hPos
        · rcases hσ_cases with rfl | rfl
          · right
            intro v' hv'
            have h1 := (hNeg v' hv').2
            rw [← hh'_eq_vertU v' (Finset.mem_sdiff.mp hv').1] at h1
            linarith
          · left
            intro v' hv'
            have h1 := (hNeg v' hv').2
            rw [← hh'_eq_vertU v' (Finset.mem_sdiff.mp hv').1] at h1
            linarith
        · rcases hσ_cases with rfl | rfl
          · left
            intro v' hv'
            have h1 := (hPos v' hv').1
            rw [← hh'_eq_vertU v' (Finset.mem_sdiff.mp hv').1] at h1
            linarith
          · right
            intro v' hv'
            have h1 := (hPos v' hv').1
            rw [← hh'_eq_vertU v' (Finset.mem_sdiff.mp hv').1] at h1
            linarith
    · 
      have hv₀'_not_open : ι_ref (Pi.single v₀' 1) ∉ E_box₁ '' openCube3 (15 / 16) :=
        (hSubOut ⟨Pi.single v₀' 1, hSingle_in_simp hv₀'_t, rfl⟩).2
      have hv₀'_S : ι_ref (Pi.single v₀' 1) ∈ S_all := by
        rcases (Finset.mem_filter.mp hv₀'_X).2 with ⟨hS, _⟩ | ⟨q, ⟨hq1, hq_r, hq_z⟩, hEq⟩
        · exact hS
        · exfalso
          have hDnDp : ι_ref (Pi.single v₀' 1) ∈ A_open ∪ D_neg ∪ D_pos := by
            rcases hq_z with hzn | hzp
            · exact Or.inl (Or.inr ⟨q, ⟨hq1, hq_r, hzn⟩, hEq⟩)
            · exact Or.inr ⟨q, ⟨hq1, hq_r, hzp⟩, hEq⟩
          exact hv₀'_not_open (hSub_ADP_open1516 hDnDp)
      obtain ⟨hh'_eq_Hlin, t, ht, ht_ne, hSub_ref⟩ :=
        hAout_height_eq t' v₀' ht' hv₀'_t hv₀'_S hSubOut hAout
      obtain ⟨hHlin_props, hHlin_sign⟩ := hHlin1_tet t ht ht_ne
      have hv_X_iff_S : ∀ v' ∈ zhTetFinset t',
          v' ∈ X₀' ↔ ι_ref (Pi.single v' 1) ∈ S_all := by
        intro v' hv'_t
        have hnot_open : ι_ref (Pi.single v' 1) ∉ E_box₁ '' openCube3 (15 / 16) :=
          (hSubOut ⟨Pi.single v' 1, hSingle_in_simp hv'_t, rfl⟩).2
        constructor
        · intro hv'_X
          rcases (Finset.mem_filter.mp hv'_X).2 with ⟨hS, _⟩ | ⟨q, ⟨hq1, hq_r, hq_z⟩, hEq⟩
          · exact hS
          · exfalso
            have hDnDp : ι_ref (Pi.single v' 1) ∈ A_open ∪ D_neg ∪ D_pos := by
              rcases hq_z with hzn | hzp
              · exact Or.inl (Or.inr ⟨q, ⟨hq1, hq_r, hzn⟩, hEq⟩)
              · exact Or.inr ⟨q, ⟨hq1, hq_r, hzp⟩, hEq⟩
            exact hnot_open (hSub_ADP_open1516 hDnDp)
        · intro hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v', Or.inl ⟨hS, fun hA => ?_⟩⟩
          exact hnot_open (hSub_ADP_open1516 (Or.inl (Or.inl hA)))
      refine ⟨?_, ?_, ?_⟩
      · intro v' hv'_t
        have hzv'_t : ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hSub_ref ⟨Pi.single v' 1, hSingle_in_simp hv'_t, rfl⟩
        obtain ⟨hlt, _, hiff⟩ := hHlin_props _ hzv'_t
        rw [hh'_eq_Hlin v' hv'_t, hv_X_iff_S v' hv'_t]
        exact ⟨hlt, hiff⟩
      · intro w hw
        have hzw_t : ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hSub_ref ⟨w, hw, rfl⟩
        obtain ⟨_, hw_eq⟩ := hSimp_decomp hw
        have hsum_lin : (∑ i : Fin K'.n, w i * h_K' i) = H_lin₁ (ι_ref w) := by
          have h1 : (∑ i : Fin K'.n, w i * h_K' i) = ∑ i ∈ zhTetFinset t', w i * h_K' i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            rw [hw.2.2 i hi, zero_mul]
          rw [h1]
          have h2 : ∑ i ∈ zhTetFinset t', w i * h_K' i =
              ∑ i ∈ zhTetFinset t', (H_lin₁.comp ι_ref) (w i • Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hh'_eq_Hlin i hi, LinearMap.map_smul, smul_eq_mul, LinearMap.comp_apply]
          rw [h2, ← map_sum, ← hw_eq, LinearMap.comp_apply]
        rw [hPsi_Aout t' ht' hAout w hw, hsum_lin]
        exact (hHlin_props _ hzw_t).2.1
      · rcases hHlin_sign with hNeg | hPos
        · left
          intro v' hv'
          rcases Finset.mem_sdiff.mp hv' with ⟨hv'_t, hv'_notX⟩
          rw [hh'_eq_Hlin v' hv'_t]
          exact hNeg _ (hSub_ref ⟨Pi.single v' 1, hSingle_in_simp hv'_t, rfl⟩)
            (fun hS => hv'_notX ((hv_X_iff_S v' hv'_t).mpr hS))
        · right
          intro v' hv'
          rcases Finset.mem_sdiff.mp hv' with ⟨hv'_t, hv'_notX⟩
          rw [hh'_eq_Hlin v' hv'_t]
          exact hPos _ (hSub_ref ⟨Pi.single v' 1, hSingle_in_simp hv'_t, rfl⟩)
            (fun hS => hv'_notX ((hv_X_iff_S v' hv'_t).mpr hS))

  
  have hh'_two : ∀ f' ∈ tris',
      ¬ K'.isBdryFace f' ∧
      (∃ t_neg ∈ K'.tets, f' ⊆ zhTetFinset t_neg ∧
        ∀ v' ∈ zhTetFinset t_neg \ f', h_K' v' < c₁) ∧
      (∃ t_pos ∈ K'.tets, f' ⊆ zhTetFinset t_pos ∧
        ∀ v' ∈ zhTetFinset t_pos \ f', c₁ < h_K' v') := by
    intro f' hf'
    obtain ⟨hNotBdry, hTwoBranches⟩ := hCF_two f' hf'
    refine ⟨hNotBdry, ?_⟩
    rcases hTwoBranches with
        ⟨_, t'_core, t'_ext, ht_c, hf_c, ht_e, hf_e, hCore_v, hExt_v⟩ |
        ⟨hf'_Srem, f_old, hf_old, _, hLift_old⟩
    · 
      have hCore_sign : ∀ v' ∈ zhTetFinset t'_core \ f',
          σ_attach * (h_K' v' - c₁) < 0 := by
        intro v' hv'
        obtain ⟨q, hq15, hq_E, hq_r, hq_z⟩ := hCore_v v' hv'
        have hq1 := hSub_1516_1 hq15
        have hh_eq : h_K' v' = cut2adUSurg c₁ σ_attach u_box q := by
          dsimp only [h_K']
          rw [if_pos ⟨q, hq15, hq_E⟩, hVertU_eq v' q hq1 hq_E]
        rw [hh_eq]
        have hm_lt : min (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4) < 0 :=
          lt_of_le_of_lt (min_le_right _ _) (by linarith)
        exact ((hUSurg_law q hq1).2.1 hm_lt).2
      have hExt_sign : ∀ v' ∈ zhTetFinset t'_ext \ f',
          0 < σ_attach * (h_K' v' - c₁) := by
        intro v' hv'
        obtain ⟨q, hq15, hq_E, hq_r, hq_z⟩ := hExt_v v' hv'
        have hq1 := hSub_1516_1 hq15
        have hh_eq : h_K' v' = cut2adUSurg c₁ σ_attach u_box q := by
          dsimp only [h_K']
          rw [if_pos ⟨q, hq15, hq_E⟩, hVertU_eq v' q hq1 hq_E]
        rw [hh_eq]
        have hm_gt : 0 < min (3 / 4 - max (|q 0|) (|q 1|)) (|q 2| - 3 / 4) :=
          lt_min (by linarith) (by linarith)
        exact ((hUSurg_law q hq1).2.2 hm_gt).1
      rcases hσ_cases with rfl | rfl
      · exact ⟨⟨t'_ext, ht_e, hf_e, fun v' hv' => by linarith [hExt_sign v' hv']⟩,
               ⟨t'_core, ht_c, hf_c, fun v' hv' => by linarith [hCore_sign v' hv']⟩⟩
      · exact ⟨⟨t'_core, ht_c, hf_c, fun v' hv' => by linarith [hCore_sign v' hv']⟩,
               ⟨t'_ext, ht_e, hf_e, fun v' hv' => by linarith [hExt_sign v' hv']⟩⟩
    · 
      obtain ⟨_, ⟨t_old_neg, ht_on, hf_on, h_on⟩, ⟨t_old_pos, ht_op, hf_op, h_op⟩⟩ :=
        hh1_two f_old hf_old
      obtain ⟨t'_neg, ht'_neg, hf'_neg, hSub_neg, hOff_neg⟩ := hLift_old t_old_neg ht_on hf_on
      obtain ⟨t'_pos, ht'_pos, hf'_pos, hSub_pos, hOff_pos⟩ := hLift_old t_old_pos ht_op hf_op
      have hf'_card : f'.card = 3 := ((hCF_tris' f').mp hf').1
      have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀', hu₀'_f'⟩ := hf'_ne
      have hu₀'_S : ι_ref (Pi.single u₀' 1) ∈ S_all :=
        (hf'_Srem ⟨Pi.single u₀' 1, hSingle_in_simp hu₀'_f', rfl⟩).1
      have hf_old_sub_X01 : f_old ⊆ X₀₁ := by
        dsimp only [fc1SurfTris] at hf_old
        exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_old).1)).1
      have hf_old_ne : f_old.Nonempty := by
        have hcard3 : f_old.card = 3 :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_old).1)).2
        exact Finset.card_pos.mp (by omega)
      
      have hSign_match : ∀ (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
          (t_old : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          t' ∈ K'.tets →
          f' ⊆ zhTetFinset t' →
          t_old ∈ K₁.tets →
          f_old ⊆ zhTetFinset t_old →
          ι_ref '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
            zhSimplexCarrier K₁.n (zhTetFinset t_old) →
          ∀ v' ∈ zhTetFinset t' \ f',
            v' ∉ X₀' →
            ι_ref (Pi.single v' 1) ∉ S_all →
            0 < (h_K' v' - c₁) * (H_lin₁ (ι_ref (Pi.single v' 1)) - c₁) := by
        intro t' t_old ht' hf'_sub_t' ht_old hf_old_sub hSub_t v' hv'_sdiff hv'_notX hzv'_notS
        have hv'_t' : v' ∈ zhTetFinset t' := (Finset.mem_sdiff.mp hv'_sdiff).1
        have hu₀'_t' : u₀' ∈ zhTetFinset t' := hf'_sub_t' hu₀'_f'
        have ht_old_ne : (zhTetFinset t_old ∩ X₀₁).Nonempty := by
          obtain ⟨x₀, hx₀⟩ := hf_old_ne
          exact ⟨x₀, Finset.mem_inter.mpr ⟨hf_old_sub hx₀, hf_old_sub_X01 hx₀⟩⟩
        obtain ⟨hHlin_old, _⟩ := hHlin1_tet t_old ht_old ht_old_ne
        have hzv'_old : ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old) :=
          hSub_t ⟨Pi.single v' 1, hSingle_in_simp hv'_t', rfl⟩
        obtain ⟨hHl_lt, hHl_ψ, hHl_iff⟩ := hHlin_old _ hzv'_old
        have hHl_ne : H_lin₁ (ι_ref (Pi.single v' 1)) - c₁ ≠ 0 :=
          sub_ne_zero.mpr (fun heq => hzv'_notS (hHl_iff.mp heq))
        rcases hCF_dich t' ht' with ⟨hSub1516, H, hH, hH_in, hBoxes⟩ | ⟨hSubOut, hAout⟩
        · let B_H := cut2adCellInvAff E_box₁ (t_of_cell₁ H) H
          obtain ⟨⟨hq_H, _⟩, hq_E⟩ := hH_in (Pi.single v' 1) (hSingle_in_simp hv'_t')
          have hq_1 := hCell_sub_cube1 hH hq_H
          have hh'_eq : h_K' v' = cut2adUSurg c₁ σ_attach u_box (B_H (ι_ref (Pi.single v' 1))) := by
            dsimp only [h_K']
            rw [if_pos (hSub1516 ⟨Pi.single v' 1, hSingle_in_simp hv'_t', rfl⟩),
                hVertU_eq v' _ hq_1 hq_E]
          have hu₀'_Xref : u₀' ∈ X₀_ref :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₀', hu₀'_S⟩
          have hDiam := hCF_diam_X t' ht'
            ⟨u₀', Finset.mem_inter.mpr ⟨hu₀'_t', Finset.mem_union_left _ hu₀'_Xref⟩⟩
          have hdist_lt : dist (E_box₁ (B_H (ι_ref (Pi.single v' 1))))
              (ι_ref (Pi.single u₀' 1)) < δ_surg := by
            rw [hq_E]; exact (hDiam v' hv'_t' u₀' hu₀'_t').1
          have hub_lt : |u_box (B_H (ι_ref (Pi.single v' 1))) - c₁| < 1 / 16 := by
            by_contra hge
            have h1 := hDist_deep _ hq_1 (not_lt.mp hge) _ hu₀'_S
            linarith
          have hub_eq_Hlin : u_box (B_H (ι_ref (Pi.single v' 1))) =
              H_lin₁ (ι_ref (Pi.single v' 1)) := by
            have hmk : (QuotientAddGroup.mk (u_box (B_H (ι_ref (Pi.single v' 1)))) :
                AddCircle (1 : ℝ)) = QuotientAddGroup.mk (H_lin₁ (ι_ref (Pi.single v' 1))) := by
              rw [← hψ1_ubox _ hq_1, hq_E, hHl_ψ]
            have htri := abs_sub_le (u_box (B_H (ι_ref (Pi.single v' 1)))) c₁
              (H_lin₁ (ι_ref (Pi.single v' 1)))
            rw [abs_sub_comm c₁] at htri
            exact hMod1_eq hmk (by linarith)
          have hr_ne : max (|B_H (ι_ref (Pi.single v' 1)) 0|)
              (|B_H (ι_ref (Pi.single v' 1)) 1|) ≠ 3 / 4 := by
            intro hr_eq
            exact hzv'_notS (hq_E ▸ (hE_Sall _ hq_1).mpr hr_eq)
          have hσ_sq : σ_attach * σ_attach = 1 := by rcases hσ_cases with rfl | rfl <;> norm_num
          have hprod_eq : (h_K' v' - c₁) * (H_lin₁ (ι_ref (Pi.single v' 1)) - c₁) =
              (σ_attach * (h_K' v' - c₁)) *
              (σ_attach * (u_box (B_H (ι_ref (Pi.single v' 1))) - c₁)) := by
            rw [hub_eq_Hlin]
            calc (h_K' v' - c₁) * (H_lin₁ (ι_ref (Pi.single v' 1)) - c₁)
                = (σ_attach * σ_attach) * ((h_K' v' - c₁) *
                    (H_lin₁ (ι_ref (Pi.single v' 1)) - c₁)) := by rw [hσ_sq, one_mul]
              _ = _ := by ring
          rw [hprod_eq]
          rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
          · 
            have hz_ne34 : |B_H (ι_ref (Pi.single v' 1)) 2| ≠ 3 / 4 := by
              intro hz_eq
              have hm0 : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
                  (|B_H (ι_ref (Pi.single v' 1)) 1|))
                  (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) = 0 := by
                rw [hz_eq, sub_self]
                exact min_eq_right (by linarith)
              exact hv'_notX ((hX0Prime_iff_m0 v' _ hq_1 hq_E).mpr hm0)
            have hz_gt34 : 3 / 4 < |B_H (ι_ref (Pi.single v' 1)) 2| := by
              rcases hBoxes with ⟨hBox1, _⟩ | hBox2 | hBox3
              · exfalso
                linarith [hBox1 (Pi.single v' 1) (hSingle_in_simp hv'_t')]
              · exfalso
                
                have hf'_props : ∀ z ∈ zhSimplexCarrier K'.n f',
                    max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) = 3 / 4 ∧
                    |B_H (ι_ref z) 2| = 3 / 4 := by
                  intro z hz_f'
                  have hz_t' : z ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
                    hSimp_mono hf'_sub_t' hz_f'
                  obtain ⟨⟨hqz_H, _⟩, hqz_E⟩ := hH_in z hz_t'
                  have hqz_1 := hCell_sub_cube1 hH hqz_H
                  obtain ⟨hz_S, hz_notA⟩ := hf'_Srem ⟨z, hz_f', rfl⟩
                  have hr_eq : max (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|) = 3 / 4 :=
                    (hE_Sall _ hqz_1).mp (hqz_E.symm ▸ hz_S)
                  have hz_ge : 3 / 4 ≤ |B_H (ι_ref z) 2| := by
                    by_contra hlt
                    exact hz_notA ⟨B_H (ι_ref z), ⟨hqz_1, hr_eq, not_le.mp hlt⟩, hqz_E⟩
                  exact ⟨hr_eq, le_antisymm (hBox2 z hz_t').2 hz_ge⟩
                have hz2_const : ∀ z₁ ∈ zhSimplexCarrier K'.n f', ∀ z₂ ∈ zhSimplexCarrier K'.n f',
                    B_H (ι_ref z₁) 2 = B_H (ι_ref z₂) 2 := by
                  intro z₁ hz₁ z₂ hz₂
                  have ha1 : B_H (ι_ref z₁) 2 = 3 / 4 ∨ B_H (ι_ref z₁) 2 = -(3 / 4) :=
                    (abs_eq (by norm_num)).mp (hf'_props z₁ hz₁).2
                  have ha2 : B_H (ι_ref z₂) 2 = 3 / 4 ∨ B_H (ι_ref z₂) 2 = -(3 / 4) :=
                    (abs_eq (by norm_num)).mp (hf'_props z₂ hz₂).2
                  rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
                  · rw [h1, h2]
                  · exfalso
                    let z_m : Fin K'.n → ℝ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
                    have hzm_f' : z_m ∈ zhSimplexCarrier K'.n f' := by
                      refine ⟨fun i => by dsimp [z_m]; linarith [hz₁.1 i, hz₂.1 i], ?_, fun i hi => ?_⟩
                      · dsimp only [z_m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                            hz₁.2.1, hz₂.2.1]
                        norm_num
                      · dsimp only [z_m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                        rw [hz₁.2.2 i hi, hz₂.2.2 i hi]; ring
                    have hBH_aff : ∀ z : Fin K₁.n → ℝ, B_H z = B_H.linear z + B_H 0 :=
                      fun z => by simpa [vadd_eq_add] using B_H.map_vadd 0 z
                    have hzm_val : B_H (ι_ref z_m) 2 = 0 := by
                      have hv1 : B_H.linear (ι_ref z₁) 2 + B_H 0 2 = 3 / 4 := by
                        have h := h1; rw [hBH_aff] at h; exact h
                      have hv2 : B_H.linear (ι_ref z₂) 2 + B_H 0 2 = -(3 / 4) := by
                        have h := h2; rw [hBH_aff] at h; exact h
                      dsimp only [z_m]
                      rw [map_add, ι_ref.map_smul, ι_ref.map_smul, hBH_aff, map_add,
                          B_H.linear.map_smul, B_H.linear.map_smul]
                      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv1 hv2 ⊢
                      linarith
                    have hm_abs := (hf'_props z_m hzm_f').2
                    rw [hzm_val, abs_zero] at hm_abs
                    norm_num at hm_abs
                  · exfalso
                    let z_m : Fin K'.n → ℝ := (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂
                    have hzm_f' : z_m ∈ zhSimplexCarrier K'.n f' := by
                      refine ⟨fun i => by dsimp [z_m]; linarith [hz₁.1 i, hz₂.1 i], ?_, fun i hi => ?_⟩
                      · dsimp only [z_m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                            hz₁.2.1, hz₂.2.1]
                        norm_num
                      · dsimp only [z_m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                        rw [hz₁.2.2 i hi, hz₂.2.2 i hi]; ring
                    have hBH_aff : ∀ z : Fin K₁.n → ℝ, B_H z = B_H.linear z + B_H 0 :=
                      fun z => by simpa [vadd_eq_add] using B_H.map_vadd 0 z
                    have hzm_val : B_H (ι_ref z_m) 2 = 0 := by
                      have hv1 : B_H.linear (ι_ref z₁) 2 + B_H 0 2 = -(3 / 4) := by
                        have h := h1; rw [hBH_aff] at h; exact h
                      have hv2 : B_H.linear (ι_ref z₂) 2 + B_H 0 2 = 3 / 4 := by
                        have h := h2; rw [hBH_aff] at h; exact h
                      dsimp only [z_m]
                      rw [map_add, ι_ref.map_smul, ι_ref.map_smul, hBH_aff, map_add,
                          B_H.linear.map_smul, B_H.linear.map_smul]
                      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv1 hv2 ⊢
                      linarith
                    have hm_abs := (hf'_props z_m hzm_f').2
                    rw [hzm_val, abs_zero] at hm_abs
                    norm_num at hm_abs
                  · rw [h1, h2]
                have hInj_BH : ∀ z₁ ∈ zhSimplexCarrier K'.n f', ∀ z₂ ∈ zhSimplexCarrier K'.n f',
                    B_H (ι_ref z₁) = B_H (ι_ref z₂) → z₁ = z₂ := by
                  intro z₁ hz₁ z₂ hz₂ hBH_eq
                  have hz₁_t' : z₁ ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
                    hSimp_mono hf'_sub_t' hz₁
                  have hz₂_t' : z₂ ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
                    hSimp_mono hf'_sub_t' hz₂
                  have href_eq : ι_ref z₁ = ι_ref z₂ := by
                    rw [← (hH_in z₁ hz₁_t').2, hBH_eq, (hH_in z₂ hz₂_t').2]
                  exact hInj_ref ⟨t', ht', hz₁_t'⟩ ⟨t', ht', hz₂_t'⟩ href_eq
                have hBH_aff : ∀ z : Fin K₁.n → ℝ, B_H z = B_H.linear z + B_H 0 :=
                  fun z => by simpa [vadd_eq_add] using B_H.map_vadd 0 z
                have hBH_comb2 : ∀ (θ : ℝ) (z₁ z₃ : Fin K'.n → ℝ) (i : Fin 3),
                    B_H (ι_ref ((1 - θ) • z₁ + θ • z₃)) i =
                      (1 - θ) * B_H (ι_ref z₁) i + θ * B_H (ι_ref z₃) i := by
                  intro θ z₁ z₃ i
                  rw [ι_ref.map_add, ι_ref.map_smul, ι_ref.map_smul, hBH_aff, B_H.linear.map_add,
                      B_H.linear.map_smul, B_H.linear.map_smul,
                      hBH_aff (ι_ref z₁), hBH_aff (ι_ref z₃)]
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                have hBH_comb3 : ∀ (z₁ z₂ z₃ : Fin K'.n → ℝ) (i : Fin 3),
                    B_H (ι_ref ((1 / 3 : ℝ) • z₁ + (1 / 3 : ℝ) • z₂ + (1 / 3 : ℝ) • z₃)) i =
                      (B_H (ι_ref z₁) i + B_H (ι_ref z₂) i + B_H (ι_ref z₃) i) / 3 := by
                  intro z₁ z₂ z₃ i
                  rw [ι_ref.map_add, ι_ref.map_add,
                      ι_ref.map_smul, ι_ref.map_smul, ι_ref.map_smul, hBH_aff,
                      B_H.linear.map_add, B_H.linear.map_add,
                      B_H.linear.map_smul, B_H.linear.map_smul, B_H.linear.map_smul,
                      hBH_aff (ι_ref z₁), hBH_aff (ι_ref z₂), hBH_aff (ι_ref z₃)]
                  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
                obtain ⟨va, vb, vc, hvab, hvac, hvbc, hf'_eq⟩ := Finset.card_eq_three.mp hf'_card
                have hva_f : va ∈ f' := by simp [hf'_eq]
                have hvb_f : vb ∈ f' := by simp [hf'_eq]
                have hvc_f : vc ∈ f' := by simp [hf'_eq]
                have hea := hSingle_in_simp hva_f
                have heb := hSingle_in_simp hvb_f
                have hec := hSingle_in_simp hvc_f
                let z_bar : Fin K'.n → ℝ :=
                  (1 / 3 : ℝ) • Pi.single va (1 : ℝ) + (1 / 3 : ℝ) • Pi.single vb (1 : ℝ) +
                    (1 / 3 : ℝ) • Pi.single vc (1 : ℝ)
                have hzbar_f : z_bar ∈ zhSimplexCarrier K'.n f' := by
                  refine ⟨fun i => by
                      dsimp only [z_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      linarith [hea.1 i, heb.1 i, hec.1 i], ?_, fun i hi => ?_⟩
                  · dsimp only [z_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                        hea.2.1, heb.2.1, hec.2.1]
                    norm_num
                  · dsimp only [z_bar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    rw [hea.2.2 i hi, heb.2.2 i hi, hec.2.2 i hi]; ring
                have hCollinear_contra : ∀ (k₁ : Fin 3) (u₁ u₂ u₃ : Fin K'.n),
                    u₁ ∈ f' → u₂ ∈ f' → u₃ ∈ f' →
                    u₂ ≠ u₁ → u₂ ≠ u₃ →
                    (∀ i : Fin 3, i ≠ k₁ →
                      B_H (ι_ref (Pi.single u₁ 1)) i = B_H (ι_ref (Pi.single u₂ 1)) i ∧
                      B_H (ι_ref (Pi.single u₃ 1)) i = B_H (ι_ref (Pi.single u₂ 1)) i) →
                    B_H (ι_ref (Pi.single u₁ 1)) k₁ ≤ B_H (ι_ref (Pi.single u₂ 1)) k₁ →
                    B_H (ι_ref (Pi.single u₂ 1)) k₁ ≤ B_H (ι_ref (Pi.single u₃ 1)) k₁ →
                    False := by
                  intro k₁ u₁ u₂ u₃ hu₁ hu₂ hu₃ h21 h23 hConst hle12 hle23
                  let t₁ := B_H (ι_ref (Pi.single u₁ 1)) k₁
                  let t₂ := B_H (ι_ref (Pi.single u₂ 1)) k₁
                  let t₃ := B_H (ι_ref (Pi.single u₃ 1)) k₁
                  let θ : ℝ := if t₃ = t₁ then 0 else (t₂ - t₁) / (t₃ - t₁)
                  have hθ_props : 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * t₁ + θ * t₃ = t₂ := by
                    dsimp only [θ]
                    by_cases hEq_t : t₃ = t₁
                    · rw [if_pos hEq_t]
                      exact ⟨le_rfl, by norm_num,
                        by dsimp [t₁, t₂, t₃] at hEq_t hle12 hle23 ⊢; linarith⟩
                    · rw [if_neg hEq_t]
                      have hpos : 0 < t₃ - t₁ := by
                        have : t₁ ≤ t₃ := le_trans hle12 hle23
                        exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hEq_t))
                      refine ⟨div_nonneg (by dsimp [t₁, t₂]; linarith) (le_of_lt hpos),
                              (div_le_one hpos).mpr (by dsimp [t₁, t₂, t₃]; linarith), ?_⟩
                      have hne : t₃ - t₁ ≠ 0 := ne_of_gt hpos
                      field_simp [hne]
                      ring
                  obtain ⟨hθ0, hθ1, hθ_eq⟩ := hθ_props
                  have he1 := hSingle_in_simp hu₁
                  have he2 := hSingle_in_simp hu₂
                  have he3 := hSingle_in_simp hu₃
                  let z_θ : Fin K'.n → ℝ :=
                    (1 - θ) • Pi.single u₁ (1 : ℝ) + θ • Pi.single u₃ (1 : ℝ)
                  have hzθ_f : z_θ ∈ zhSimplexCarrier K'.n f' := by
                    refine ⟨fun i => by
                        dsimp only [z_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                        exact add_nonneg (mul_nonneg (by linarith) (he1.1 i))
                          (mul_nonneg hθ0 (he3.1 i)),
                      ?_, fun i hi => ?_⟩
                    · dsimp only [z_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                          he1.2.1, he3.2.1]
                      ring
                    · dsimp only [z_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      rw [he1.2.2 i hi, he3.2.2 i hi]; ring
                  have hB_eq : B_H (ι_ref z_θ) = B_H (ι_ref (Pi.single u₂ 1)) := by
                    ext i
                    rw [hBH_comb2 θ (Pi.single u₁ 1) (Pi.single u₃ 1) i]
                    by_cases hik : i = k₁
                    · subst hik; exact hθ_eq
                    · obtain ⟨hc1, hc3⟩ := hConst i hik
                      rw [hc1, hc3]; ring
                  have hz_eq : z_θ = Pi.single u₂ (1 : ℝ) :=
                    hInj_BH z_θ hzθ_f (Pi.single u₂ 1) he2 hB_eq
                  have hval := congrFun hz_eq u₂
                  dsimp only [z_θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
                  rw [Pi.single_eq_of_ne h21, Pi.single_eq_of_ne h23, Pi.single_eq_same] at hval
                  linarith
                have hOrder3 : ∀ (k₁ : Fin 3),
                    (∀ i : Fin 3, i ≠ k₁ →
                      B_H (ι_ref (Pi.single va 1)) i = B_H (ι_ref (Pi.single vb 1)) i ∧
                      B_H (ι_ref (Pi.single vb 1)) i = B_H (ι_ref (Pi.single vc 1)) i) →
                    False := by
                  intro k₁ hConst_abc
                  have hSymm : ∀ (u₁ u₂ u₃ : Fin K'.n),
                      ({u₁, u₂, u₃} : Finset (Fin K'.n)) = {va, vb, vc} →
                      u₂ ≠ u₁ → u₂ ≠ u₃ →
                      B_H (ι_ref (Pi.single u₁ 1)) k₁ ≤ B_H (ι_ref (Pi.single u₂ 1)) k₁ →
                      B_H (ι_ref (Pi.single u₂ 1)) k₁ ≤ B_H (ι_ref (Pi.single u₃ 1)) k₁ →
                      False := by
                    intro u₁ u₂ u₃ hPerm h21 h23 h12 h23_le
                    have hu1 : u₁ ∈ f' := by rw [hf'_eq, ← hPerm]; simp
                    have hu2 : u₂ ∈ f' := by rw [hf'_eq, ← hPerm]; simp
                    have hu3 : u₃ ∈ f' := by rw [hf'_eq, ← hPerm]; simp
                    refine hCollinear_contra k₁ u₁ u₂ u₃ hu1 hu2 hu3 h21 h23
                      (fun i hi => ?_) h12 h23_le
                    obtain ⟨h_ab, h_bc⟩ := hConst_abc i hi
                    have h_eq_a : ∀ u ∈ ({va, vb, vc} : Finset (Fin K'.n)),
                        B_H (ι_ref (Pi.single u 1)) i = B_H (ι_ref (Pi.single va 1)) i := by
                      intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · rfl
                      · exact h_ab.symm
                      · exact (h_ab.trans h_bc).symm
                    have h1a := h_eq_a u₁ (by rw [← hPerm]; simp)
                    have h2a := h_eq_a u₂ (by rw [← hPerm]; simp)
                    have h3a := h_eq_a u₃ (by rw [← hPerm]; simp)
                    exact ⟨h1a.trans h2a.symm, h3a.trans h2a.symm⟩
                  rcases le_total (B_H (ι_ref (Pi.single va 1)) k₁)
                      (B_H (ι_ref (Pi.single vb 1)) k₁) with h_ab | h_ba
                  · rcases le_total (B_H (ι_ref (Pi.single vb 1)) k₁)
                        (B_H (ι_ref (Pi.single vc 1)) k₁) with h_bc | h_cb
                    · exact hSymm va vb vc rfl hvab.symm hvbc h_ab h_bc
                    · rcases le_total (B_H (ι_ref (Pi.single va 1)) k₁)
                          (B_H (ι_ref (Pi.single vc 1)) k₁) with h_ac | h_ca
                      · exact hSymm va vc vb (by ext; simp; tauto) hvac.symm hvbc.symm h_ac h_cb
                      · exact hSymm vc va vb (by ext; simp; tauto) hvac hvab h_ca h_ab
                  · rcases le_total (B_H (ι_ref (Pi.single va 1)) k₁)
                        (B_H (ι_ref (Pi.single vc 1)) k₁) with h_ac | h_ca
                    · exact hSymm vb va vc (by ext; simp; tauto) hvab hvac h_ba h_ac
                    · rcases le_total (B_H (ι_ref (Pi.single vb 1)) k₁)
                          (B_H (ι_ref (Pi.single vc 1)) k₁) with h_bc | h_cb
                      · exact hSymm vb vc va (by ext; simp; tauto) hvbc.symm hvac.symm h_bc h_ca
                      · exact hSymm vc vb va (by ext; simp; tauto) hvbc hvab.symm h_cb h_ba
                have hBound_v : ∀ z ∈ zhSimplexCarrier K'.n f', ∀ k : Fin 2,
                    -(3 / 4 : ℝ) ≤ B_H (ι_ref z) ⟨k.val, by omega⟩ ∧
                      B_H (ι_ref z) ⟨k.val, by omega⟩ ≤ 3 / 4 := by
                  intro z hz k
                  have hrim := (hf'_props z hz).1
                  fin_cases k
                  · exact abs_le.mp
                      ((le_max_left (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|)).trans_eq hrim)
                  · exact abs_le.mp
                      ((le_max_right (|B_H (ι_ref z) 0|) (|B_H (ι_ref z) 1|)).trans_eq hrim)
                have hbar_rim := (hf'_props z_bar hzbar_f).1
                rcases max_choice (|B_H (ι_ref z_bar) 0|) (|B_H (ι_ref z_bar) 1|) with hmax0 | hmax1
                · rw [hmax0] at hbar_rim
                  have havg := hBH_comb3 (Pi.single va 1) (Pi.single vb 1) (Pi.single vc 1) 0
                  have hba := hBound_v _ hea 0; dsimp at hba
                  have hbb := hBound_v _ heb 0; dsimp at hbb
                  have hbc_bd := hBound_v _ hec 0; dsimp at hbc_bd
                  have h0_eq : B_H (ι_ref (Pi.single va 1)) 0 = B_H (ι_ref (Pi.single vb 1)) 0 ∧
                      B_H (ι_ref (Pi.single vb 1)) 0 = B_H (ι_ref (Pi.single vc 1)) 0 := by
                    rcases (abs_eq (by norm_num)).mp hbar_rim with hp | hn
                    · exact ⟨by linarith, by linarith⟩
                    · exact ⟨by linarith, by linarith⟩
                  refine hOrder3 1 fun i hi => ?_
                  rcases hFin3 i with rfl | rfl | rfl
                  · exact h0_eq
                  · exact False.elim (hi rfl)
                  · exact ⟨hz2_const _ hea _ heb, hz2_const _ heb _ hec⟩
                · rw [hmax1] at hbar_rim
                  have havg := hBH_comb3 (Pi.single va 1) (Pi.single vb 1) (Pi.single vc 1) 1
                  have hba := hBound_v _ hea 1; dsimp at hba
                  have hbb := hBound_v _ heb 1; dsimp at hbb
                  have hbc_bd := hBound_v _ hec 1; dsimp at hbc_bd
                  have h1_eq : B_H (ι_ref (Pi.single va 1)) 1 = B_H (ι_ref (Pi.single vb 1)) 1 ∧
                      B_H (ι_ref (Pi.single vb 1)) 1 = B_H (ι_ref (Pi.single vc 1)) 1 := by
                    rcases (abs_eq (by norm_num)).mp hbar_rim with hp | hn
                    · exact ⟨by linarith, by linarith⟩
                    · exact ⟨by linarith, by linarith⟩
                  refine hOrder3 0 fun i hi => ?_
                  rcases hFin3 i with rfl | rfl | rfl
                  · exact False.elim (hi rfl)
                  · exact h1_eq
                  · exact ⟨hz2_const _ hea _ heb, hz2_const _ heb _ hec⟩
              · exact lt_of_le_of_ne (hBox3 (Pi.single v' 1) (hSingle_in_simp hv'_t')).2
                  (Ne.symm hz_ne34)
            have hm_pos : 0 < min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
                (|B_H (ι_ref (Pi.single v' 1)) 1|))
                (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) :=
              lt_min (by linarith) (by linarith)
            rw [hh'_eq]
            exact mul_pos ((hUSurg_law _ hq_1).2.2 hm_pos).1 (hubox_in _ hq_1 hr_lt).1
          · 
            have hm_neg : min (3 / 4 - max (|B_H (ι_ref (Pi.single v' 1)) 0|)
                (|B_H (ι_ref (Pi.single v' 1)) 1|))
                (|B_H (ι_ref (Pi.single v' 1)) 2| - 3 / 4) < 0 :=
              lt_of_le_of_lt (min_le_left _ _) (by linarith)
            rw [hh'_eq]
            exact mul_pos_of_neg_of_neg ((hUSurg_law _ hq_1).2.1 hm_neg).2
              (hubox_out _ hq_1 hr_gt).2
        · 
          obtain ⟨hh'_eq_Hlin, _⟩ := hAout_height_eq t' u₀' ht' hu₀'_t' hu₀'_S hSubOut hAout
          rw [hh'_eq_Hlin v' hv'_t']
          exact mul_self_pos.mpr hHl_ne
      
      have hHlin_old_neg : ∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old_neg),
          z ∉ S_all → H_lin₁ z < c₁ := by
        intro z hz hz_notS
        have hz_K1 : z ∈ K₁.carrier := ⟨t_old_neg, ht_on, hz⟩
        have hex_j : ∃ j : Fin K₁.n, j ∉ X₀₁ ∧ z j ≠ 0 := by
          by_contra hAll; push_neg at hAll
          exact hz_notS ((hFull_Sall z hz_K1).mpr hAll)
        obtain ⟨j₀, hj₀_notX, hj₀_ne⟩ := hex_j
        have hj₀_t : j₀ ∈ zhTetFinset t_old_neg := by
          by_contra hnot; exact hj₀_ne (hz.2.2 j₀ hnot)
        have hj₀_pos : 0 < z j₀ := lt_of_le_of_ne (hz.1 j₀) (Ne.symm hj₀_ne)
        have h1 : H_lin₁ z - c₁ = ∑ i ∈ zhTetFinset t_old_neg \ X₀₁, z i * (h_K₁ i - c₁) := by
          change (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = _
          have hs1 : (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = ∑ i : Fin K₁.n, z i * (h_K₁ i - c₁) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2.1, one_mul]
          rw [hs1]
          have hs2 : (∑ i : Fin K₁.n, z i * (h_K₁ i - c₁)) =
              ∑ i ∈ zhTetFinset t_old_neg, z i * (h_K₁ i - c₁) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            rw [hz.2.2 i hi, zero_mul]
          rw [hs2]; symm
          refine Finset.sum_subset Finset.sdiff_subset fun i hi_t hi_not => ?_
          rw [Finset.mem_sdiff, not_and_or, not_not] at hi_not
          rcases hi_not with hno | hi_X
          · exact False.elim (hno hi_t)
          · rw [hh1_X01 i hi_X, sub_self, mul_zero]
        have hlt0 : H_lin₁ z - c₁ < 0 := by
          rw [h1]
          refine lt_of_lt_of_le ?_ (Finset.sum_const_zero (s := zhTetFinset t_old_neg \ X₀₁)).le
          refine Finset.sum_lt_sum (fun i hi => ?_)
            ⟨j₀, Finset.mem_sdiff.mpr ⟨hj₀_t, hj₀_notX⟩, ?_⟩
          · rcases Finset.mem_sdiff.mp hi with ⟨hi_t, hi_notX⟩
            have hi_notf : i ∈ zhTetFinset t_old_neg \ f_old :=
              Finset.mem_sdiff.mpr ⟨hi_t, fun hif => hi_notX (hf_old_sub_X01 hif)⟩
            exact mul_nonpos_of_nonneg_of_nonpos (hz.1 i) (by linarith [h_on i hi_notf])
          · have hj₀_notf : j₀ ∈ zhTetFinset t_old_neg \ f_old :=
              Finset.mem_sdiff.mpr ⟨hj₀_t, fun hjf => hj₀_notX (hf_old_sub_X01 hjf)⟩
            exact mul_neg_of_pos_of_neg hj₀_pos (by linarith [h_on j₀ hj₀_notf])
        linarith
      have hHlin_old_pos : ∀ z ∈ zhSimplexCarrier K₁.n (zhTetFinset t_old_pos),
          z ∉ S_all → c₁ < H_lin₁ z := by
        intro z hz hz_notS
        have hz_K1 : z ∈ K₁.carrier := ⟨t_old_pos, ht_op, hz⟩
        have hex_j : ∃ j : Fin K₁.n, j ∉ X₀₁ ∧ z j ≠ 0 := by
          by_contra hAll; push_neg at hAll
          exact hz_notS ((hFull_Sall z hz_K1).mpr hAll)
        obtain ⟨j₀, hj₀_notX, hj₀_ne⟩ := hex_j
        have hj₀_t : j₀ ∈ zhTetFinset t_old_pos := by
          by_contra hnot; exact hj₀_ne (hz.2.2 j₀ hnot)
        have hj₀_pos : 0 < z j₀ := lt_of_le_of_ne (hz.1 j₀) (Ne.symm hj₀_ne)
        have h1 : H_lin₁ z - c₁ = ∑ i ∈ zhTetFinset t_old_pos \ X₀₁, z i * (h_K₁ i - c₁) := by
          change (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = _
          have hs1 : (∑ i : Fin K₁.n, z i * h_K₁ i) - c₁ = ∑ i : Fin K₁.n, z i * (h_K₁ i - c₁) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2.1, one_mul]
          rw [hs1]
          have hs2 : (∑ i : Fin K₁.n, z i * (h_K₁ i - c₁)) =
              ∑ i ∈ zhTetFinset t_old_pos, z i * (h_K₁ i - c₁) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            rw [hz.2.2 i hi, zero_mul]
          rw [hs2]; symm
          refine Finset.sum_subset Finset.sdiff_subset fun i hi_t hi_not => ?_
          rw [Finset.mem_sdiff, not_and_or, not_not] at hi_not
          rcases hi_not with hno | hi_X
          · exact False.elim (hno hi_t)
          · rw [hh1_X01 i hi_X, sub_self, mul_zero]
        have hgt0 : 0 < H_lin₁ z - c₁ := by
          rw [h1]
          refine lt_of_le_of_lt (Finset.sum_const_zero (s := zhTetFinset t_old_pos \ X₀₁)).symm.le ?_
          refine Finset.sum_lt_sum (fun i hi => ?_)
            ⟨j₀, Finset.mem_sdiff.mpr ⟨hj₀_t, hj₀_notX⟩, ?_⟩
          · rcases Finset.mem_sdiff.mp hi with ⟨hi_t, hi_notX⟩
            have hi_notf : i ∈ zhTetFinset t_old_pos \ f_old :=
              Finset.mem_sdiff.mpr ⟨hi_t, fun hif => hi_notX (hf_old_sub_X01 hif)⟩
            exact mul_nonneg (hz.1 i) (by linarith [h_op i hi_notf])
          · have hj₀_notf : j₀ ∈ zhTetFinset t_old_pos \ f_old :=
              Finset.mem_sdiff.mpr ⟨hj₀_t, fun hjf => hj₀_notX (hf_old_sub_X01 hjf)⟩
            exact mul_pos hj₀_pos (by linarith [h_op j₀ hj₀_notf])
        linarith
      refine ⟨⟨t'_neg, ht'_neg, hf'_neg, fun v' hv' => ?_⟩,
              ⟨t'_pos, ht'_pos, hf'_pos, fun v' hv' => ?_⟩⟩
      · obtain ⟨hv'_notX, hzv'_notS⟩ := hOff_neg v' hv'
        have hprod := hSign_match t'_neg t_old_neg ht'_neg hf'_neg ht_on hf_on hSub_neg
          v' hv' hv'_notX hzv'_notS
        have hv'_t' : v' ∈ zhTetFinset t'_neg := (Finset.mem_sdiff.mp hv').1
        have hHl_neg : H_lin₁ (ι_ref (Pi.single v' 1)) - c₁ < 0 := by
          have hlt := hHlin_old_neg _
            (hSub_neg ⟨Pi.single v' 1, hSingle_in_simp hv'_t', rfl⟩) hzv'_notS
          linarith
        nlinarith
      · obtain ⟨hv'_notX, hzv'_notS⟩ := hOff_pos v' hv'
        have hprod := hSign_match t'_pos t_old_pos ht'_pos hf'_pos ht_op hf_op hSub_pos
          v' hv' hv'_notX hzv'_notS
        have hv'_t' : v' ∈ zhTetFinset t'_pos := (Finset.mem_sdiff.mp hv').1
        have hHl_pos : 0 < H_lin₁ (ι_ref (Pi.single v' 1)) - c₁ := by
          have hgt := hHlin_old_pos _
            (hSub_pos ⟨Pi.single v' 1, hSingle_in_simp hv'_t', rfl⟩) hzv'_notS
          linarith
        nlinarith

  
  exact ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
    hFC1_K', hPre_K', hInj_ιK', hCarr_K',
    hCl_m', hCl_p', hCl_s', hDisj_mp', hDisj_ms', hDisj_ps', hBdry_K',
    hImg_Tm', hImg_Tp', hShell_K', hParTet_K', hSafe_K',
    hCont_ψ', hCont_y2', hy2'_φ1, hEx_GK',
    hSlab_m', hSlab_p', hψ'_r3, hAffLift_K', hRefl_K',
    hCF_verts', hLevel_K', hCF_no4', hCF_chord',
    hLinks_v, hLinks_e, hLinks_bdryC,
    ⟨h_K', hh'_X0', hh'_tet, hh'_two⟩,
    hLinks_lk⟩


theorem cut2ad_usurg_blend_and_proper_slice_preservation : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      ∀ (K₁ : ZHCombMan3)
        (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
        (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
        (X₀₁ C_star₁ : Finset (Fin K₁.n))
        (ψ_K₁ y₂_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
        (σ_attach α_mid : ℝ)
        (E_box₁ : R3 → (Fin K₁.n → ℝ))
        (u_box : R3 → ℝ)
        (cells_E₁ : List PolyCell3)
        (t_of_cell₁ : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁ y₂_K₁ →
        Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
          C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
        ∃ δ_surg : ℝ,
          0 < δ_surg ∧
          ∀ (M_grid : ℕ)
            (ℒ : List (Fin K₁.n → ℝ))
            (K' : ZHCombMan3)
            (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
            (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
            (v_r2_K' v_r3_K' : Fin 4 → Fin K'.n)
            (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
            Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
              r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
              M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
            IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
              K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K'
              (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref)
              (cut2adPsiPrime c₁ σ_attach ψ_K₁ E_box₁ u_box ι_ref)
              (y₂_K₁ ∘ ι_ref) ∧
            Cut2ADSurgeryCoreSpec K₁ X₀₁ E_box₁ K' ι_ref :=
by
  intro _hEquiv hArr
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    _hMan_W11 _hBdry_W11 _ht0 _hInj_ι1
    K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
    ψ_K₁ y₂_K₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁
    hSlice₁ hIso₁
  obtain ⟨δ_surg, hScale⟩ :=
    cut2ad_cell_inv_ubox_affine_and_scale
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁
      hSlice₁ hIso₁
  refine ⟨δ_surg, hScale.1, ?_⟩
  intro M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref hArrSpec
  have hCF : Cut2AD1ClosedFaceAndFullnessSpec W₁₁ K₁ X₀₁ E_box₁ cells_E₁ t_of_cell₁
      δ_surg K' ι_K' ι_ref :=
    cut2ad_closed_face_core_and_chamber_spec hArr
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hSlice₁ hIso₁ hScale hArrSpec
  have hLinks : Cut2AD1LinksAndBdrySpec K₁ X₀₁ E_box₁ K' T_K'_m T_K'_p ι_ref :=
    cut2ad_proper_surf_star_charts_and_rim_links
      fc1sa_flat_star_link_cycle
      pecs_two_regular_graph_cycle_walk
      cut2ad_flat_half_star_link_path
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hSlice₁ hIso₁ hScale hArrSpec hCF
  have hSlice' : IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K'
      (cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref)
      (cut2adPsiPrime c₁ σ_attach ψ_K₁ E_box₁ u_box ι_ref)
      (y₂_K₁ ∘ ι_ref) :=
    cut2ad_usurg_blend_seam_and_proper_slice
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1 X₀₁ C_star₁
      ψ_K₁ y₂_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
      M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
      hSlice₁ hIso₁ hScale hArrSpec hCF hLinks
  have hCore' : Cut2ADSurgeryCoreSpec K₁ X₀₁ E_box₁ K' ι_ref :=
    ⟨hCF.1, hCF.2.1, hCF.2.2.1, hLinks.1, hLinks.2.1,
     hCF.2.2.2.1, hCF.2.2.2.2.1, hCF.2.2.2.2.2.1, hCF.2.2.2.2.2.2.1, hCF.2.2.2.2.2.2.2.1⟩
  exact ⟨hSlice', hCore'⟩


theorem cut2ad_presurgery_subdiv_invariance_and_bystanders : FC1SPSquarePatchToolkit →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsFC1SContractiblePatch N tris → fc1edSurfChi N tris = 1) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₂ r₃ c₁ : ℝ)
      (K₁ : ZHCombMan3)
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K₁_m T_K₁_p S_mid_K₁ : Set (Fin K₁.n → ℝ))
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀₁ C_star₁ : Finset (Fin K₁.n))
      (ψ_K₁ : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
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
      let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star₁)))
      let D_neg := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = -(3 / 4 : ℝ)}
      let D_pos := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧ q 2 = (3 / 4 : ℝ)}
      let X₀_ref := cut2adX0Ref K₁ X₀₁ K' ι_ref
      let X₀' := cut2adX0Prime K₁ X₀₁ E_box₁ K' ι_ref
      let compHasBdry := fun (M : ZHCombMan3) (X C : Finset (Fin M.n)) =>
        (surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C)))).Nonempty
      IsFC1CombMan3 K₁ →
      surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) = X₀₁ →
      (∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀₁)) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
        (∃ t ∈ K₁.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁)) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀₁ →
        ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀₁))) →
      (∀ f ∈ fc1SurfTris K₁ X₀₁, ¬ K₁.isBdryFace f) →
      (∀ e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (e ⊆ f))).length = 2) →
      Cut2ADIsolated2HandleSpec W₁₁ t₀ X₁ r₃ c₁ K₁ ι_K₁ v_r2_1 v_r3_1 X₀₁ ψ_K₁
        C_star₁ σ_attach α_mid E_box₁ u_box cells_E₁ t_of_cell₁ →
      Cut2ADShellPreservingArrSpec W₁₁ t₀ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁
        r₂ r₃ v_r2_1 v_r3_1 δ_surg (cut2adHandleFuncs E_box₁ cells_E₁ t_of_cell₁)
        M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref →
      surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ X₀' →
        ((∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ e ⊆ f_b) ↔
          e ∈ surf2BdryEdges K'.n (fc1SurfTris K' X₀'))) →
      (∀ e ∈ surf2Edges K'.n (fc1SurfTris K' X₀'),
        ((fc1SurfTris K' X₀').filter (fun f => decide (e ⊆ f))).length = 1 ∨
        ((fc1SurfTris K' X₀').filter (fun f => decide (e ⊆ f))).length = 2) →
      Cut2ADSurgeryCoreSpec K₁ X₀₁ E_box₁ K' ι_ref →
      ∃ (C_star_ref : Finset (Fin K'.n)) (bystanders : Finset (Finset (Fin K'.n))),
        let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
        C_star_ref ∈ fc1SurfComps K' X₀_ref ∧
        bystanders = (fc1SurfComps K' X₀_ref).erase C_star_ref ∧
        surf2Verts K'.n tris_pre = C_star_ref ∧
        ι_ref '' surf2Carrier K'.n tris_pre = S_Cstar ∧
        (∀ f' ∈ fc1SurfTris K' X₀_ref,
          (ι_ref '' zhSimplexCarrier K'.n f' ∩ S_Cstar).Nonempty → f' ⊆ C_star_ref) ∧
        fc1edCompChi K' X₀_ref C_star_ref = fc1edCompChi K₁ X₀₁ C_star₁ ∧
        (compHasBdry K₁ X₀₁ C_star₁ ↔ compHasBdry K' X₀_ref C_star_ref) ∧
        (∀ C_r ∈ bystanders,
          C_r ∈ fc1SurfComps K' X₀' ∧
          Disjoint (ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r))))
            (E_box₁ '' closedCube3 1) ∧
          (∀ f' ∈ fc1SurfTris K' X₀', (f' ∩ C_r).Nonempty → f' ⊆ C_r)) ∧
        (∀ v' ∈ X₀' \ bystanders.biUnion id,
          v' ∈ C_star_ref ∨ ι_ref (Pi.single v' 1) ∈ D_neg ∪ D_pos) ∧
        (∑ C' ∈ bystanders, cut2CompWeight K' X₀' C') =
          ∑ C ∈ (fc1SurfComps K₁ X₀₁).erase C_star₁, cut2CompWeight K₁ X₀₁ C :=
by
  
  
  
  have hSingleMem : ∀ {N : ℕ} {s : Finset (Fin N)} {v : Fin N},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro N s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => Pi.single_eq_of_ne (fun h : i = v => hi (h ▸ hv)) _⟩
    · by_cases h : i = v <;> simp [h]
    · rw [Finset.sum_eq_single v (fun j _ hj => Pi.single_eq_of_ne hj _)
        (fun h => absurd (Finset.mem_univ v) h), Pi.single_eq_same]
  have hSingleInj : ∀ {N : ℕ} {u v : Fin N},
      (Pi.single u (1 : ℝ) : Fin N → ℝ) = Pi.single v (1 : ℝ) → u = v := by
    intro N u v h
    by_contra huv
    have h1 := congrFun h u
    rw [Pi.single_eq_same, Pi.single_eq_of_ne huv] at h1
    norm_num at h1
  have hSimpDecomp : ∀ {N : ℕ} {s : Finset (Fin N)} {w : Fin N → ℝ},
      w ∈ zhSimplexCarrier N s → w = ∑ u ∈ s, w u • Pi.single u (1 : ℝ) := by
    intro N s w hw
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i
        (fun j _ hji => by rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero])
        (fun h => absurd hi h), Pi.single_eq_same, mul_one]
    · rw [hw.2.2 i hi, Finset.sum_eq_zero]
      intro j hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [Pi.single_eq_of_ne hij, mul_zero]
  have hSimpMono : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)},
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩
  have hSimpInter : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)},
      zhSimplexCarrier N s₁ ∩ zhSimplexCarrier N s₂ ⊆ zhSimplexCarrier N (s₁ ∩ s₂) := by
    intro N s₁ s₂ w ⟨hw1, hw2⟩
    refine ⟨hw1.1, hw1.2.1, fun i hi => ?_⟩
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with h1 | h2
    · exact hw1.2.2 i h1
    · exact hw2.2.2 i h2
  have hSimpNonempty : ∀ {N : ℕ} {s : Finset (Fin N)} {w : Fin N → ℝ},
      w ∈ zhSimplexCarrier N s → s.Nonempty := by
    intro N s w hw
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have h0 : ∑ i : Fin N, w i = 0 :=
      Finset.sum_eq_zero (fun i _ => hw.2.2 i (by simp [hEmpty]))
    linarith [hw.2.1]
  have hSimpSingleton : ∀ {N : ℕ} {v : Fin N} {w : Fin N → ℝ},
      w ∈ zhSimplexCarrier N {v} → w = Pi.single v (1 : ℝ) := by
    intro N v w hw
    rw [hSimpDecomp hw, Finset.sum_singleton]
    have hsum : w v = 1 := by
      have := hw.2.1
      rw [Finset.sum_eq_single v
        (fun j _ hj => hw.2.2 j (Finset.notMem_singleton.mpr hj))
        (fun h => absurd (Finset.mem_univ v) h)] at this
      exact this
    rw [hsum, one_smul]
  have hBaryMem : ∀ {N : ℕ} {s : Finset (Fin N)}, s.Nonempty →
      simpBarycenter N s ∈ zhSimplexCarrier N s ∧
      ∀ i : Fin N, (0 < simpBarycenter N s i ↔ i ∈ s) := by
    intro N s hs
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hdiv_pos : (0 : ℝ) < (1 : ℝ) / (s.card : ℝ) := div_pos one_pos hcard_pos
    refine ⟨⟨fun i => ?_, ?_, fun i hi => ?_⟩, fun i => ?_⟩
    · simp only [simpBarycenter]
      split_ifs
      · exact le_of_lt hdiv_pos
      · exact le_rfl
    · simp only [simpBarycenter]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ s) = s := by
        ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
    · simp [simpBarycenter, hi]
    · simp only [simpBarycenter]
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => hdiv_pos⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hi⟩
  have hSimpClosed : ∀ (N : ℕ) (s : Finset (Fin N)), IsClosed (zhSimplexCarrier N s) := by
    intro N s
    have hEq : zhSimplexCarrier N s =
        (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
        {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1} ∩
        (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ s → w i = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ s
    · have hUniv : {w : Fin N → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
      rw [hUniv]; exact isClosed_univ
    · have hZero : {w : Fin N → ℝ | i ∉ s → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
  have hSimpCompact : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (zhSimplexCarrier N s) := by
    intro N s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (hSimpClosed N s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hSurfCompact : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCompact (surf2Carrier N tris) := by
    intro N tris
    have hEq : surf2Carrier N tris = ⋃ f ∈ tris.toFinset, zhSimplexCarrier N f := by
      ext w; simp only [surf2Carrier, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]; rfl
    rw [hEq]
    exact tris.toFinset.isCompact_biUnion (fun f _ => hSimpCompact N f)
  have hSimpSubCar : ∀ {M : ZHCombMan3} {s : Finset (Fin M.n)},
      (∃ t ∈ M.tets, s ⊆ zhTetFinset t) → zhSimplexCarrier M.n s ⊆ M.carrier := by
    intro M s ⟨t, ht, hsub⟩ w hw
    exact ⟨t, ht, hSimpMono hsub hw⟩
  have hSurfTrisMem : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (f : Finset (Fin M.n)),
      f ∈ fc1SurfTris M X ↔ f ⊆ X ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
    intro M X f
    simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard,
      decide_eq_true_eq, and_assoc]
  have hSurfTrisNodup : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)),
      (fc1SurfTris M X).Nodup := by
    intro M X
    exact (X.powersetCard 3).nodup_toList.filter _
  have hAdjSymm : ∀ {N : ℕ} {tris : List (Finset (Fin N))} {u v : Fin N},
      fc1SurfAdj tris u v → fc1SurfAdj tris v u := by
    intro N tris u v ⟨f, hf, hu, hv⟩
    exact ⟨f, hf, hv, hu⟩
  have hRTGSymm : ∀ {N : ℕ} {tris : List (Finset (Fin N))} {u v : Fin N},
      Relation.ReflTransGen (fc1SurfAdj tris) u v →
      Relation.ReflTransGen (fc1SurfAdj tris) v u := by
    intro N tris u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hAdjSymm hstep) ih
  have hCompProps : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)),
      surf2Verts M.n (fc1SurfTris M X) = X →
      (∀ v ∈ X, v ∈ fc1CompVerts M X v ∧ fc1CompVerts M X v ∈ fc1SurfComps M X) ∧
      (∀ C ∈ fc1SurfComps M X,
        C.Nonempty ∧ C ⊆ X ∧
        (∀ u ∈ C, fc1CompVerts M X u = C) ∧
        (∀ C' ∈ fc1SurfComps M X, C ≠ C' → Disjoint C C') ∧
        (∀ f ∈ fc1SurfTris M X, (f ∩ C).Nonempty → f ⊆ C) ∧
        surf2Verts M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) = C ∧
        surf2Edges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) =
          (surf2Edges M.n (fc1SurfTris M X)).filter (fun e => e ⊆ C) ∧
        surf2BdryEdges M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) =
          (surf2BdryEdges M.n (fc1SurfTris M X)).filter (fun e => e ⊆ C)) := by
    intro M X hVX
    have hCompSelf : ∀ v ∈ X, v ∈ fc1CompVerts M X v ∧ fc1CompVerts M X v ∈ fc1SurfComps M X := by
      intro v hv
      refine ⟨?_, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
      simp [fc1CompVerts, hv, Relation.ReflTransGen.refl]
    have hCompEq : ∀ u ∈ X, ∀ v ∈ X,
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v u →
        fc1CompVerts M X u = fc1CompVerts M X v := by
      intro u _ v _ hvu
      ext w
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨fun ⟨hw, huw⟩ => ⟨hw, hvu.trans huw⟩,
             fun ⟨hw, hvw⟩ => ⟨hw, (hRTGSymm hvu).trans hvw⟩⟩
    refine ⟨hCompSelf, ?_⟩
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨v₀, hv₀, rfl⟩
    have hSub : fc1CompVerts M X v₀ ⊆ X := by
      intro u hu; exact (by simpa [fc1CompVerts] using hu : u ∈ X ∧ _).1
    have hNE : (fc1CompVerts M X v₀).Nonempty := ⟨v₀, (hCompSelf v₀ hv₀).1⟩
    have hRep : ∀ u ∈ fc1CompVerts M X v₀, fc1CompVerts M X u = fc1CompVerts M X v₀ := by
      intro u hu
      have hu' : u ∈ X ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v₀ u := by
        simpa [fc1CompVerts] using hu
      exact hCompEq u hu'.1 v₀ hv₀ hu'.2
    have hDisj : ∀ C' ∈ fc1SurfComps M X,
        fc1CompVerts M X v₀ ≠ C' → Disjoint (fc1CompVerts M X v₀) C' := by
      intro C' hC' hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hC' with ⟨v₁, hv₁, rfl⟩
      have hu2' : u ∈ X ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v₁ u := by
        simpa [fc1CompVerts] using hu2
      have eq1 := hRep u hu1
      have eq2 := hCompEq u hu2'.1 v₁ hv₁ hu2'.2
      exact hne (eq1.symm.trans eq2)
    have hTriCl : ∀ f ∈ fc1SurfTris M X,
        (f ∩ fc1CompVerts M X v₀).Nonempty → f ⊆ fc1CompVerts M X v₀ := by
      intro f hf ⟨u, hu⟩
      rcases Finset.mem_inter.mp hu with ⟨huf, huC⟩
      have huC' : u ∈ X ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v₀ u := by
        simpa [fc1CompVerts] using huC
      have hfX : f ⊆ X := ((hSurfTrisMem M X f).mp hf).1
      intro w hwf
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨hfX hwf, huC'.2.tail ⟨f, hf, huf, hwf⟩⟩
    set C₀ := fc1CompVerts M X v₀
    let trisC := (fc1SurfTris M X).filter (fun f => decide (f ⊆ C₀))
    have hVC : surf2Verts M.n trisC = C₀ := by
      ext u
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hf, huf⟩
        simp only [trisC, List.mem_filter, decide_eq_true_eq] at hf
        exact hf.2 huf
      · intro huC
        have huX : u ∈ surf2Verts M.n (fc1SurfTris M X) := hVX.symm ▸ hSub huC
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at huX
        rcases huX with ⟨f, hf, huf⟩
        refine ⟨f, ?_, huf⟩
        simp only [trisC, List.mem_filter, decide_eq_true_eq]
        exact ⟨hf, hTriCl f hf ⟨u, Finset.mem_inter.mpr ⟨huf, huC⟩⟩⟩
    have hEC : surf2Edges M.n trisC =
        (surf2Edges M.n (fc1SurfTris M X)).filter (fun e => e ⊆ C₀) := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he2, f, hf, hef⟩
        simp only [trisC, List.mem_filter, decide_eq_true_eq] at hf
        exact ⟨⟨he2, f, hf.1, hef⟩, hef.trans hf.2⟩
      · rintro ⟨⟨he2, f, hf, hef⟩, heC⟩
        have heNE : e.Nonempty := Finset.card_pos.mp (by omega)
        rcases heNE with ⟨u, hue⟩
        have hfC : f ⊆ C₀ := hTriCl f hf ⟨u, Finset.mem_inter.mpr ⟨hef hue, heC hue⟩⟩
        refine ⟨he2, f, ?_, hef⟩
        simp only [trisC, List.mem_filter, decide_eq_true_eq]
        exact ⟨hf, hfC⟩
    have hBEC : surf2BdryEdges M.n trisC =
        (surf2BdryEdges M.n (fc1SurfTris M X)).filter (fun e => e ⊆ C₀) := by
      have hFiltEq : ∀ e : Finset (Fin M.n), e.Nonempty → e ⊆ C₀ →
          trisC.filter (fun f => decide (e ⊆ f)) =
            (fc1SurfTris M X).filter (fun f => decide (e ⊆ f)) := by
        intro e ⟨u, hue⟩ heC
        simp only [trisC, List.filter_filter]
        refine List.filter_congr (fun f hf => ?_)
        by_cases hef : e ⊆ f
        · have hfC : f ⊆ C₀ := hTriCl f hf ⟨u, Finset.mem_inter.mpr ⟨hef hue, heC hue⟩⟩
          simp [hef, hfC]
        · simp [hef]
      ext e
      simp only [surf2BdryEdges, Finset.mem_filter, hEC]
      constructor
      · rintro ⟨⟨heE, heC⟩, hlen⟩
        have he2 : e.card = 2 := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at heE
          exact heE.1
        rw [hFiltEq e (Finset.card_pos.mp (by omega)) heC] at hlen
        exact ⟨⟨heE, hlen⟩, heC⟩
      · rintro ⟨⟨heE, hlen⟩, heC⟩
        have he2 : e.card = 2 := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at heE
          exact heE.1
        rw [← hFiltEq e (Finset.card_pos.mp (by omega)) heC] at hlen
        exact ⟨⟨heE, heC⟩, hlen⟩
    exact ⟨hNE, hSub, hRep, hDisj, hTriCl, hVC, hEC, hBEC⟩

  
  intro hTk hChi1
    W₁₁ t₀ X₁ r₂ r₃ c₁ K₁ ι_K₁ T_K₁_m T_K₁_p S_mid_K₁ v_r2_1 v_r3_1
    X₀₁ C_star₁ ψ_K₁ σ_attach α_mid δ_surg E_box₁ u_box cells_E₁ t_of_cell₁
    M_grid ℒ K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' ι_ref
    S_Cstar D_neg D_pos X₀_ref X₀' compHasBdry
    _hMan₁ hVerts₁ _hNo4₁ _hNoChord₁ hBdryEdge₁ hNotBdry₁ _hMult₁
    hIso hRef hVerts' _hBdryEdge' _hMult' hCore
  have hTk_punc := hTk.1
  have hTk_nofold : ∀ (N : ℕ) (f : Finset (Fin N)), f.card = 3 →
      ∀ g : (Fin N → ℝ) → ℝ,
        ContinuousOn g (zhSimplexCarrier N f) → ¬ Set.InjOn g (zhSimplexCarrier N f) :=
    fun N f hf => (hTk.2.1 N f hf).1
  have hTk_sq := hTk.2.2.2.1
  rcases hIso with ⟨-, -, hHandle, -⟩
  rcases hHandle with ⟨hCs₁_mem, -, -, -, -, -, -, -, -, -, -, -, -, hE_Sall, hE_SCstar, -⟩
  rcases hRef with ⟨hMan', -, -, -, -, -, -, hInj_ref, hImg_car, hImg_bdry,
    -, -, -, -, -, -, -, -, -, -, -, hBdryFace_iff, -, -, -, hEdgeChain⟩
  have hVert_K' : ∀ v : Fin K'.n, ∃ t ∈ K'.tets, v ∈ zhTetFinset t := hMan'.2.2.2.1

  
  
  
  rcases hCore with ⟨hVerts_ref, hNo4_ref, hNoChord_ref, hBdryEdge_ref,
    hMult_ref, hTrisRef_iff, hImg_Sall, hTrisPrime_iff, hEdgesPrime, _⟩
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let tris_ref := fc1SurfTris K' X₀_ref
  let w_ref : Fin K'.n → (Fin K₁.n → ℝ) := fun v' => ι_ref (Pi.single v' (1 : ℝ))
  let vSupp : Fin K'.n → Finset (Fin K₁.n) := fun v' =>
    @Finset.filter _ (fun i : Fin K₁.n => 0 < w_ref v' i) (Classical.decPred _) Finset.univ
  let sSupp : Finset (Fin K'.n) → Finset (Fin K₁.n) := fun s' => s'.biUnion vSupp

  have hVertCar' : ∀ v' : Fin K'.n, Pi.single v' (1 : ℝ) ∈ K'.carrier := by
    intro v'
    rcases hVert_K' v' with ⟨t', ht', hv'⟩
    exact ⟨t', ht', hSingleMem hv'⟩
  have hw_car : ∀ v' : Fin K'.n, w_ref v' ∈ K₁.carrier := by
    intro v'
    rw [← hImg_car]
    exact ⟨Pi.single v' 1, hVertCar' v', rfl⟩
  have hw_nonneg : ∀ (v' : Fin K'.n) (i : Fin K₁.n), 0 ≤ w_ref v' i := by
    intro v' i
    rcases hw_car v' with ⟨_, _, hw⟩
    exact hw.1 i
  have hw_sum : ∀ v' : Fin K'.n, ∑ i : Fin K₁.n, w_ref v' i = 1 := by
    intro v'
    rcases hw_car v' with ⟨_, _, hw⟩
    exact hw.2.1
  have hvSupp_mem : ∀ (v' : Fin K'.n) (i : Fin K₁.n), i ∈ vSupp v' ↔ 0 < w_ref v' i := by
    intro v' i
    simp [vSupp]
  have hvSupp_zero : ∀ (v' : Fin K'.n) (i : Fin K₁.n), i ∉ vSupp v' ↔ w_ref v' i = 0 := by
    intro v' i
    rw [hvSupp_mem]
    exact ⟨fun h => le_antisymm (not_lt.mp h) (hw_nonneg v' i), fun h => by simp [h]⟩
  have hvSupp_ne : ∀ v' : Fin K'.n, (vSupp v').Nonempty := by
    intro v'
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have h0 : ∑ i : Fin K₁.n, w_ref v' i = 0 :=
      Finset.sum_eq_zero (fun i _ => (hvSupp_zero v' i).mp (by simp [hEmpty]))
    linarith [hw_sum v']
  have hw_in_simp : ∀ (v' : Fin K'.n) (s : Finset (Fin K₁.n)),
      w_ref v' ∈ zhSimplexCarrier K₁.n s ↔ vSupp v' ⊆ s := by
    intro v' s
    refine ⟨fun hw i hi => ?_, fun hsub => ⟨hw_nonneg v', hw_sum v', fun i hi => ?_⟩⟩
    · by_contra his
      exact ne_of_gt ((hvSupp_mem v' i).mp hi) (hw.2.2 i his)
    · exact (hvSupp_zero v' i).mp (fun his => hi (hsub his))
  have hvSupp_sing : ∀ (v' : Fin K'.n) (x : Fin K₁.n),
      vSupp v' = {x} ↔ w_ref v' = Pi.single x (1 : ℝ) := by
    intro v' x
    constructor
    · intro h
      have hmem : w_ref v' ∈ zhSimplexCarrier K₁.n {x} := (hw_in_simp v' {x}).mpr (by rw [h])
      exact hSimpSingleton hmem
    · intro h
      ext i
      rw [hvSupp_mem, Finset.mem_singleton, h]
      by_cases hix : i = x
      · subst hix; simp
      · simp [hix]
  have hw_inj : ∀ u' v' : Fin K'.n, w_ref u' = w_ref v' → u' = v' := by
    intro u' v' h
    exact hSingleInj (hInj_ref (hVertCar' u') (hVertCar' v') h)
  have hIotaDecomp : ∀ {s' : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ zhSimplexCarrier K'.n s' →
      ∀ i : Fin K₁.n, (ι_ref z) i = ∑ u' ∈ s', z u' * w_ref u' i := by
    intro s' z hz i
    conv_lhs => rw [hSimpDecomp hz, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, w_ref]
  have hSimpImgSub : ∀ (s' : Finset (Fin K'.n)) (s : Finset (Fin K₁.n)),
      ι_ref '' zhSimplexCarrier K'.n s' ⊆ zhSimplexCarrier K₁.n s ↔ sSupp s' ⊆ s := by
    intro s' s
    constructor
    · intro hsub i hi
      simp only [sSupp, Finset.mem_biUnion] at hi
      rcases hi with ⟨u', hu', hiu'⟩
      have hw : w_ref u' ∈ zhSimplexCarrier K₁.n s :=
        hsub ⟨Pi.single u' 1, hSingleMem hu', rfl⟩
      exact (hw_in_simp u' s).mp hw hiu'
    · rintro hsub _ ⟨z, hz, rfl⟩
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hIotaDecomp hz i]
        exact Finset.sum_nonneg (fun u' _ => mul_nonneg (hz.1 u') (hw_nonneg u' i))
      · have h1 : ∑ i : Fin K₁.n, (ι_ref z) i =
            ∑ i : Fin K₁.n, ∑ u' ∈ s', z u' * w_ref u' i :=
          Finset.sum_congr rfl (fun i _ => hIotaDecomp hz i)
        rw [h1, Finset.sum_comm]
        have h2 : ∑ u' ∈ s', ∑ i : Fin K₁.n, z u' * w_ref u' i = ∑ u' ∈ s', z u' := by
          refine Finset.sum_congr rfl (fun u' _ => ?_)
          rw [← Finset.mul_sum, hw_sum u', mul_one]
        rw [h2, Finset.sum_subset (Finset.subset_univ s') (fun u' _ hu' => hz.2.2 u' hu')]
        exact hz.2.1
      · rw [hIotaDecomp hz i]
        refine Finset.sum_eq_zero (fun u' hu' => ?_)
        have hiu' : i ∉ vSupp u' := fun h => hi (hsub (Finset.mem_biUnion.mpr ⟨u', hu', h⟩))
        rw [(hvSupp_zero u' i).mp hiu', mul_zero]
  have hBaryStrict : ∀ {s' : Finset (Fin K'.n)}, s'.Nonempty →
      ∀ i : Fin K₁.n, (0 < (ι_ref (simpBarycenter K'.n s')) i ↔ i ∈ sSupp s') := by
    intro s' hs' i
    have hb := (hBaryMem hs').1
    have hcard_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr hs'.card_pos
    have hdiv_pos : (0 : ℝ) < (1 : ℝ) / (s'.card : ℝ) := div_pos one_pos hcard_pos
    have hnonneg : ∀ u' ∈ s', 0 ≤ simpBarycenter K'.n s' u' * w_ref u' i :=
      fun u' _ => mul_nonneg (hb.1 u') (hw_nonneg u' i)
    have hzero_iff : (ι_ref (simpBarycenter K'.n s')) i = 0 ↔ i ∉ sSupp s' := by
      rw [hIotaDecomp hb i, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
      simp only [sSupp, Finset.mem_biUnion, not_exists, not_and]
      refine ⟨fun h u' hu' => (hvSupp_zero u' i).mpr ?_, fun h u' hu' => ?_⟩
      · have hmul := h u' hu'
        simp only [simpBarycenter, hu', ite_true, mul_eq_zero] at hmul
        exact hmul.resolve_left (ne_of_gt hdiv_pos)
      · rw [(hvSupp_zero u' i).mp (h u' hu'), mul_zero]
    have hge0 : 0 ≤ (ι_ref (simpBarycenter K'.n s')) i := by
      rw [hIotaDecomp hb i]
      exact Finset.sum_nonneg hnonneg
    exact ⟨fun hpos => by_contra (fun hni => ne_of_gt hpos (hzero_iff.mpr hni)),
           fun hi => lt_of_le_of_ne hge0 (Ne.symm (fun hz => (hzero_iff.mp hz) hi))⟩
  have hBaryHitSimp : ∀ {s' : Finset (Fin K'.n)} {s : Finset (Fin K₁.n)},
      s'.Nonempty → ι_ref (simpBarycenter K'.n s') ∈ zhSimplexCarrier K₁.n s →
      sSupp s' ⊆ s := by
    intro s' s hs' hmem i hi
    by_contra his
    exact ne_of_gt ((hBaryStrict hs' i).mpr hi) (hmem.2.2 i his)
  have hBaryHitSall : ∀ {s' : Finset (Fin K'.n)},
      s'.Nonempty → ι_ref (simpBarycenter K'.n s') ∈ S_all →
      ∃ g_old ∈ fc1SurfTris K₁ X₀₁, sSupp s' ⊆ g_old := by
    intro s' hs' ⟨g_old, hg_old, hmem⟩
    exact ⟨g_old, hg_old, hBaryHitSimp hs' hmem⟩

  
  have hVertRefClass : ∀ v' ∈ X₀_ref,
      ((vSupp v').card = 1 ∨ (vSupp v').card = 2 ∨ (vSupp v').card = 3) ∧
      ((vSupp v').card = 1 → ∃ x ∈ X₀₁, vSupp v' = {x}) ∧
      ((vSupp v').card = 2 → vSupp v' ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁)) ∧
      ((vSupp v').card = 3 → vSupp v' ∈ fc1SurfTris K₁ X₀₁) := by
    intro v' hv'
    have hwS : w_ref v' ∈ S_all := by
      simpa [X₀_ref, cut2adX0Ref, w_ref, S_all] using hv'
    rcases hwS with ⟨g_old, hg_old, hwg⟩
    have hg_props := (hSurfTrisMem K₁ X₀₁ g_old).mp hg_old
    have hsub : vSupp v' ⊆ g_old := (hw_in_simp v' g_old).mp hwg
    have hc1 : 1 ≤ (vSupp v').card := (hvSupp_ne v').card_pos
    have hc3 : (vSupp v').card ≤ 3 := hg_props.2.1 ▸ Finset.card_le_card hsub
    refine ⟨by omega, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
      exact ⟨x, hg_props.1 (hsub (hx ▸ Finset.mem_singleton_self x)), hx⟩
    · simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h2, g_old, hg_old, hsub⟩
    · have heq : vSupp v' = g_old := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact heq ▸ hg_old

  
  have hCornerLift : ∀ x ∈ X₀₁, ∃! v' : Fin K'.n, v' ∈ X₀_ref ∧ vSupp v' = {x} := by
    intro x hx
    have hxV : x ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := hVerts₁.symm ▸ hx
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hxV
    rcases hxV with ⟨f_old, hf_old, hxf⟩
    have hf_props := (hSurfTrisMem K₁ X₀₁ f_old).mp hf_old
    rcases Finset.exists_mem_ne (by omega : 1 < f_old.card) x with ⟨y, hyf, hyx⟩
    rcases hf_props.2.2 with ⟨t, ht, hft⟩
    have hpair : ({x, y} : Finset (Fin K₁.n)) ⊆ zhTetFinset t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hft hxf
      · rw [Finset.mem_singleton.mp hz']; exact hft hyf
    rcases hEdgeChain x y (Ne.symm hyx) ⟨t, ht, hpair⟩ with
      ⟨ch, hlen2, _, hch0, _, _, _, _⟩
    have h0 : 0 < ch.length := by omega
    let v₀ := ch[0]'h0
    have hw0 : w_ref v₀ = Pi.single x (1 : ℝ) := hch0 h0
    have hv0_ref : v₀ ∈ X₀_ref := by
      simp only [X₀_ref, cut2adX0Ref, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨f_old, hf_old, ?_⟩
      change w_ref v₀ ∈ zhSimplexCarrier K₁.n f_old
      rw [hw0]; exact hSingleMem hxf
    refine ⟨v₀, ⟨hv0_ref, (hvSupp_sing v₀ x).mpr hw0⟩, ?_⟩
    rintro v' ⟨_, hv'⟩
    exact hw_inj v' v₀ (((hvSupp_sing v' x).mp hv').trans hw0.symm)

  
  have hEdgeRefClass : ∀ e' ∈ surf2Edges K'.n tris_ref,
      ((sSupp e').card = 2 ∨ (sSupp e').card = 3) ∧
      ((sSupp e').card = 2 → sSupp e' ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁)) ∧
      ((sSupp e').card = 3 → sSupp e' ∈ fc1SurfTris K₁ X₀₁) := by
    intro e' he'
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    rcases he' with ⟨he'2, f', hf', he'f'⟩
    have hf'_iff := (hTrisRef_iff f').mp hf'
    have he'_ne : e'.Nonempty := Finset.card_pos.mp (by omega)
    have hb_in : ι_ref (simpBarycenter K'.n e') ∈ S_all :=
      hf'_iff.2.2 ⟨simpBarycenter K'.n e', hSimpMono he'f' (hBaryMem he'_ne).1, rfl⟩
    rcases hBaryHitSall he'_ne hb_in with ⟨g_old, hg_old, hsub⟩
    have hg_props := (hSurfTrisMem K₁ X₀₁ g_old).mp hg_old
    have hc3 : (sSupp e').card ≤ 3 := hg_props.2.1 ▸ Finset.card_le_card hsub
    have hc2 : 2 ≤ (sSupp e').card := by
      by_contra hlt
      rcases Finset.card_eq_two.mp he'2 with ⟨u', v', huv', rfl⟩
      rcases hvSupp_ne u' with ⟨a, hau⟩
      have ha_mem : a ∈ sSupp {u', v'} :=
        Finset.mem_biUnion.mpr ⟨u', by simp, hau⟩
      have h1 : (sSupp {u', v'}).card = 1 := by
        have hpos : 1 ≤ (sSupp {u', v'}).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
        omega
      rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
      have hu_sub : vSupp u' ⊆ {c} := by
        rw [← hc]; intro x hx; exact Finset.mem_biUnion.mpr ⟨u', by simp, hx⟩
      have hv_sub : vSupp v' ⊆ {c} := by
        rw [← hc]; intro x hx; exact Finset.mem_biUnion.mpr ⟨v', by simp, hx⟩
      have hu_eq : vSupp u' = {c} :=
        Finset.eq_of_subset_of_card_le hu_sub (by rw [Finset.card_singleton]; exact (hvSupp_ne u').card_pos)
      have hv_eq : vSupp v' = {c} :=
        Finset.eq_of_subset_of_card_le hv_sub (by rw [Finset.card_singleton]; exact (hvSupp_ne v').card_pos)
      exact huv' (hw_inj u' v' (((hvSupp_sing u' c).mp hu_eq).trans ((hvSupp_sing v' c).mp hv_eq).symm))
    refine ⟨by omega, fun h2 => ?_, fun h3 => ?_⟩
    · simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h2, g_old, hg_old, hsub⟩
    · have heq : sSupp e' = g_old := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact heq ▸ hg_old

  
  have hCont_ι : Continuous ι_ref := ι_ref.continuous_of_finiteDimensional
  have hTriRefClass : ∀ f' ∈ tris_ref,
      (sSupp f').card = 3 ∧ sSupp f' ∈ fc1SurfTris K₁ X₀₁ := by
    intro f' hf'
    have hf'_iff := (hTrisRef_iff f').mp hf'
    have hf'3 : f'.card = 3 := hf'_iff.1
    have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
    have hb_in : ι_ref (simpBarycenter K'.n f') ∈ S_all :=
      hf'_iff.2.2 ⟨simpBarycenter K'.n f', (hBaryMem hf'_ne).1, rfl⟩
    rcases hBaryHitSall hf'_ne hb_in with ⟨g_old, hg_old, hsub⟩
    have hg_props := (hSurfTrisMem K₁ X₀₁ g_old).mp hg_old
    have hc3 : (sSupp f').card ≤ 3 := hg_props.2.1 ▸ Finset.card_le_card hsub
    have heq3 : (sSupp f').card = 3 := by
      by_contra hne3
      have hnot_sub : ¬ g_old ⊆ sSupp f' := by
        intro hgs
        have := Finset.card_le_card hgs
        omega
      rcases Finset.sdiff_nonempty.mpr hnot_sub with ⟨c, hc⟩
      rcases Finset.mem_sdiff.mp hc with ⟨hcg, hcs⟩
      let e₂ := g_old \ {c}
      have he₂_card : e₂.card = 2 := by
        have hdisj : Disjoint e₂ {c} := Finset.disjoint_left.mpr (fun _ hx h => (Finset.mem_sdiff.mp hx).2 h)
        have hunion : e₂ ∪ {c} = g_old := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hcg)
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_singleton] at hcard
        omega
      rcases Finset.card_eq_two.mp he₂_card with ⟨a, b, hab, he₂_eq⟩
      have hsub_ab : sSupp f' ⊆ {a, b} := by
        rw [← he₂_eq]
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hsub hx, Finset.notMem_singleton.mpr (fun hxc => hcs (hxc ▸ hx))⟩
      have himg_ab : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n {a, b} :=
        (hSimpImgSub f' {a, b}).mpr hsub_ab
      let g_fn : (Fin K'.n → ℝ) → ℝ := fun w => (ι_ref w) a
      have hg_cont : ContinuousOn g_fn (zhSimplexCarrier K'.n f') :=
        ((continuous_apply a).comp hCont_ι).continuousOn
      have hg_inj : Set.InjOn g_fn (zhSimplexCarrier K'.n f') := by
        intro w₁ hw₁ w₂ hw₂ hgeq
        have hy₁ : ι_ref w₁ ∈ zhSimplexCarrier K₁.n {a, b} := himg_ab ⟨w₁, hw₁, rfl⟩
        have hy₂ : ι_ref w₂ ∈ zhSimplexCarrier K₁.n {a, b} := himg_ab ⟨w₂, hw₂, rfl⟩
        have hsum_ab : ∀ y : Fin K₁.n → ℝ, y ∈ zhSimplexCarrier K₁.n {a, b} → y a + y b = 1 := by
          intro y hy
          have hs := hy.2.1
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin K₁.n)))
            (fun i _ hi => hy.2.2 i hi), Finset.sum_pair hab] at hs
          exact hs
        have h_iota_eq : ι_ref w₁ = ι_ref w₂ := by
          ext i
          by_cases hia : i = a
          · subst hia; exact hgeq
          · by_cases hib : i = b
            · subst hib
              linarith [hsum_ab (ι_ref w₁) hy₁, hsum_ab (ι_ref w₂) hy₂]
            · have hi_not : i ∉ ({a, b} : Finset (Fin K₁.n)) := by simp [hia, hib]
              rw [hy₁.2.2 i hi_not, hy₂.2.2 i hi_not]
        have hf'_car : zhSimplexCarrier K'.n f' ⊆ K'.carrier := hSimpSubCar hf'_iff.2.1
        exact hInj_ref (hf'_car hw₁) (hf'_car hw₂) h_iota_eq
      exact hTk_nofold K'.n f' hf'3 g_fn hg_cont hg_inj
    have heq_g : sSupp f' = g_old := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨heq3, heq_g ▸ hg_old⟩

  
  let Vf : Finset (Fin K₁.n) → Finset (Fin K'.n) :=
    fun s => X₀_ref.filter (fun v' => vSupp v' = s)
  let Ef : Finset (Fin K₁.n) → Finset (Finset (Fin K'.n)) :=
    fun s => (surf2Edges K'.n tris_ref).filter (fun e' => sSupp e' = s)
  let Ff : Finset (Fin K₁.n) → Finset (Finset (Fin K'.n)) :=
    fun s => tris_ref.toFinset.filter (fun f' => sSupp f' = s)

  have hVf_disj : ∀ T : Finset (Finset (Fin K₁.n)), (↑T : Set (Finset (Fin K₁.n))).PairwiseDisjoint Vf := by
    intro T s₁ _ s₂ _ hne
    change Disjoint (Vf s₁) (Vf s₂)
    rw [Finset.disjoint_left]
    intro v' hv₁ hv₂
    simp only [Vf, Finset.mem_filter] at hv₁ hv₂
    exact hne (hv₁.2.symm.trans hv₂.2)
  have hEf_disj : ∀ T : Finset (Finset (Fin K₁.n)), (↑T : Set (Finset (Fin K₁.n))).PairwiseDisjoint Ef := by
    intro T s₁ _ s₂ _ hne
    change Disjoint (Ef s₁) (Ef s₂)
    rw [Finset.disjoint_left]
    intro e' he₁ he₂
    simp only [Ef, Finset.mem_filter] at he₁ he₂
    exact hne (he₁.2.symm.trans he₂.2)
  have hFf_disj : ∀ T : Finset (Finset (Fin K₁.n)), (↑T : Set (Finset (Fin K₁.n))).PairwiseDisjoint Ff := by
    intro T s₁ _ s₂ _ hne
    change Disjoint (Ff s₁) (Ff s₂)
    rw [Finset.disjoint_left]
    intro f' hf₁ hf₂
    simp only [Ff, Finset.mem_filter] at hf₁ hf₂
    exact hne (hf₁.2.symm.trans hf₂.2)

  have hVf_corner : ∀ x ∈ X₀₁, (Vf {x}).card = 1 := by
    intro x hx
    rcases hCornerLift x hx with ⟨v₀, hv₀, huniq⟩
    rw [Finset.card_eq_one]
    refine ⟨v₀, ?_⟩
    ext v'
    simp only [Vf, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hv' => huniq v' hv', fun h => h ▸ hv₀⟩

  
  have hEdgeBalance : ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
      (Ef e_old).Nonempty ∧ ((Vf e_old).card : ℤ) - ((Ef e_old).card : ℤ) = -1 := by
    intro e_old he_old
    have he_mem := he_old
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
    rcases he_mem with ⟨he2, f_old, hf_old, hef⟩
    have hf_props := (hSurfTrisMem K₁ X₀₁ f_old).mp hf_old
    rcases hf_props.2.2 with ⟨t, ht, hft⟩
    rcases Finset.card_eq_two.mp he2 with ⟨u₀, v₀, huv₀, rfl⟩
    rcases hEdgeChain u₀ v₀ huv₀ ⟨t, ht, hef.trans hft⟩ with
      ⟨ch, hlen2, hnodup, hch0, hchL, hchStep, hchVerts, hchEdges⟩
    have h0 : 0 < ch.length := by omega
    have hL : ch.length - 1 < ch.length := by omega
    let a₀ := ch[0]'h0
    let b₀ := ch[ch.length - 1]'hL
    have hab₀ : a₀ ≠ b₀ := by
      intro heq
      have hidx := (hnodup.getElem_inj_iff (i := 0) (hi := h0) (j := ch.length - 1) (hj := hL)).mp heq
      omega
    have hVsub_eq : X₀_ref.filter (fun v' => vSupp v' ⊆ {u₀, v₀}) = ch.toFinset := by
      ext v'
      simp only [Finset.mem_filter, List.mem_toFinset, ← hchVerts v', ← hw_in_simp v' {u₀, v₀}]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        simp only [X₀_ref, cut2adX0Ref, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f_old, hf_old, hSimpMono hef h⟩
    have ha₀_supp : vSupp a₀ = {u₀} := (hvSupp_sing a₀ u₀).mpr (hch0 h0)
    have hb₀_supp : vSupp b₀ = {v₀} := (hvSupp_sing b₀ v₀).mpr (hchL hL)
    have hVf_eq : Vf {u₀, v₀} = ch.toFinset \ {a₀, b₀} := by
      ext v'
      rw [← hVsub_eq]
      simp only [Vf, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv', hsupp⟩
        refine ⟨⟨hv', hsupp.symm ▸ Finset.Subset.rfl⟩, ?_⟩
        rintro (rfl | rfl)
        · have := congrArg Finset.card (hsupp.symm.trans ha₀_supp)
          rw [Finset.card_pair huv₀, Finset.card_singleton] at this; omega
        · have := congrArg Finset.card (hsupp.symm.trans hb₀_supp)
          rw [Finset.card_pair huv₀, Finset.card_singleton] at this; omega
      · rintro ⟨⟨hv', hsub⟩, hnot_end⟩
        refine ⟨hv', ?_⟩
        by_contra hne_pair
        have hc_le : (vSupp v').card ≤ 1 := by
          have hc_le2 : (vSupp v').card ≤ 2 := Finset.card_pair huv₀ ▸ Finset.card_le_card hsub
          by_contra hc2
          exact hne_pair (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv₀]; omega))
        have hc1 : (vSupp v').card = 1 := by
          have := (hvSupp_ne v').card_pos; omega
        rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
        have hx_mem : x ∈ ({u₀, v₀} : Finset (Fin K₁.n)) := hsub (hx ▸ Finset.mem_singleton_self x)
        rcases Finset.mem_insert.mp hx_mem with hxu | hxv
        · rw [hxu] at hx
          exact hnot_end (Or.inl (hw_inj v' a₀ (((hvSupp_sing v' u₀).mp hx).trans (hch0 h0).symm)))
        · rw [Finset.mem_singleton] at hxv; rw [hxv] at hx
          exact hnot_end (Or.inr (hw_inj v' b₀ (((hvSupp_sing v' v₀).mp hx).trans (hchL hL).symm)))
    have hab_sub : ({a₀, b₀} : Finset (Fin K'.n)) ⊆ ch.toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact List.getElem_mem h0
      · rw [Finset.mem_singleton] at hxb; subst hxb; exact List.getElem_mem hL
    have hVf_card : (Vf {u₀, v₀}).card + 2 = ch.length := by
      have hdisj : Disjoint (ch.toFinset \ {a₀, b₀}) {a₀, b₀} :=
        Finset.disjoint_left.mpr (fun _ hx h => (Finset.mem_sdiff.mp hx).2 h)
      have hc := Finset.card_union_of_disjoint hdisj
      rw [Finset.sdiff_union_of_subset hab_sub, List.toFinset_card_of_nodup hnodup,
          Finset.card_pair hab₀, ← hVf_eq] at hc
      omega
    
    let edgeAt : Fin (ch.length - 1) → Finset (Fin K'.n) := fun m =>
      {ch[m.val]'(by omega), ch[m.val + 1]'(by omega)}
    have hedgeAt_mem : ∀ m : Fin (ch.length - 1), edgeAt m ∈ Ef {u₀, v₀} := by
      intro m
      have hm : m.val + 1 < ch.length := by omega
      have hstep := (hchStep m.val hm).1
      let am := ch[m.val]'(Nat.lt_of_succ_lt hm)
      let bm := ch[m.val + 1]'hm
      have habm : am ≠ bm := by
        intro heq
        have := (hnodup.getElem_inj_iff (i := m.val) (hi := Nat.lt_of_succ_lt hm)
          (j := m.val + 1) (hj := hm)).mp heq
        omega
      have ham_ref : am ∈ X₀_ref := by
        have : am ∈ ch.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        rw [← hVsub_eq] at this
        exact (Finset.mem_filter.mp this).1
      have hbm_ref : bm ∈ X₀_ref := by
        have : bm ∈ ch.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        rw [← hVsub_eq] at this
        exact (Finset.mem_filter.mp this).1
      have he_sub_ref : edgeAt m ⊆ X₀_ref := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact ham_ref
        · rw [Finset.mem_singleton] at hxb; exact hxb ▸ hbm_ref
      have he_in_edges : edgeAt m ∈ surf2Edges K'.n tris_ref :=
        hNoChord_ref (edgeAt m) (Finset.card_pair habm) he_sub_ref hstep
      have hs_sub : sSupp (edgeAt m) ⊆ {u₀, v₀} := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨w', hw', hxw'⟩
        have hw'_ch : w' ∈ ch.toFinset := by
          rcases Finset.mem_insert.mp hw' with rfl | hwb
          · exact List.mem_toFinset.mpr (List.getElem_mem _)
          · rw [Finset.mem_singleton] at hwb; subst hwb
            exact List.mem_toFinset.mpr (List.getElem_mem _)
        rw [← hVsub_eq] at hw'_ch
        exact (Finset.mem_filter.mp hw'_ch).2 hxw'
      have hc_ge2 : 2 ≤ (sSupp (edgeAt m)).card := by
        rcases (hEdgeRefClass (edgeAt m) he_in_edges).1 with h2 | h3 <;> omega
      have hs_eq : sSupp (edgeAt m) = {u₀, v₀} :=
        Finset.eq_of_subset_of_card_le hs_sub (by rw [Finset.card_pair huv₀]; exact hc_ge2)
      exact Finset.mem_filter.mpr ⟨he_in_edges, hs_eq⟩
    have hedgeAt_inj : Function.Injective edgeAt := by
      intro m₁ m₂ heq
      have hm1 : m₁.val + 1 < ch.length := by omega
      have hm2 : m₂.val + 1 < ch.length := by omega
      have hmem1 : ch[m₁.val]'(Nat.lt_of_succ_lt hm1) ∈ edgeAt m₂ := by
        rw [← heq]; simp [edgeAt]
      have hmem2 : ch[m₁.val + 1]'hm1 ∈ edgeAt m₂ := by
        rw [← heq]; simp [edgeAt]
      simp only [edgeAt, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hidx1 : m₁.val = m₂.val ∨ m₁.val = m₂.val + 1 := by
        rcases hmem1 with h | h
        · exact Or.inl ((hnodup.getElem_inj_iff).mp h)
        · exact Or.inr ((hnodup.getElem_inj_iff).mp h)
      have hidx2 : m₁.val + 1 = m₂.val ∨ m₁.val + 1 = m₂.val + 1 := by
        rcases hmem2 with h | h
        · exact Or.inl ((hnodup.getElem_inj_iff).mp h)
        · exact Or.inr ((hnodup.getElem_inj_iff).mp h)
      exact Fin.ext (by omega)
    have hEf_eq : Ef {u₀, v₀} = Finset.univ.image edgeAt := by
      ext e'
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro he'
        rcases Finset.mem_filter.mp he' with ⟨he'_ed, hs_eq⟩
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'_ed
        rcases he'_ed with ⟨he'2, f', hf', he'f'⟩
        rcases ((hTrisRef_iff f').mp hf').2.1 with ⟨t', ht', hf't'⟩
        have himg : ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {u₀, v₀} :=
          (hSimpImgSub e' {u₀, v₀}).mpr (hs_eq ▸ Finset.Subset.rfl)
        rcases hchEdges e' he'2 ⟨t', ht', he'f'.trans hf't'⟩ himg with ⟨m, hm, rfl⟩
        exact ⟨⟨m, by omega⟩, rfl⟩
      · rintro ⟨m, rfl⟩
        exact hedgeAt_mem m
    have hEf_card : (Ef {u₀, v₀}).card = ch.length - 1 := by
      rw [hEf_eq, Finset.card_image_of_injective _ hedgeAt_inj, Finset.card_fin]
    refine ⟨Finset.card_pos.mp (by omega), ?_⟩
    omega

  
  have hFacePatch : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      let tris_f := tris_ref.filter (fun f' => decide (sSupp f' = f_old))
      ι_ref '' surf2Carrier K'.n tris_f = zhSimplexCarrier K₁.n f_old ∧
      surf2Verts K'.n tris_f = X₀_ref.filter (fun v' => vSupp v' ⊆ f_old) ∧
      surf2Edges K'.n tris_f = (surf2Edges K'.n tris_ref).filter (fun e' => sSupp e' ⊆ f_old) ∧
      IsFC1SContractiblePatch K'.n tris_f ∧
      ((Vf f_old).card : ℤ) - ((Ef f_old).card : ℤ) + ((Ff f_old).card : ℤ) = 1 := by
    intro f_old hf_old
    dsimp only
    set tris_f := tris_ref.filter (fun f' => decide (sSupp f' = f_old))
    have hf_props := (hSurfTrisMem K₁ X₀₁ f_old).mp hf_old
    have hf_subX : f_old ⊆ X₀₁ := hf_props.1
    have hf_card : f_old.card = 3 := hf_props.2.1
    have hf_ne : f_old.Nonempty := Finset.card_pos.mp (by omega)
    have htrisf_sub : ∀ f' ∈ tris_f, f' ∈ tris_ref ∧ sSupp f' = f_old := by
      intro f' hf'
      simpa [tris_f] using hf'
    have htrisf_car : surf2Carrier K'.n tris_f ⊆ K'.carrier := by
      rintro w ⟨f', hf', hwf'⟩
      have hf'_ref := (htrisf_sub f' hf').1
      exact hSimpSubCar ((hTrisRef_iff f').mp hf'_ref).2.1 hwf'
    
    have hCar_f : ι_ref '' surf2Carrier K'.n tris_f = zhSimplexCarrier K₁.n f_old := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, ⟨f', hf', hwf'⟩, rfl⟩
        have hs_eq := (htrisf_sub f' hf').2
        exact (hSimpImgSub f' f_old).mpr (hs_eq ▸ Finset.Subset.rfl) ⟨w, hwf', rfl⟩
      · intro z hz
        let Z_f := ι_ref '' surf2Carrier K'.n tris_f
        have hZf_closed : IsClosed Z_f :=
          ((hSurfCompact K'.n tris_f).image hCont_ι).isClosed
        have hInt_in : ∀ x ∈ zhSimplexCarrier K₁.n f_old, (∀ i ∈ f_old, 0 < x i) → x ∈ Z_f := by
          intro x hx hx_pos
          have hx_Sall : x ∈ ι_ref '' surf2Carrier K'.n tris_ref := by
            rw [hImg_Sall]; exact ⟨f_old, hf_old, hx⟩
          rcases hx_Sall with ⟨w, ⟨f', hf', hwf'⟩, hwx⟩
          have hf'3 := (hTriRefClass f' hf').1
          have hx_supp : x ∈ zhSimplexCarrier K₁.n (sSupp f') := by
            rw [← hwx]
            exact (hSimpImgSub f' (sSupp f')).mpr Finset.Subset.rfl ⟨w, hwf', rfl⟩
          have hf_sub_supp : f_old ⊆ sSupp f' := by
            intro i hi
            by_contra his
            exact ne_of_gt (hx_pos i hi) (hx_supp.2.2 i his)
          have hs_eq : sSupp f' = f_old :=
            (Finset.eq_of_subset_of_card_le hf_sub_supp (by omega)).symm
          have hf'_in : f' ∈ tris_f := by
            simp [tris_f, hf', hs_eq]
          exact ⟨w, ⟨f', hf'_in, hwf'⟩, hwx⟩
        by_contra hz_not
        rcases Metric.isOpen_iff.mp hZf_closed.isOpen_compl z hz_not with ⟨ε, hε, hball⟩
        let b := simpBarycenter K₁.n f_old
        have hb := hBaryMem hf_ne
        have hdenom_pos : 0 < 2 * (‖b - z‖ + 1) := by positivity
        let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * (‖b - z‖ + 1)))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hdenom_pos)
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let xt : Fin K₁.n → ℝ := (1 - t) • z + t • b
        have hxt_simp : xt ∈ zhSimplexCarrier K₁.n f_old := by
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · simp only [xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg (mul_nonneg (by linarith) (hz.1 i)) (mul_nonneg (le_of_lt ht_pos) (hb.1.1 i))
          · simp only [xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hz.2.1, hb.1.2.1]; ring
          · simp only [xt, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz.2.2 i hi, hb.1.2.2 i hi]
            ring
        have hxt_pos : ∀ i ∈ f_old, 0 < xt i := by
          intro i hi
          simp only [xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : 0 ≤ (1 - t) * z i := mul_nonneg (by linarith) (hz.1 i)
          have h2 : 0 < t * b i := mul_pos ht_pos ((hb.2 i).mpr hi)
          linarith
        have hxt_Zf : xt ∈ Z_f := hInt_in xt hxt_simp hxt_pos
        have hxt_ball : xt ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : xt - z = t • (b - z) := by
            ext i; simp [xt]; ring
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          have ht_le : t ≤ ε / (2 * (‖b - z‖ + 1)) := min_le_right _ _
          have hmul1 : t * ‖b - z‖ ≤ (ε / (2 * (‖b - z‖ + 1))) * ‖b - z‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
          have hmul2 : (ε / (2 * (‖b - z‖ + 1))) * ‖b - z‖ ≤
              (ε / (2 * (‖b - z‖ + 1))) * (‖b - z‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hε hdenom_pos))
          have heq_half : (ε / (2 * (‖b - z‖ + 1))) * (‖b - z‖ + 1) = ε / 2 := by
            field_simp [ne_of_gt (by positivity : (0 : ℝ) < ‖b - z‖ + 1)]
          linarith
        exact hball hxt_ball hxt_Zf
    
    have hVerts_f : surf2Verts K'.n tris_f = X₀_ref.filter (fun v' => vSupp v' ⊆ f_old) := by
      ext v'
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f', hf', hv'f'⟩
        rcases htrisf_sub f' hf' with ⟨hf'_ref, hs_eq⟩
        have hv'_ref : v' ∈ X₀_ref := ((hSurfTrisMem K' X₀_ref f').mp hf'_ref).1 hv'f'
        refine ⟨hv'_ref, ?_⟩
        rw [← hs_eq]
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨v', hv'f', hx⟩
      · rintro ⟨_, hv'_sub⟩
        have hw_in : w_ref v' ∈ ι_ref '' surf2Carrier K'.n tris_f := by
          rw [hCar_f]; exact (hw_in_simp v' f_old).mpr hv'_sub
        rcases hw_in with ⟨w, hw_sf, hw_eq⟩
        have hw_single : w = Pi.single v' (1 : ℝ) :=
          hInj_ref (htrisf_car hw_sf) (hVertCar' v') hw_eq
        subst hw_single
        rcases hw_sf with ⟨f', hf', hvf'⟩
        refine ⟨f', hf', ?_⟩
        by_contra hnot
        have h0 := hvf'.2.2 v' hnot
        simp at h0
    have hEdges_f : surf2Edges K'.n tris_f =
        (surf2Edges K'.n tris_ref).filter (fun e' => sSupp e' ⊆ f_old) := by
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he'2, f', hf', he'f'⟩
        rcases htrisf_sub f' hf' with ⟨hf'_ref, hs_eq⟩
        refine ⟨⟨he'2, f', hf'_ref, he'f'⟩, ?_⟩
        rw [← hs_eq]
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨u', hu', hxu'⟩
        exact Finset.mem_biUnion.mpr ⟨u', he'f' hu', hxu'⟩
      · rintro ⟨⟨he'2, f₀', hf₀'_ref, he'f₀'⟩, hs_sub⟩
        have he'_ne : e'.Nonempty := Finset.card_pos.mp (by omega)
        have hb := hBaryMem he'_ne
        have hb_car : simpBarycenter K'.n e' ∈ K'.carrier :=
          hSimpSubCar ((hTrisRef_iff f₀').mp hf₀'_ref).2.1 (hSimpMono he'f₀' hb.1)
        have hb_in : ι_ref (simpBarycenter K'.n e') ∈ ι_ref '' surf2Carrier K'.n tris_f := by
          rw [hCar_f]
          exact (hSimpImgSub e' f_old).mpr hs_sub ⟨simpBarycenter K'.n e', hb.1, rfl⟩
        rcases hb_in with ⟨w, hw_sf, hw_eq⟩
        have hw_bary : w = simpBarycenter K'.n e' :=
          hInj_ref (htrisf_car hw_sf) hb_car hw_eq
        subst hw_bary
        rcases hw_sf with ⟨f', hf', hbf'⟩
        refine ⟨he'2, f', hf', fun u' hu' => ?_⟩
        by_contra hnot
        exact ne_of_gt ((hb.2 u').mpr hu') (hbf'.2.2 u' hnot)
    
    have htrisf_ne : tris_f ≠ [] := by
      intro hnil
      have hb_in : simpBarycenter K₁.n f_old ∈ ι_ref '' surf2Carrier K'.n tris_f := by
        rw [hCar_f]; exact (hBaryMem hf_ne).1
      rcases hb_in with ⟨w, ⟨f', hf', _⟩, _⟩
      rw [hnil] at hf'; simp at hf'
    have htrisf_nodup : tris_f.Nodup := (hSurfTrisNodup K' X₀_ref).filter _
    have htrisf_card3 : ∀ f' ∈ tris_f, f'.card = 3 :=
      fun f' hf' => ((hTrisRef_iff f').mp (htrisf_sub f' hf').1).1
    have htrisf_mult : ∀ e' ∈ surf2Edges K'.n tris_f,
        (tris_f.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
        (tris_f.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      have he'_mem := he'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'_mem
      rcases he'_mem with ⟨_, f'₀, hf'₀, he'f'₀⟩
      have hge1 : 1 ≤ (tris_f.filter (fun f' => decide (e' ⊆ f'))).length :=
        List.length_pos_iff_exists_mem.mpr ⟨f'₀, List.mem_filter.mpr ⟨hf'₀, decide_eq_true he'f'₀⟩⟩
      have he'_ref : e' ∈ surf2Edges K'.n tris_ref := by
        rw [hEdges_f] at he'; exact (Finset.mem_filter.mp he').1
      have hle : (tris_f.filter (fun f' => decide (e' ⊆ f'))).length ≤
          (tris_ref.filter (fun f' => decide (e' ⊆ f'))).length :=
        ((List.filter_sublist (l := tris_ref)).filter _).length_le
      have hmult := hMult_ref e' he'_ref
      generalize (tris_f.filter (fun f' => decide (e' ⊆ f'))).length = n₁ at hge1 hle ⊢
      generalize (tris_ref.filter (fun f' => decide (e' ⊆ f'))).length = n₂ at hle hmult
      omega
    
    have htrisf_bdry : (surf2BdryEdges K'.n tris_f).Nonempty := by
      rcases Finset.card_eq_three.mp hf_card with ⟨u₀, u₁, u₂, hu01, hu02, hu12, hf_eq⟩
      rcases hf_props.2.2 with ⟨t, ht, hft⟩
      have hpair01 : ({u₀, u₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t := by
        refine Finset.Subset.trans ?_ hft
        rw [hf_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      rcases hEdgeChain u₀ u₁ hu01 ⟨t, ht, hpair01⟩ with
        ⟨ch, hlen2, hnodup_ch, hch0, _, hchStep, _, _⟩
      have h0 : 0 < ch.length := by omega
      have h1 : 0 + 1 < ch.length := by omega
      let a := ch[0]'h0
      let b := ch[0 + 1]'h1
      have hab : a ≠ b := by
        intro heq
        have := (hnodup_ch.getElem_inj_iff (i := 0) (hi := h0) (j := 1) (hj := h1)).mp heq
        omega
      rcases hchStep 0 h1 with ⟨htet_ab, θ₀, θ₁, hθ₀_ge, hθ_lt, hθ₁_le, hwa_eq, hwb_eq⟩
      have hwa0 : w_ref a = Pi.single u₀ (1 : ℝ) := hch0 h0
      have hθ₀_zero : θ₀ = 0 := by
        have hval := congrFun (hwa0.symm.trans hwa_eq) u₁
        simp [Pi.single_eq_of_ne (Ne.symm hu01)] at hval
        exact hval.symm
      have hθ₁_pos : 0 < θ₁ := by linarith
      have hwb_form : w_ref b = (1 - θ₁) • Pi.single u₀ (1 : ℝ) + θ₁ • Pi.single u₁ (1 : ℝ) := hwb_eq
      have hsupp_a : vSupp a = {u₀} := (hvSupp_sing a u₀).mpr hwa0
      have hwb_simp01 : w_ref b ∈ zhSimplexCarrier K₁.n {u₀, u₁} := by
        refine ⟨hw_nonneg b, hw_sum b, fun i hi => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hwb_form]
        simp [Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2]
      have hsupp_b : vSupp b ⊆ {u₀, u₁} := (hw_in_simp b {u₀, u₁}).mp hwb_simp01
      have ha_ref : a ∈ X₀_ref := by
        simp only [X₀_ref, cut2adX0Ref, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨f_old, hf_old, ?_⟩
        change w_ref a ∈ zhSimplexCarrier K₁.n f_old
        rw [hwa0]
        exact hSingleMem (by rw [hf_eq]; simp)
      have hb_ref : b ∈ X₀_ref := by
        simp only [X₀_ref, cut2adX0Ref, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨f_old, hf_old, hSimpMono ?_ hwb_simp01⟩
        rw [hf_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      let e'₀ : Finset (Fin K'.n) := {a, b}
      have he'₀_ref : e'₀ ∈ surf2Edges K'.n tris_ref := by
        refine hNoChord_ref e'₀ (Finset.card_pair hab) ?_ htet_ab
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact ha_ref
        · rw [Finset.mem_singleton] at hxb; exact hxb ▸ hb_ref
      have he'₀_sub : sSupp e'₀ ⊆ f_old := by
        rw [hf_eq]
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨w', hw', hxw'⟩
        rcases Finset.mem_insert.mp hw' with rfl | hwb'
        · rw [hsupp_a] at hxw'; simp [Finset.mem_singleton.mp hxw']
        · rw [Finset.mem_singleton] at hwb'; subst hwb'
          have := hsupp_b hxw'
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      have he'₀_in : e'₀ ∈ surf2Edges K'.n tris_f := by
        rw [hEdges_f]; exact Finset.mem_filter.mpr ⟨he'₀_ref, he'₀_sub⟩
      refine ⟨e'₀, Finset.mem_filter.mpr ⟨he'₀_in, ?_⟩⟩
      rcases htrisf_mult e'₀ he'₀_in with hmult1 | hmult2
      · exact hmult1
      · exfalso
        set Le := tris_f.filter (fun f' => decide (e'₀ ⊆ f'))
        have hLe_nodup : Le.Nodup := htrisf_nodup.filter _
        have hL0 : 0 < Le.length := by omega
        have hL1 : 1 < Le.length := by omega
        let f'₁ := Le[0]'hL0
        let f'₂ := Le[1]'hL1
        have hf12_ne : f'₁ ≠ f'₂ := by
          intro heq
          have := (hLe_nodup.getElem_inj_iff (i := 0) (hi := hL0) (j := 1) (hj := hL1)).mp heq
          omega
        have hf'₁_mem : f'₁ ∈ tris_f ∧ e'₀ ⊆ f'₁ := by
          simpa only [f'₁, Le, List.mem_filter, decide_eq_true_eq] using List.getElem_mem hL0
        have hf'₂_mem : f'₂ ∈ tris_f ∧ e'₀ ⊆ f'₂ := by
          simpa only [f'₂, Le, List.mem_filter, decide_eq_true_eq] using List.getElem_mem hL1
        have hex_third : ∀ f' : Finset (Fin K'.n), f' ∈ tris_f → e'₀ ⊆ f' →
            ∃ c : Fin K'.n, c ∉ e'₀ ∧ f' = insert c e'₀ := by
          intro f' hf' hef'
          have hcard1 : (f' \ e'₀).card = 1 := by
            have hd : Disjoint (f' \ e'₀) e'₀ :=
              Finset.disjoint_left.mpr (fun _ hx h => (Finset.mem_sdiff.mp hx).2 h)
            have hu := Finset.card_union_of_disjoint hd
            rw [Finset.sdiff_union_of_subset hef', htrisf_card3 f' hf', Finset.card_pair hab] at hu
            omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨c, hc⟩
          have hc_mem : c ∈ f' \ e'₀ := hc ▸ Finset.mem_singleton_self c
          refine ⟨c, (Finset.mem_sdiff.mp hc_mem).2, ?_⟩
          rw [← Finset.singleton_union, ← hc, Finset.sdiff_union_of_subset hef']
        rcases hex_third f'₁ hf'₁_mem.1 hf'₁_mem.2 with ⟨c₁, hc₁_not, hf'₁_eq⟩
        rcases hex_third f'₂ hf'₂_mem.1 hf'₂_mem.2 with ⟨c₂, hc₂_not, hf'₂_eq⟩
        have hc12_ne : c₁ ≠ c₂ := fun h => hf12_ne (by rw [hf'₁_eq, hf'₂_eq, h])
        have hc_u2_pos : ∀ c : Fin K'.n, insert c e'₀ ∈ tris_f →
            0 < w_ref c u₂ ∧ w_ref c ∈ zhSimplexCarrier K₁.n f_old := by
          intro c hc_tf
          have hs_eq : sSupp (insert c e'₀) = f_old := (htrisf_sub _ hc_tf).2
          have hc_sub : vSupp c ⊆ f_old := by
            rw [← hs_eq]; intro x hx; exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_insert_self c e'₀, hx⟩
          have hu2_mem : u₂ ∈ sSupp (insert c e'₀) := by rw [hs_eq, hf_eq]; simp
          rcases Finset.mem_biUnion.mp hu2_mem with ⟨w', hw', hu2w'⟩
          rcases Finset.mem_insert.mp hw' with hwc | hw'_e
          · rw [hwc] at hu2w'
            exact ⟨(hvSupp_mem c u₂).mp hu2w', (hw_in_simp c f_old).mpr hc_sub⟩
          · exfalso
            have hu2_01 : u₂ ∈ ({u₀, u₁} : Finset (Fin K₁.n)) := by
              rcases Finset.mem_insert.mp hw'_e with rfl | hwb'
              · rw [hsupp_a] at hu2w'; simp [Finset.mem_singleton.mp hu2w']
              · rw [Finset.mem_singleton] at hwb'; subst hwb'; exact hsupp_b hu2w'
            simp [Ne.symm hu02, Ne.symm hu12] at hu2_01
        rcases hc_u2_pos c₁ (hf'₁_eq ▸ hf'₁_mem.1) with ⟨hβ₁_pos, hwc₁⟩
        rcases hc_u2_pos c₂ (hf'₂_eq ▸ hf'₂_mem.1) with ⟨hβ₂_pos, hwc₂⟩
        let β₁ := w_ref c₁ u₂
        let β₂ := w_ref c₂ u₂
        let mβ := min β₁ β₂
        have hmβ_pos : 0 < mβ := lt_min hβ₁_pos hβ₂_pos
        let t_star : ℝ := (1 / 4 : ℝ) * min mβ (θ₁ * mβ)
        have ht_pos : 0 < t_star := mul_pos (by norm_num) (lt_min hmβ_pos (mul_pos hθ₁_pos hmβ_pos))
        let mkPt : Fin K'.n → (Fin K'.n → ℝ) := fun c =>
          let γ := t_star / (w_ref c u₂)
          let μ := (1 / 2 : ℝ) - (w_ref c u₁) * γ / θ₁
          let ν := 1 - μ - γ
          ν • Pi.single a (1 : ℝ) + μ • Pi.single b (1 : ℝ) + γ • Pi.single c (1 : ℝ)
        have hmkPt_props : ∀ c : Fin K'.n, c ∉ e'₀ → 0 < w_ref c u₂ → mβ ≤ w_ref c u₂ →
            w_ref c ∈ zhSimplexCarrier K₁.n f_old →
            mkPt c ∈ zhSimplexCarrier K'.n (insert c e'₀) ∧
            0 < mkPt c c ∧
            (ι_ref (mkPt c)) u₁ = θ₁ / 2 ∧
            (ι_ref (mkPt c)) u₂ = t_star ∧
            ι_ref (mkPt c) ∈ zhSimplexCarrier K₁.n f_old := by
          intro c hc_not hβ_pos hmβ_le hwc_f
          have hca : c ≠ a := fun h => hc_not (h ▸ by simp [e'₀])
          have hcb : c ≠ b := fun h => hc_not (h ▸ by simp [e'₀])
          let γ := t_star / (w_ref c u₂)
          let α := w_ref c u₁
          let μ := (1 / 2 : ℝ) - α * γ / θ₁
          let ν := 1 - μ - γ
          have hmkPt_eq : mkPt c = ν • Pi.single a (1 : ℝ) + μ • Pi.single b (1 : ℝ) + γ • Pi.single c (1 : ℝ) := rfl
          have hγ_pos : 0 < γ := div_pos ht_pos hβ_pos
          have ht_le1 : t_star ≤ (1 / 4 : ℝ) * w_ref c u₂ := by
            have : min mβ (θ₁ * mβ) ≤ w_ref c u₂ := le_trans (min_le_left _ _) hmβ_le
            dsimp only [t_star]; linarith
          have hγ_le : γ ≤ 1 / 4 := (div_le_iff₀ hβ_pos).mpr (by linarith)
          have ht_le2 : t_star ≤ (1 / 4 : ℝ) * (θ₁ * w_ref c u₂) := by
            have h1 : min mβ (θ₁ * mβ) ≤ θ₁ * mβ := min_le_right _ _
            have h2 : θ₁ * mβ ≤ θ₁ * w_ref c u₂ := mul_le_mul_of_nonneg_left hmβ_le (le_of_lt hθ₁_pos)
            dsimp only [t_star]; linarith
          have hγθ_le : γ / θ₁ ≤ 1 / 4 := by
            rw [div_div]
            exact (div_le_iff₀ (mul_pos hβ_pos hθ₁_pos)).mpr (by linarith)
          have hα_ge0 : 0 ≤ α := hw_nonneg c u₁
          have hα_le1 : α ≤ 1 := by
            rw [← hw_sum c]
            exact Finset.single_le_sum (fun j _ => hw_nonneg c j) (Finset.mem_univ u₁)
          have hαγθ_ge0 : 0 ≤ α * γ / θ₁ := div_nonneg (mul_nonneg hα_ge0 (le_of_lt hγ_pos)) (le_of_lt hθ₁_pos)
          have hαγθ_le : α * γ / θ₁ ≤ 1 / 4 := by
            have : α * (γ / θ₁) ≤ 1 * (1 / 4) :=
              mul_le_mul hα_le1 hγθ_le (div_nonneg (le_of_lt hγ_pos) (le_of_lt hθ₁_pos)) zero_le_one
            linarith [mul_div_assoc α γ θ₁]
          have hμ_ge : 0 ≤ μ := by dsimp [μ]; linarith
          have hν_ge : 0 ≤ ν := by dsimp [ν, μ]; linarith
          have hwc_simp : mkPt c ∈ zhSimplexCarrier K'.n (insert c e'₀) := by
            refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
            · rw [hmkPt_eq]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hia : i = a
              · subst hia
                simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hca),
                  mul_one, mul_zero, add_zero]
                exact hν_ge
              · by_cases hib : i = b
                · subst hib
                  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne (Ne.symm hcb),
                    mul_one, mul_zero, zero_add, add_zero]
                  exact hμ_ge
                · by_cases hic : i = c
                  · subst hic
                    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib,
                      mul_one, mul_zero, zero_add, add_zero]
                    exact le_of_lt hγ_pos
                  · simp only [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic,
                      mul_zero, add_zero, le_refl]
            · have heq_set : insert c e'₀ = {c, a, b} := rfl
              rw [← Finset.sum_subset (Finset.subset_univ (insert c e'₀))]
              · rw [heq_set, Finset.sum_insert (by simp [hca, hcb]), Finset.sum_pair hab, hmkPt_eq]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                  Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hcb,
                  Pi.single_eq_of_ne (Ne.symm hca), Pi.single_eq_of_ne (Ne.symm hcb),
                  Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hab)]
                dsimp only [ν]; ring
              · intro i _ hi
                simp only [e'₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                rw [hmkPt_eq]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.single_eq_of_ne hi.2.1, Pi.single_eq_of_ne hi.2.2, Pi.single_eq_of_ne hi.1]
                ring
            · simp only [e'₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              rw [hmkPt_eq]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_eq_of_ne hi.2.1, Pi.single_eq_of_ne hi.2.2, Pi.single_eq_of_ne hi.1]
              ring
          have hval_c : mkPt c c = γ := by
            rw [hmkPt_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hcb]
            ring
          have hiota_eval : ι_ref (mkPt c) = ν • w_ref a + μ • w_ref b + γ • w_ref c := by
            rw [hmkPt_eq]
            simp only [map_add, map_smul, w_ref]
          have hu1_val : (ι_ref (mkPt c)) u₁ = θ₁ / 2 := by
            rw [hiota_eval]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwa0, hwb_form,
              Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hu01)]
            change ν * 0 + μ * ((1 - θ₁) * 0 + θ₁ * 1) + γ * α = θ₁ / 2
            dsimp only [μ]
            field_simp [ne_of_gt hθ₁_pos]
            ring
          have hu2_val : (ι_ref (mkPt c)) u₂ = t_star := by
            rw [hiota_eval]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwa0, hwb_form,
              Pi.single_eq_of_ne (Ne.symm hu02), Pi.single_eq_of_ne (Ne.symm hu12)]
            have hγβ : γ * w_ref c u₂ = t_star := div_mul_cancel₀ t_star (ne_of_gt hβ_pos)
            linarith
          have hiota_simp : ι_ref (mkPt c) ∈ zhSimplexCarrier K₁.n f_old := by
            have hs_sub : sSupp (insert c e'₀) ⊆ f_old := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨u', hu', hxu'⟩
              rcases Finset.mem_insert.mp hu' with hu'c | hu'_e
              · rw [hu'c] at hxu'; exact (hw_in_simp c f_old).mp hwc_f hxu'
              · exact he'₀_sub (Finset.mem_biUnion.mpr ⟨u', hu'_e, hxu'⟩)
            exact (hSimpImgSub (insert c e'₀) f_old).mpr hs_sub ⟨mkPt c, hwc_simp, rfl⟩
          exact ⟨hwc_simp, hval_c ▸ hγ_pos, hu1_val, hu2_val, hiota_simp⟩
        rcases hmkPt_props c₁ hc₁_not hβ₁_pos (min_le_left _ _) hwc₁ with
          ⟨hw1_s, hw1_pos, hw1_u1, hw1_u2, hiw1_s⟩
        rcases hmkPt_props c₂ hc₂_not hβ₂_pos (min_le_right _ _) hwc₂ with
          ⟨hw2_s, _, hw2_u1, hw2_u2, hiw2_s⟩
        have hiota_eq : ι_ref (mkPt c₁) = ι_ref (mkPt c₂) := by
          have hsum3 : ∀ y : Fin K₁.n → ℝ, y ∈ zhSimplexCarrier K₁.n f_old →
              y u₀ + y u₁ + y u₂ = 1 := by
            intro y hy
            have hs := hy.2.1
            rw [← Finset.sum_subset (Finset.subset_univ f_old) (fun i _ hi => hy.2.2 i hi),
                hf_eq, Finset.sum_insert (by simp [hu01, hu02]), Finset.sum_pair hu12] at hs
            linarith
          ext i
          by_cases hiu1 : i = u₁
          · subst hiu1; exact hw1_u1.trans hw2_u1.symm
          · by_cases hiu2 : i = u₂
            · subst hiu2; exact hw1_u2.trans hw2_u2.symm
            · by_cases hiu0 : i = u₀
              · subst hiu0
                linarith [hsum3 _ hiw1_s, hsum3 _ hiw2_s, hw1_u1, hw2_u1, hw1_u2, hw2_u2]
              · have hi_not : i ∉ f_old := by rw [hf_eq]; simp [hiu0, hiu1, hiu2]
                rw [hiw1_s.2.2 i hi_not, hiw2_s.2.2 i hi_not]
        have hw1_car : mkPt c₁ ∈ K'.carrier :=
          htrisf_car ⟨f'₁, hf'₁_mem.1, hf'₁_eq ▸ hw1_s⟩
        have hw2_car : mkPt c₂ ∈ K'.carrier :=
          htrisf_car ⟨f'₂, hf'₂_mem.1, hf'₂_eq ▸ hw2_s⟩
        have hw_eq : mkPt c₁ = mkPt c₂ := hInj_ref hw1_car hw2_car hiota_eq
        have hw2_c1 : mkPt c₂ c₁ = 0 :=
          hw2_s.2.2 c₁ (by simp [hc12_ne, hc₁_not])
        rw [hw_eq, hw2_c1] at hw1_pos
        exact lt_irrefl 0 hw1_pos
    
    let S'_f := surf2Carrier K'.n tris_f
    let Δ_f := zhSimplexCarrier K₁.n f_old
    have hMaps_ιf : Set.MapsTo ι_ref S'_f Δ_f := by
      intro w hw
      change ι_ref w ∈ zhSimplexCarrier K₁.n f_old
      rw [← hCar_f]
      exact ⟨w, hw, rfl⟩
    haveI : CompactSpace ↥S'_f := isCompact_iff_compactSpace.mp (hSurfCompact K'.n tris_f)
    let e_f : ↥S'_f ≃ ↥Δ_f :=
      Equiv.ofBijective
        (fun w => ⟨ι_ref w.1, hMaps_ιf w.2⟩)
        ⟨fun w₁ w₂ h => Subtype.ext (hInj_ref (htrisf_car w₁.2) (htrisf_car w₂.2) (Subtype.ext_iff.mp h)),
         fun ⟨z, hz⟩ => by
           have hz' : z ∈ ι_ref '' surf2Carrier K'.n tris_f := hCar_f.symm ▸ hz
           rcases hz' with ⟨w, hw, rfl⟩
           exact ⟨⟨w, hw⟩, rfl⟩⟩
    have hCont_ef : Continuous ⇑e_f :=
      (hCont_ι.comp continuous_subtype_val).subtype_mk (fun w => hMaps_ιf w.2)
    have hCont_ef_symm : Continuous ⇑e_f.symm :=
      hCont_ef.continuous_symm_of_equiv_compact_to_t2
    let inv_f : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
      @dite _ (z ∈ Δ_f) (Classical.propDecidable _) (fun hz => (e_f.symm ⟨z, hz⟩).1) (fun _ => 0)
    have hCont_invf : ContinuousOn inv_f Δ_f := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : Δ_f.domRestrict inv_f = fun z : ↥Δ_f => (e_f.symm z).1 := by
        funext ⟨z, hz⟩
        change @dite _ (z ∈ Δ_f) (Classical.propDecidable _)
          (fun hz' => (e_f.symm ⟨z, hz'⟩).1) (fun _ => 0) = (e_f.symm ⟨z, hz⟩).1
        exact dif_pos hz
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_ef_symm
    have hMaps_invf : Set.MapsTo inv_f Δ_f S'_f := by
      intro z hz; dsimp only [inv_f]; rw [dif_pos hz]; exact (e_f.symm ⟨z, hz⟩).2
    have hRight_invf : ∀ z ∈ Δ_f, ι_ref (inv_f z) = z := by
      intro z hz; dsimp only [inv_f]; rw [dif_pos hz]
      exact Subtype.ext_iff.mp (e_f.apply_symm_apply ⟨z, hz⟩)
    have hLeft_invf : ∀ w ∈ S'_f, inv_f (ι_ref w) = w := by
      intro w hw
      have hz : ι_ref w ∈ Δ_f := hMaps_ιf hw
      exact hInj_ref (htrisf_car (hMaps_invf hz)) (htrisf_car hw) (hRight_invf (ι_ref w) hz)
    rcases hTk_sq K₁.n f_old hf_card with
      ⟨φ_old, ψ_old, hCont_φo, hCont_ψo, hMaps_φo, hMaps_ψo, hLeft_o, hRight_o⟩
    let φ : (Fin K'.n → ℝ) → ℝ × ℝ := fun w => φ_old (ι_ref w)
    let ψ : ℝ × ℝ → (Fin K'.n → ℝ) := fun p => inv_f (ψ_old p)
    have hCont_φ : ContinuousOn φ S'_f := hCont_φo.comp hCont_ι.continuousOn hMaps_ιf
    have hCont_ψ : ContinuousOn ψ (closedSquare2 1) := hCont_invf.comp hCont_ψo hMaps_ψo
    have hMaps_φ : Set.MapsTo φ S'_f (closedSquare2 1) := hMaps_φo.comp hMaps_ιf
    have hMaps_ψ : Set.MapsTo ψ (closedSquare2 1) S'_f := hMaps_invf.comp hMaps_ψo
    have hLeft_φψ : ∀ w ∈ S'_f, ψ (φ w) = w := by
      intro w hw
      dsimp [φ, ψ]
      rw [hLeft_o (ι_ref w) (hMaps_ιf hw), hLeft_invf w hw]
    have hRight_φψ : ∀ p ∈ closedSquare2 1, φ (ψ p) = p := by
      intro p hp
      dsimp [φ, ψ]
      rw [hRight_invf (ψ_old p) (hMaps_ψo hp), hRight_o p hp]
    
    let R_dual : Finset (Fin K'.n) → Finset (Fin K'.n) → Prop :=
      fun a b => a ∈ tris_f ∧ b ∈ tris_f ∧ (a ∩ b).card = 2
    have hDualConn : ∀ f₁ ∈ tris_f, ∀ f₂ ∈ tris_f, Relation.ReflTransGen R_dual f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      by_contra hNotConn
      let V_f := surf2Verts K'.n tris_f
      let F_pts : Finset (ℝ × ℝ) := by
        classical exact V_f.image (fun v' => φ (Pi.single v' 1))
      have hSq_eq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
        ext p; simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      have hU_pre : IsPreconnected (closedSquare2 1 \ (F_pts : Set (ℝ × ℝ))) := by
        rw [hSq_eq]
        exact (hTk_punc (-1) 1 (-1) 1 F_pts (by norm_num) (by norm_num)).2
      let U := closedSquare2 1 \ (F_pts : Set (ℝ × ℝ))
      let Y := ψ '' U
      have hY_pre : IsPreconnected Y := hU_pre.image ψ (hCont_ψ.mono Set.diff_subset)
      have hSingle_in_Sf : ∀ v' ∈ V_f, Pi.single v' (1 : ℝ) ∈ S'_f := by
        intro v' hv'
        simp only [V_f, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
        rcases hv' with ⟨g, hg, hv'g⟩
        exact ⟨g, hg, hSingleMem hv'g⟩
      have hY_not_vert : ∀ w ∈ Y, ∀ v' ∈ V_f, w ≠ Pi.single v' (1 : ℝ) := by
        rintro _ ⟨p, ⟨hp_sq, hp_notF⟩, rfl⟩ v' hv' heq
        apply hp_notF
        have hp_eq : p = φ (Pi.single v' 1) := by
          rw [← hRight_φψ p hp_sq, heq]
        rw [hp_eq]
        classical exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v', hv', rfl⟩)
      have hBary_in_Y : ∀ g ∈ tris_f, simpBarycenter K'.n g ∈ Y := by
        intro g hg
        have hg3 := htrisf_card3 g hg
        have hg_ne : g.Nonempty := Finset.card_pos.mp (by omega)
        have hb := hBaryMem hg_ne
        have hb_Sf : simpBarycenter K'.n g ∈ S'_f := ⟨g, hg, hb.1⟩
        refine ⟨φ (simpBarycenter K'.n g), ⟨hMaps_φ hb_Sf, ?_⟩, hLeft_φψ _ hb_Sf⟩
        intro hmemF
        classical
        rw [Finset.mem_coe, Finset.mem_image] at hmemF
        rcases hmemF with ⟨v', hv', hφ_eq⟩
        have hv'_Sf := hSingle_in_Sf v' hv'
        have hb_eq_v : simpBarycenter K'.n g = Pi.single v' (1 : ℝ) := by
          rw [← hLeft_φψ _ hb_Sf, ← hLeft_φψ _ hv'_Sf, hφ_eq]
        have hval := congrFun hb_eq_v v'
        rw [Pi.single_eq_same] at hval
        by_cases hv'g : v' ∈ g
        · simp [simpBarycenter, hv'g, hg3] at hval
        · simp [simpBarycenter, hv'g] at hval
      let C₁_set : Finset (Finset (Fin K'.n)) :=
        @Finset.filter _ (fun g => Relation.ReflTransGen R_dual f₁ g) (Classical.decPred _) tris_f.toFinset
      let C₂_set : Finset (Finset (Fin K'.n)) :=
        @Finset.filter _ (fun g => ¬ Relation.ReflTransGen R_dual f₁ g) (Classical.decPred _) tris_f.toFinset
      let Z₁ : Set (Fin K'.n → ℝ) := ⋃ g ∈ C₁_set, zhSimplexCarrier K'.n g
      let Z₂ : Set (Fin K'.n → ℝ) := ⋃ g ∈ C₂_set, zhSimplexCarrier K'.n g
      have hZ₁_cl : IsClosed Z₁ := (C₁_set.isCompact_biUnion (fun g _ => hSimpCompact K'.n g)).isClosed
      have hZ₂_cl : IsClosed Z₂ := (C₂_set.isCompact_biUnion (fun g _ => hSimpCompact K'.n g)).isClosed
      have hY_cov : Y ⊆ Z₁ ∪ Z₂ := by
        rintro _ ⟨p, ⟨hp_sq, _⟩, rfl⟩
        rcases hMaps_ψ hp_sq with ⟨g, hg, hψg⟩
        by_cases hconn : Relation.ReflTransGen R_dual f₁ g
        · left; exact Set.mem_biUnion (by simp [C₁_set, hg, hconn]) hψg
        · right; exact Set.mem_biUnion (by simp [C₂_set, hg, hconn]) hψg
      have hYZ₁_ne : (Y ∩ Z₁).Nonempty :=
        ⟨simpBarycenter K'.n f₁, hBary_in_Y f₁ hf₁,
         Set.mem_biUnion (by simp [C₁_set, hf₁, Relation.ReflTransGen.refl])
           (hBaryMem (Finset.card_pos.mp (by have := htrisf_card3 f₁ hf₁; omega))).1⟩
      have hYZ₂_ne : (Y ∩ Z₂).Nonempty :=
        ⟨simpBarycenter K'.n f₂, hBary_in_Y f₂ hf₂,
         Set.mem_biUnion (by simp [C₂_set, hf₂, hNotConn])
           (hBaryMem (Finset.card_pos.mp (by have := htrisf_card3 f₂ hf₂; omega))).1⟩
      rcases isPreconnected_closed_iff.mp hY_pre Z₁ Z₂ hZ₁_cl hZ₂_cl hY_cov hYZ₁_ne hYZ₂_ne with
        ⟨w, hwY, hwZ₁, hwZ₂⟩
      simp only [Z₁, Set.mem_iUnion, exists_prop] at hwZ₁
      simp only [Z₂, Set.mem_iUnion, exists_prop] at hwZ₂
      rcases hwZ₁ with ⟨g₁, hg₁_C₁, hwg₁⟩
      rcases hwZ₂ with ⟨g₂, hg₂_C₂, hwg₂⟩
      have hg₁_props : g₁ ∈ tris_f ∧ Relation.ReflTransGen R_dual f₁ g₁ := by
        simpa [C₁_set] using hg₁_C₁
      have hg₂_props : g₂ ∈ tris_f ∧ ¬ Relation.ReflTransGen R_dual f₁ g₂ := by
        simpa [C₂_set] using hg₂_C₂
      have hw_inter : w ∈ zhSimplexCarrier K'.n (g₁ ∩ g₂) := hSimpInter ⟨hwg₁, hwg₂⟩
      have hinter_ne : (g₁ ∩ g₂).Nonempty := hSimpNonempty hw_inter
      have hc_ge1 : 1 ≤ (g₁ ∩ g₂).card := hinter_ne.card_pos
      have hc_le3 : (g₁ ∩ g₂).card ≤ 3 :=
        htrisf_card3 g₁ hg₁_props.1 ▸ Finset.card_le_card Finset.inter_subset_left
      have hc_cases : (g₁ ∩ g₂).card = 1 ∨ (g₁ ∩ g₂).card = 2 ∨ (g₁ ∩ g₂).card = 3 := by omega
      rcases hc_cases with hc1 | hc2 | hc3
      · rcases Finset.card_eq_one.mp hc1 with ⟨v', hv'_eq⟩
        have hw_eq_v : w = Pi.single v' (1 : ℝ) := hSimpSingleton (hv'_eq ▸ hw_inter)
        have hv'_g₁ : v' ∈ g₁ :=
          Finset.inter_subset_left (hv'_eq ▸ Finset.mem_singleton_self v')
        have hv'_Vf : v' ∈ V_f := by
          simp only [V_f, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨g₁, hg₁_props.1, hv'_g₁⟩
        exact hY_not_vert w hwY v' hv'_Vf hw_eq_v
      · exact hg₂_props.2 (hg₁_props.2.tail ⟨hg₁_props.1, hg₂_props.1, hc2⟩)
      · have hg12_eq : g₁ = g₂ := by
          have h1 : g₁ ∩ g₂ = g₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [htrisf_card3 g₁ hg₁_props.1]; omega)
          have h2 : g₁ ∩ g₂ = g₂ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [htrisf_card3 g₂ hg₂_props.1]; omega)
          exact h1.symm.trans h2
        exact hg₂_props.2 (hg12_eq ▸ hg₁_props.2)
    
    have hGraphConn : IsSimpleGraphConn (surf2Verts K'.n tris_f) tris_f := by
      have hhead : 0 < tris_f.length := List.length_pos_of_ne_nil htrisf_ne
      let f₀ := tris_f[0]'hhead
      have hf₀_mem : f₀ ∈ tris_f := List.getElem_mem hhead
      have hf₀_ne : f₀.Nonempty := Finset.card_pos.mp (by have := htrisf_card3 f₀ hf₀_mem; omega)
      rcases hf₀_ne with ⟨v₀, hv₀_f₀⟩
      refine ⟨⟨v₀, by simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨f₀, hf₀_mem, hv₀_f₀⟩⟩, ?_⟩
      intro u hu v hv
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨g_u, hgu, hug⟩
      rcases hv with ⟨g_v, hgv, hvg⟩
      have hwalk_tri : ∀ {a b : Finset (Fin K'.n)}, Relation.ReflTransGen R_dual a b →
          a ∈ tris_f → ∀ x ∈ a, ∀ y ∈ b,
          Relation.ReflTransGen (fun p q => ∃ c ∈ tris_f, p ∈ c ∧ q ∈ c) x y := by
        intro a b hrtg
        induction hrtg with
        | refl =>
          intro ha x hx y hy
          exact Relation.ReflTransGen.single ⟨a, ha, hx, hy⟩
        | @tail mid b hab hstep ih =>
          intro ha x hx y hy
          rcases hstep with ⟨_, hmid_b, hinter2⟩
          rcases Finset.card_pos.mp (by rw [hinter2]; decide : 0 < (mid ∩ b).card) with ⟨z, hz⟩
          rcases Finset.mem_inter.mp hz with ⟨hz_mid, hz_b⟩
          exact (ih ha x hx z hz_mid).tail ⟨b, hmid_b, hz_b, hy⟩
      exact hwalk_tri (hDualConn g_u hgu g_v hgv) hgu u hug v hvg
    have hPatch_f : IsFC1SContractiblePatch K'.n tris_f :=
      ⟨htrisf_ne, htrisf_nodup, htrisf_card3, htrisf_mult, htrisf_bdry,
       hGraphConn, hDualConn, φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_φψ, hRight_φψ⟩
    
    have hChi_f := hChi1 K'.n tris_f hPatch_f
    let S₁ := f_old.powersetCard 1
    let S₂ := f_old.powersetCard 2
    let S₃ : Finset (Finset (Fin K₁.n)) := {f_old}
    have hS1_card : S₁.card = 3 := by
      rw [Finset.card_powersetCard, hf_card]; decide
    have hS2_card : S₂.card = 3 := by
      rw [Finset.card_powersetCard, hf_card]; decide
    have hDisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1 := (Finset.mem_powersetCard.mp hs1).2
      have h2 := (Finset.mem_powersetCard.mp hs2).2
      omega
    have hDisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]
      intro s hs12 hs3
      rw [Finset.mem_singleton.mp hs3] at hs12
      rcases Finset.mem_union.mp hs12 with hs1 | hs2
      · have h1 := (Finset.mem_powersetCard.mp hs1).2; omega
      · have h2 := (Finset.mem_powersetCard.mp hs2).2; omega
    have hDisj23 : Disjoint S₂ S₃ :=
      Disjoint.mono_left Finset.subset_union_right hDisj12_3
    have hVerts_part : surf2Verts K'.n tris_f = ((S₁ ∪ S₂) ∪ S₃).biUnion Vf := by
      rw [hVerts_f]
      ext v'
      simp only [Finset.mem_filter, Finset.mem_biUnion, Vf]
      constructor
      · rintro ⟨hv'_ref, hsub⟩
        have hc1 : 1 ≤ (vSupp v').card := (hvSupp_ne v').card_pos
        have hc3 : (vSupp v').card ≤ 3 := hf_card ▸ Finset.card_le_card hsub
        have hcases : (vSupp v').card = 1 ∨ (vSupp v').card = 2 ∨ (vSupp v').card = 3 := by omega
        refine ⟨vSupp v', ?_, hv'_ref, rfl⟩
        rcases hcases with h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hsub, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hsub, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hsub (by omega)))
      · rintro ⟨s, hs, hv'_ref, rfl⟩
        refine ⟨hv'_ref, ?_⟩
        rcases Finset.mem_union.mp hs with hs12 | hs3
        · rcases Finset.mem_union.mp hs12 with hs1 | hs2
          · exact (Finset.mem_powersetCard.mp hs1).1
          · exact (Finset.mem_powersetCard.mp hs2).1
        · rw [Finset.mem_singleton.mp hs3]
    have hEdges_part : surf2Edges K'.n tris_f = (S₂ ∪ S₃).biUnion Ef := by
      rw [hEdges_f]
      ext e'
      simp only [Finset.mem_filter, Finset.mem_biUnion, Ef]
      constructor
      · rintro ⟨he'_ref, hsub⟩
        refine ⟨sSupp e', ?_, he'_ref, rfl⟩
        rcases (hEdgeRefClass e' he'_ref).1 with h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hsub, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hsub (by omega)))
      · rintro ⟨s, hs, he'_ref, rfl⟩
        refine ⟨he'_ref, ?_⟩
        rcases Finset.mem_union.mp hs with hs2 | hs3
        · exact (Finset.mem_powersetCard.mp hs2).1
        · rw [Finset.mem_singleton.mp hs3]
    have hV_sum : (surf2Verts K'.n tris_f).card =
        3 + (∑ e ∈ S₂, (Vf e).card) + (Vf f_old).card := by
      rw [hVerts_part, Finset.card_biUnion (hVf_disj _),
          Finset.sum_union hDisj12_3, Finset.sum_union hDisj12, Finset.sum_singleton]
      have hS1_sum : ∑ s ∈ S₁, (Vf s).card = 3 := by
        have h1 : ∀ s ∈ S₁, (Vf s).card = 1 := by
          intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨hs_sub, hs1⟩
          rcases Finset.card_eq_one.mp hs1 with ⟨x, rfl⟩
          exact hVf_corner x (hf_subX (hs_sub (Finset.mem_singleton_self x)))
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hS1_card]
      rw [hS1_sum]
    have hE_sum : (surf2Edges K'.n tris_f).card =
        (∑ e ∈ S₂, (Ef e).card) + (Ef f_old).card := by
      rw [hEdges_part, Finset.card_biUnion (hEf_disj _), Finset.sum_union hDisj23, Finset.sum_singleton]
    have hF_len : tris_f.length = (Ff f_old).card := by
      rw [← List.toFinset_card_of_nodup htrisf_nodup]
      congr 1
      ext f'
      simp [tris_f, Ff]
    have hS2_bal : (∑ e ∈ S₂, ((Vf e).card : ℤ)) - (∑ e ∈ S₂, ((Ef e).card : ℤ)) = -3 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ e ∈ S₂, ((Vf e).card : ℤ) - ((Ef e).card : ℤ) = -1 := by
        intro e he
        rcases Finset.mem_powersetCard.mp he with ⟨he_sub, he2⟩
        have he_old : e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) := by
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he2, f_old, hf_old, he_sub⟩
        exact (hEdgeBalance e he_old).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hS2_card]
      norm_num
    have hInt_euler : ((Vf f_old).card : ℤ) - ((Ef f_old).card : ℤ) + ((Ff f_old).card : ℤ) = 1 := by
      unfold fc1edSurfChi at hChi_f
      rw [hV_sum, hE_sum, hF_len] at hChi_f
      push_cast at hChi_f
      linarith
    exact ⟨hCar_f, hVerts_f, hEdges_f, hPatch_f, hInt_euler⟩

  
  
  
  have hComp₁ := hCompProps K₁ X₀₁ hVerts₁
  have hComp_ref := hCompProps K' X₀_ref hVerts_ref
  have hComp_prime := hCompProps K' X₀' hVerts'

  let Ψ : Finset (Fin K₁.n) → Finset (Fin K'.n) :=
    fun C => X₀_ref.filter (fun v' => vSupp v' ⊆ C)
  let liftV : ∀ x : Fin K₁.n, x ∈ X₀₁ → Fin K'.n :=
    fun x hx => Classical.choose (hCornerLift x hx)
  have hliftV_spec : ∀ x : Fin K₁.n, ∀ hx : x ∈ X₀₁,
      liftV x hx ∈ X₀_ref ∧ vSupp (liftV x hx) = {x} :=
    fun x hx => (Classical.choose_spec (hCornerLift x hx)).1

  have hPatchWalk : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      ∀ u' ∈ X₀_ref, vSupp u' ⊆ f_old →
      ∀ v' ∈ X₀_ref, vSupp v' ⊆ f_old →
      Relation.ReflTransGen (fc1SurfAdj tris_ref) u' v' := by
    intro f_old hf_old u' hu' hu'_sub v' hv' hv'_sub
    have hfp := hFacePatch f_old hf_old
    let tris_f := tris_ref.filter (fun f' => decide (sSupp f' = f_old))
    have hVf : surf2Verts K'.n tris_f = X₀_ref.filter (fun w' => vSupp w' ⊆ f_old) := hfp.2.1
    have hConn : IsSimpleGraphConn (surf2Verts K'.n tris_f) tris_f :=
      hfp.2.2.2.1.2.2.2.2.2.1
    have hu'_Vf : u' ∈ surf2Verts K'.n tris_f := by
      rw [hVf]; exact Finset.mem_filter.mpr ⟨hu', hu'_sub⟩
    have hv'_Vf : v' ∈ surf2Verts K'.n tris_f := by
      rw [hVf]; exact Finset.mem_filter.mpr ⟨hv', hv'_sub⟩
    have hrtg_sub := hConn.2 u' hu'_Vf v' hv'_Vf
    clear hv' hv'_sub hv'_Vf
    induction hrtg_sub with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc_tf, hac, hbc⟩
      exact ih.tail ⟨c, List.mem_of_mem_filter hc_tf, hac, hbc⟩

  have hOldWalkLift : ∀ {x y : Fin K₁.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) x y →
      ∀ (hx : x ∈ X₀₁) (hy : y ∈ X₀₁),
      Relation.ReflTransGen (fc1SurfAdj tris_ref) (liftV x hx) (liftV y hy) := by
    intro x y hrtg
    induction hrtg with
    | refl =>
      intro hx hy
      exact Relation.ReflTransGen.refl
    | @tail mid z hab hstep ih =>
      intro hx hz
      rcases hstep with ⟨f_old, hf_old, hmid_f, hz_f⟩
      have hf_subX : f_old ⊆ X₀₁ := ((hSurfTrisMem K₁ X₀₁ f_old).mp hf_old).1
      have hmid_X : mid ∈ X₀₁ := hf_subX hmid_f
      have h1 := ih hx hmid_X
      have h2 := hPatchWalk f_old hf_old
        (liftV mid hmid_X) (hliftV_spec mid hmid_X).1
        ((hliftV_spec mid hmid_X).2.symm ▸ Finset.singleton_subset_iff.mpr hmid_f)
        (liftV z hz) (hliftV_spec z hz).1
        ((hliftV_spec z hz).2.symm ▸ Finset.singleton_subset_iff.mpr hz_f)
      exact h1.trans h2

  
  have hPsiProps : ∀ C ∈ fc1SurfComps K₁ X₀₁,
      let S_C := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))
      let tris_PsiC := tris_ref.filter (fun f' => decide (f' ⊆ Ψ C))
      Ψ C ∈ fc1SurfComps K' X₀_ref ∧
      surf2Verts K'.n tris_PsiC = Ψ C ∧
      ι_ref '' surf2Carrier K'.n tris_PsiC = S_C ∧
      (∀ f' ∈ tris_ref, (ι_ref '' zhSimplexCarrier K'.n f' ∩ S_C).Nonempty → f' ⊆ Ψ C) ∧
      fc1edCompChi K' X₀_ref (Ψ C) = fc1edCompChi K₁ X₀₁ C ∧
      (compHasBdry K₁ X₀₁ C ↔ compHasBdry K' X₀_ref (Ψ C)) := by
    intro C hC
    dsimp only
    set S_C := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))
    set tris_PsiC := tris_ref.filter (fun f' => decide (f' ⊆ Ψ C))
    rcases hComp₁.2 C hC with
      ⟨hC_ne, hC_subX, hC_rep, _, hC_triCl, hC_verts, hC_edges, hC_bdry⟩
    rcases hC_ne with ⟨u₀, hu₀_C⟩
    have hu₀_X : u₀ ∈ X₀₁ := hC_subX hu₀_C
    let u'₀ := liftV u₀ hu₀_X
    have hu'₀_spec := hliftV_spec u₀ hu₀_X
    
    have hPsi_eq_comp : Ψ C = fc1CompVerts K' X₀_ref u'₀ := by
      ext v'
      simp only [Ψ, fc1CompVerts, Finset.mem_filter]
      constructor
      · rintro ⟨hv'_ref, hv'_subC⟩
        refine ⟨hv'_ref, ?_⟩
        have hv'_V : v' ∈ surf2Verts K'.n tris_ref := hVerts_ref.symm ▸ hv'_ref
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv'_V
        rcases hv'_V with ⟨f', hf'_ref, hv'f'⟩
        have hf'_old : sSupp f' ∈ fc1SurfTris K₁ X₀₁ := (hTriRefClass f' hf'_ref).2
        have hv'_sub_f : vSupp v' ⊆ sSupp f' :=
          fun x hx => Finset.mem_biUnion.mpr ⟨v', hv'f', hx⟩
        rcases hvSupp_ne v' with ⟨x, hxv'⟩
        have hx_C : x ∈ C := hv'_subC hxv'
        have hx_X : x ∈ X₀₁ := hC_subX hx_C
        have hx_f : x ∈ sSupp f' := hv'_sub_f hxv'
        have hx_comp : x ∈ fc1CompVerts K₁ X₀₁ u₀ := by rw [hC_rep u₀ hu₀_C]; exact hx_C
        have hwalk_u0_x : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) u₀ x :=
          (by simpa [fc1CompVerts] using hx_comp : x ∈ X₀₁ ∧ _).2
        have h1 := hOldWalkLift hwalk_u0_x hu₀_X hx_X
        have h2 := hPatchWalk (sSupp f') hf'_old
          (liftV x hx_X) (hliftV_spec x hx_X).1
          ((hliftV_spec x hx_X).2.symm ▸ Finset.singleton_subset_iff.mpr hx_f)
          v' hv'_ref hv'_sub_f
        exact h1.trans h2
      · rintro ⟨hv'_ref, hrtg⟩
        refine ⟨hv'_ref, ?_⟩
        have hwalk_trap : ∀ {w' : Fin K'.n},
            Relation.ReflTransGen (fc1SurfAdj tris_ref) u'₀ w' → vSupp w' ⊆ C := by
          intro w' hwalk
          induction hwalk with
          | refl =>
            rw [hu'₀_spec.2]; exact Finset.singleton_subset_iff.mpr hu₀_C
          | @tail a' b' hab hstep ih =>
            rcases hstep with ⟨f', hf'_ref, ha'f', hb'f'⟩
            have hf'_old : sSupp f' ∈ fc1SurfTris K₁ X₀₁ := (hTriRefClass f' hf'_ref).2
            rcases hvSupp_ne a' with ⟨x, hxa'⟩
            have hx_f : x ∈ sSupp f' := Finset.mem_biUnion.mpr ⟨a', ha'f', hxa'⟩
            have hf'_subC : sSupp f' ⊆ C :=
              hC_triCl (sSupp f') hf'_old ⟨x, Finset.mem_inter.mpr ⟨hx_f, ih hxa'⟩⟩
            exact fun y hy => hf'_subC (Finset.mem_biUnion.mpr ⟨b', hb'f', hy⟩)
        exact hwalk_trap hrtg
    have hPsi_mem : Ψ C ∈ fc1SurfComps K' X₀_ref := by
      rw [hPsi_eq_comp]
      exact (hComp_ref.1 u'₀ hu'₀_spec.1).2
    rcases hComp_ref.2 (Ψ C) hPsi_mem with
      ⟨_, hPsi_subX, _, _, _, hPsi_verts, hPsi_edges, hPsi_bdry⟩
    
    have hSubPsi_iff : ∀ {s' : Finset (Fin K'.n)}, s' ⊆ X₀_ref →
        (s' ⊆ Ψ C ↔ sSupp s' ⊆ C) := by
      intro s' hs'_X
      constructor
      · intro hsub x hx
        rcases Finset.mem_biUnion.mp hx with ⟨u', hu', hxu'⟩
        exact (Finset.mem_filter.mp (hsub hu')).2 hxu'
      · intro hsub u' hu'
        refine Finset.mem_filter.mpr ⟨hs'_X hu', fun x hx => ?_⟩
        exact hsub (Finset.mem_biUnion.mpr ⟨u', hu', hx⟩)
    
    have hHit_C : ∀ f' ∈ tris_ref,
        (ι_ref '' zhSimplexCarrier K'.n f' ∩ S_C).Nonempty → f' ⊆ Ψ C := by
      rintro f' hf'_ref ⟨y, ⟨w, hwf', rfl⟩, ⟨g_old, hg_filt, hyg⟩⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hg_filt
      have hf'_subX : f' ⊆ X₀_ref := ((hSurfTrisMem K' X₀_ref f').mp hf'_ref).1
      have hf'_old : sSupp f' ∈ fc1SurfTris K₁ X₀₁ := (hTriRefClass f' hf'_ref).2
      have hy_supp : ι_ref w ∈ zhSimplexCarrier K₁.n (sSupp f') :=
        (hSimpImgSub f' (sSupp f')).mpr Finset.Subset.rfl ⟨w, hwf', rfl⟩
      have hinter_ne : (sSupp f' ∩ g_old).Nonempty :=
        hSimpNonempty (hSimpInter ⟨hy_supp, hyg⟩)
      rcases hinter_ne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxf, hxg⟩
      have hs_subC : sSupp f' ⊆ C :=
        hC_triCl (sSupp f') hf'_old ⟨x, Finset.mem_inter.mpr ⟨hxf, hg_filt.2 hxg⟩⟩
      exact (hSubPsi_iff hf'_subX).mpr hs_subC
    
    have hCar_C : ι_ref '' surf2Carrier K'.n tris_PsiC = S_C := by
      apply Set.Subset.antisymm
      · rintro _ ⟨w, ⟨f', hf'_filt, hwf'⟩, rfl⟩
        simp only [tris_PsiC, List.mem_filter, decide_eq_true_eq] at hf'_filt
        rcases hf'_filt with ⟨hf'_ref, hf'_subPsi⟩
        have hf'_subX : f' ⊆ X₀_ref := ((hSurfTrisMem K' X₀_ref f').mp hf'_ref).1
        have hs_old : sSupp f' ∈ fc1SurfTris K₁ X₀₁ := (hTriRefClass f' hf'_ref).2
        have hs_subC : sSupp f' ⊆ C := (hSubPsi_iff hf'_subX).mp hf'_subPsi
        refine ⟨sSupp f', by simp [hs_old, hs_subC], ?_⟩
        exact (hSimpImgSub f' (sSupp f')).mpr Finset.Subset.rfl ⟨w, hwf', rfl⟩
      · rintro y ⟨f_old, hf_filt, hyf⟩
        simp only [List.mem_filter, decide_eq_true_eq] at hf_filt
        rcases hf_filt with ⟨hf_old, hf_subC⟩
        have hy_patch : y ∈ ι_ref '' surf2Carrier K'.n
            (tris_ref.filter (fun f' => decide (sSupp f' = f_old))) := by
          rw [(hFacePatch f_old hf_old).1]; exact hyf
        rcases hy_patch with ⟨w, ⟨f', hf'_pf, hwf'⟩, rfl⟩
        simp only [List.mem_filter, decide_eq_true_eq] at hf'_pf
        rcases hf'_pf with ⟨hf'_ref, hs_eq⟩
        have hf'_subX : f' ⊆ X₀_ref := ((hSurfTrisMem K' X₀_ref f').mp hf'_ref).1
        have hf'_subPsi : f' ⊆ Ψ C :=
          (hSubPsi_iff hf'_subX).mpr (hs_eq.symm ▸ hf_subC)
        exact ⟨w, ⟨f', by simp [tris_PsiC, hf'_ref, hf'_subPsi], hwf'⟩, rfl⟩
    
    have hChi_C : fc1edCompChi K' X₀_ref (Ψ C) = fc1edCompChi K₁ X₀₁ C := by
      let tris_C := (fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C))
      let S₁_C : Finset (Finset (Fin K₁.n)) := C.image (fun x => ({x} : Finset (Fin K₁.n)))
      let E_C : Finset (Finset (Fin K₁.n)) := surf2Edges K₁.n tris_C
      let F_C : Finset (Finset (Fin K₁.n)) := tris_C.toFinset
      have hS1C_card : S₁_C.card = C.card :=
        Finset.card_image_of_injective C Finset.singleton_injective
      have hFC_card : F_C.card = tris_C.length :=
        List.toFinset_card_of_nodup ((hSurfTrisNodup K₁ X₀₁).filter _)
      have hDisj_S1_E : Disjoint S₁_C E_C := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases Finset.mem_image.mp hs1 with ⟨x, _, rfl⟩
        simp only [E_C, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
        have := hs2.1; simp at this
      have hDisj_S1E_F : Disjoint (S₁_C ∪ E_C) F_C := by
        rw [Finset.disjoint_left]
        intro s hs12 hs3
        simp only [F_C, tris_C, List.mem_toFinset, List.mem_filter] at hs3
        have hc3 : s.card = 3 := ((hSurfTrisMem K₁ X₀₁ s).mp hs3.1).2.1
        rcases Finset.mem_union.mp hs12 with hs1 | hs2
        · rcases Finset.mem_image.mp hs1 with ⟨x, _, rfl⟩; simp at hc3
        · simp only [E_C, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hs2
          omega
      have hDisj_E_F : Disjoint E_C F_C :=
        Disjoint.mono_left Finset.subset_union_right hDisj_S1E_F
      have hPsi_part : Ψ C = ((S₁_C ∪ E_C) ∪ F_C).biUnion Vf := by
        ext v'
        simp only [Ψ, Vf, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hv'_ref, hsubC⟩
          rcases hVertRefClass v' hv'_ref with ⟨hc_cases, hc1, hc2, hc3⟩
          refine ⟨vSupp v', ?_, hv'_ref, rfl⟩
          rcases hc_cases with h1 | h2 | h3
          · rcases hc1 h1 with ⟨x, _, hx_eq⟩
            have hxC : x ∈ C := hsubC (hx_eq ▸ Finset.mem_singleton_self x)
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨x, hxC, hx_eq.symm⟩))
          · have he_in : vSupp v' ∈ E_C := by
              change vSupp v' ∈ surf2Edges K₁.n tris_C
              rw [hC_edges]
              exact Finset.mem_filter.mpr ⟨hc2 h2, hsubC⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ he_in)
          · have hf_in : vSupp v' ∈ F_C := by
              simp [F_C, tris_C, hc3 h3, hsubC]
            exact Finset.mem_union_right _ hf_in
        · rintro ⟨s, hs, hv'_ref, rfl⟩
          refine ⟨hv'_ref, ?_⟩
          rcases Finset.mem_union.mp hs with hs12 | hs3
          · rcases Finset.mem_union.mp hs12 with hs1 | hs2
            · rcases Finset.mem_image.mp hs1 with ⟨x, hxC, hx_eq⟩
              rw [← hx_eq]
              exact Finset.singleton_subset_iff.mpr hxC
            · change vSupp v' ∈ surf2Edges K₁.n tris_C at hs2
              rw [hC_edges] at hs2
              exact (Finset.mem_filter.mp hs2).2
          · simp only [F_C, tris_C, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs3
            exact hs3.2
      have hEdgesPsi_part : surf2Edges K'.n tris_PsiC = (E_C ∪ F_C).biUnion Ef := by
        rw [hPsi_edges]
        ext e'
        simp only [Ef, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨he'_ref, he'_subPsi⟩
          rcases hEdgeRefClass e' he'_ref with ⟨hc_cases, hc2, hc3⟩
          have he'_subX : e' ⊆ X₀_ref := by
            have he_m := he'_ref
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_m
            rcases he_m with ⟨_, f', hf', he'f'⟩
            exact he'f'.trans ((hSurfTrisMem K' X₀_ref f').mp hf').1
          have hs_subC : sSupp e' ⊆ C := (hSubPsi_iff he'_subX).mp he'_subPsi
          refine ⟨sSupp e', ?_, he'_ref, rfl⟩
          rcases hc_cases with h2 | h3
          · refine Finset.mem_union_left _ ?_
            change sSupp e' ∈ surf2Edges K₁.n tris_C
            rw [hC_edges]; exact Finset.mem_filter.mpr ⟨hc2 h2, hs_subC⟩
          · exact Finset.mem_union_right _ (by simp [F_C, tris_C, hc3 h3, hs_subC])
        · rintro ⟨s, hs, he'_ref, rfl⟩
          have he'_subX : e' ⊆ X₀_ref := by
            have he_m := he'_ref
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_m
            rcases he_m with ⟨_, f', hf', he'f'⟩
            exact he'f'.trans ((hSurfTrisMem K' X₀_ref f').mp hf').1
          refine ⟨he'_ref, (hSubPsi_iff he'_subX).mpr ?_⟩
          rcases Finset.mem_union.mp hs with hs2 | hs3
          · change sSupp e' ∈ surf2Edges K₁.n tris_C at hs2
            rw [hC_edges] at hs2; exact (Finset.mem_filter.mp hs2).2
          · simp only [F_C, tris_C, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hs3
            exact hs3.2
      have hTrisPsi_part : tris_PsiC.toFinset = F_C.biUnion Ff := by
        ext f'
        simp only [tris_PsiC, Ff, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hf'_ref, hf'_subPsi⟩
          have hf'_subX : f' ⊆ X₀_ref := ((hSurfTrisMem K' X₀_ref f').mp hf'_ref).1
          have hs_subC : sSupp f' ⊆ C := (hSubPsi_iff hf'_subX).mp hf'_subPsi
          exact ⟨sSupp f', by simp [F_C, tris_C, (hTriRefClass f' hf'_ref).2, hs_subC], hf'_ref, rfl⟩
        · rintro ⟨f_old, hf_FC, hf'_ref, rfl⟩
          simp only [F_C, tris_C, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hf_FC
          have hf'_subX : f' ⊆ X₀_ref := ((hSurfTrisMem K' X₀_ref f').mp hf'_ref).1
          exact ⟨hf'_ref, (hSubPsi_iff hf'_subX).mpr hf_FC.2⟩
      have hVC_sum : (Ψ C).card =
          C.card + (∑ e ∈ E_C, (Vf e).card) + (∑ f ∈ F_C, (Vf f).card) := by
        rw [hPsi_part, Finset.card_biUnion (hVf_disj _),
            Finset.sum_union hDisj_S1E_F, Finset.sum_union hDisj_S1_E]
        have hS1_sum : ∑ s ∈ S₁_C, (Vf s).card = C.card := by
          have h1 : ∀ s ∈ S₁_C, (Vf s).card = 1 := by
            intro s hs
            rcases Finset.mem_image.mp hs with ⟨x, hxC, rfl⟩
            exact hVf_corner x (hC_subX hxC)
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hS1C_card]
        rw [hS1_sum]
      have hEC_sum : (surf2Edges K'.n tris_PsiC).card =
          (∑ e ∈ E_C, (Ef e).card) + (∑ f ∈ F_C, (Ef f).card) := by
        rw [hEdgesPsi_part, Finset.card_biUnion (hEf_disj _), Finset.sum_union hDisj_E_F]
      have hFC_sum : tris_PsiC.length = ∑ f ∈ F_C, (Ff f).card := by
        rw [← List.toFinset_card_of_nodup ((hSurfTrisNodup K' X₀_ref).filter _),
            hTrisPsi_part, Finset.card_biUnion (hFf_disj _)]
      have hEdgeSum : (∑ e ∈ E_C, ((Vf e).card : ℤ)) - (∑ e ∈ E_C, ((Ef e).card : ℤ)) =
          -(E_C.card : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ e ∈ E_C, ((Vf e).card : ℤ) - ((Ef e).card : ℤ) = -1 := by
          intro e he
          change e ∈ surf2Edges K₁.n tris_C at he
          rw [hC_edges] at he
          exact (hEdgeBalance e (Finset.mem_filter.mp he).1).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring
      have hFaceSum : (∑ f ∈ F_C, ((Vf f).card : ℤ)) - (∑ f ∈ F_C, ((Ef f).card : ℤ)) +
          (∑ f ∈ F_C, ((Ff f).card : ℤ)) = (tris_C.length : ℤ) := by
        have hcomb : (∑ f ∈ F_C, ((Vf f).card : ℤ)) - (∑ f ∈ F_C, ((Ef f).card : ℤ)) +
            (∑ f ∈ F_C, ((Ff f).card : ℤ)) =
            ∑ f ∈ F_C, (((Vf f).card : ℤ) - ((Ef f).card : ℤ) + ((Ff f).card : ℤ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hcomb]
        have h1 : ∀ f ∈ F_C, ((Vf f).card : ℤ) - ((Ef f).card : ℤ) + ((Ff f).card : ℤ) = 1 := by
          intro f hf
          simp only [F_C, tris_C, List.mem_toFinset, List.mem_filter] at hf
          exact (hFacePatch f hf.1).2.2.2.2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hFC_card]
      show ((Ψ C).card : ℤ) - ((surf2Edges K'.n tris_PsiC).card : ℤ) + (tris_PsiC.length : ℤ) =
        (C.card : ℤ) - (E_C.card : ℤ) + (tris_C.length : ℤ)
      rw [hVC_sum, hEC_sum, hFC_sum]
      push_cast
      linarith
    
    have hBdry_C : compHasBdry K₁ X₀₁ C ↔ compHasBdry K' X₀_ref (Ψ C) := by
      show (surf2BdryEdges K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))).Nonempty ↔
        (surf2BdryEdges K'.n tris_PsiC).Nonempty
      rw [hC_bdry, hPsi_bdry]
      constructor
      · rintro ⟨e_old, he_filt⟩
        rcases Finset.mem_filter.mp he_filt with ⟨he_bdry, he_subC⟩
        have he_ed : e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
          (Finset.mem_filter.mp he_bdry).1
        have he_card : e_old.card = 2 := by
          have hm := he_ed
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.1
        rcases (hBdryEdge₁ e_old he_card (he_subC.trans hC_subX)).mpr he_bdry with
          ⟨f_b, hf_b, he_sub_fb⟩
        rcases (hEdgeBalance e_old he_ed).1 with ⟨e'₀, he'₀_Ef⟩
        rcases Finset.mem_filter.mp he'₀_Ef with ⟨he'₀_ed, hs_eq⟩
        have he'₀_m := he'₀_ed
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'₀_m
        rcases he'₀_m with ⟨he'₀_card, f'₀, hf'₀_ref, he'₀_f'₀⟩
        have he'₀_subX : e'₀ ⊆ X₀_ref :=
          he'₀_f'₀.trans ((hSurfTrisMem K' X₀_ref f'₀).mp hf'₀_ref).1
        have he'₀_subPsi : e'₀ ⊆ Ψ C :=
          (hSubPsi_iff he'₀_subX).mpr (hs_eq.symm ▸ he_subC)
        have he'₀_ne : e'₀.Nonempty := Finset.card_pos.mp (by omega)
        let m₀ := simpBarycenter K'.n e'₀
        have hm₀ := hBaryMem he'₀_ne
        have hm₀_car : m₀ ∈ K'.carrier :=
          hSimpSubCar ((hTrisRef_iff f'₀).mp hf'₀_ref).2.1 (hSimpMono he'₀_f'₀ hm₀.1)
        have hm₀_bdry : ι_ref m₀ ∈ ι_ref '' K'.bdryCarrier := by
          rw [hImg_bdry]
          refine ⟨f_b, hf_b, hSimpMono he_sub_fb ?_⟩
          exact (hSimpImgSub e'₀ e_old).mpr (hs_eq ▸ Finset.Subset.rfl) ⟨m₀, hm₀.1, rfl⟩
        rcases hm₀_bdry with ⟨w', ⟨f'_b, hf'_b, hw'_fb⟩, hw'_eq⟩
        have hw'_car : w' ∈ K'.carrier :=
          hSimpSubCar ((hBdryFace_iff f'_b).mp hf'_b).2.1 hw'_fb
        have hw'_m₀ : w' = m₀ := hInj_ref hw'_car hm₀_car hw'_eq
        subst hw'_m₀
        have he'₀_sub_fb' : e'₀ ⊆ f'_b := by
          intro u' hu'
          by_contra hnot
          exact ne_of_gt ((hm₀.2 u').mpr hu') (hw'_fb.2.2 u' hnot)
        have he'₀_bdry : e'₀ ∈ surf2BdryEdges K'.n tris_ref :=
          (hBdryEdge_ref e'₀ he'₀_card he'₀_subX).mp ⟨f'_b, hf'_b, he'₀_sub_fb'⟩
        exact ⟨e'₀, Finset.mem_filter.mpr ⟨he'₀_bdry, he'₀_subPsi⟩⟩
      · rintro ⟨e', he'_filt⟩
        rcases Finset.mem_filter.mp he'_filt with ⟨he'_bdry, he'_subPsi⟩
        have he'_ed : e' ∈ surf2Edges K'.n tris_ref := (Finset.mem_filter.mp he'_bdry).1
        have he'_card : e'.card = 2 := by
          have hm := he'_ed
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.1
        have he'_subX : e' ⊆ X₀_ref := he'_subPsi.trans hPsi_subX
        rcases (hBdryEdge_ref e' he'_card he'_subX).mpr he'_bdry with ⟨f'_b, hf'_b, he'_sub_fb'⟩
        rcases ((hBdryFace_iff f'_b).mp hf'_b).2.2 with ⟨f_b, hf_b, himg_fb⟩
        have hs_sub_fb : sSupp e' ⊆ f_b := by
          refine (hSimpImgSub e' f_b).mp ?_
          rintro _ ⟨w, hwe', rfl⟩
          exact himg_fb ⟨w, hSimpMono he'_sub_fb' hwe', rfl⟩
        have hs_subC : sSupp e' ⊆ C := (hSubPsi_iff he'_subX).mp he'_subPsi
        rcases hEdgeRefClass e' he'_ed with ⟨hc_cases, _, hc3⟩
        rcases hc_cases with h2 | h3
        · have hs_bdry : sSupp e' ∈ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀₁) :=
            (hBdryEdge₁ (sSupp e') h2 (hs_subC.trans hC_subX)).mp ⟨f_b, hf_b, hs_sub_fb⟩
          exact ⟨sSupp e', Finset.mem_filter.mpr ⟨hs_bdry, hs_subC⟩⟩
        · exfalso
          have hs_eq_fb : sSupp e' = f_b :=
            Finset.eq_of_subset_of_card_le hs_sub_fb (by rw [hf_b.1, h3])
          exact hNotBdry₁ (sSupp e') (hc3 h3) (hs_eq_fb ▸ hf_b)
    exact ⟨hPsi_mem, hPsi_verts, hCar_C, hHit_C, hChi_C, hBdry_C⟩

  
  have hPsi_inj : ∀ C₁ ∈ fc1SurfComps K₁ X₀₁, ∀ C₂ ∈ fc1SurfComps K₁ X₀₁,
      Ψ C₁ = Ψ C₂ → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ heq
    by_contra hne
    rcases hComp₁.2 C₁ hC₁ with ⟨⟨u₁, hu₁⟩, hC₁_subX, _, hC₁_disj, _⟩
    have hu₁_X : u₁ ∈ X₀₁ := hC₁_subX hu₁
    let u'₁ := liftV u₁ hu₁_X
    have hu'₁_spec := hliftV_spec u₁ hu₁_X
    have hu'₁_Psi1 : u'₁ ∈ Ψ C₁ :=
      Finset.mem_filter.mpr ⟨hu'₁_spec.1, hu'₁_spec.2.symm ▸ Finset.singleton_subset_iff.mpr hu₁⟩
    have hu'₁_Psi2 : u'₁ ∈ Ψ C₂ := heq ▸ hu'₁_Psi1
    have hu₁_C₂ : u₁ ∈ C₂ :=
      (Finset.mem_filter.mp hu'₁_Psi2).2 (hu'₁_spec.2.symm ▸ Finset.mem_singleton_self u₁)
    exact Finset.disjoint_left.mp (hC₁_disj C₂ hC₂ hne) hu₁ hu₁_C₂

  have hPsi_surj : ∀ C_r ∈ fc1SurfComps K' X₀_ref,
      ∃ C ∈ fc1SurfComps K₁ X₀₁, Ψ C = C_r := by
    intro C_r hC_r
    rcases hComp_ref.2 C_r hC_r with ⟨⟨v'₀, hv'₀_Cr⟩, hCr_subX, _, hCr_disj, _⟩
    have hv'₀_ref : v'₀ ∈ X₀_ref := hCr_subX hv'₀_Cr
    have hv'₀_V : v'₀ ∈ surf2Verts K'.n tris_ref := hVerts_ref.symm ▸ hv'₀_ref
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv'₀_V
    rcases hv'₀_V with ⟨f'₀, hf'₀_ref, hv'₀_f'₀⟩
    have hf₀_old : sSupp f'₀ ∈ fc1SurfTris K₁ X₀₁ := (hTriRefClass f'₀ hf'₀_ref).2
    have hf₀_subX : sSupp f'₀ ⊆ X₀₁ := ((hSurfTrisMem K₁ X₀₁ (sSupp f'₀)).mp hf₀_old).1
    rcases hvSupp_ne v'₀ with ⟨x₀, hx₀_v'₀⟩
    have hx₀_f₀ : x₀ ∈ sSupp f'₀ := Finset.mem_biUnion.mpr ⟨v'₀, hv'₀_f'₀, hx₀_v'₀⟩
    have hx₀_X : x₀ ∈ X₀₁ := hf₀_subX hx₀_f₀
    let C := fc1CompVerts K₁ X₀₁ x₀
    have hC_mem : C ∈ fc1SurfComps K₁ X₀₁ := (hComp₁.1 x₀ hx₀_X).2
    have hx₀_C : x₀ ∈ C := (hComp₁.1 x₀ hx₀_X).1
    have hf₀_subC : sSupp f'₀ ⊆ C :=
      (hComp₁.2 C hC_mem).2.2.2.2.1 (sSupp f'₀) hf₀_old ⟨x₀, Finset.mem_inter.mpr ⟨hx₀_f₀, hx₀_C⟩⟩
    have hv'₀_PsiC : v'₀ ∈ Ψ C :=
      Finset.mem_filter.mpr ⟨hv'₀_ref, fun y hy => hf₀_subC (Finset.mem_biUnion.mpr ⟨v'₀, hv'₀_f'₀, hy⟩)⟩
    have hPsiC_mem : Ψ C ∈ fc1SurfComps K' X₀_ref := (hPsiProps C hC_mem).1
    refine ⟨C, hC_mem, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hCr_disj (Ψ C) hPsiC_mem (Ne.symm hne)) hv'₀_Cr hv'₀_PsiC

  
  
  
  let C_star_ref := Ψ C_star₁
  let bystanders := (fc1SurfComps K' X₀_ref).erase C_star_ref
  let A_open := E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 3 / 4 ∧ |q 2| < 3 / 4}

  have hCs_props := hPsiProps C_star₁ hCs₁_mem

  
  have hBysOldDisj : ∀ C ∈ fc1SurfComps K₁ X₀₁, C ≠ C_star₁ →
      Disjoint
        (surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C))))
        (E_box₁ '' closedCube3 1) := by
    intro C hC hne
    rw [Set.disjoint_left]
    rintro y ⟨f₁, hf₁_filt, hyf₁⟩ ⟨q, hq_cube, rfl⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hf₁_filt
    have hEq_Sall : E_box₁ q ∈ S_all := ⟨f₁, hf₁_filt.1, hyf₁⟩
    have hmax := (hE_Sall q hq_cube).mp hEq_Sall
    rcases hE_SCstar q hq_cube hmax with ⟨f₂, hf₂_filt, hyf₂⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hf₂_filt
    rcases hSimpNonempty (hSimpInter ⟨hyf₁, hyf₂⟩) with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxf₁, hxf₂⟩
    have hDisjC := (hComp₁.2 C hC).2.2.2.1 C_star₁ hCs₁_mem hne
    exact Finset.disjoint_left.mp hDisjC (hf₁_filt.2 hxf₁) (hf₂_filt.2 hxf₂)

  
  have hBysFull : ∀ C ∈ fc1SurfComps K₁ X₀₁, C ≠ C_star₁ →
      Ψ C ∈ fc1SurfComps K' X₀' ∧
      Disjoint (ι_ref '' surf2Carrier K'.n ((fc1SurfTris K' X₀').filter (fun f' => decide (f' ⊆ Ψ C))))
        (E_box₁ '' closedCube3 1) ∧
      (∀ f' ∈ fc1SurfTris K' X₀', (f' ∩ Ψ C).Nonempty → f' ⊆ Ψ C) ∧
      cut2CompWeight K' X₀' (Ψ C) = cut2CompWeight K₁ X₀₁ C := by
    intro C hC hne
    let S_C := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))
    let C_r := Ψ C
    let tris_Cr := tris_ref.filter (fun f' => decide (f' ⊆ C_r))
    let tris'_Cr := (fc1SurfTris K' X₀').filter (fun f' => decide (f' ⊆ C_r))
    have hDisj_box : Disjoint S_C (E_box₁ '' closedCube3 1) := hBysOldDisj C hC hne
    have hPsiC_props := hPsiProps C hC
    have hCr_mem_ref : C_r ∈ fc1SurfComps K' X₀_ref := hPsiC_props.1
    have hCr_verts : surf2Verts K'.n tris_Cr = C_r := hPsiC_props.2.1
    have hCr_car : ι_ref '' surf2Carrier K'.n tris_Cr = S_C := hPsiC_props.2.2.1
    have hCr_chi : fc1edCompChi K' X₀_ref C_r = fc1edCompChi K₁ X₀₁ C := hPsiC_props.2.2.2.2.1
    have hCr_bdry : compHasBdry K₁ X₀₁ C ↔ compHasBdry K' X₀_ref C_r := hPsiC_props.2.2.2.2.2
    rcases hComp_ref.2 C_r hCr_mem_ref with ⟨hCr_ne, _, hCr_rep_ref, _, hCr_triCl_ref, _⟩
    have hSC_sub_Sall : S_C ⊆ S_all := by
      rintro y ⟨f, hf, hyf⟩
      exact ⟨f, List.mem_of_mem_filter hf, hyf⟩
    have hSC_not_box : ∀ y ∈ S_C, y ∉ E_box₁ '' closedCube3 1 :=
      fun y hy hbox => Set.disjoint_left.mp hDisj_box hy hbox
    have hA_sub_box : A_open ⊆ E_box₁ '' closedCube3 1 :=
      Set.image_mono (fun _ hq => hq.1)
    have hDn_sub_box : D_neg ⊆ E_box₁ '' closedCube3 1 :=
      Set.image_mono (fun _ hq => hq.1)
    have hDp_sub_box : D_pos ⊆ E_box₁ '' closedCube3 1 :=
      Set.image_mono (fun _ hq => hq.1)
    have hSC_sub_diff : S_C ⊆ S_all \ A_open :=
      fun y hy => ⟨hSC_sub_Sall hy, fun hA => hSC_not_box y hy (hA_sub_box hA)⟩
    have hVert_in_SC : ∀ v' ∈ C_r, w_ref v' ∈ S_C := by
      intro v' hv'
      have hv'_V : v' ∈ surf2Verts K'.n tris_Cr := hCr_verts.symm ▸ hv'
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv'_V
      rcases hv'_V with ⟨f', hf'_Cr, hv'f'⟩
      rw [← hCr_car]
      exact ⟨Pi.single v' 1, ⟨f', hf'_Cr, hSingleMem hv'f'⟩, rfl⟩
    have hCr_sub_X0' : C_r ⊆ X₀' := by
      intro v' hv'
      have hw_diff : w_ref v' ∈ S_all \ A_open := hSC_sub_diff (hVert_in_SC v' hv')
      simp only [X₀', cut2adX0Prime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hw_diff
    
    have hSub_to_prime : ∀ f' ∈ tris_Cr, f' ∈ fc1SurfTris K' X₀' := by
      intro f' hf'_Cr
      have hf'_filt : f' ∈ tris_ref ∧ f' ⊆ C_r := by
        simpa [tris_Cr] using hf'_Cr
      rcases (hTrisRef_iff f').mp hf'_filt.1 with ⟨hf'3, hf'tet, _⟩
      refine (hTrisPrime_iff f').mpr ⟨hf'3, hf'tet, Or.inl ?_⟩
      refine Set.Subset.trans ?_ hSC_sub_diff
      rw [← hCr_car]
      rintro _ ⟨w, hwf', rfl⟩
      exact ⟨w, ⟨f', hf'_Cr, hwf'⟩, rfl⟩
    
    have hTrap_prime : ∀ f' ∈ fc1SurfTris K' X₀',
        (f' ∩ C_r).Nonempty → f' ∈ tris_ref ∧ f' ⊆ C_r := by
      intro f' hf'_prime ⟨u', hu'⟩
      rcases Finset.mem_inter.mp hu' with ⟨hu'f', hu'Cr⟩
      have hwu'_SC : w_ref u' ∈ S_C := hVert_in_SC u' hu'Cr
      have hwu'_img : w_ref u' ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
        ⟨Pi.single u' 1, hSingleMem hu'f', rfl⟩
      rcases (hTrisPrime_iff f').mp hf'_prime with ⟨hf'3, hf'tet, hcases⟩
      rcases hcases with hdiff | hDn | hDp
      · have hf'_ref : f' ∈ tris_ref :=
          (hTrisRef_iff f').mpr ⟨hf'3, hf'tet, Set.Subset.trans hdiff Set.diff_subset⟩
        exact ⟨hf'_ref, hCr_triCl_ref f' hf'_ref ⟨u', hu'⟩⟩
      · exfalso; exact hSC_not_box (w_ref u') hwu'_SC (hDn_sub_box (hDn hwu'_img))
      · exfalso; exact hSC_not_box (w_ref u') hwu'_SC (hDp_sub_box (hDp hwu'_img))
    
    have hToFinset_eq : tris'_Cr.toFinset = tris_Cr.toFinset := by
      ext f'
      simp only [tris'_Cr, tris_Cr, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hf'_p, hf'_sub⟩
        have hf'3 : f'.card = 3 := ((hSurfTrisMem K' X₀' f').mp hf'_p).2.1
        rcases Finset.card_pos.mp (by omega : 0 < f'.card) with ⟨u', hu'⟩
        have hinter : (f' ∩ C_r).Nonempty := ⟨u', Finset.mem_inter.mpr ⟨hu', hf'_sub hu'⟩⟩
        exact ⟨(hTrap_prime f' hf'_p hinter).1, hf'_sub⟩
      · rintro ⟨hf'_r, hf'_sub⟩
        exact ⟨hSub_to_prime f' (by simp [tris_Cr, hf'_r, hf'_sub]), hf'_sub⟩
    have hPerm_Cr : List.Perm tris'_Cr tris_Cr :=
      List.perm_of_nodup_nodup_toFinset_eq
        ((hSurfTrisNodup K' X₀').filter _)
        ((hSurfTrisNodup K' X₀_ref).filter _)
        hToFinset_eq
    
    have hCr_mem_prime : C_r ∈ fc1SurfComps K' X₀' := by
      rcases hCr_ne with ⟨v'₀, hv'₀_Cr⟩
      have hv'₀_X0' : v'₀ ∈ X₀' := hCr_sub_X0' hv'₀_Cr
      have hCr_eq_prime : C_r = fc1CompVerts K' X₀' v'₀ := by
        ext u'
        simp only [fc1CompVerts, Finset.mem_filter]
        constructor
        · intro hu'_Cr
          refine ⟨hCr_sub_X0' hu'_Cr, ?_⟩
          have hu'_comp : u' ∈ fc1CompVerts K' X₀_ref v'₀ := by
            rw [hCr_rep_ref v'₀ hv'₀_Cr]; exact hu'_Cr
          have hrtg_ref : Relation.ReflTransGen (fc1SurfAdj tris_ref) v'₀ u' :=
            (by simpa [fc1CompVerts] using hu'_comp : u' ∈ X₀_ref ∧ _).2
          have hwalk_fwd : ∀ {w' : Fin K'.n},
              Relation.ReflTransGen (fc1SurfAdj tris_ref) v'₀ w' →
              w' ∈ C_r ∧ Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) v'₀ w' := by
            intro w' hwalk
            induction hwalk with
            | refl => exact ⟨hv'₀_Cr, Relation.ReflTransGen.refl⟩
            | @tail a' b' hab hstep ih =>
              rcases hstep with ⟨f', hf'_ref, ha'f', hb'f'⟩
              have hf'_sub : f' ⊆ C_r :=
                hCr_triCl_ref f' hf'_ref ⟨a', Finset.mem_inter.mpr ⟨ha'f', ih.1⟩⟩
              have hf'_p : f' ∈ fc1SurfTris K' X₀' :=
                hSub_to_prime f' (by simp [tris_Cr, hf'_ref, hf'_sub])
              exact ⟨hf'_sub hb'f', ih.2.tail ⟨f', hf'_p, ha'f', hb'f'⟩⟩
          exact (hwalk_fwd hrtg_ref).2
        · rintro ⟨_, hrtg_p⟩
          have hwalk_bwd : ∀ {w' : Fin K'.n},
              Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) v'₀ w' → w' ∈ C_r := by
            intro w' hwalk
            induction hwalk with
            | refl => exact hv'₀_Cr
            | @tail a' b' hab hstep ih =>
              rcases hstep with ⟨f', hf'_p, ha'f', hb'f'⟩
              exact (hTrap_prime f' hf'_p ⟨a', Finset.mem_inter.mpr ⟨ha'f', ih⟩⟩).2 hb'f'
          exact hwalk_bwd hrtg_p
      rw [hCr_eq_prime]
      exact (hComp_prime.1 v'₀ hv'₀_X0').2
    
    have hCar_eq_Cr : surf2Carrier K'.n tris'_Cr = surf2Carrier K'.n tris_Cr := by
      ext w; simp [surf2Carrier, hPerm_Cr.mem_iff]
    have hDisj_Cr : Disjoint (ι_ref '' surf2Carrier K'.n tris'_Cr) (E_box₁ '' closedCube3 1) := by
      rw [hCar_eq_Cr, hCr_car]; exact hDisj_box
    
    have hEdges_eq_Cr : surf2Edges K'.n tris'_Cr = surf2Edges K'.n tris_Cr := by
      ext e; simp [surf2Edges, hPerm_Cr.mem_iff]
    have hBdryEdges_eq_Cr : surf2BdryEdges K'.n tris'_Cr = surf2BdryEdges K'.n tris_Cr := by
      ext e
      simp only [surf2BdryEdges, Finset.mem_filter, hEdges_eq_Cr,
        (hPerm_Cr.filter (fun f' => decide (e ⊆ f'))).length_eq]
    have hWt_prime_ref : cut2CompWeight K' X₀' C_r = cut2CompWeight K' X₀_ref C_r := by
      unfold cut2CompWeight cut2SurfTris
      dsimp only
      have hBdry_iff : (surf2BdryEdges K'.n tris'_Cr).Nonempty ↔ (surf2BdryEdges K'.n tris_Cr).Nonempty := by
        rw [hBdryEdges_eq_Cr]
      have hChi_eq' : ((C_r.card : ℤ) - ((surf2Edges K'.n tris'_Cr).card : ℤ) + (tris'_Cr.length : ℤ)) =
          ((C_r.card : ℤ) - ((surf2Edges K'.n tris_Cr).card : ℤ) + (tris_Cr.length : ℤ)) := by
        rw [hEdges_eq_Cr, hPerm_Cr.length_eq]
      by_cases hB : (surf2BdryEdges K'.n tris_Cr).Nonempty
      · have hB' : (surf2BdryEdges K'.n tris'_Cr).Nonempty := hBdry_iff.mpr hB
        rw [@if_pos _ (Classical.propDecidable _) hB', @if_pos _ (Classical.propDecidable _) hB]
        exact congrArg Int.toNat (congrArg Neg.neg hChi_eq')
      · have hB' : ¬ (surf2BdryEdges K'.n tris'_Cr).Nonempty := fun h => hB (hBdry_iff.mp h)
        rw [@if_neg _ (Classical.propDecidable _) hB', @if_neg _ (Classical.propDecidable _) hB]
        exact congrArg Int.toNat (congrArg (fun z : ℤ => 1 - z) hChi_eq')
    have hWt_ref_old : cut2CompWeight K' X₀_ref C_r = cut2CompWeight K₁ X₀₁ C := by
      unfold cut2CompWeight cut2SurfTris
      dsimp only
      have hchi_eq : ((C_r.card : ℤ) - ((surf2Edges K'.n tris_Cr).card : ℤ) + (tris_Cr.length : ℤ)) =
          ((C.card : ℤ) - ((surf2Edges K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))).card : ℤ) +
            (((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C))).length : ℤ)) := hCr_chi
      by_cases hB : compHasBdry K₁ X₀₁ C
      · have hB' : compHasBdry K' X₀_ref C_r := hCr_bdry.mp hB
        rw [@if_pos _ (Classical.propDecidable _) hB', @if_pos _ (Classical.propDecidable _) hB]
        exact congrArg Int.toNat (congrArg Neg.neg hchi_eq)
      · have hB' : ¬ compHasBdry K' X₀_ref C_r := fun h => hB (hCr_bdry.mpr h)
        rw [@if_neg _ (Classical.propDecidable _) hB', @if_neg _ (Classical.propDecidable _) hB]
        exact congrArg Int.toNat (congrArg (fun z : ℤ => 1 - z) hchi_eq)
    exact ⟨hCr_mem_prime, hDisj_Cr, fun f' hf' hne' => (hTrap_prime f' hf' hne').2,
      hWt_prime_ref.trans hWt_ref_old⟩

  
  refine ⟨C_star_ref, bystanders, ?_⟩
  dsimp only
  refine ⟨hCs_props.1, rfl, hCs_props.2.1, hCs_props.2.2.1, hCs_props.2.2.2.1,
    hCs_props.2.2.2.2.1, hCs_props.2.2.2.2.2, ?_, ?_, ?_⟩
  
  · intro C_r hCr_bys
    rcases Finset.mem_erase.mp hCr_bys with ⟨hCr_ne, hCr_mem⟩
    rcases hPsi_surj C_r hCr_mem with ⟨C, hC_mem, rfl⟩
    have hC_ne : C ≠ C_star₁ := fun h => hCr_ne (h ▸ rfl)
    rcases hBysFull C hC_mem hC_ne with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  
  · intro v' hv'_sdiff
    rcases Finset.mem_sdiff.mp hv'_sdiff with ⟨hv'_X0', hv'_not_bys⟩
    have hv'_cases : (w_ref v' ∈ S_all ∧ w_ref v' ∉ A_open) ∨
        w_ref v' ∈ E_box₁ '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 ∧
          (q 2 = -(3 / 4 : ℝ) ∨ q 2 = (3 / 4 : ℝ))} := by
      simpa [X₀', cut2adX0Prime, w_ref, S_all, A_open] using hv'_X0'
    rcases hv'_cases with ⟨hw_Sall, _⟩ | ⟨q, ⟨hq_cube, hq_max, hq_z⟩, hEq⟩
    · left
      have hv'_ref : v' ∈ X₀_ref := by
        simp only [X₀_ref, cut2adX0Ref, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hw_Sall
      let C_r := fc1CompVerts K' X₀_ref v'
      rcases hComp_ref.1 v' hv'_ref with ⟨hv'_Cr, hCr_mem⟩
      by_cases hCr_eq : C_r = C_star_ref
      · exact hCr_eq ▸ hv'_Cr
      · exfalso
        apply hv'_not_bys
        exact Finset.mem_biUnion.mpr ⟨C_r, Finset.mem_erase.mpr ⟨hCr_eq, hCr_mem⟩, hv'_Cr⟩
    · right
      rcases hq_z with hzn | hzp
      · exact Or.inl ⟨q, ⟨hq_cube, hq_max, hzn⟩, hEq⟩
      · exact Or.inr ⟨q, ⟨hq_cube, hq_max, hzp⟩, hEq⟩
  
  · symm
    refine Finset.sum_nbij Ψ ?_ ?_ ?_ ?_
    · intro C hC_er
      rcases Finset.mem_erase.mp hC_er with ⟨hC_ne, hC_mem⟩
      refine Finset.mem_erase.mpr ⟨?_, (hPsiProps C hC_mem).1⟩
      intro heq
      exact hC_ne (hPsi_inj C hC_mem C_star₁ hCs₁_mem heq)
    · intro C₁ hC₁_er C₂ hC₂_er heq
      exact hPsi_inj C₁ (Finset.mem_erase.mp hC₁_er).2 C₂ (Finset.mem_erase.mp hC₂_er).2 heq
    · intro C_r hCr_er
      rcases Finset.mem_erase.mp hCr_er with ⟨hCr_ne, hCr_mem⟩
      rcases hPsi_surj C_r hCr_mem with ⟨C, hC_mem, hPsi_eq⟩
      have hC_ne : C ≠ C_star₁ := fun h => hCr_ne (hPsi_eq.symm.trans (h ▸ rfl))
      exact ⟨C, Finset.mem_erase.mpr ⟨hC_ne, hC_mem⟩, hPsi_eq⟩
    · intro C hC_er
      rcases Finset.mem_erase.mp hC_er with ⟨hC_ne, hC_mem⟩
      exact (hBysFull C hC_mem hC_ne).2.2.2.symm

