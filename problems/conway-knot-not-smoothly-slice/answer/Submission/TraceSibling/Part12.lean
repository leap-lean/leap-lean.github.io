import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part10
import Submission.TraceSibling.Part11

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_disk_collar_mvt_alignment : ∀ (U_DB Ω_DB : Set (ℝ × ℝ)) (γ_bdry : ℝ × ℝ → ℝ × ℝ)
      (F_disk : ℝ × ℝ → ℝ × ℝ) (K_in : Set (ℝ × ℝ)),
      IsOpen U_DB →
      Ω_DB ⊆ U_DB →
      ContDiff ℝ (⊤ : ℕ∞) γ_bdry →
      (∀ θ t, γ_bdry (θ + 2 * Real.pi, t) = γ_bdry (θ, t)) →
      Set.InjOn γ_bdry (Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8))) →
      (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
        γ_bdry (θ, t) ∈ U_DB ∧
        0 < det2Linear (fderiv ℝ γ_bdry (θ, t)) ∧
        (0 ≤ t ↔ γ_bdry (θ, t) ∈ Ω_DB) ∧
        (t = 0 ↔ γ_bdry (θ, t) ∈ frontier Ω_DB)) →
      IsGlobalPosDiffeo2 F_disk →
      F_disk '' rbgClosedDisk2 (3 / 4) = Ω_DB →
      IsCompact K_in →
      K_in ⊆ interior Ω_DB →
      ∃ (r_col c₀ : ℝ) (F_al : ℝ × ℝ → ℝ × ℝ),
        r_col ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) ∧
        c₀ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) F_al (openDisk2 ((3 / 4 + 7 / 8) / 2)) ∧
        Set.InjOn F_al (openDisk2 ((3 / 4 + 7 / 8) / 2)) ∧
        (∀ z ∈ openDisk2 ((3 / 4 + 7 / 8) / 2),
          0 < det2Linear (fderiv ℝ F_al z) ∧ F_al z ∈ U_DB) ∧
        F_al '' rbgClosedDisk2 (3 / 4) = Ω_DB ∧
        (∀ p ∈ K_in, ∃ z ∈ openDisk2 r_col, F_al z = p) ∧
        (∀ r ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2), ∀ θ : ℝ,
          F_al (r * Real.cos θ, r * Real.sin θ) = γ_bdry (θ, c₀ * (3 / 4 - r))) :=
by
  
  have det2Linear_comp :
      ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        det2Linear (L₂.comp L₁) = det2Linear L₂ * det2Linear L₁ := by
    intro L₁ L₂
    have hdecomp : ∀ p : ℝ × ℝ, p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      intro p; ext <;> simp
    have h10 : L₂ (L₁ (1, 0)) = (L₁ (1, 0)).1 • L₂ (1, 0) + (L₁ (1, 0)).2 • L₂ (0, 1) := by
      conv_lhs => rw [hdecomp (L₁ (1, 0))]; rw [map_add, map_smul, map_smul]
    have h01 : L₂ (L₁ (0, 1)) = (L₁ (0, 1)).1 • L₂ (1, 0) + (L₁ (0, 1)).2 • L₂ (0, 1) := by
      conv_lhs => rw [hdecomp (L₁ (0, 1))]; rw [map_add, map_smul, map_smul]
    simp only [det2Linear, ContinuousLinearMap.comp_apply, h10, h01,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have isGlobalPosDiffeo2_comp :
      ∀ {F G : ℝ × ℝ → ℝ × ℝ},
        IsGlobalPosDiffeo2 F → IsGlobalPosDiffeo2 G → IsGlobalPosDiffeo2 (G ∘ F) := by
    rintro F G ⟨hF_sm, hF_bij, hF_det⟩ ⟨hG_sm, hG_bij, hG_det⟩
    refine ⟨hG_sm.comp hF_sm, hG_bij.comp hF_bij, fun z => ?_⟩
    have hdF : DifferentiableAt ℝ F z := hF_sm.contDiffAt.differentiableAt (by simp)
    have hdG : DifferentiableAt ℝ G (F z) := hG_sm.contDiffAt.differentiableAt (by simp)
    rw [fderiv_comp z hdG hdF, det2Linear_comp]
    exact mul_pos (hG_det (F z)) (hF_det z)

  have hCle : ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), 0 < det2Linear L →
      ∃ L_eq : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (L_eq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
    intro L hd
    let d := det2Linear L
    have hne : d ≠ 0 := ne_of_gt hd
    let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
    let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
    let L_inv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (((L (0, 1)).2 / d) • fstL - ((L (0, 1)).1 / d) • sndL).prod
      ((-(L (1, 0)).2 / d) • fstL + ((L (1, 0)).1 / d) • sndL)
    have hL_exp : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]
    have hLI : Function.LeftInverse L_inv L := by
      intro v; rw [hL_exp v]
      ext <;> {
        simp only [L_inv, fstL, sndL, ContinuousLinearMap.prod_apply,
          add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd',
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hne]
        dsimp only [d, det2Linear]; ring
      }
    have hRI : Function.RightInverse L_inv L := by
      intro w; rw [hL_exp (L_inv w)]
      ext <;> {
        simp only [L_inv, fstL, sndL, ContinuousLinearMap.prod_apply,
          add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd',
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hne]
        dsimp only [d, det2Linear]; ring
      }
    exact ⟨ContinuousLinearEquiv.equivOfInverse L L_inv hLI hRI, rfl⟩

  have polar_circle_eq :
      ∀ (z : ℝ × ℝ) (R : ℝ), 0 < R → z.1 ^ 2 + z.2 ^ 2 = R ^ 2 →
        z = (R * Real.cos (polarAngle z), R * Real.sin (polarAngle z)) := by
    intro z R hR hz
    have hR_ne : R ≠ 0 := ne_of_gt hR
    unfold polarAngle
    split_ifs with hx hy hx_neg
    · have hx_ne : z.1 ≠ 0 := ne_of_gt hx
      have hsq : 1 + (z.2 / z.1) ^ 2 = (R / z.1) ^ 2 := by field_simp [hx_ne]; linarith
      have hsqrt : Real.sqrt (1 + (z.2 / z.1) ^ 2) = R / z.1 := by
        rw [hsq, Real.sqrt_sq (le_of_lt (div_pos hR hx))]
      rw [Real.cos_arctan, Real.sin_arctan, hsqrt]
      ext <;> field_simp [hx_ne, hR_ne]
    · have hy_ne : z.2 ≠ 0 := ne_of_gt hy
      have hsq : 1 + (z.1 / z.2) ^ 2 = (R / z.2) ^ 2 := by field_simp [hy_ne]; linarith
      have hsqrt : Real.sqrt (1 + (z.1 / z.2) ^ 2) = R / z.2 := by
        rw [hsq, Real.sqrt_sq (le_of_lt (div_pos hR hy))]
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
        Real.cos_arctan, Real.sin_arctan, hsqrt]
      ext <;> field_simp [hy_ne, hR_ne]
    · have hx_ne : z.1 ≠ 0 := ne_of_lt hx_neg
      have hsq : 1 + (z.2 / z.1) ^ 2 = (R / (-z.1)) ^ 2 := by field_simp [hx_ne]; linarith
      have hsqrt : Real.sqrt (1 + (z.2 / z.1) ^ 2) = -R / z.1 := by
        rw [hsq, Real.sqrt_sq (le_of_lt (div_pos hR (neg_pos.mpr hx_neg)))]; ring
      rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
        Real.cos_arctan, Real.sin_arctan, hsqrt]
      ext <;> { field_simp [hx_ne, hR_ne]; ring }
    · have hz1 : z.1 = 0 := by linarith
      have hz2 : z.2 = -R := by nlinarith
      ext <;> simp [hz1, hz2]

  have polarAngle_local_chart :
      ∀ z₀ : ℝ × ℝ, z₀ ≠ (0, 0) →
        ∃ θ_loc : ℝ × ℝ → ℝ,
          ContDiffAt ℝ (⊤ : ℕ∞) θ_loc z₀ ∧
          ∀ᶠ z in nhds z₀,
            polarAngle z = θ_loc z ∨ polarAngle z = θ_loc z + 2 * Real.pi := by
    intro z₀ hz₀
    by_cases hz1_pos : 0 < z₀.1
    · refine ⟨fun z => Real.arctan (z.2 / z.1),
        Real.contDiff_arctan.contDiffAt.comp z₀ (contDiffAt_snd.div contDiffAt_fst (ne_of_gt hz1_pos)), ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz1_pos] with z hz
      left; unfold polarAngle; rw [ite_eq_left_iff.mpr (fun h => False.elim (h hz))]
    · by_cases hz2_pos : 0 < z₀.2
      · refine ⟨fun z => Real.pi / 2 - Real.arctan (z.1 / z.2),
          contDiffAt_const.sub
            (Real.contDiff_arctan.contDiffAt.comp z₀ (contDiffAt_fst.div contDiffAt_snd (ne_of_gt hz2_pos))), ?_⟩
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz2_pos] with z hz
        left; unfold polarAngle
        split_ifs with h1
        · have hdiv : 0 < z.1 / z.2 := div_pos h1 hz
          have hinv := Real.arctan_inv_of_pos hdiv
          rw [inv_div] at hinv; exact hinv
        · rfl
      · by_cases hz1_neg : z₀.1 < 0
        · refine ⟨fun z => Real.pi + Real.arctan (z.2 / z.1),
            contDiffAt_const.add
              (Real.contDiff_arctan.contDiffAt.comp z₀ (contDiffAt_snd.div contDiffAt_fst (ne_of_lt hz1_neg))), ?_⟩
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz1_neg] with z hz
          left; unfold polarAngle
          have hn1 : ¬ (0 < z.1) := not_lt.mpr (le_of_lt hz)
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hn1 h))]
          split_ifs with h2
          · have hdiv : z.2 / z.1 < 0 := div_neg_of_pos_of_neg h2 hz
            have hinv := Real.arctan_inv_of_neg hdiv
            rw [inv_div] at hinv; linarith
          · rfl
        · have hz2_neg : z₀.2 < 0 := by
            by_contra hn2; apply hz₀; ext <;> linarith
          refine ⟨fun z => -(Real.pi / 2) - Real.arctan (z.1 / z.2),
            contDiffAt_const.sub
              (Real.contDiff_arctan.contDiffAt.comp z₀ (contDiffAt_fst.div contDiffAt_snd (ne_of_lt hz2_neg))), ?_⟩
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz2_neg] with z hz
          unfold polarAngle
          split_ifs with h1 h2 h3
          · left
            have hdiv : z.1 / z.2 < 0 := div_neg_of_pos_of_neg h1 hz
            have hinv := Real.arctan_inv_of_neg hdiv
            rw [inv_div] at hinv; exact hinv
          · exact False.elim (not_lt.mpr (le_of_lt hz) h2)
          · right
            have hdiv : 0 < z.1 / z.2 := div_pos_of_neg_of_neg h3 hz
            have hinv := Real.arctan_inv_of_pos hdiv
            rw [inv_div] at hinv; linarith
          · left; rfl

  have polar_jacobian_pos :
      ∀ (Ψ G : ℝ × ℝ → ℝ × ℝ) (U_rt : Set (ℝ × ℝ)) (r θ : ℝ) (z₀ : ℝ × ℝ),
        IsOpen U_rt → (r, θ) ∈ U_rt →
        (r * Real.cos θ, r * Real.sin θ) = z₀ →
        0 < r → 0 < (G (r, θ)).1 →
        DifferentiableAt ℝ Ψ z₀ →
        DifferentiableAt ℝ G (r, θ) →
        0 < det2Linear (fderiv ℝ G (r, θ)) →
        (∀ q ∈ U_rt, Ψ (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
          ((G q).1 * Real.cos (G q).2, (G q).1 * Real.sin (G q).2)) →
        0 < det2Linear (fderiv ℝ Ψ z₀) := by
    let P_pol : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    have hP_sm : ContDiff ℝ (⊤ : ℕ∞) P_pol :=
      (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
        (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
    have hP_det : ∀ q : ℝ × ℝ, det2Linear (fderiv ℝ P_pol q) = q.1 := by
      intro q
      have hd1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.cos p.2)
          ((Real.cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (q.1 * (-Real.sin q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hc : HasFDerivAt (fun p : ℝ × ℝ => Real.cos p.2)
            ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
          (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
        convert hasFDerivAt_fst.mul hc using 1
        ext <;> simp
      have hd2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.sin p.2)
          ((Real.sin q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hs : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.2)
            ((Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
          (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
        convert hasFDerivAt_fst.mul hs using 1
        ext <;> simp
      have hdP : HasFDerivAt P_pol _ q := hd1.prodMk hd2
      rw [hdP.fderiv]
      simp [det2Linear]
      linear_combination q.1 * Real.cos_sq_add_sin_sq q.2
    intro Ψ G U_rt r θ z₀ hU_open hq_mem hPz hr_pos hG1_pos hdΨ hdG hdetG hEq
    have hev : (Ψ ∘ P_pol) =ᶠ[nhds (r, θ)] (P_pol ∘ G) :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hq_mem) hEq
    have hfderiv_eq : fderiv ℝ (Ψ ∘ P_pol) (r, θ) = fderiv ℝ (P_pol ∘ G) (r, θ) :=
      hev.fderiv_eq
    have hdP1 : DifferentiableAt ℝ P_pol (r, θ) := hP_sm.contDiffAt.differentiableAt (by simp)
    have hdP2 : DifferentiableAt ℝ P_pol (G (r, θ)) := hP_sm.contDiffAt.differentiableAt (by simp)
    have hPz' : P_pol (r, θ) = z₀ := hPz
    have hdΨ' : DifferentiableAt ℝ Ψ (P_pol (r, θ)) := by rwa [hPz']
    rw [fderiv_comp (r, θ) hdΨ' hdP1, fderiv_comp (r, θ) hdP2 hdG] at hfderiv_eq
    have hdet_eq := congrArg det2Linear hfderiv_eq
    rw [det2Linear_comp, det2Linear_comp, hPz', hP_det (r, θ), hP_det (G (r, θ))] at hdet_eq
    change det2Linear (fderiv ℝ Ψ z₀) * r = (G (r, θ)).1 * det2Linear (fderiv ℝ G (r, θ)) at hdet_eq
    have hprod_pos : 0 < (G (r, θ)).1 * det2Linear (fderiv ℝ G (r, θ)) := mul_pos hG1_pos hdetG
    nlinarith

  
  have global_inv :
      ∀ F : ℝ × ℝ → ℝ × ℝ, IsGlobalPosDiffeo2 F →
        ∃ F_inv : ℝ × ℝ → ℝ × ℝ,
          IsGlobalPosDiffeo2 F_inv ∧
          (∀ z : ℝ × ℝ, F_inv (F z) = z) ∧
          (∀ p : ℝ × ℝ, F (F_inv p) = p) := by
    rintro F ⟨hF_sm, hF_bij, hF_det⟩
    let e := Equiv.ofBijective F hF_bij
    let F_inv : ℝ × ℝ → ℝ × ℝ := e.symm
    have hLeft : ∀ z : ℝ × ℝ, F_inv (F z) = z := e.left_inv
    have hRight : ∀ p : ℝ × ℝ, F (F_inv p) = p := e.right_inv
    have hFinv_sm : ContDiff ℝ (⊤ : ℕ∞) F_inv := by
      rw [contDiff_iff_contDiffAt]
      intro p
      let z := F_inv p
      have hz_eq : F z = p := hRight p
      obtain ⟨L_eq, hL_eq⟩ := hCle (fderiv ℝ F z) (hF_det z)
      have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) F z := hF_sm.contDiffAt
      have hf' : HasFDerivAt F (L_eq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := by
        rw [hL_eq]; exact (hf_cd.differentiableAt (by simp)).hasFDerivAt
      have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
      let φ := ContDiffAt.toOpenPartialHomeomorph F hf_cd hf' hn
      have hz_src : z ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hf_cd hf' hn
      have hφ_coe : (φ : ℝ × ℝ → ℝ × ℝ) = F := ContDiffAt.toOpenPartialHomeomorph_coe hf_cd hf' hn
      have hφz : φ z = p := by rw [hφ_coe]; exact hz_eq
      have hp_tgt : p ∈ φ.target := hφz ▸ φ.map_source hz_src
      have hsymm_p : φ.symm p = z := by rw [← hφz]; exact φ.left_inv hz_src
      have hsymm_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm p := by
        refine φ.contDiffAt_symm (f₀' := L_eq) hp_tgt ?_ ?_
        · rw [hφ_coe, hsymm_p]; exact hf'
        · rw [hφ_coe, hsymm_p]; exact hf_cd
      have hev : F_inv =ᶠ[nhds p] φ.symm := by
        filter_upwards [φ.open_target.mem_nhds hp_tgt] with q hq
        apply hF_bij.1
        rw [hRight q, ← hφ_coe, φ.right_inv hq]
      exact hsymm_cd.congr_of_eventuallyEq hev
    have hFinv_det : ∀ p : ℝ × ℝ, 0 < det2Linear (fderiv ℝ F_inv p) := by
      intro p
      have hd_inv : DifferentiableAt ℝ F_inv p := hFinv_sm.contDiffAt.differentiableAt (by simp)
      have hd_F : DifferentiableAt ℝ F (F_inv p) := hF_sm.contDiffAt.differentiableAt (by simp)
      have hcomp_id : F ∘ F_inv = id := funext hRight
      have hdet1 : det2Linear (fderiv ℝ (F ∘ F_inv) p) = 1 := by
        rw [hcomp_id, fderiv_id]; simp [det2Linear]
      rw [fderiv_comp p hd_F hd_inv, det2Linear_comp] at hdet1
      have hposF : 0 < det2Linear (fderiv ℝ F (F_inv p)) := hF_det (F_inv p)
      nlinarith
    exact ⟨F_inv, ⟨hFinv_sm, e.symm.bijective, hFinv_det⟩, hLeft, hRight⟩

  
  have h_s3 :
      ∀ (Ω_DB : Set (ℝ × ℝ)) (γ_bdry F_disk : ℝ × ℝ → ℝ × ℝ) (K_in : Set (ℝ × ℝ)),
        ContDiff ℝ (⊤ : ℕ∞) γ_bdry →
        (∀ θ t, γ_bdry (θ + 2 * Real.pi, t) = γ_bdry (θ, t)) →
        Set.InjOn γ_bdry (Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8))) →
        (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
          0 < det2Linear (fderiv ℝ γ_bdry (θ, t)) ∧ (0 ≤ t ↔ γ_bdry (θ, t) ∈ Ω_DB)) →
        IsGlobalPosDiffeo2 F_disk →
        F_disk '' rbgClosedDisk2 (3 / 4) = Ω_DB →
        IsCompact K_in →
        K_in ⊆ interior Ω_DB →
        ∃ (r₀ : ℝ) (F_inv : ℝ × ℝ → ℝ × ℝ) (α : ℝ → ℝ),
          r₀ ∈ Set.Ico (5 / 8 : ℝ) (3 / 4) ∧
          IsGlobalPosDiffeo2 F_inv ∧
          (∀ z : ℝ × ℝ, F_inv (F_disk z) = z) ∧
          (∀ p : ℝ × ℝ, F_disk (F_inv p) = p) ∧
          (∀ p ∈ K_in, F_inv p ∈ openDisk2 r₀) ∧
          ContDiff ℝ (⊤ : ℕ∞) α ∧
          (∀ θ : ℝ, 0 < deriv α θ) ∧
          (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + 2 * Real.pi) ∧
          (∀ θ : ℝ, F_inv (γ_bdry (θ, 0)) = ((3 / 4) * Real.cos (α θ), (3 / 4) * Real.sin (α θ))) := by
    intro Ω_DB γ_bdry F_disk K_in hγ_sm hγ_per hγ_inj hγ_col hF_disk hF_img hK_comp hK_int
    obtain ⟨F_inv, hF_inv, hLeft, hRight⟩ := global_inv F_disk hF_disk
    have hInt_open : ∀ p ∈ interior Ω_DB, F_inv p ∈ openDisk2 (3 / 4) := by
      intro p hp
      have hp_Ω : p ∈ Ω_DB := interior_subset hp
      rw [← hF_img] at hp_Ω
      rcases hp_Ω with ⟨z₀, hz₀_cl, hz₀_eq⟩
      have hz_eq : F_inv p = z₀ := by rw [← hz₀_eq, hLeft]
      let z := F_inv p
      have hz_le : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        change (F_inv p).1 ^ 2 + (F_inv p).2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2
        rw [hz_eq]; exact hz₀_cl
      show z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2
      by_contra h_not_lt
      have hz_norm : z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 := by linarith
      let σ : ℝ → ℝ × ℝ := fun s => F_disk ((1 + s) * z.1, (1 + s) * z.2)
      have hσ_cont : Continuous σ :=
        hF_disk.1.continuous.comp
          (((continuous_const.add continuous_id).mul continuous_const).prodMk
            ((continuous_const.add continuous_id).mul continuous_const))
      have hσ0 : σ 0 ∈ interior Ω_DB := by
        change F_disk ((1 + 0) * z.1, (1 + 0) * z.2) ∈ interior Ω_DB
        simp only [add_zero, one_mul, z, hRight p]
        exact hp
      have hOpen_pre : IsOpen (σ ⁻¹' interior Ω_DB) := isOpen_interior.preimage hσ_cont
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hOpen_pre 0 hσ0
      have hmem_half : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hσ_in_Ω : σ (δ / 2) ∈ Ω_DB := interior_subset (hδ_ball hmem_half)
      rw [← hF_img] at hσ_in_Ω
      rcases hσ_in_Ω with ⟨w, hw_cl, hw_eq⟩
      have hw_val : w = ((1 + δ / 2) * z.1, (1 + δ / 2) * z.2) := by
        have := congrArg F_inv hw_eq
        rwa [hLeft, hLeft] at this
      have hw_cl' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw_cl
      have hw_sq : ((1 + δ / 2) * z.1) ^ 2 + ((1 + δ / 2) * z.2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rwa [hw_val] at hw_cl'
      have hexp : ((1 + δ / 2) * z.1) ^ 2 + ((1 + δ / 2) * z.2) ^ 2 =
          (1 + δ / 2) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
      rw [hexp, hz_norm] at hw_sq
      nlinarith [sq_nonneg (δ / 2)]
    have hr₀_ex : ∃ r₀ : ℝ, r₀ ∈ Set.Ico (5 / 8 : ℝ) (3 / 4) ∧ ∀ p ∈ K_in, F_inv p ∈ openDisk2 r₀ := by
      by_cases hKne : K_in.Nonempty
      · let q : ℝ × ℝ → ℝ := fun p => (F_inv p).1 ^ 2 + (F_inv p).2 ^ 2
        have hq_cont : Continuous q :=
          ((continuous_fst.comp hF_inv.1.continuous).pow 2).add
            ((continuous_snd.comp hF_inv.1.continuous).pow 2)
        obtain ⟨p_max, hp_max_in, hp_max⟩ := hK_comp.exists_isMaxOn hKne hq_cont.continuousOn
        have hq_nonneg : 0 ≤ q p_max := by positivity
        have hq_lt : q p_max < (3 / 4 : ℝ) ^ 2 := hInt_open p_max (hK_int hp_max_in)
        have hsqrt_lt : Real.sqrt (q p_max) < 3 / 4 := by
          have h1 := Real.sqrt_lt_sqrt hq_nonneg hq_lt
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)] at h1
        let r₀ := max (5 / 8 : ℝ) ((Real.sqrt (q p_max) + 3 / 4) / 2)
        refine ⟨r₀, ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩, fun p hp => ?_⟩
        have hp_le : q p ≤ q p_max := hp_max hp
        have hrmax_lt : Real.sqrt (q p_max) < r₀ := by
          have : (Real.sqrt (q p_max) + 3 / 4) / 2 ≤ r₀ := le_max_right _ _
          linarith
        have hsq_lt : q p_max < r₀ ^ 2 := by
          have hsqrt_nonneg : 0 ≤ Real.sqrt (q p_max) := Real.sqrt_nonneg _
          rw [← Real.sq_sqrt hq_nonneg]
          nlinarith
        show q p < r₀ ^ 2
        linarith
      · refine ⟨5 / 8, ⟨by norm_num, by norm_num⟩, fun p hp => False.elim (hKne ⟨p, hp⟩)⟩
    obtain ⟨r₀, hr₀_mem, hr₀_K⟩ := hr₀_ex
    let γ_tilde : ℝ × ℝ → ℝ × ℝ := F_inv ∘ γ_bdry
    have hγt_sm : ContDiff ℝ (⊤ : ℕ∞) γ_tilde := hF_inv.1.comp hγ_sm
    let g : ℝ → ℝ × ℝ := fun θ => γ_tilde (θ, 0)
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := hγt_sm.comp (contDiff_id.prodMk contDiff_const)
    have hg_per : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := fun θ => congrArg F_inv (hγ_per θ 0)
    let g₁ : ℝ → ℝ := fun θ => (g θ).1
    let g₂ : ℝ → ℝ := fun θ => (g θ).2
    have hg₁_sm : ContDiff ℝ (⊤ : ℕ∞) g₁ := contDiff_fst.comp hg_sm
    have hg₂_sm : ContDiff ℝ (⊤ : ℕ∞) g₂ := contDiff_snd.comp hg_sm
    have hg_norm : ∀ θ : ℝ, g₁ θ ^ 2 + g₂ θ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      intro θ
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := by constructor <;> norm_num
      have h_in_Ω : γ_bdry (θ, 0) ∈ Ω_DB := (hγ_col θ 0 h0_mem).2.mp (le_refl 0)
      rw [← hF_img] at h_in_Ω
      rcases h_in_Ω with ⟨w, hw_cl, hw_eq⟩
      have hgw : g θ = w := by change F_inv (γ_bdry (θ, 0)) = w; rw [← hw_eq, hLeft]
      have h_le : g₁ θ ^ 2 + g₂ θ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        change (g θ).1 ^ 2 + (g θ).2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2
        rw [hgw]; exact hw_cl
      let t_seq : ℕ → ℝ := fun n => -1 / (128 * ((n : ℝ) + 1))
      have ht_tendsto : Filter.Tendsto t_seq Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 128 * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num)
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds (x := (-1 : ℝ)).div_atTop h1
      let q_t : ℝ → ℝ := fun t => (γ_tilde (θ, t)).1 ^ 2 + (γ_tilde (θ, t)).2 ^ 2
      have hqt_cont : Continuous q_t :=
        ((continuous_fst.comp (hγt_sm.continuous.comp (continuous_const.prodMk continuous_id))).pow 2).add
          ((continuous_snd.comp (hγt_sm.continuous.comp (continuous_const.prodMk continuous_id))).pow 2)
      have hqt_tend : Filter.Tendsto (q_t ∘ t_seq) Filter.atTop (nhds (q_t 0)) :=
        (hqt_cont.tendsto 0).comp ht_tendsto
      have hqt_gt : ∀ n : ℕ, (3 / 4 : ℝ) ^ 2 ≤ (q_t ∘ t_seq) n := by
        intro n
        have hn_pos : (0 : ℝ) < 128 * ((n : ℝ) + 1) := by positivity
        have hn_ge : (128 : ℝ) ≤ 128 * ((n : ℝ) + 1) := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have htn_neg : t_seq n < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
        have htn_gt : -1 / 64 < t_seq n := by
          change -1 / 64 < -1 / (128 * ((n : ℝ) + 1))
          rw [div_lt_div_iff₀ (by norm_num) hn_pos]; linarith
        have htn_mem : t_seq n ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := ⟨htn_gt, by linarith⟩
        have hnot_Ω : γ_bdry (θ, t_seq n) ∉ Ω_DB := by
          intro h_in
          have := (hγ_col θ (t_seq n) htn_mem).2.mpr h_in
          linarith
        by_contra h_lt
        have h_lt' : (q_t ∘ t_seq) n < (3 / 4 : ℝ) ^ 2 := not_le.mp h_lt
        have h_cl : γ_tilde (θ, t_seq n) ∈ rbgClosedDisk2 (3 / 4) := le_of_lt h_lt'
        have h_img : F_disk (γ_tilde (θ, t_seq n)) ∈ Ω_DB := by
          rw [← hF_img]; exact ⟨_, h_cl, rfl⟩
        change F_disk (F_inv (γ_bdry (θ, t_seq n))) ∈ Ω_DB at h_img
        rw [hRight] at h_img
        exact hnot_Ω h_img
      have h_ge : (3 / 4 : ℝ) ^ 2 ≤ q_t 0 :=
        ge_of_tendsto hqt_tend (Filter.Eventually.of_forall hqt_gt)
      change (3 / 4 : ℝ) ^ 2 ≤ g₁ θ ^ 2 + g₂ θ ^ 2 at h_ge
      linarith
    have hg₁_diff : ∀ θ : ℝ, HasDerivAt g₁ (deriv g₁ θ) θ :=
      fun θ => (hg₁_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hg₂_diff : ∀ θ : ℝ, HasDerivAt g₂ (deriv g₂ θ) θ :=
      fun θ => (hg₂_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hg_orth : ∀ θ : ℝ, g₁ θ * deriv g₁ θ + g₂ θ * deriv g₂ θ = 0 := by
      intro θ
      have hd1 : HasDerivAt (fun s => g₁ s ^ 2 + g₂ s ^ 2)
          (2 * g₁ θ * deriv g₁ θ + 2 * g₂ θ * deriv g₂ θ) θ := by
        have h1 := (hg₁_diff θ).pow 2
        have h2 := (hg₂_diff θ).pow 2
        convert h1.add h2 using 1; ring
      have hd2 : HasDerivAt (fun s => g₁ s ^ 2 + g₂ s ^ 2) 0 θ := by
        have hconst : (fun s => g₁ s ^ 2 + g₂ s ^ 2) = fun _ => (3 / 4 : ℝ) ^ 2 := funext hg_norm
        rw [hconst]; exact hasDerivAt_const θ _
      have heq := hd1.unique hd2
      linarith
    let α₀ : ℝ := polarAngle (g 0)
    have hg0 : g 0 = ((3 / 4) * Real.cos α₀, (3 / 4) * Real.sin α₀) :=
      polar_circle_eq (g 0) (3 / 4) (by norm_num) (hg_norm 0)
    let ω : ℝ → ℝ := fun s => (16 / 9 : ℝ) * (g₁ s * deriv g₂ s - g₂ s * deriv g₁ s)
    have hdg₁_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv g₁) := hg₁_sm.deriv'
    have hdg₂_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv g₂) := hg₂_sm.deriv'
    have hω_sm : ContDiff ℝ (⊤ : ℕ∞) ω :=
      contDiff_const.mul ((hg₁_sm.mul hdg₂_sm).sub (hg₂_sm.mul hdg₁_sm))
    have hdg₁_per : ∀ s : ℝ, deriv g₁ (s + 2 * Real.pi) = deriv g₁ s := by
      intro s
      have hcomp : g₁ ∘ (fun u => u + 2 * Real.pi) = g₁ := funext fun u => congrArg Prod.fst (hg_per u)
      have hd : HasDerivAt (g₁ ∘ (fun u => u + 2 * Real.pi)) (deriv g₁ (s + 2 * Real.pi) * 1) s :=
        (hg₁_diff (s + 2 * Real.pi)).comp s ((hasDerivAt_id s).add_const (2 * Real.pi))
      rw [mul_one, hcomp] at hd; exact hd.deriv.symm
    have hdg₂_per : ∀ s : ℝ, deriv g₂ (s + 2 * Real.pi) = deriv g₂ s := by
      intro s
      have hcomp : g₂ ∘ (fun u => u + 2 * Real.pi) = g₂ := funext fun u => congrArg Prod.snd (hg_per u)
      have hd : HasDerivAt (g₂ ∘ (fun u => u + 2 * Real.pi)) (deriv g₂ (s + 2 * Real.pi) * 1) s :=
        (hg₂_diff (s + 2 * Real.pi)).comp s ((hasDerivAt_id s).add_const (2 * Real.pi))
      rw [mul_one, hcomp] at hd; exact hd.deriv.symm
    have hω_per : ∀ s : ℝ, ω (s + 2 * Real.pi) = ω s := by
      intro s
      have h1 : g₁ (s + 2 * Real.pi) = g₁ s := congrArg Prod.fst (hg_per s)
      have h2 : g₂ (s + 2 * Real.pi) = g₂ s := congrArg Prod.snd (hg_per s)
      simp only [ω, h1, h2, hdg₁_per s, hdg₂_per s]
    let α : ℝ → ℝ := fun θ => α₀ + ∫ s in (0 : ℝ)..θ, ω s
    have hα_hasDeriv : ∀ θ : ℝ, HasDerivAt α (ω θ) θ := by
      intro θ
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hω_sm.continuous.intervalIntegrable 0 θ)
        (hω_sm.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
        hω_sm.continuous.continuousAt
      exact hint.const_add α₀
    have hα_diff : Differentiable ℝ α := fun θ => (hα_hasDeriv θ).differentiableAt
    have hα_deriv : deriv α = ω := funext fun θ => (hα_hasDeriv θ).deriv
    have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α := by
      rw [contDiff_infty]
      intro n
      induction n with
      | zero => exact contDiff_zero.mpr hα_diff.continuous
      | succ k _ =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hα_diff, ?_, ?_⟩
        · intro h; simp at h
        · rw [hα_deriv]; exact hω_sm.of_le (by simp)
    have hg₁_ode : ∀ θ : ℝ, deriv g₁ θ = -g₂ θ * ω θ := by
      intro θ
      have hn := hg_norm θ; have ho := hg_orth θ; dsimp only [ω]
      linear_combination -(16 / 9 : ℝ) * deriv g₁ θ * hn + (16 / 9 : ℝ) * g₁ θ * ho
    have hg₂_ode : ∀ θ : ℝ, deriv g₂ θ = g₁ θ * ω θ := by
      intro θ
      have hn := hg_norm θ; have ho := hg_orth θ; dsimp only [ω]
      linear_combination -(16 / 9 : ℝ) * deriv g₂ θ * hn + (16 / 9 : ℝ) * g₂ θ * ho
    have hg_lift : ∀ θ : ℝ, g θ = ((3 / 4) * Real.cos (α θ), (3 / 4) * Real.sin (α θ)) := by
      let c₁ : ℝ → ℝ := fun θ => g₁ θ * Real.cos (α θ) + g₂ θ * Real.sin (α θ)
      let c₂ : ℝ → ℝ := fun θ => -g₁ θ * Real.sin (α θ) + g₂ θ * Real.cos (α θ)
      have hc₁_hd : ∀ θ : ℝ, HasDerivAt c₁ 0 θ := by
        intro θ
        have hcos : HasDerivAt (fun s => Real.cos (α s)) (-Real.sin (α θ) * ω θ) θ :=
          (Real.hasDerivAt_cos (α θ)).comp θ (hα_hasDeriv θ)
        have hsin : HasDerivAt (fun s => Real.sin (α s)) (Real.cos (α θ) * ω θ) θ :=
          (Real.hasDerivAt_sin (α θ)).comp θ (hα_hasDeriv θ)
        convert ((hg₁_diff θ).mul hcos).add ((hg₂_diff θ).mul hsin) using 1
        rw [hg₁_ode θ, hg₂_ode θ]; ring
      have hc₂_hd : ∀ θ : ℝ, HasDerivAt c₂ 0 θ := by
        intro θ
        have hcos : HasDerivAt (fun s => Real.cos (α s)) (-Real.sin (α θ) * ω θ) θ :=
          (Real.hasDerivAt_cos (α θ)).comp θ (hα_hasDeriv θ)
        have hsin : HasDerivAt (fun s => Real.sin (α s)) (Real.cos (α θ) * ω θ) θ :=
          (Real.hasDerivAt_sin (α θ)).comp θ (hα_hasDeriv θ)
        convert (((hg₁_diff θ).mul hsin).neg).add ((hg₂_diff θ).mul hcos) using 1
        · ext s; dsimp only [c₂]; simp [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
        · rw [hg₁_ode θ, hg₂_ode θ]; ring
      have hα0 : α 0 = α₀ := by simp [α]
      have hc₁_0 : c₁ 0 = 3 / 4 := by
        have h1 : g₁ 0 = (3 / 4) * Real.cos α₀ := congrArg Prod.fst hg0
        have h2 : g₂ 0 = (3 / 4) * Real.sin α₀ := congrArg Prod.snd hg0
        dsimp only [c₁]; rw [h1, h2, hα0]
        linear_combination (3 / 4 : ℝ) * Real.cos_sq_add_sin_sq α₀
      have hc₂_0 : c₂ 0 = 0 := by
        have h1 : g₁ 0 = (3 / 4) * Real.cos α₀ := congrArg Prod.fst hg0
        have h2 : g₂ 0 = (3 / 4) * Real.sin α₀ := congrArg Prod.snd hg0
        dsimp only [c₂]; rw [h1, h2, hα0]; ring
      have hc₁_eq : ∀ θ : ℝ, c₁ θ = 3 / 4 := fun θ => by
        rw [is_const_of_deriv_eq_zero (fun s => (hc₁_hd s).differentiableAt)
          (fun s => (hc₁_hd s).deriv) θ 0, hc₁_0]
      have hc₂_eq : ∀ θ : ℝ, c₂ θ = 0 := fun θ => by
        rw [is_const_of_deriv_eq_zero (fun s => (hc₂_hd s).differentiableAt)
          (fun s => (hc₂_hd s).deriv) θ 0, hc₂_0]
      intro θ
      have e1 := hc₁_eq θ; have e2 := hc₂_eq θ; have cs := Real.cos_sq_add_sin_sq (α θ)
      dsimp only [c₁, c₂] at e1 e2
      ext
      · change g₁ θ = (3 / 4) * Real.cos (α θ)
        linear_combination Real.cos (α θ) * e1 - Real.sin (α θ) * e2 - g₁ θ * cs
      · change g₂ θ = (3 / 4) * Real.sin (α θ)
        linear_combination Real.sin (α θ) * e1 + Real.cos (α θ) * e2 - g₂ θ * cs
    have hα_pos : ∀ θ : ℝ, 0 < deriv α θ := by
      intro θ
      rw [hα_deriv]
      let L := fderiv ℝ γ_tilde (θ, 0)
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := by constructor <;> norm_num
      have hdet_pos : 0 < det2Linear L := by
        dsimp only [L, γ_tilde]
        have hd1 : DifferentiableAt ℝ γ_bdry (θ, 0) := hγ_sm.contDiffAt.differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ F_inv (γ_bdry (θ, 0)) := hF_inv.1.contDiffAt.differentiableAt (by simp)
        rw [fderiv_comp (θ, 0) hd2 hd1, det2Linear_comp]
        exact mul_pos (hF_inv.2.2 _) (hγ_col θ 0 h0_mem).1
      have hd_γt : HasFDerivAt γ_tilde L (θ, 0) :=
        (hγt_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hd_theta : HasDerivAt g (L (1, 0)) θ := by
        have h := hd_γt.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
        exact h
      have hL10_1 : (L (1, 0)).1 = deriv g₁ θ :=
        (HasFDerivAt.comp_hasDerivAt θ (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_theta).unique (hg₁_diff θ)
      have hL10_2 : (L (1, 0)).2 = deriv g₂ θ :=
        (HasFDerivAt.comp_hasDerivAt θ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_theta).unique (hg₂_diff θ)
      let v := L (0, 1)
      have hdet_eq : det2Linear L = -ω θ * (g₁ θ * v.1 + g₂ θ * v.2) := by
        simp only [det2Linear, v, hL10_1, hL10_2, hg₁_ode θ, hg₂_ode θ]; ring
      let h_t : ℝ → ℝ × ℝ := fun t => γ_tilde (θ, t)
      have hd_t : HasDerivAt h_t v 0 :=
        hd_γt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ)))
      let q_θ : ℝ → ℝ := fun t => (h_t t).1 ^ 2 + (h_t t).2 ^ 2
      have hq_hd : HasDerivAt q_θ (2 * (g₁ θ * v.1 + g₂ θ * v.2)) 0 := by
        have ht1 : HasDerivAt (fun t => (h_t t).1) v.1 0 :=
          HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_t
        have ht2 : HasDerivAt (fun t => (h_t t).2) v.2 0 :=
          HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_t
        convert (ht1.pow 2).add (ht2.pow 2) using 1
        change 2 * (g₁ θ * v.1 + g₂ θ * v.2) =
          2 * (g θ).1 ^ (2 - 1) * v.1 + 2 * (g θ).2 ^ (2 - 1) * v.2
        dsimp only [g₁, g₂]; ring
      have hslope_tend := hq_hd.tendsto_slope_zero_right
      have hslope_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          t⁻¹ • (q_θ (0 + t) - q_θ 0) ≤ 0 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [isOpen_lt continuous_id continuous_const |>.mem_nhds
          (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht_lt ht_pos
        have ht_pos' : 0 < t := Set.mem_Ioi.mp ht_pos
        have ht_mem : t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := ⟨by linarith, ht_lt⟩
        have h_in_Ω : γ_bdry (θ, t) ∈ Ω_DB := (hγ_col θ t ht_mem).2.mp (le_of_lt ht_pos')
        rw [← hF_img] at h_in_Ω
        rcases h_in_Ω with ⟨w, hw_cl, hw_eq⟩
        have hht_eq : h_t t = w := by change F_inv (γ_bdry (θ, t)) = w; rw [← hw_eq, hLeft]
        have hqt_le : q_θ (0 + t) ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [zero_add]; dsimp only [q_θ]; rw [hht_eq]; exact hw_cl
        have hq0_eq : q_θ 0 = (3 / 4 : ℝ) ^ 2 := hg_norm θ
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht_pos')) (by linarith)
      have hderiv_le : 2 * (g₁ θ * v.1 + g₂ θ * v.2) ≤ 0 := le_of_tendsto hslope_tend hslope_le
      rw [hdet_eq] at hdet_pos
      nlinarith
    have hα_per : ∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + 2 * Real.pi := by
      have hd_diff : ∀ s : ℝ, HasDerivAt (fun u => α (u + 2 * Real.pi) - α u) 0 s := by
        intro s
        have hsh : HasDerivAt (fun u : ℝ => u + 2 * Real.pi) 1 s :=
          (hasDerivAt_id' s).add_const (2 * Real.pi)
        have h1 : HasDerivAt (α ∘ fun u : ℝ => u + 2 * Real.pi) (ω (s + 2 * Real.pi) * 1) s :=
          HasDerivAt.comp s (h₂ := α) (h := fun u : ℝ => u + 2 * Real.pi)
            (hα_hasDeriv (s + 2 * Real.pi)) hsh
        rw [mul_one, hω_per s] at h1
        convert h1.sub (hα_hasDeriv s) using 1
        · ext u; rfl
        · ring
      have hconst_per : ∀ θ : ℝ, α (θ + 2 * Real.pi) - α θ = α (2 * Real.pi) - α 0 := by
        intro θ
        have h := is_const_of_deriv_eq_zero (fun s => (hd_diff s).differentiableAt)
          (fun s => (hd_diff s).deriv) θ 0
        simpa using h
      have hg_2pi : g (2 * Real.pi) = g 0 := by simpa using hg_per 0
      have hcos_eq : Real.cos (α (2 * Real.pi)) = Real.cos (α 0) := by
        have := congrArg Prod.fst ((hg_lift (2 * Real.pi)).symm.trans (hg_2pi.trans (hg_lift 0)))
        linarith
      have hsin_eq : Real.sin (α (2 * Real.pi)) = Real.sin (α 0) := by
        have := congrArg Prod.snd ((hg_lift (2 * Real.pi)).symm.trans (hg_2pi.trans (hg_lift 0)))
        linarith
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcos_eq hsin_eq)
      have hα_mono : StrictMono α := strictMono_of_deriv_pos hα_pos
      have h_gt0 : α 0 < α (2 * Real.pi) := hα_mono Real.two_pi_pos
      have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
      have hk_pos : 0 < (k : ℝ) := by nlinarith
      have hk_ge1 : 1 ≤ k := by
        have : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
        omega
      have hk_le1 : k ≤ 1 := by
        by_contra hk_gt1
        have hk_gt1' : 1 < k := not_le.mp hk_gt1
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt1'
        have h_target : α 0 + 2 * Real.pi ∈ Set.Icc (α 0) (α (2 * Real.pi)) :=
          ⟨by linarith, by nlinarith⟩
        obtain ⟨θ₁, _, hθ₁_eq⟩ :=
          intermediate_value_Icc (le_of_lt Real.two_pi_pos) hα_diff.continuous.continuousOn h_target
        have hθ₁_gt : 0 < θ₁ := by
          by_contra hle
          have h1 : α θ₁ ≤ α 0 := hα_mono.monotone (not_lt.mp hle)
          linarith
        have hθ₁_lt : θ₁ < 2 * Real.pi := by
          by_contra hge
          have h1 : α (2 * Real.pi) ≤ α θ₁ := hα_mono.monotone (not_lt.mp hge)
          nlinarith
        have hg_θ₁ : g θ₁ = g 0 := by
          rw [hg_lift θ₁, hg_lift 0, hθ₁_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
        have hγ_eq : γ_bdry (θ₁, 0) = γ_bdry (0, 0) := by
          have := congrArg F_disk hg_θ₁
          change F_disk (F_inv (γ_bdry (θ₁, 0))) = F_disk (F_inv (γ_bdry (0, 0))) at this
          rwa [hRight, hRight] at this
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := ⟨by norm_num, by norm_num⟩
        have hp1 : (θ₁, (0 : ℝ)) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8)) :=
          ⟨⟨le_of_lt hθ₁_gt, hθ₁_lt⟩, h0_mem⟩
        have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8)) :=
          ⟨⟨le_refl 0, Real.two_pi_pos⟩, h0_mem⟩
        have : θ₁ = 0 := congrArg Prod.fst (hγ_inj hp1 hp0 hγ_eq)
        linarith
      have hk1 : k = 1 := le_antisymm hk_le1 hk_ge1
      intro θ
      have hc := hconst_per θ
      rw [hk, hk1] at hc
      push_cast at hc
      linarith
    exact ⟨r₀, F_inv, α, hr₀_mem, hF_inv, hLeft, hRight, hr₀_K, hα_sm, hα_pos, hα_per, hg_lift⟩

  
  have h_s4 :
      ∀ (r₀ r₁ : ℝ) (α : ℝ → ℝ),
        0 < r₀ → r₀ < r₁ →
        ContDiff ℝ (⊤ : ℕ∞) α →
        (∀ θ : ℝ, 0 < deriv α θ) →
        (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + 2 * Real.pi) →
        ∃ Ψ_ang : ℝ × ℝ → ℝ × ℝ,
          IsGlobalPosDiffeo2 Ψ_ang ∧
          (∀ z : ℝ × ℝ, (Ψ_ang z).1 ^ 2 + (Ψ_ang z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2) ∧
          (∀ z ∈ rbgClosedDisk2 r₀, Ψ_ang z = z) ∧
          (∀ r : ℝ, r₁ ≤ r → ∀ θ : ℝ,
            Ψ_ang (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos (α θ), r * Real.sin (α θ))) := by
    intro r₀ r₁ α hr₀_pos hr₀₁ hα_sm hα_pos hα_per
    let φ_ang : ℝ → ℝ := fun θ => α θ - θ
    have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ_ang := hα_sm.sub contDiff_id
    have hφ_per : ∀ θ : ℝ, φ_ang (θ + 2 * Real.pi) = φ_ang θ := by
      intro θ; dsimp only [φ_ang]; rw [hα_per θ]; ring
    have hφ_per_int : ∀ (θ : ℝ) (k : ℤ), φ_ang (θ + 2 * Real.pi * (k : ℝ)) = φ_ang θ := by
      intro θ k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast at ih ⊢
        have hstep : θ + 2 * Real.pi * ((n : ℝ) + 1) = (θ + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi := by ring
        rw [hstep, hφ_per, ih]
      | pred n ih =>
        push_cast at ih ⊢
        have hstep : (θ + 2 * Real.pi * (-(n : ℝ) - 1)) + 2 * Real.pi = θ + 2 * Real.pi * (-(n : ℝ)) := by ring
        rw [← hφ_per (θ + 2 * Real.pi * (-(n : ℝ) - 1)), hstep, ih]
    have hdiff_sq : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
    let b_sq : ℝ → ℝ := fun s => Real.smoothTransition ((s - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2))
    have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b_sq :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hb_nonneg : ∀ s : ℝ, 0 ≤ b_sq s := fun s => Real.smoothTransition.nonneg _
    have hb_le_one : ∀ s : ℝ, b_sq s ≤ 1 := fun s => Real.smoothTransition.le_one _
    have hb_zero : ∀ s : ℝ, s ≤ r₀ ^ 2 → b_sq s = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdiff_sq))
    have hb_one : ∀ s : ℝ, r₁ ^ 2 ≤ s → b_sq s = 1 := by
      intro s hs; apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hdiff_sq]; linarith
    let δ_ang : ℝ × ℝ → ℝ := fun z => b_sq (z.1 ^ 2 + z.2 ^ 2) * φ_ang (polarAngle z)
    let Ψ_ang : ℝ × ℝ → ℝ × ℝ := fun z =>
      (z.1 * Real.cos (δ_ang z) - z.2 * Real.sin (δ_ang z),
       z.1 * Real.sin (δ_ang z) + z.2 * Real.cos (δ_ang z))
    have hΨ_norm : ∀ z : ℝ × ℝ, (Ψ_ang z).1 ^ 2 + (Ψ_ang z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := fun z => by
      dsimp only [Ψ_ang]; linear_combination (z.1 ^ 2 + z.2 ^ 2) * Real.cos_sq_add_sin_sq (δ_ang z)
    have hΨ_core : ∀ z ∈ rbgClosedDisk2 r₀, Ψ_ang z = z := by
      intro z hz
      have hb0 : b_sq (z.1 ^ 2 + z.2 ^ 2) = 0 := hb_zero _ hz
      have hδ0 : δ_ang z = 0 := by simp [δ_ang, hb0]
      ext <;> simp [Ψ_ang, hδ0]
    have hΨ_polar : ∀ (r : ℝ), 0 ≤ r → ∀ θ : ℝ,
        Ψ_ang (r * Real.cos θ, r * Real.sin θ) =
          (r * Real.cos (θ + b_sq (r ^ 2) * φ_ang θ),
           r * Real.sin (θ + b_sq (r ^ 2) * φ_ang θ)) := by
      intro r hr θ
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [Ψ_ang]
      · let z : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
        have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
          dsimp only [z]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
        have hz_pol := polar_circle_eq z r hr_pos hz_sq
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hcos_eq : Real.cos (polarAngle z) = Real.cos θ :=
          mul_left_cancel₀ hr_ne (congrArg Prod.fst hz_pol).symm
        have hsin_eq : Real.sin (polarAngle z) = Real.sin θ :=
          mul_left_cancel₀ hr_ne (congrArg Prod.snd hz_pol).symm
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcos_eq hsin_eq)
        have hp_eq : polarAngle z = θ + 2 * Real.pi * (k : ℝ) := by linarith
        have hδ_eq : δ_ang z = b_sq (r ^ 2) * φ_ang θ := by
          dsimp only [δ_ang]; rw [hz_sq, hp_eq, hφ_per_int θ k]
        change Ψ_ang z = _
        dsimp only [Ψ_ang, z]; rw [hδ_eq, Real.cos_add, Real.sin_add]
        ext <;> ring
    have hΨ_outer : ∀ r : ℝ, r₁ ≤ r → ∀ θ : ℝ,
        Ψ_ang (r * Real.cos θ, r * Real.sin θ) = (r * Real.cos (α θ), r * Real.sin (α θ)) := by
      intro r hr θ
      rw [hΨ_polar r (by linarith) θ, hb_one (r ^ 2) (by nlinarith)]
      have hth : θ + 1 * φ_ang θ = α θ := by dsimp only [φ_ang]; ring
      rw [hth]
    have hOpen_r₀ : IsOpen (openDisk2 r₀) :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ_ang := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      by_cases hz_in : z₀ ∈ openDisk2 r₀
      · have hev : Ψ_ang =ᶠ[nhds z₀] id := by
          filter_upwards [hOpen_r₀.mem_nhds hz_in] with z hz
          have hz' : z.1 ^ 2 + z.2 ^ 2 < r₀ ^ 2 := hz
          exact hΨ_core z (le_of_lt hz')
        exact contDiffAt_id.congr_of_eventuallyEq hev
      · have hz_ne : z₀ ≠ (0, 0) := by
          intro h0; apply hz_in; rw [h0]; show (0 : ℝ) ^ 2 + 0 ^ 2 < r₀ ^ 2; nlinarith
        obtain ⟨θ_loc, hθ_cd, hθ_ev⟩ := polarAngle_local_chart z₀ hz_ne
        let δ_loc : ℝ × ℝ → ℝ := fun z => b_sq (z.1 ^ 2 + z.2 ^ 2) * φ_ang (θ_loc z)
        let Ψ_loc : ℝ × ℝ → ℝ × ℝ := fun z =>
          (z.1 * Real.cos (δ_loc z) - z.2 * Real.sin (δ_loc z),
           z.1 * Real.sin (δ_loc z) + z.2 * Real.cos (δ_loc z))
        have hδ_cd : ContDiffAt ℝ (⊤ : ℕ∞) δ_loc z₀ :=
          (hb_sm.contDiffAt.comp z₀ ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))).mul
            (hφ_sm.contDiffAt.comp z₀ hθ_cd)
        have hΨ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_loc z₀ :=
          ((contDiffAt_fst.mul (Real.contDiff_cos.contDiffAt.comp z₀ hδ_cd)).sub
            (contDiffAt_snd.mul (Real.contDiff_sin.contDiffAt.comp z₀ hδ_cd))).prodMk
          ((contDiffAt_fst.mul (Real.contDiff_sin.contDiffAt.comp z₀ hδ_cd)).add
            (contDiffAt_snd.mul (Real.contDiff_cos.contDiffAt.comp z₀ hδ_cd)))
        have hev : Ψ_ang =ᶠ[nhds z₀] Ψ_loc := by
          filter_upwards [hθ_ev] with z hz
          have hφ_eq : φ_ang (polarAngle z) = φ_ang (θ_loc z) := by
            rcases hz with h | h
            · rw [h]
            · rw [h, hφ_per]
          simp only [Ψ_ang, Ψ_loc, δ_ang, δ_loc, hφ_eq]
        exact hΨ_cd.congr_of_eventuallyEq hev
    have hh_bij : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
        StrictMono (fun θ => θ + b * φ_ang θ) ∧
        Function.Surjective (fun θ => θ + b * φ_ang θ) := by
      intro b hb0 hb1
      let h_b : ℝ → ℝ := fun θ => θ + b * φ_ang θ
      have hα_diff : ∀ θ : ℝ, HasDerivAt α (deriv α θ) θ :=
        fun θ => (hα_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hhb_hd : ∀ θ : ℝ, HasDerivAt h_b ((1 - b) + b * deriv α θ) θ := by
        intro θ
        have hφ_hd : HasDerivAt φ_ang (deriv α θ - 1) θ := (hα_diff θ).sub (hasDerivAt_id θ)
        convert (hasDerivAt_id θ).add (hφ_hd.const_mul b) using 1
        · ext y; simp [h_b]
        · ring
      have hhb_pos : ∀ θ : ℝ, 0 < deriv h_b θ := by
        intro θ; rw [(hhb_hd θ).deriv]; have hpos := hα_pos θ
        rcases eq_or_lt_of_le hb0 with rfl | hb_pos
        · linarith
        · nlinarith
      have hmono : StrictMono h_b := strictMono_of_deriv_pos hhb_pos
      refine ⟨hmono, fun y => ?_⟩
      have hhb_per_int : ∀ k : ℤ, h_b (2 * Real.pi * (k : ℝ)) = h_b 0 + 2 * Real.pi * (k : ℝ) := by
        intro k; dsimp only [h_b]; have := hφ_per_int 0 k; rw [zero_add] at this; rw [this]; ring
      let k₁ : ℤ := Int.floor ((y - h_b 0) / (2 * Real.pi))
      let k₂ : ℤ := k₁ + 1
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hk₁_le : (k₁ : ℝ) ≤ (y - h_b 0) / (2 * Real.pi) := Int.floor_le _
      have hk₂_gt : (y - h_b 0) / (2 * Real.pi) < (k₂ : ℝ) := by
        dsimp only [k₂]; push_cast; exact Int.lt_floor_add_one _
      have ha_le_b : 2 * Real.pi * (k₁ : ℝ) ≤ 2 * Real.pi * (k₂ : ℝ) := by
        dsimp only [k₂]; push_cast; linarith
      have hy_mem : y ∈ Set.Icc (h_b (2 * Real.pi * (k₁ : ℝ))) (h_b (2 * Real.pi * (k₂ : ℝ))) := by
        rw [hhb_per_int k₁, hhb_per_int k₂]
        rw [le_div_iff₀ h2pi] at hk₁_le; rw [div_lt_iff₀ h2pi] at hk₂_gt
        exact ⟨by linarith, by linarith⟩
      have hcont : Continuous h_b := continuous_id.add (continuous_const.mul hφ_sm.continuous)
      obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc ha_le_b hcont.continuousOn hy_mem
      exact ⟨θ, hθ⟩
    have hΨ_bij : Function.Bijective Ψ_ang := by
      refine ⟨?_, ?_⟩
      · intro z₁ z₂ hEq
        by_cases hz₁0 : z₁ = (0, 0)
        · subst hz₁0
          have hn := hΨ_norm z₂; have h0 : Ψ_ang (0, 0) = (0, 0) := by simp [Ψ_ang]
          rw [← hEq, h0] at hn
          ext <;> nlinarith [sq_nonneg z₂.1, sq_nonneg z₂.2]
        · have hr₁_sq_pos : 0 < z₁.1 ^ 2 + z₁.2 ^ 2 := by
            by_contra hle; apply hz₁0; ext <;> nlinarith [sq_nonneg z₁.1, sq_nonneg z₁.2]
          have hr_sq_eq : z₁.1 ^ 2 + z₁.2 ^ 2 = z₂.1 ^ 2 + z₂.2 ^ 2 := by
            rw [← hΨ_norm z₁, ← hΨ_norm z₂, hEq]
          let r := polarRadius z₁
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hr₁_sq_pos
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hr_sq1 : z₁.1 ^ 2 + z₁.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (le_of_lt hr₁_sq_pos)).symm
          have hr_sq2 : z₂.1 ^ 2 + z₂.2 ^ 2 = r ^ 2 := hr_sq_eq ▸ hr_sq1
          let θ₁ := polarAngle z₁; let θ₂ := polarAngle z₂
          have hz₁_p := polar_circle_eq z₁ r hr_pos hr_sq1
          have hz₂_p := polar_circle_eq z₂ r hr_pos hr_sq2
          rw [hz₁_p, hz₂_p, hΨ_polar r (le_of_lt hr_pos) θ₁, hΨ_polar r (le_of_lt hr_pos) θ₂] at hEq
          let b := b_sq (r ^ 2)
          have hcos : Real.cos (θ₁ + b * φ_ang θ₁) = Real.cos (θ₂ + b * φ_ang θ₂) :=
            mul_left_cancel₀ hr_ne (congrArg Prod.fst hEq)
          have hsin : Real.sin (θ₁ + b * φ_ang θ₁) = Real.sin (θ₂ + b * φ_ang θ₂) :=
            mul_left_cancel₀ hr_ne (congrArg Prod.snd hEq)
          obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcos hsin)
          have hmono := (hh_bij b (hb_nonneg _) (hb_le_one _)).1
          have hshift : (θ₂ + 2 * Real.pi * (k : ℝ)) + b * φ_ang (θ₂ + 2 * Real.pi * (k : ℝ)) =
              (θ₂ + b * φ_ang θ₂) + 2 * Real.pi * (k : ℝ) := by rw [hφ_per_int θ₂ k]; ring
          have hinj_eq : θ₁ + b * φ_ang θ₁ =
              (θ₂ + 2 * Real.pi * (k : ℝ)) + b * φ_ang (θ₂ + 2 * Real.pi * (k : ℝ)) := by
            rw [hshift]; linarith
          have hθ_eq : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by have := hmono.injective hinj_eq; linarith
          rw [hz₁_p, hz₂_p]
          change (r * Real.cos θ₁, r * Real.sin θ₁) = (r * Real.cos θ₂, r * Real.sin θ₂)
          rw [hθ_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      · intro w
        by_cases hw0 : w = (0, 0)
        · subst hw0; exact ⟨(0, 0), by simp [Ψ_ang]⟩
        · have hw_sq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
            by_contra hle; apply hw0; ext <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
          let r := polarRadius w
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_sq_pos
          have hr_sq : w.1 ^ 2 + w.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (le_of_lt hw_sq_pos)).symm
          have hw_p := polar_circle_eq w r hr_pos hr_sq
          let b := b_sq (r ^ 2)
          obtain ⟨θ, hθ⟩ := (hh_bij b (hb_nonneg _) (hb_le_one _)).2 (polarAngle w)
          change θ + b_sq (r ^ 2) * φ_ang θ = polarAngle w at hθ
          refine ⟨(r * Real.cos θ, r * Real.sin θ), ?_⟩
          rw [hΨ_polar r (le_of_lt hr_pos) θ, hθ, ← hw_p]
    have hΨ_det : ∀ z : ℝ × ℝ, 0 < det2Linear (fderiv ℝ Ψ_ang z) := by
      intro z₀
      by_cases hz_in : z₀ ∈ openDisk2 r₀
      · have hev : Ψ_ang =ᶠ[nhds z₀] id := by
          filter_upwards [hOpen_r₀.mem_nhds hz_in] with z hz
          have hz' : z.1 ^ 2 + z.2 ^ 2 < r₀ ^ 2 := hz
          exact hΨ_core z (le_of_lt hz')
        rw [hev.fderiv_eq, fderiv_id]; simp [det2Linear]
      · have hz_sq_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := by
          have : r₀ ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hz_in
          nlinarith
        let r := polarRadius z₀; let θ := polarAngle z₀
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_sq_pos
        have hr_sq : z₀.1 ^ 2 + z₀.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (le_of_lt hz_sq_pos)).symm
        have hPz : (r * Real.cos θ, r * Real.sin θ) = z₀ := (polar_circle_eq z₀ r hr_pos hr_sq).symm
        let G : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + b_sq (q.1 ^ 2) * φ_ang q.2)
        have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G :=
          contDiff_fst.prodMk
            (contDiff_snd.add ((hb_sm.comp (contDiff_fst.pow 2)).mul (hφ_sm.comp contDiff_snd)))
        have hdG2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 + b_sq (q.1 ^ 2) * φ_ang q.2)
            ((deriv (fun s => b_sq (s ^ 2)) r * φ_ang θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (1 + b_sq (r ^ 2) * (deriv α θ - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
          have hbs : HasDerivAt (fun s => b_sq (s ^ 2)) (deriv (fun s => b_sq (s ^ 2)) r) (r, θ).1 :=
            ((hb_sm.comp (contDiff_id.pow 2)).contDiffAt.differentiableAt (by simp)).hasDerivAt
          have hb_fd : HasFDerivAt (fun q : ℝ × ℝ => b_sq (q.1 ^ 2))
              ((deriv (fun s => b_sq (s ^ 2)) r) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
            hbs.comp_hasFDerivAt (r, θ) hasFDerivAt_fst
          have hφ_hd : HasDerivAt φ_ang (deriv α θ - 1) (r, θ).2 :=
            ((hα_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).sub (hasDerivAt_id θ)
          have hφ_fd : HasFDerivAt (fun q : ℝ × ℝ => φ_ang q.2)
              ((deriv α θ - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
            hφ_hd.comp_hasFDerivAt (r, θ) hasFDerivAt_snd
          convert hasFDerivAt_snd.add (hb_fd.mul hφ_fd) using 1
          refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
          simp; ring
        have hdG : HasFDerivAt G _ (r, θ) := hasFDerivAt_fst.prodMk hdG2
        have hdetG : 0 < det2Linear (fderiv ℝ G (r, θ)) := by
          rw [hdG.fderiv]; simp [det2Linear]
          have hb0 := hb_nonneg (r ^ 2); have hb1 := hb_le_one (r ^ 2); have ha := hα_pos θ
          rcases eq_or_lt_of_le hb0 with hb_eq0 | hb_gt0
          · rw [← hb_eq0]; linarith
          · nlinarith
        let U_rt : Set (ℝ × ℝ) := {q | 0 < q.1}
        have hU_open : IsOpen U_rt := isOpen_lt continuous_const continuous_fst
        exact polar_jacobian_pos Ψ_ang G U_rt r θ z₀ hU_open hr_pos hPz hr_pos hr_pos
          (hΨ_sm.contDiffAt.differentiableAt (by simp))
          (hG_sm.contDiffAt.differentiableAt (by simp))
          hdetG
          (fun q hq => hΨ_polar q.1 (le_of_lt hq) q.2)
    exact ⟨Ψ_ang, ⟨hΨ_sm, hΨ_bij, hΨ_det⟩, hΨ_norm, hΨ_core, hΨ_outer⟩

  
  have h_s5 :
      ∀ (r₁ : ℝ) (γ_pull : ℝ × ℝ → ℝ × ℝ),
        r₁ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) →
        ContDiff ℝ (⊤ : ℕ∞) γ_pull →
        (∀ θ t : ℝ, γ_pull (θ + 2 * Real.pi, t) = γ_pull (θ, t)) →
        (∀ θ : ℝ, γ_pull (θ, 0) = ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)) →
        (∀ θ : ℝ, 0 < det2Linear (fderiv ℝ γ_pull (θ, 0))) →
        ∃ (c₀ : ℝ) (Ψ_col : ℝ × ℝ → ℝ × ℝ),
          c₀ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) Ψ_col (openDisk2 ((3 / 4 + 7 / 8) / 2)) ∧
          Set.InjOn Ψ_col (openDisk2 ((3 / 4 + 7 / 8) / 2)) ∧
          (∀ z ∈ openDisk2 ((3 / 4 + 7 / 8) / 2), 0 < det2Linear (fderiv ℝ Ψ_col z)) ∧
          Ψ_col '' rbgClosedDisk2 (3 / 4) = rbgClosedDisk2 (3 / 4) ∧
          (∀ z ∈ rbgClosedDisk2 r₁, Ψ_col z = z) ∧
          (∀ r ∈ Set.Ioo ((r₁ + 3 / 4) / 2) ((3 / 4 + 7 / 8) / 2), ∀ θ : ℝ,
            Ψ_col (r * Real.cos θ, r * Real.sin θ) = γ_pull (θ, c₀ * (3 / 4 - r))) := by
    let P_pol : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    have hP_sm : ContDiff ℝ (⊤ : ℕ∞) P_pol :=
      (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
        (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
    have fderiv_dir_sm :
        ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
          ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p v) := by
      intro f v hf
      exact ContDiff.fderiv_apply (f := fun _ : ℝ × ℝ => f) (g := id) (k := fun _ => v)
        (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
        (hf.comp contDiff_snd) contDiff_id contDiff_const
        (by rw [← WithTop.coe_one, ← WithTop.coe_add]; simp)
    have fderiv_dir_per :
        ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
          (∀ θ u : ℝ, f (θ + 2 * Real.pi, u) = f (θ, u)) →
          (∀ θ u : ℝ, fderiv ℝ f (θ + 2 * Real.pi, u) v = fderiv ℝ f (θ, u) v) := by
      intro f v hf hper θ u
      let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + 2 * Real.pi, p.2)
      have hdT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (θ, u) := by
        have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (θ, u))).add_const (2 * Real.pi)
        have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (θ, u))
        convert h1.prodMk h2 using 1
        ext <;> simp
      have hdf : HasFDerivAt f (fderiv ℝ f (θ + 2 * Real.pi, u)) (T (θ, u)) :=
        (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hcomp := hdf.comp (θ, u) hdT
      have hfeq : f ∘ T = f := funext fun ⟨ϑ, t⟩ => hper ϑ t
      rw [hfeq, ContinuousLinearMap.comp_id] at hcomp
      rw [hcomp.fderiv]
    have per_int_2d :
        ∀ (f : ℝ × ℝ → ℝ), (∀ θ u : ℝ, f (θ + 2 * Real.pi, u) = f (θ, u)) →
          ∀ (θ u : ℝ) (k : ℤ), f (θ + 2 * Real.pi * (k : ℝ), u) = f (θ, u) := by
      intro f hper θ u k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        push_cast at ih ⊢
        have hstep : θ + 2 * Real.pi * ((n : ℝ) + 1) = (θ + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi := by ring
        rw [hstep, hper, ih]
      | pred n ih =>
        push_cast at ih ⊢
        have hstep : (θ + 2 * Real.pi * (-(n : ℝ) - 1)) + 2 * Real.pi = θ + 2 * Real.pi * (-(n : ℝ)) := by ring
        rw [← hper (θ + 2 * Real.pi * (-(n : ℝ) - 1)) u, hstep, ih]
    have reduce_mod_2pi :
        ∀ θ : ℝ, ∃ k : ℤ, θ - 2 * Real.pi * (k : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      intro θ
      let k : ℤ := Int.floor (θ / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ h2pi] at h1; rw [div_lt_iff₀ h2pi] at h2
      exact ⟨k, ⟨by linarith, by linarith⟩⟩
    have mvt_upper :
        ∀ (f f' : ℝ → ℝ) (I : Set ℝ) (C : ℝ),
          Convex ℝ I →
          (∀ t ∈ I, HasDerivAt f (f' t) t) →
          (∀ t ∈ I, |f' t| ≤ C) →
          ∀ x ∈ I, ∀ y ∈ I, |f y - f x| ≤ C * |y - x| := by
      intro f f' I C hConv hd hbound x hx y hy
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun t ht => (hd t ht).differentiableAt)
        (fun t ht => by rw [(hd t ht).deriv, Real.norm_eq_abs]; exact hbound t ht)
        hConv hx hy
      simpa [Real.norm_eq_abs] using h
    have mvt_lower :
        ∀ (f f' : ℝ → ℝ) (I : Set ℝ) (K : ℝ),
          Convex ℝ I →
          (∀ t ∈ I, HasDerivAt f (f' t) t) →
          (∀ t ∈ I, K ≤ f' t) →
          ∀ x ∈ I, ∀ y ∈ I, K * |y - x| ≤ |f y - f x| := by
      intro f f' I K hConv hd hK x hx y hy
      let g : ℝ → ℝ := fun t => f t - K * t
      have hgd : ∀ t ∈ I, HasDerivAt g (f' t - K) t := by
        intro t ht
        have hk : HasDerivAt (fun s => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
        exact (hd t ht).sub hk
      have hmono : MonotoneOn g I := by
        apply monotoneOn_of_deriv_nonneg hConv
        · exact fun t ht => (hgd t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [(hgd t (interior_subset ht)).deriv]; linarith [hK t (interior_subset ht)]
      rcases le_total x y with hxy | hyx
      · have hle : g x ≤ g y := hmono hx hy hxy
        have h1 : K * (y - x) ≤ f y - f x := by dsimp only [g] at hle; linarith
        have h2 : f y - f x ≤ |f y - f x| := le_abs_self _
        rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
      · have hle : g y ≤ g x := hmono hy hx hyx
        have h1 : K * (x - y) ≤ -(f y - f x) := by dsimp only [g] at hle; linarith
        have h2 : -(f y - f x) ≤ |f y - f x| := neg_le_abs _
        rw [abs_of_nonpos (sub_nonpos.mpr hyx)]; linarith
    intro r₁ γ_pull hr₁ hγ_sm hγ_per hγ_0 hγ_det
    let r_col : ℝ := (r₁ + 3 / 4) / 2
    let R_ext : ℝ := (3 / 4 + 7 / 8) / 2
    let D_ext : Set (ℝ × ℝ) := openDisk2 R_ext
    have hr₁_lo : 1 / 2 < r₁ := hr₁.1
    have hr₁_hi : r₁ < 3 / 4 := hr₁.2
    have hr_col_gt : r₁ < r_col := by dsimp only [r_col]; linarith
    have hr_col_lt : r_col < 3 / 4 := by dsimp only [r_col]; linarith
    have hR_ext_val : R_ext = 13 / 16 := by dsimp only [R_ext]; norm_num
    
    have h_stage1 :
        ∃ (δ₂ m_r M δ_u : ℝ) (r_hat φ_hat r_u r_θ φ_u φ_θ : ℝ × ℝ → ℝ),
          0 < δ₂ ∧ 0 < m_r ∧ 1 ≤ M ∧ 0 < M ∧ 0 < δ_u ∧ δ_u ≤ δ₂ ∧
          ContDiff ℝ (⊤ : ℕ∞) r_hat ∧
          ContDiff ℝ (⊤ : ℕ∞) φ_hat ∧
          (∀ θ u : ℝ, r_hat (θ + 2 * Real.pi, u) = r_hat (θ, u)) ∧
          (∀ θ u : ℝ, φ_hat (θ + 2 * Real.pi, u) = φ_hat (θ, u)) ∧
          (∀ p : ℝ × ℝ, 1 / 2 ≤ r_hat p) ∧
          (∀ θ : ℝ, r_hat (θ, 0) = 3 / 4) ∧
          (∀ θ : ℝ, φ_hat (θ, 0) = 0) ∧
          (∀ (θ : ℝ), ∀ u ∈ Set.Icc (-δ₂) δ₂,
            (r_hat (θ, u) * Real.cos (θ + φ_hat (θ, u)),
             r_hat (θ, u) * Real.sin (θ + φ_hat (θ, u))) = γ_pull (θ, u)) ∧
          (∀ p : ℝ × ℝ, r_u p = fderiv ℝ r_hat p (0, 1)) ∧
          (∀ p : ℝ × ℝ, r_θ p = fderiv ℝ r_hat p (1, 0)) ∧
          (∀ p : ℝ × ℝ, φ_u p = fderiv ℝ φ_hat p (0, 1)) ∧
          (∀ p : ℝ × ℝ, φ_θ p = fderiv ℝ φ_hat p (1, 0)) ∧
          (∀ (θ : ℝ), ∀ u ∈ Set.Icc (-δ_u) δ_u,
            m_r ≤ -r_u (θ, u) ∧
            |r_hat (θ, u) - 3 / 4| ≤ M * |u| ∧
            |r_θ (θ, u)| ≤ M * |u| ∧
            |φ_hat (θ, u)| ≤ M * |u| ∧
            |φ_θ (θ, u)| ≤ M * |u| ∧
            |φ_u (θ, u)| ≤ M) := by
      let A : ℝ × ℝ → ℝ := fun p => (γ_pull p).1 * Real.cos p.1 + (γ_pull p).2 * Real.sin p.1
      let B : ℝ × ℝ → ℝ := fun p => -(γ_pull p).1 * Real.sin p.1 + (γ_pull p).2 * Real.cos p.1
      have hA_sm : ContDiff ℝ (⊤ : ℕ∞) A :=
        ((contDiff_fst.comp hγ_sm).mul (Real.contDiff_cos.comp contDiff_fst)).add
          ((contDiff_snd.comp hγ_sm).mul (Real.contDiff_sin.comp contDiff_fst))
      have hB_sm : ContDiff ℝ (⊤ : ℕ∞) B :=
        (((contDiff_fst.comp hγ_sm).neg).mul (Real.contDiff_sin.comp contDiff_fst)).add
          ((contDiff_snd.comp hγ_sm).mul (Real.contDiff_cos.comp contDiff_fst))
      have hA_per : ∀ θ u : ℝ, A (θ + 2 * Real.pi, u) = A (θ, u) := fun θ u => by
        simp only [A, hγ_per θ u, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hB_per : ∀ θ u : ℝ, B (θ + 2 * Real.pi, u) = B (θ, u) := fun θ u => by
        simp only [B, hγ_per θ u, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hA_0 : ∀ θ : ℝ, A (θ, 0) = 3 / 4 := fun θ => by
        dsimp only [A]; rw [hγ_0 θ]; linear_combination (3 / 4 : ℝ) * Real.cos_sq_add_sin_sq θ
      have hB_0 : ∀ θ : ℝ, B (θ, 0) = 0 := fun θ => by dsimp only [B]; rw [hγ_0 θ]; ring
      have hAB_rec : ∀ θ u : ℝ,
          (A (θ, u) * Real.cos θ - B (θ, u) * Real.sin θ,
           A (θ, u) * Real.sin θ + B (θ, u) * Real.cos θ) = γ_pull (θ, u) := by
        intro θ u; have cs := Real.cos_sq_add_sin_sq θ; dsimp only [A, B]; ext
        · linear_combination (γ_pull (θ, u)).1 * cs
        · linear_combination (γ_pull (θ, u)).2 * cs
      let A_u : ℝ × ℝ → ℝ := fun p => fderiv ℝ A p (0, 1)
      have hAu_sm : ContDiff ℝ (⊤ : ℕ∞) A_u := fderiv_dir_sm A (0, 1) hA_sm
      have hAu_per : ∀ θ u : ℝ, A_u (θ + 2 * Real.pi, u) = A_u (θ, u) :=
        fderiv_dir_per A (0, 1) hA_sm hA_per
      have hAu_per_int := per_int_2d A_u hAu_per
      let K_strip1 : Set (ℝ × ℝ) := Set.prod (Set.Icc (0 : ℝ) (2 * Real.pi)) (Set.Icc (-1 / 16 : ℝ) (1 / 16))
      obtain ⟨L_A0, hL_A0⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K_strip1).exists_bound_of_continuousOn
        hAu_sm.continuous.continuousOn
      let L_A : ℝ := max 1 L_A0
      have hL_A_ge1 : 1 ≤ L_A := le_max_left _ _
      have hL_A_pos : 0 < L_A := by linarith
      have hAu_bound : ∀ (θ : ℝ), ∀ u ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16), |A_u (θ, u)| ≤ L_A := by
        intro θ u hu; obtain ⟨k, hk⟩ := reduce_mod_2pi θ
        have heq : A_u (θ, u) = A_u (θ - 2 * Real.pi * (k : ℝ), u) := by
          have := hAu_per_int (θ - 2 * Real.pi * (k : ℝ)) u k; ring_nf at this ⊢; exact this
        rw [heq]; have hb := hL_A0 (θ - 2 * Real.pi * (k : ℝ), u) ⟨hk, hu⟩
        rw [Real.norm_eq_abs] at hb; exact le_trans hb (le_max_right _ _)
      let δ₁ : ℝ := min (1 / 16 : ℝ) (1 / (4 * L_A))
      have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
      have hδ₁_le_16 : δ₁ ≤ 1 / 16 := min_le_left _ _
      have hδ₁_LA : L_A * δ₁ ≤ 1 / 4 := by
        have h : δ₁ ≤ 1 / (4 * L_A) := min_le_right _ _
        have := mul_le_mul_of_nonneg_left h (le_of_lt hL_A_pos)
        field_simp [ne_of_gt hL_A_pos] at this; linarith
      have hA_gt_half : ∀ (θ : ℝ), ∀ v ∈ Set.Icc (-δ₁) δ₁, 1 / 2 ≤ A (θ, v) := by
        intro θ v hv
        have hv16 : v ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have h0_16 : (0 : ℝ) ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16) := ⟨by norm_num, by norm_num⟩
        have hd_slice : ∀ t ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16),
            HasDerivAt (fun s => A (θ, s)) (A_u (θ, t)) t := fun t _ =>
          ((hA_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
        have hdiff := mvt_upper (fun s => A (θ, s)) (fun t => A_u (θ, t))
          (Set.Icc (-1 / 16 : ℝ) (1 / 16)) L_A (convex_Icc _ _) hd_slice (hAu_bound θ) 0 h0_16 v hv16
        rw [hA_0 θ, sub_zero] at hdiff
        have hmul : L_A * |v| ≤ 1 / 4 :=
          le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr hv) (le_of_lt hL_A_pos)) hδ₁_LA
        have hlo := (abs_le.mp (le_trans hdiff hmul)).1
        linarith
      let δ₂ : ℝ := δ₁ / 2
      have hδ₂_pos : 0 < δ₂ := half_pos hδ₁_pos
      let χ_u : ℝ → ℝ := fun u =>
        Real.smoothTransition ((u + δ₁) / δ₂) * Real.smoothTransition ((δ₁ - u) / δ₂)
      let u_clamp : ℝ → ℝ := fun u => χ_u u * u
      have hu_clamp_sm : ContDiff ℝ (⊤ : ℕ∞) u_clamp :=
        ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
          (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
          contDiff_id
      have hu_clamp_mem : ∀ u : ℝ, u_clamp u ∈ Set.Icc (-δ₁) δ₁ := by
        intro u
        by_cases h1 : u ≤ -δ₁
        · have hz : Real.smoothTransition ((u + δ₁) / δ₂) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ₂_pos))
          have h0 : u_clamp u = 0 := by simp [u_clamp, χ_u, hz]
          rw [h0]; exact ⟨by linarith, by linarith⟩
        · by_cases h2 : δ₁ ≤ u
          · have hz : Real.smoothTransition ((δ₁ - u) / δ₂) = 0 :=
              Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ₂_pos))
            have h0 : u_clamp u = 0 := by simp [u_clamp, χ_u, hz]
            rw [h0]; exact ⟨by linarith, by linarith⟩
          · have hχ_0 : 0 ≤ χ_u u := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
            have hχ_1 : χ_u u ≤ 1 := by
              have s1 := Real.smoothTransition.le_one ((u + δ₁) / δ₂)
              have s2 := Real.smoothTransition.le_one ((δ₁ - u) / δ₂)
              have n2 := Real.smoothTransition.nonneg ((δ₁ - u) / δ₂)
              dsimp only [χ_u]; nlinarith
            have habs : |u_clamp u| ≤ δ₁ := by
              dsimp only [u_clamp]; rw [abs_mul, abs_of_nonneg hχ_0]
              have hu_abs : |u| ≤ δ₁ := abs_le.mpr ⟨by linarith, by linarith⟩
              exact le_trans (mul_le_of_le_one_left (abs_nonneg u) hχ_1) hu_abs
            exact abs_le.mp habs
      have hu_clamp_id : ∀ u ∈ Set.Icc (-δ₂) δ₂, u_clamp u = u := by
        intro u hu
        have h1 : Real.smoothTransition ((u + δ₁) / δ₂) = 1 := by
          apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hδ₂_pos]; dsimp only [δ₂] at hu ⊢; linarith [hu.1]
        have h2 : Real.smoothTransition ((δ₁ - u) / δ₂) = 1 := by
          apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hδ₂_pos]; dsimp only [δ₂] at hu ⊢; linarith [hu.2]
        simp [u_clamp, χ_u, h1, h2]
      let A_c : ℝ × ℝ → ℝ := fun p => A (p.1, u_clamp p.2)
      let B_c : ℝ × ℝ → ℝ := fun p => B (p.1, u_clamp p.2)
      have hAc_sm : ContDiff ℝ (⊤ : ℕ∞) A_c := hA_sm.comp (contDiff_fst.prodMk (hu_clamp_sm.comp contDiff_snd))
      have hBc_sm : ContDiff ℝ (⊤ : ℕ∞) B_c := hB_sm.comp (contDiff_fst.prodMk (hu_clamp_sm.comp contDiff_snd))
      have hAc_gt_half : ∀ p : ℝ × ℝ, 1 / 2 ≤ A_c p := fun p => hA_gt_half p.1 (u_clamp p.2) (hu_clamp_mem p.2)
      have hAc_pos : ∀ p : ℝ × ℝ, 0 < A_c p := fun p => by linarith [hAc_gt_half p]
      have hAc_ne : ∀ p : ℝ × ℝ, A_c p ≠ 0 := fun p => ne_of_gt (hAc_pos p)
      have hABc_pos : ∀ p : ℝ × ℝ, 0 < A_c p ^ 2 + B_c p ^ 2 := by
        intro p; have := hAc_gt_half p; nlinarith [sq_nonneg (B_c p)]
      let r_hat : ℝ × ℝ → ℝ := fun p => Real.sqrt (A_c p ^ 2 + B_c p ^ 2)
      let φ_hat : ℝ × ℝ → ℝ := fun p => Real.arctan (B_c p / A_c p)
      have hr_hat_sm : ContDiff ℝ (⊤ : ℕ∞) r_hat :=
        ((hAc_sm.pow 2).add (hBc_sm.pow 2)).sqrt (fun p => ne_of_gt (hABc_pos p))
      have hφ_hat_sm : ContDiff ℝ (⊤ : ℕ∞) φ_hat := Real.contDiff_arctan.comp (hBc_sm.div hAc_sm hAc_ne)
      have hr_hat_per : ∀ θ u : ℝ, r_hat (θ + 2 * Real.pi, u) = r_hat (θ, u) := fun θ u => by
        dsimp only [r_hat, A_c, B_c]; rw [hA_per, hB_per]
      have hφ_hat_per : ∀ θ u : ℝ, φ_hat (θ + 2 * Real.pi, u) = φ_hat (θ, u) := fun θ u => by
        dsimp only [φ_hat, A_c, B_c]; rw [hA_per, hB_per]
      have hr_hat_ge_half : ∀ p : ℝ × ℝ, 1 / 2 ≤ r_hat p := by
        intro p; have h1 := hAc_gt_half p
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ A_c p ^ 2 + B_c p ^ 2 := by nlinarith [sq_nonneg (B_c p)]
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      have hr_hat_0 : ∀ θ : ℝ, r_hat (θ, 0) = 3 / 4 := by
        intro θ; have hu0 : u_clamp 0 = 0 := by simp [u_clamp]
        dsimp only [r_hat, A_c, B_c]; rw [hu0, hA_0 θ, hB_0 θ]; norm_num
      have hφ_hat_0 : ∀ θ : ℝ, φ_hat (θ, 0) = 0 := by
        intro θ; have hu0 : u_clamp 0 = 0 := by simp [u_clamp]
        dsimp only [φ_hat, A_c, B_c]; rw [hu0, hA_0 θ, hB_0 θ]; simp
      have hrφ_rec : ∀ (θ : ℝ), ∀ u ∈ Set.Icc (-δ₂) δ₂,
          (r_hat (θ, u) * Real.cos (θ + φ_hat (θ, u)),
           r_hat (θ, u) * Real.sin (θ + φ_hat (θ, u))) = γ_pull (θ, u) := by
        intro θ u hu
        have huc : u_clamp u = u := hu_clamp_id u hu
        have ha_pos : 0 < A (θ, u) := by have := hAc_pos (θ, u); dsimp only [A_c] at this; rwa [huc] at this
        have ha_ne : A (θ, u) ≠ 0 := ne_of_gt ha_pos
        have hr_pos : 0 < r_hat (θ, u) := by linarith [hr_hat_ge_half (θ, u)]
        have hr_ne : r_hat (θ, u) ≠ 0 := ne_of_gt hr_pos
        have hr_eq : r_hat (θ, u) = Real.sqrt (A (θ, u) ^ 2 + B (θ, u) ^ 2) := by
          dsimp only [r_hat, A_c, B_c]; rw [huc]
        have hφ_eq : φ_hat (θ, u) = Real.arctan (B (θ, u) / A (θ, u)) := by
          dsimp only [φ_hat, A_c, B_c]; rw [huc]
        have hsq1 : 1 + (B (θ, u) / A (θ, u)) ^ 2 = (r_hat (θ, u) / A (θ, u)) ^ 2 := by
          have hrsq : r_hat (θ, u) ^ 2 = A (θ, u) ^ 2 + B (θ, u) ^ 2 := by
            rw [hr_eq]; exact Real.sq_sqrt (by positivity)
          field_simp [ha_ne]; linarith
        have hsqrt1 : Real.sqrt (1 + (B (θ, u) / A (θ, u)) ^ 2) = r_hat (θ, u) / A (θ, u) := by
          rw [hsq1, Real.sqrt_sq (le_of_lt (div_pos hr_pos ha_pos))]
        have hcosφ : r_hat (θ, u) * Real.cos (φ_hat (θ, u)) = A (θ, u) := by
          rw [hφ_eq, Real.cos_arctan, hsqrt1]; field_simp [ha_ne, hr_ne]
        have hsinφ : r_hat (θ, u) * Real.sin (φ_hat (θ, u)) = B (θ, u) := by
          rw [hφ_eq, Real.sin_arctan, hsqrt1]; field_simp [ha_ne, hr_ne]
        rw [Real.cos_add, Real.sin_add]
        have h1 : r_hat (θ, u) * (Real.cos θ * Real.cos (φ_hat (θ, u)) - Real.sin θ * Real.sin (φ_hat (θ, u))) =
            A (θ, u) * Real.cos θ - B (θ, u) * Real.sin θ := by
          linear_combination Real.cos θ * hcosφ - Real.sin θ * hsinφ
        have h2 : r_hat (θ, u) * (Real.sin θ * Real.cos (φ_hat (θ, u)) + Real.cos θ * Real.sin (φ_hat (θ, u))) =
            A (θ, u) * Real.sin θ + B (θ, u) * Real.cos θ := by
          linear_combination Real.sin θ * hcosφ + Real.cos θ * hsinφ
        rw [h1, h2, hAB_rec θ u]
      let r_u : ℝ × ℝ → ℝ := fun p => fderiv ℝ r_hat p (0, 1)
      let r_θ : ℝ × ℝ → ℝ := fun p => fderiv ℝ r_hat p (1, 0)
      let r_uu : ℝ × ℝ → ℝ := fun p => fderiv ℝ r_u p (0, 1)
      let r_θu : ℝ × ℝ → ℝ := fun p => fderiv ℝ r_θ p (0, 1)
      let φ_u : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ_hat p (0, 1)
      let φ_θ : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ_hat p (1, 0)
      let φ_θu : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ_θ p (0, 1)
      have hru_sm : ContDiff ℝ (⊤ : ℕ∞) r_u := fderiv_dir_sm r_hat (0, 1) hr_hat_sm
      have hrθ_sm : ContDiff ℝ (⊤ : ℕ∞) r_θ := fderiv_dir_sm r_hat (1, 0) hr_hat_sm
      have hruu_sm : ContDiff ℝ (⊤ : ℕ∞) r_uu := fderiv_dir_sm r_u (0, 1) hru_sm
      have hrθu_sm : ContDiff ℝ (⊤ : ℕ∞) r_θu := fderiv_dir_sm r_θ (0, 1) hrθ_sm
      have hφu_sm : ContDiff ℝ (⊤ : ℕ∞) φ_u := fderiv_dir_sm φ_hat (0, 1) hφ_hat_sm
      have hφθ_sm : ContDiff ℝ (⊤ : ℕ∞) φ_θ := fderiv_dir_sm φ_hat (1, 0) hφ_hat_sm
      have hφθu_sm : ContDiff ℝ (⊤ : ℕ∞) φ_θu := fderiv_dir_sm φ_θ (0, 1) hφθ_sm
      have hru_per : ∀ θ u : ℝ, r_u (θ + 2 * Real.pi, u) = r_u (θ, u) :=
        fderiv_dir_per r_hat (0, 1) hr_hat_sm hr_hat_per
      have hrθ_per : ∀ θ u : ℝ, r_θ (θ + 2 * Real.pi, u) = r_θ (θ, u) :=
        fderiv_dir_per r_hat (1, 0) hr_hat_sm hr_hat_per
      have hruu_per : ∀ θ u : ℝ, r_uu (θ + 2 * Real.pi, u) = r_uu (θ, u) :=
        fderiv_dir_per r_u (0, 1) hru_sm hru_per
      have hrθu_per : ∀ θ u : ℝ, r_θu (θ + 2 * Real.pi, u) = r_θu (θ, u) :=
        fderiv_dir_per r_θ (0, 1) hrθ_sm hrθ_per
      have hφu_per : ∀ θ u : ℝ, φ_u (θ + 2 * Real.pi, u) = φ_u (θ, u) :=
        fderiv_dir_per φ_hat (0, 1) hφ_hat_sm hφ_hat_per
      have hφθ_per : ∀ θ u : ℝ, φ_θ (θ + 2 * Real.pi, u) = φ_θ (θ, u) :=
        fderiv_dir_per φ_hat (1, 0) hφ_hat_sm hφ_hat_per
      have hφθu_per : ∀ θ u : ℝ, φ_θu (θ + 2 * Real.pi, u) = φ_θu (θ, u) :=
        fderiv_dir_per φ_θ (0, 1) hφθ_sm hφθ_per
      have hru_0_pos : ∀ θ : ℝ, 0 < -r_u (θ, 0) := by
        intro θ
        let L := fderiv ℝ γ_pull (θ, 0)
        have hd_γ : HasFDerivAt γ_pull L (θ, 0) := (hγ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hd_θ1 : HasDerivAt (fun ϑ => γ_pull (ϑ, 0)) (L (1, 0)) θ :=
          hd_γ.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
        have hd_θ2 : HasDerivAt (fun ϑ => γ_pull (ϑ, 0))
            (-(3 / 4) * Real.sin θ, (3 / 4) * Real.cos θ) θ := by
          have hconst : (fun ϑ => γ_pull (ϑ, 0)) = fun ϑ => ((3 / 4) * Real.cos ϑ, (3 / 4) * Real.sin ϑ) :=
            funext hγ_0
          rw [hconst]
          have hc : HasDerivAt (fun ϑ => (3 / 4) * Real.cos ϑ) (-(3 / 4) * Real.sin θ) θ := by
            convert (Real.hasDerivAt_cos θ).const_mul (3 / 4 : ℝ) using 1; ring
          have hs : HasDerivAt (fun ϑ => (3 / 4) * Real.sin ϑ) ((3 / 4) * Real.cos θ) θ := by
            convert (Real.hasDerivAt_sin θ).const_mul (3 / 4 : ℝ) using 1
          exact hc.prodMk hs
        have hL10 : L (1, 0) = (-(3 / 4) * Real.sin θ, (3 / 4) * Real.cos θ) := hd_θ1.unique hd_θ2
        let v := L (0, 1)
        have hdet_val : det2Linear L = -(3 / 4) * (v.1 * Real.cos θ + v.2 * Real.sin θ) := by
          simp only [det2Linear, hL10, v]; ring
        have hd_rh1 : HasDerivAt (fun t => r_hat (θ, t)) (r_u (θ, 0)) 0 :=
          ((hr_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0
            ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ)))
        have hd_t : HasDerivAt (fun t => γ_pull (θ, t)) v 0 :=
          hd_γ.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ)))
        have hd_At : HasDerivAt (fun t => A (θ, t)) (v.1 * Real.cos θ + v.2 * Real.sin θ) 0 := by
          have ht1 : HasDerivAt (fun t => (γ_pull (θ, t)).1) v.1 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_t
          have ht2 : HasDerivAt (fun t => (γ_pull (θ, t)).2) v.2 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_t
          exact (ht1.mul_const (Real.cos θ)).add (ht2.mul_const (Real.sin θ))
        let b_der := -v.1 * Real.sin θ + v.2 * Real.cos θ
        have hd_Bt : HasDerivAt (fun t => B (θ, t)) b_der 0 := by
          have ht1 : HasDerivAt (fun t => (γ_pull (θ, t)).1) v.1 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_t
          have ht2 : HasDerivAt (fun t => (γ_pull (θ, t)).2) v.2 0 :=
            HasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) hd_t
          have h1 : HasDerivAt (fun t => -(γ_pull (θ, t)).1 * Real.sin θ) (-v.1 * Real.sin θ) 0 := by
            convert (ht1.mul_const (Real.sin θ)).neg using 1
            · ext t; simp
            · ring
          exact h1.add (ht2.mul_const (Real.cos θ))
        let r_raw : ℝ → ℝ := fun t => Real.sqrt (A (θ, t) ^ 2 + B (θ, t) ^ 2)
        have hd_raw : HasDerivAt r_raw (v.1 * Real.cos θ + v.2 * Real.sin θ) 0 := by
          have hsum : HasDerivAt (fun t => A (θ, t) ^ 2 + B (θ, t) ^ 2)
              (2 * A (θ, 0) * (v.1 * Real.cos θ + v.2 * Real.sin θ) + 2 * B (θ, 0) * b_der) 0 := by
            convert (hd_At.pow 2).add (hd_Bt.pow 2) using 1; ring
          have hpos0 : A (θ, 0) ^ 2 + B (θ, 0) ^ 2 ≠ 0 := by rw [hA_0 θ, hB_0 θ]; norm_num
          convert hsum.sqrt hpos0 using 1
          rw [hA_0 θ, hB_0 θ]
          have hrt : Real.sqrt ((3 / 4 : ℝ) ^ 2 + 0 ^ 2) = 3 / 4 := by norm_num
          rw [hrt]; ring
        have hev_r : (fun t => r_hat (θ, t)) =ᶠ[nhds 0] r_raw := by
          have h0_in : (0 : ℝ) ∈ Set.Ioo (-δ₂) δ₂ := ⟨by linarith, by linarith⟩
          filter_upwards [(isOpen_Ioo.mem_nhds h0_in)] with t ht
          have htc : u_clamp t = t := hu_clamp_id t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
          dsimp only [r_hat, r_raw, A_c, B_c]; rw [htc]
        have hru_eq : r_u (θ, 0) = v.1 * Real.cos θ + v.2 * Real.sin θ :=
          hd_rh1.unique (hd_raw.congr_of_eventuallyEq hev_r)
        have hp := hγ_det θ; change 0 < det2Linear L at hp; rw [hdet_val, ← hru_eq] at hp; linarith
      have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
        Set.nonempty_Icc.mpr (le_of_lt Real.two_pi_pos)
      have hneg_ru0_cont : Continuous (fun θ => -r_u (θ, 0)) :=
        (hru_sm.continuous.comp (continuous_id.prodMk continuous_const)).neg
      obtain ⟨θ_min, _, hθ_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hneg_ru0_cont.continuousOn
      let m_r : ℝ := -r_u (θ_min, 0) / 2
      have hm_r_pos : 0 < m_r := half_pos (hru_0_pos θ_min)
      have hru_0_ge : ∀ θ : ℝ, 2 * m_r ≤ -r_u (θ, 0) := by
        intro θ; obtain ⟨k, hk⟩ := reduce_mod_2pi θ
        have heq : r_u (θ, 0) = r_u (θ - 2 * Real.pi * (k : ℝ), 0) := by
          have := per_int_2d r_u hru_per (θ - 2 * Real.pi * (k : ℝ)) 0 k; ring_nf at this ⊢; exact this
        rw [heq]; have hle : -r_u (θ_min, 0) ≤ -r_u (θ - 2 * Real.pi * (k : ℝ), 0) := hθ_min hk
        dsimp only [m_r]; linarith
      let sum7 : ℝ × ℝ → ℝ := fun p =>
        |r_u p| + |r_θ p| + |r_uu p| + |r_θu p| + |φ_u p| + |φ_θ p| + |φ_θu p|
      have hsum7_cont : Continuous sum7 :=
        ((((((hru_sm.continuous.abs.add hrθ_sm.continuous.abs).add hruu_sm.continuous.abs).add
          hrθu_sm.continuous.abs).add hφu_sm.continuous.abs).add hφθ_sm.continuous.abs).add
          hφθu_sm.continuous.abs)
      have hsum7_per : ∀ θ u : ℝ, sum7 (θ + 2 * Real.pi, u) = sum7 (θ, u) := fun θ u => by
        simp only [sum7, hru_per, hrθ_per, hruu_per, hrθu_per, hφu_per, hφθ_per, hφθu_per]
      let K_strip2 : Set (ℝ × ℝ) := Set.prod (Set.Icc (0 : ℝ) (2 * Real.pi)) (Set.Icc (-δ₂) δ₂)
      obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K_strip2).exists_bound_of_continuousOn
        hsum7_cont.continuousOn
      let M : ℝ := max 1 M₀
      have hM_ge1 : 1 ≤ M := le_max_left _ _
      have hM_pos : 0 < M := by linarith
      have hsum7_le : ∀ (θ : ℝ), ∀ u ∈ Set.Icc (-δ₂) δ₂, sum7 (θ, u) ≤ M := by
        intro θ u hu; obtain ⟨k, hk⟩ := reduce_mod_2pi θ
        have heq : sum7 (θ, u) = sum7 (θ - 2 * Real.pi * (k : ℝ), u) := by
          have := per_int_2d sum7 hsum7_per (θ - 2 * Real.pi * (k : ℝ)) u k; ring_nf at this ⊢; exact this
        rw [heq]; have hb := hM₀ (θ - 2 * Real.pi * (k : ℝ), u) ⟨hk, hu⟩
        rw [Real.norm_eq_abs] at hb
        exact le_trans (le_trans (le_abs_self _) hb) (le_max_right _ _)
      have h7_bounds : ∀ (θ : ℝ), ∀ u ∈ Set.Icc (-δ₂) δ₂,
          |r_u (θ, u)| ≤ M ∧ |r_θ (θ, u)| ≤ M ∧ |r_uu (θ, u)| ≤ M ∧ |r_θu (θ, u)| ≤ M ∧
          |φ_u (θ, u)| ≤ M ∧ |φ_θ (θ, u)| ≤ M ∧ |φ_θu (θ, u)| ≤ M := by
        intro θ u hu; have hs := hsum7_le θ u hu; dsimp only [sum7] at hs
        have a1 := abs_nonneg (r_u (θ, u)); have a2 := abs_nonneg (r_θ (θ, u))
        have a3 := abs_nonneg (r_uu (θ, u)); have a4 := abs_nonneg (r_θu (θ, u))
        have a5 := abs_nonneg (φ_u (θ, u)); have a6 := abs_nonneg (φ_θ (θ, u))
        have a7 := abs_nonneg (φ_θu (θ, u))
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hrθ_0 : ∀ θ : ℝ, r_θ (θ, 0) = 0 := by
        intro θ
        have hd1 : HasDerivAt (fun ϑ => r_hat (ϑ, 0)) (r_θ (θ, 0)) θ :=
          ((hr_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt θ
            ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
        have hd2 : HasDerivAt (fun ϑ => r_hat (ϑ, 0)) 0 θ := by
          have hc : (fun ϑ => r_hat (ϑ, 0)) = fun _ => (3 / 4 : ℝ) := funext hr_hat_0
          rw [hc]; exact hasDerivAt_const θ _
        exact hd1.unique hd2
      have hφθ_0 : ∀ θ : ℝ, φ_θ (θ, 0) = 0 := by
        intro θ
        have hd1 : HasDerivAt (fun ϑ => φ_hat (ϑ, 0)) (φ_θ (θ, 0)) θ :=
          ((hφ_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt θ
            ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
        have hd2 : HasDerivAt (fun ϑ => φ_hat (ϑ, 0)) 0 θ := by
          have hc : (fun ϑ => φ_hat (ϑ, 0)) = fun _ => (0 : ℝ) := funext hφ_hat_0
          rw [hc]; exact hasDerivAt_const θ _
        exact hd1.unique hd2
      let δ_u : ℝ := min δ₂ (m_r / M)
      have hδ_u_pos : 0 < δ_u := lt_min hδ₂_pos (div_pos hm_r_pos hM_pos)
      have hδ_u_le2 : δ_u ≤ δ₂ := min_le_left _ _
      have hδ_u_M : M * δ_u ≤ m_r := by
        have h : δ_u ≤ m_r / M := min_le_right _ _
        have := mul_le_mul_of_nonneg_left h (le_of_lt hM_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at this
      have hstrip_est : ∀ (θ : ℝ), ∀ u ∈ Set.Icc (-δ_u) δ_u,
          m_r ≤ -r_u (θ, u) ∧
          |r_hat (θ, u) - 3 / 4| ≤ M * |u| ∧
          |r_θ (θ, u)| ≤ M * |u| ∧
          |φ_hat (θ, u)| ≤ M * |u| ∧
          |φ_θ (θ, u)| ≤ M * |u| ∧
          |φ_u (θ, u)| ≤ M := by
        intro θ u hu
        have hu2 : u ∈ Set.Icc (-δ₂) δ₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h0_2 : (0 : ℝ) ∈ Set.Icc (-δ₂) δ₂ := ⟨by linarith, by linarith⟩
        have hI_conv : Convex ℝ (Set.Icc (-δ₂) δ₂) := convex_Icc _ _
        have hd_ru : ∀ t ∈ Set.Icc (-δ₂) δ₂, HasDerivAt (fun s => r_u (θ, s)) (r_uu (θ, t)) t :=
          fun t _ => ((hru_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
        have hd_r : ∀ t ∈ Set.Icc (-δ₂) δ₂, HasDerivAt (fun s => r_hat (θ, s)) (r_u (θ, t)) t :=
          fun t _ => ((hr_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
        have hd_rθ : ∀ t ∈ Set.Icc (-δ₂) δ₂, HasDerivAt (fun s => r_θ (θ, s)) (r_θu (θ, t)) t :=
          fun t _ => ((hrθ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
        have hd_φ : ∀ t ∈ Set.Icc (-δ₂) δ₂, HasDerivAt (fun s => φ_hat (θ, s)) (φ_u (θ, t)) t :=
          fun t _ => ((hφ_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
        have hd_φθ : ∀ t ∈ Set.Icc (-δ₂) δ₂, HasDerivAt (fun s => φ_θ (θ, s)) (φ_θu (θ, t)) t :=
          fun t _ => ((hφθ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
            ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t))
        have e1 := mvt_upper _ _ _ M hI_conv hd_ru (fun t ht => (h7_bounds θ t ht).2.2.1) 0 h0_2 u hu2
        have e2 := mvt_upper _ _ _ M hI_conv hd_r (fun t ht => (h7_bounds θ t ht).1) 0 h0_2 u hu2
        have e3 := mvt_upper _ _ _ M hI_conv hd_rθ (fun t ht => (h7_bounds θ t ht).2.2.2.1) 0 h0_2 u hu2
        have e4 := mvt_upper _ _ _ M hI_conv hd_φ (fun t ht => (h7_bounds θ t ht).2.2.2.2.1) 0 h0_2 u hu2
        have e5 := mvt_upper _ _ _ M hI_conv hd_φθ (fun t ht => (h7_bounds θ t ht).2.2.2.2.2.2) 0 h0_2 u hu2
        rw [sub_zero] at e1 e2 e3 e4 e5
        rw [hr_hat_0 θ] at e2; rw [hrθ_0 θ, sub_zero] at e3
        rw [hφ_hat_0 θ, sub_zero] at e4; rw [hφθ_0 θ, sub_zero] at e5
        have hMu : M * |u| ≤ m_r :=
          le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (le_of_lt hM_pos)) hδ_u_M
        have hru_diff : r_u (θ, u) - r_u (θ, 0) ≤ m_r := le_trans (le_abs_self _) (le_trans e1 hMu)
        have hru0 := hru_0_ge θ
        exact ⟨by linarith, e2, e3, e4, e5, (h7_bounds θ u hu2).2.2.2.2.1⟩
      exact ⟨δ₂, m_r, M, δ_u, r_hat, φ_hat, r_u, r_θ, φ_u, φ_θ,
        hδ₂_pos, hm_r_pos, hM_ge1, hM_pos, hδ_u_pos, hδ_u_le2,
        hr_hat_sm, hφ_hat_sm, hr_hat_per, hφ_hat_per, hr_hat_ge_half, hr_hat_0, hφ_hat_0, hrφ_rec,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hstrip_est⟩

    obtain ⟨δ₂, m_r, M, δ_u, r_hat, φ_hat, r_u, r_θ, φ_u, φ_θ,
      hδ₂_pos, hm_r_pos, hM_ge1, hM_pos, hδ_u_pos, hδ_u_le2,
      hr_hat_sm, hφ_hat_sm, hr_hat_per, hφ_hat_per, hr_hat_ge_half, hr_hat_0, hφ_hat_0, hrφ_rec,
      hru_def, hrθ_def, hφu_def, hφθ_def, hstrip_est⟩ := h_stage1

    
    have hdr_pos : 0 < r_col - r₁ := by linarith
    let β_col : ℝ → ℝ := fun r => Real.smoothTransition ((r - r₁) / (r_col - r₁))
    have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β_col :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hβ_nonneg : ∀ r : ℝ, 0 ≤ β_col r := fun r => Real.smoothTransition.nonneg _
    have hβ_le_one : ∀ r : ℝ, β_col r ≤ 1 := fun r => Real.smoothTransition.le_one _
    have hβ_zero : ∀ r : ℝ, r ≤ r₁ → β_col r = 0 := fun r hr =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdr_pos))
    have hβ_one : ∀ r : ℝ, r_col ≤ r → β_col r = 1 := by
      intro r hr; apply Real.smoothTransition.one_of_one_le; rw [le_div_iff₀ hdr_pos]; linarith
    have hβ_mono : Monotone β_col := fun a b hab =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (le_of_lt hdr_pos))
    have hβ_deriv_nonneg : ∀ r : ℝ, 0 ≤ deriv β_col r := fun _ => hβ_mono.deriv_nonneg
    have hβ_deriv_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv β_col) := hβ_sm.deriv'
    obtain ⟨B₁_0, hB₁_0⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hβ_deriv_sm.continuous.continuousOn
    let B₁ : ℝ := max 1 B₁_0
    have hB₁_ge1 : 1 ≤ B₁ := le_max_left _ _
    have hB₁_bound : ∀ r ∈ Set.Icc (0 : ℝ) 1, |deriv β_col r| ≤ B₁ := by
      intro r hr; have hb := hB₁_0 r hr; rw [Real.norm_eq_abs] at hb; exact le_trans hb (le_max_right _ _)

    let C_Θ : ℝ := (B₁ + 1) * M
    have hC_Θ_pos : 0 < C_Θ := by positivity
    let c₀ : ℝ := (1 / 2 : ℝ) *
      min (1 / 8 : ℝ) (min δ_u (min (1 / m_r) (min (1 / (4 * M)) ((3 * m_r) / (8 * M * C_Θ)))))
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]
      exact mul_pos (by norm_num)
        (lt_min (by norm_num) (lt_min hδ_u_pos (lt_min (by positivity)
          (lt_min (by positivity) (by positivity)))))
    have hc₀_lt_8 : c₀ < 1 / 8 := by
      have h : min (1 / 8 : ℝ) (min δ_u (min (1 / m_r) (min (1 / (4 * M)) ((3 * m_r) / (8 * M * C_Θ))))) ≤ 1 / 8 :=
        min_le_left _ _
      dsimp only [c₀]; linarith
    have hc₀_le_δu : c₀ ≤ δ_u := by
      have h : min (1 / 8 : ℝ) (min δ_u (min (1 / m_r) (min (1 / (4 * M)) ((3 * m_r) / (8 * M * C_Θ))))) ≤ δ_u :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [c₀]; linarith
    have hc₀_mr_le1 : c₀ * m_r ≤ 1 := by
      have h : min (1 / 8 : ℝ) (min δ_u (min (1 / m_r) (min (1 / (4 * M)) ((3 * m_r) / (8 * M * C_Θ))))) ≤ 1 / m_r :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hm := mul_le_mul_of_nonneg_right h (le_of_lt hm_r_pos)
      rw [one_div_mul_cancel (ne_of_gt hm_r_pos)] at hm
      dsimp only [c₀]; linarith
    have hMc₀_le4 : M * c₀ ≤ 1 / 4 := by
      have h : min (1 / 8 : ℝ) (min δ_u (min (1 / m_r) (min (1 / (4 * M)) ((3 * m_r) / (8 * M * C_Θ))))) ≤ 1 / (4 * M) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hc_le : c₀ ≤ (1 / 2 : ℝ) * (1 / (4 * M)) := mul_le_mul_of_nonneg_left h (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hc_le (le_of_lt hM_pos)
      have hrhs : M * ((1 / 2 : ℝ) * (1 / (4 * M))) = 1 / 8 := by field_simp [ne_of_gt hM_pos]; ring
      rw [hrhs] at hm; linarith
    have hMCΘc₀_le : M * C_Θ * c₀ ≤ (3 / 16 : ℝ) * m_r := by
      have h : min (1 / 8 : ℝ) (min δ_u (min (1 / m_r) (min (1 / (4 * M)) ((3 * m_r) / (8 * M * C_Θ))))) ≤
          (3 * m_r) / (8 * M * C_Θ) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hc_le : c₀ ≤ (1 / 2 : ℝ) * ((3 * m_r) / (8 * M * C_Θ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      have hMC_pos : 0 < M * C_Θ := mul_pos hM_pos hC_Θ_pos
      have hm := mul_le_mul_of_nonneg_left hc_le (le_of_lt hMC_pos)
      have hrhs : M * C_Θ * ((1 / 2 : ℝ) * ((3 * m_r) / (8 * M * C_Θ))) = (3 / 16 : ℝ) * m_r := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hC_Θ_pos]; ring
      rwa [hrhs] at hm

    let R_al : ℝ × ℝ → ℝ := fun q =>
      (1 - β_col q.1) * q.1 + β_col q.1 * r_hat (q.2, c₀ * (3 / 4 - q.1))
    let Θ_al : ℝ × ℝ → ℝ := fun q =>
      q.2 + β_col q.1 * φ_hat (q.2, c₀ * (3 / 4 - q.1))
    let G_col : ℝ × ℝ → ℝ × ℝ := fun q => (R_al q, Θ_al q)
    let Ψ_polar : ℝ × ℝ → ℝ × ℝ := fun q => P_pol (G_col q)
    let Ψ_col : ℝ × ℝ → ℝ × ℝ := fun z => Ψ_polar (polarRadius z, polarAngle z)

    have hu_arg_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.2, c₀ * (3 / 4 - q.1))) :=
      contDiff_snd.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_fst))
    have hR_al_sm : ContDiff ℝ (⊤ : ℕ∞) R_al :=
      (((contDiff_const.sub (hβ_sm.comp contDiff_fst)).mul contDiff_fst).add
        ((hβ_sm.comp contDiff_fst).mul (hr_hat_sm.comp hu_arg_sm)))
    have hΘ_al_sm : ContDiff ℝ (⊤ : ℕ∞) Θ_al :=
      contDiff_snd.add ((hβ_sm.comp contDiff_fst).mul (hφ_hat_sm.comp hu_arg_sm))
    have hG_col_sm : ContDiff ℝ (⊤ : ℕ∞) G_col := hR_al_sm.prodMk hΘ_al_sm
    have hΨ_polar_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ_polar := hP_sm.comp hG_col_sm

    have hR_al_per : ∀ r θ : ℝ, R_al (r, θ + 2 * Real.pi) = R_al (r, θ) := fun r θ => by
      dsimp only [R_al]; rw [hr_hat_per]
    have hΘ_al_per : ∀ r θ : ℝ, Θ_al (r, θ + 2 * Real.pi) = Θ_al (r, θ) + 2 * Real.pi := fun r θ => by
      dsimp only [Θ_al]; rw [hφ_hat_per]; ring
    have hΨ_polar_per : ∀ r θ : ℝ, Ψ_polar (r, θ + 2 * Real.pi) = Ψ_polar (r, θ) := fun r θ => by
      dsimp only [Ψ_polar, P_pol, G_col]
      rw [hR_al_per, hΘ_al_per, Real.cos_add_two_pi, Real.sin_add_two_pi]

    have hΨ_core : ∀ z ∈ rbgClosedDisk2 r₁, Ψ_col z = z := by
      intro z hz
      have hz_cl : z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 := hz
      by_cases hz0 : z = (0, 0)
      · subst hz0
        have hr0 : polarRadius (0, 0) = 0 := by simp [polarRadius]
        have hb0 : β_col 0 = 0 := hβ_zero 0 (by linarith)
        simp [Ψ_col, Ψ_polar, P_pol, G_col, R_al, hr0, hb0]
      · have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
          by_contra hle; apply hz0; ext <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        let r := polarRadius z
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
        have hr_le : r ≤ r₁ := by
          have hs := Real.sqrt_le_sqrt hz_cl
          rwa [Real.sqrt_sq (by linarith : 0 ≤ r₁)] at hs
        have hr_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (le_of_lt hz_pos)).symm
        have hb0 : β_col r = 0 := hβ_zero r hr_le
        change (((1 - β_col r) * r + β_col r * r_hat (polarAngle z, c₀ * (3 / 4 - r))) *
              Real.cos (polarAngle z + β_col r * φ_hat (polarAngle z, c₀ * (3 / 4 - r))),
            ((1 - β_col r) * r + β_col r * r_hat (polarAngle z, c₀ * (3 / 4 - r))) *
              Real.sin (polarAngle z + β_col r * φ_hat (polarAngle z, c₀ * (3 / 4 - r)))) = z
        rw [hb0]; simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact (polar_circle_eq z r hr_pos hr_sq).symm

    have hΨ_polar_eval : ∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ,
        Ψ_col (r * Real.cos θ, r * Real.sin θ) = Ψ_polar (r, θ) := by
      intro r hr θ
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · have hb0 : β_col 0 = 0 := hβ_zero 0 (by linarith)
        have hr0 : polarRadius (0, 0) = 0 := by simp [polarRadius]
        simp [Ψ_col, Ψ_polar, P_pol, G_col, R_al, hr0, hb0]
      · let z : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
        have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
          dsimp only [z]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
        have hrad : polarRadius z = r := by
          dsimp only [polarRadius]; rw [hz_sq, Real.sqrt_sq (le_of_lt hr_pos)]
        have hz_p := polar_circle_eq z r hr_pos hz_sq
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hcos : Real.cos (polarAngle z) = Real.cos θ :=
          mul_left_cancel₀ hr_ne (congrArg Prod.fst hz_p).symm
        have hsin : Real.sin (polarAngle z) = Real.sin θ :=
          mul_left_cancel₀ hr_ne (congrArg Prod.snd hz_p).symm
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcos hsin)
        have hp_eq : polarAngle z = θ + 2 * Real.pi * (k : ℝ) := by linarith
        change Ψ_polar (polarRadius z, polarAngle z) = Ψ_polar (r, θ)
        rw [hrad, hp_eq]
        have hper_1 := per_int_2d (fun p => (Ψ_polar (p.2, p.1)).1)
          (fun ϑ s => congrArg Prod.fst (hΨ_polar_per s ϑ)) θ r k
        have hper_2 := per_int_2d (fun p => (Ψ_polar (p.2, p.1)).2)
          (fun ϑ s => congrArg Prod.snd (hΨ_polar_per s ϑ)) θ r k
        exact Prod.ext hper_1 hper_2

    have hu_in_strip : ∀ r ∈ Set.Icc (0 : ℝ) R_ext,
        |c₀ * (3 / 4 - r)| ≤ c₀ ∧
        c₀ * (3 / 4 - r) ∈ Set.Icc (-δ_u) δ_u ∧
        c₀ * (3 / 4 - r) ∈ Set.Icc (-δ₂) δ₂ := by
      intro r hr
      have hr_hi : r ≤ 13 / 16 := by rw [← hR_ext_val]; exact hr.2
      have hdiff_abs : |3 / 4 - r| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.1]⟩
      have habs : |c₀ * (3 / 4 - r)| ≤ c₀ := by
        rw [abs_mul, abs_of_pos hc₀_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hdiff_abs (le_of_lt hc₀_pos)) (by linarith)
      have h1 : |c₀ * (3 / 4 - r)| ≤ δ_u := le_trans habs hc₀_le_δu
      have h2 : |c₀ * (3 / 4 - r)| ≤ δ₂ := le_trans h1 hδ_u_le2
      exact ⟨habs, abs_le.mp h1, abs_le.mp h2⟩

    have hΨ_collar : ∀ r ∈ Set.Ioo r_col R_ext, ∀ θ : ℝ,
        Ψ_col (r * Real.cos θ, r * Real.sin θ) = γ_pull (θ, c₀ * (3 / 4 - r)) := by
      intro r hr θ
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hu2 : c₀ * (3 / 4 - r) ∈ Set.Icc (-δ₂) δ₂ := (hu_in_strip r ⟨hr0, le_of_lt hr.2⟩).2.2
      rw [hΨ_polar_eval r hr0 θ]; dsimp only [Ψ_polar, P_pol, G_col, R_al, Θ_al]
      rw [hβ_one r (le_of_lt hr.1)]; simp only [sub_self, zero_mul, zero_add, one_mul]
      exact hrφ_rec θ (c₀ * (3 / 4 - r)) hu2

    have hOpen_r₁ : IsOpen (openDisk2 r₁) :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hD_ext_open : IsOpen D_ext :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

    have hΨ_contDiffAt : ∀ z₀ ∈ D_ext, ContDiffAt ℝ (⊤ : ℕ∞) Ψ_col z₀ := by
      intro z₀ _
      by_cases hz_in : z₀ ∈ openDisk2 r₁
      · have hev : Ψ_col =ᶠ[nhds z₀] id := by
          filter_upwards [hOpen_r₁.mem_nhds hz_in] with z hz
          have hz' : z.1 ^ 2 + z.2 ^ 2 < r₁ ^ 2 := hz
          exact hΨ_core z (le_of_lt hz')
        exact contDiffAt_id.congr_of_eventuallyEq hev
      · have hz_sq_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := by
          have : r₁ ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hz_in
          nlinarith
        have hz_ne : z₀ ≠ (0, 0) := by intro h0; rw [h0] at hz_sq_pos; norm_num at hz_sq_pos
        obtain ⟨θ_loc, hθ_cd, hθ_ev⟩ := polarAngle_local_chart z₀ hz_ne
        have hrad_cd : ContDiffAt ℝ (⊤ : ℕ∞) polarRadius z₀ :=
          ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt (ne_of_gt hz_sq_pos)
        let Ψ_loc : ℝ × ℝ → ℝ × ℝ := fun z => Ψ_polar (polarRadius z, θ_loc z)
        have hΨ_loc_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_loc z₀ :=
          hΨ_polar_sm.contDiffAt.comp z₀ (hrad_cd.prodMk hθ_cd)
        have hev : Ψ_col =ᶠ[nhds z₀] Ψ_loc := by
          filter_upwards [hθ_ev] with z hz
          dsimp only [Ψ_col, Ψ_loc]
          rcases hz with h | h
          · rw [h]
          · rw [h, hΨ_polar_per]
        exact hΨ_loc_cd.congr_of_eventuallyEq hev

    have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_col D_ext :=
      hD_ext_open.contDiffOn_iff.mpr hΨ_contDiffAt

    let dR_dr : ℝ × ℝ → ℝ := fun q =>
      (1 - β_col q.1) - β_col q.1 * c₀ * r_u (q.2, c₀ * (3 / 4 - q.1)) +
        deriv β_col q.1 * (r_hat (q.2, c₀ * (3 / 4 - q.1)) - q.1)
    let dR_dθ : ℝ × ℝ → ℝ := fun q => β_col q.1 * r_θ (q.2, c₀ * (3 / 4 - q.1))
    let dΘ_dr : ℝ × ℝ → ℝ := fun q =>
      deriv β_col q.1 * φ_hat (q.2, c₀ * (3 / 4 - q.1)) -
        β_col q.1 * c₀ * φ_u (q.2, c₀ * (3 / 4 - q.1))
    let dΘ_dθ : ℝ × ℝ → ℝ := fun q => 1 + β_col q.1 * φ_θ (q.2, c₀ * (3 / 4 - q.1))

    have hdG_col : ∀ q : ℝ × ℝ,
        HasFDerivAt G_col
          ((dR_dr q • ContinuousLinearMap.fst ℝ ℝ ℝ + dR_dθ q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
           (dΘ_dr q • ContinuousLinearMap.fst ℝ ℝ ℝ + dΘ_dθ q • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      intro q
      let u_q := c₀ * (3 / 4 - q.1)
      have hβ_fd : HasFDerivAt (fun p : ℝ × ℝ => β_col p.1)
          (deriv β_col q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        HasDerivAt.comp_hasFDerivAt q ((hβ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt)
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hu_fd : HasFDerivAt (fun p : ℝ × ℝ => (p.2, c₀ * (3 / 4 - p.1)))
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
        have h2 : HasFDerivAt (fun p : ℝ × ℝ => c₀ * (3 / 4 - p.1))
            ((-c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
          have hs := (hasFDerivAt_const (3 / 4 : ℝ) q).sub (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
          convert hs.const_mul c₀ using 1
          ext <;> simp
        exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk h2
      have hrh_fd : HasFDerivAt (fun p : ℝ × ℝ => r_hat (p.2, c₀ * (3 / 4 - p.1)))
          ((-c₀ * r_u (q.2, u_q)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            r_θ (q.2, u_q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hcomp := ((hr_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp q hu_fd
        have hclm : ((-c₀ * r_u (q.2, u_q)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            r_θ (q.2, u_q) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
            (fderiv ℝ r_hat (q.2, u_q)).comp
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
          refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
          have hlin : fderiv ℝ r_hat (q.2, u_q) (y, -c₀ * x) =
              y * r_θ (q.2, u_q) + (-c₀ * x) * r_u (q.2, u_q) := by
            have hv : ((y : ℝ), -c₀ * x) = y • ((1 : ℝ), (0 : ℝ)) + (-c₀ * x) • ((0 : ℝ), (1 : ℝ)) := by
              ext <;> simp
            rw [hv, map_add, map_smul, map_smul, hru_def, hrθ_def]; simp only [smul_eq_mul]
          change -c₀ * r_u (q.2, u_q) * x + r_θ (q.2, u_q) * y = fderiv ℝ r_hat (q.2, u_q) (y, -c₀ * x)
          rw [hlin]; ring
        rw [hclm]; exact hcomp
      have hφh_fd : HasFDerivAt (fun p : ℝ × ℝ => φ_hat (p.2, c₀ * (3 / 4 - p.1)))
          ((-c₀ * φ_u (q.2, u_q)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            φ_θ (q.2, u_q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hcomp := ((hφ_hat_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp q hu_fd
        have hclm : ((-c₀ * φ_u (q.2, u_q)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            φ_θ (q.2, u_q) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
            (fderiv ℝ φ_hat (q.2, u_q)).comp
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
          refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
          have hlin : fderiv ℝ φ_hat (q.2, u_q) (y, -c₀ * x) =
              y * φ_θ (q.2, u_q) + (-c₀ * x) * φ_u (q.2, u_q) := by
            have hv : ((y : ℝ), -c₀ * x) = y • ((1 : ℝ), (0 : ℝ)) + (-c₀ * x) • ((0 : ℝ), (1 : ℝ)) := by
              ext <;> simp
            rw [hv, map_add, map_smul, map_smul, hφu_def, hφθ_def]; simp only [smul_eq_mul]
          change -c₀ * φ_u (q.2, u_q) * x + φ_θ (q.2, u_q) * y = fderiv ℝ φ_hat (q.2, u_q) (y, -c₀ * x)
          rw [hlin]; ring
        rw [hclm]; exact hcomp
      have hdR : HasFDerivAt R_al
          (dR_dr q • ContinuousLinearMap.fst ℝ ℝ ℝ + dR_dθ q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h1 := ((hasFDerivAt_const (1 : ℝ) q).sub hβ_fd).mul (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        have h2 := hβ_fd.mul hrh_fd
        convert h1.add h2 using 1
        refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
        dsimp only [dR_dr, dR_dθ, u_q]; simp; ring
      have hdΘ : HasFDerivAt Θ_al
          (dΘ_dr q • ContinuousLinearMap.fst ℝ ℝ ℝ + dΘ_dθ q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h2 := hβ_fd.mul hφh_fd
        convert (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add h2 using 1
        refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
        dsimp only [dΘ_dr, dΘ_dθ, u_q]; simp; ring
      exact hdR.prodMk hdΘ

    have hG_col_bounds : ∀ r ∈ Set.Ioo (0 : ℝ) R_ext, ∀ θ : ℝ,
        0 < R_al (r, θ) ∧
        c₀ * m_r ≤ dR_dr (r, θ) ∧
        |dR_dθ (r, θ)| ≤ M * c₀ ∧
        3 / 4 ≤ dΘ_dθ (r, θ) ∧
        |dΘ_dr (r, θ)| ≤ C_Θ * c₀ ∧
        0 < det2Linear (fderiv ℝ G_col (r, θ)) := by
      intro r hr θ
      have hr_closed : r ∈ Set.Icc (0 : ℝ) R_ext := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
      have hr_01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hr.1, by rw [hR_ext_val] at hr; linarith [hr.2]⟩
      obtain ⟨hu_abs, hu_strip, _⟩ := hu_in_strip r hr_closed
      obtain ⟨h_ru, h_rh, h_rθ, h_φh, h_φθ, h_φu⟩ := hstrip_est θ (c₀ * (3 / 4 - r)) hu_strip
      let b := β_col r
      have hb0 : 0 ≤ b := hβ_nonneg r
      have hb1 : b ≤ 1 := hβ_le_one r
      have hR_pos : 0 < R_al (r, θ) := by
        dsimp only [R_al]
        have hrh_half := hr_hat_ge_half (θ, c₀ * (3 / 4 - r))
        rcases eq_or_lt_of_le hb0 with hb_eq | hb_gt
        · change 0 < (1 - b) * r + b * r_hat (θ, c₀ * (3 / 4 - r)); rw [← hb_eq]; linarith [hr.1]
        · change 0 < (1 - b) * r + b * r_hat (θ, c₀ * (3 / 4 - r)); nlinarith [hr.1]
      have hdR_dr_ge : c₀ * m_r ≤ dR_dr (r, θ) := by
        have hbase : c₀ * m_r ≤ (1 - b) - b * c₀ * r_u (θ, c₀ * (3 / 4 - r)) := by
          have h1 : (1 - b) * (c₀ * m_r) ≤ 1 - b := mul_le_of_le_one_right (by linarith) hc₀_mr_le1
          have hcm : c₀ * m_r ≤ c₀ * (-r_u (θ, c₀ * (3 / 4 - r))) :=
            mul_le_mul_of_nonneg_left h_ru (le_of_lt hc₀_pos)
          have h2 : b * (c₀ * m_r) ≤ b * (c₀ * (-r_u (θ, c₀ * (3 / 4 - r)))) :=
            mul_le_mul_of_nonneg_left hcm hb0
          linarith
        have hterm3 : 0 ≤ deriv β_col r * (r_hat (θ, c₀ * (3 / 4 - r)) - r) := by
          by_cases h_lo : r < r₁
          · have hev : β_col =ᶠ[nhds r] (fun _ => (0 : ℝ)) := by
              filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h_lo] with s hs
              exact hβ_zero s (le_of_lt hs)
            rw [hev.deriv_eq, deriv_const, zero_mul]
          · by_cases h_hi : r_col < r
            · have hev : β_col =ᶠ[nhds r] (fun _ => (1 : ℝ)) := by
                filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h_hi] with s hs
                exact hβ_one s (le_of_lt hs)
              rw [hev.deriv_eq, deriv_const, zero_mul]
            · have hr_lo_le : r₁ ≤ r := not_lt.mp h_lo
              have hr_hi_le : r ≤ r_col := not_lt.mp h_hi
              have h34_pos : 0 < 3 / 4 - r := by linarith
              have hu_pos : |c₀ * (3 / 4 - r)| = c₀ * (3 / 4 - r) := abs_of_pos (mul_pos hc₀_pos h34_pos)
              rw [hu_pos] at h_rh
              have hMc_le : M * (c₀ * (3 / 4 - r)) ≤ (1 / 4 : ℝ) * (3 / 4 - r) := by
                have := mul_le_mul_of_nonneg_right hMc₀_le4 (le_of_lt h34_pos); linarith
              have hrh_lo : 3 / 4 - (1 / 4 : ℝ) * (3 / 4 - r) ≤ r_hat (θ, c₀ * (3 / 4 - r)) := by
                have := (abs_le.mp (le_trans h_rh hMc_le)).1; linarith
              exact mul_nonneg (hβ_deriv_nonneg r) (by linarith)
        dsimp only [dR_dr, b] at hbase ⊢; linarith
      have hdR_dθ_le : |dR_dθ (r, θ)| ≤ M * c₀ := by
        dsimp only [dR_dθ]; rw [abs_mul, abs_of_nonneg hb0]
        have h1 : |r_θ (θ, c₀ * (3 / 4 - r))| ≤ M * c₀ :=
          le_trans h_rθ (mul_le_mul_of_nonneg_left hu_abs (le_of_lt hM_pos))
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hb1) h1
      have hdΘ_dθ_ge : 3 / 4 ≤ dΘ_dθ (r, θ) := by
        dsimp only [dΘ_dθ]
        have h1 : |β_col r * φ_θ (θ, c₀ * (3 / 4 - r))| ≤ M * c₀ := by
          rw [abs_mul, abs_of_nonneg hb0]
          have h2 : |φ_θ (θ, c₀ * (3 / 4 - r))| ≤ M * c₀ :=
            le_trans h_φθ (mul_le_mul_of_nonneg_left hu_abs (le_of_lt hM_pos))
          exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hb1) h2
        have hlo := (abs_le.mp (le_trans h1 hMc₀_le4)).1; linarith
      have hdΘ_dr_le : |dΘ_dr (r, θ)| ≤ C_Θ * c₀ := by
        dsimp only [dΘ_dr]
        have h1 : |deriv β_col r * φ_hat (θ, c₀ * (3 / 4 - r))| ≤ B₁ * (M * c₀) := by
          rw [abs_mul]
          have hφ_mc : |φ_hat (θ, c₀ * (3 / 4 - r))| ≤ M * c₀ :=
            le_trans h_φh (mul_le_mul_of_nonneg_left hu_abs (le_of_lt hM_pos))
          exact mul_le_mul (hB₁_bound r hr_01) hφ_mc (abs_nonneg _) (by positivity)
        have h2 : |β_col r * c₀ * φ_u (θ, c₀ * (3 / 4 - r))| ≤ 1 * c₀ * M := by
          rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_pos hc₀_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hb1 (le_of_lt hc₀_pos)) h_φu (abs_nonneg _) (by positivity)
        have htri := abs_sub (deriv β_col r * φ_hat (θ, c₀ * (3 / 4 - r)))
          (β_col r * c₀ * φ_u (θ, c₀ * (3 / 4 - r)))
        dsimp only [C_Θ]; linarith
      have hdetG : 0 < det2Linear (fderiv ℝ G_col (r, θ)) := by
        rw [(hdG_col (r, θ)).fderiv]
        simp only [det2Linear, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          mul_one, mul_zero, add_zero, zero_add]
        have hp1 : (c₀ * m_r) * (3 / 4) ≤ dR_dr (r, θ) * dΘ_dθ (r, θ) :=
          mul_le_mul hdR_dr_ge hdΘ_dθ_ge (by norm_num) (le_trans (by positivity) hdR_dr_ge)
        have hp2 : |dR_dθ (r, θ) * dΘ_dr (r, θ)| ≤ (M * c₀) * (C_Θ * c₀) := by
          rw [abs_mul]; exact mul_le_mul hdR_dθ_le hdΘ_dr_le (abs_nonneg _) (by positivity)
        have hp3 : dR_dθ (r, θ) * dΘ_dr (r, θ) ≤ (M * c₀) * (C_Θ * c₀) := le_trans (le_abs_self _) hp2
        have hp4 : (M * c₀) * (C_Θ * c₀) ≤ (3 / 16 : ℝ) * m_r * c₀ := by
          have hm := mul_le_mul_of_nonneg_right hMCΘc₀_le (le_of_lt hc₀_pos); linarith
        have hcm_pos : 0 < c₀ * m_r := mul_pos hc₀_pos hm_r_pos
        linarith
      exact ⟨hR_pos, hdR_dr_ge, hdR_dθ_le, hdΘ_dθ_ge, hdΘ_dr_le, hdetG⟩

    have hΨ_det : ∀ z ∈ D_ext, 0 < det2Linear (fderiv ℝ Ψ_col z) := by
      intro z₀ hz₀
      by_cases hz_in : z₀ ∈ openDisk2 r₁
      · have hev : Ψ_col =ᶠ[nhds z₀] id := by
          filter_upwards [hOpen_r₁.mem_nhds hz_in] with z hz
          have hz' : z.1 ^ 2 + z.2 ^ 2 < r₁ ^ 2 := hz
          exact hΨ_core z (le_of_lt hz')
        rw [hev.fderiv_eq, fderiv_id]; simp [det2Linear]
      · have hz_sq_lo : r₁ ^ 2 ≤ z₀.1 ^ 2 + z₀.2 ^ 2 := not_lt.mp hz_in
        have hz_sq_hi : z₀.1 ^ 2 + z₀.2 ^ 2 < R_ext ^ 2 := hz₀
        have hz_sq_pos : 0 < z₀.1 ^ 2 + z₀.2 ^ 2 := by nlinarith
        let r := polarRadius z₀; let θ := polarAngle z₀
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_sq_pos
        have hr_lt : r < R_ext := by
          have hs := Real.sqrt_lt_sqrt (le_of_lt hz_sq_pos) hz_sq_hi
          have hR_nonneg : 0 ≤ R_ext := by rw [hR_ext_val]; norm_num
          rwa [Real.sqrt_sq hR_nonneg] at hs
        have hr_sq : z₀.1 ^ 2 + z₀.2 ^ 2 = r ^ 2 := (Real.sq_sqrt (le_of_lt hz_sq_pos)).symm
        have hPz : (r * Real.cos θ, r * Real.sin θ) = z₀ := (polar_circle_eq z₀ r hr_pos hr_sq).symm
        obtain ⟨hR_pos, _, _, _, _, hdetG⟩ := hG_col_bounds r ⟨hr_pos, hr_lt⟩ θ
        let U_rt : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < R_ext}
        have hU_open : IsOpen U_rt :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        exact polar_jacobian_pos Ψ_col G_col U_rt r θ z₀ hU_open ⟨hr_pos, hr_lt⟩ hPz hr_pos hR_pos
          ((hΨ_contDiffAt z₀ hz₀).differentiableAt (by simp))
          (hG_col_sm.contDiffAt.differentiableAt (by simp))
          hdetG
          (fun q hq => hΨ_polar_eval q.1 (le_of_lt hq.1) q.2)

    have hR_al_strictMono : ∀ θ : ℝ, StrictMonoOn (fun r => R_al (r, θ)) (Set.Ioo (0 : ℝ) R_ext) := by
      intro θ
      have hd_r : ∀ r ∈ Set.Ioo (0 : ℝ) R_ext, HasDerivAt (fun s => R_al (s, θ)) (dR_dr (r, θ)) r := by
        intro r _
        have h := (hdG_col (r, θ)).comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ))
        convert HasFDerivAt.comp_hasDerivAt r (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h using 1
        · ext s; rfl
        · simp
      apply strictMonoOn_of_deriv_pos (convex_Ioo 0 R_ext)
      · exact (hR_al_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      · intro r hr; rw [interior_Ioo] at hr; rw [(hd_r r hr).deriv]
        exact lt_of_lt_of_le (mul_pos hc₀_pos hm_r_pos) (hG_col_bounds r hr θ).2.1

    
    have hΨ_inj : Set.InjOn Ψ_col D_ext := by
      have hnorm_split : ∀ z ∈ D_ext, z ∉ rbgClosedDisk2 r₁ →
          r₁ ^ 2 < (Ψ_col z).1 ^ 2 + (Ψ_col z).2 ^ 2 := by
        intro z hz_ext hz_not_cl
        have hz_gt : r₁ ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hz_not_cl
        have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith
        let r := polarRadius z; let θ := polarAngle z
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
        have hr_gt : r₁ < r := by
          have hs := Real.sqrt_lt_sqrt (by positivity) hz_gt
          rwa [Real.sqrt_sq (by linarith : 0 ≤ r₁)] at hs
        have hr_lt : r < R_ext := by
          have hs := Real.sqrt_lt_sqrt (le_of_lt hz_pos) hz_ext
          rwa [Real.sqrt_sq (by rw [hR_ext_val]; norm_num)] at hs
        have hr₁_in : r₁ ∈ Set.Ioo (0 : ℝ) R_ext := ⟨by linarith, by rw [hR_ext_val]; linarith⟩
        have hr_in : r ∈ Set.Ioo (0 : ℝ) R_ext := ⟨hr_pos, hr_lt⟩
        have hR_r₁ : R_al (r₁, θ) = r₁ := by dsimp only [R_al]; rw [hβ_zero r₁ (le_refl r₁)]; ring
        have hR_gt : r₁ < R_al (r, θ) := by rw [← hR_r₁]; exact hR_al_strictMono θ hr₁_in hr_in hr_gt
        have hsq : (Ψ_col z).1 ^ 2 + (Ψ_col z).2 ^ 2 = R_al (r, θ) ^ 2 := by
          dsimp only [Ψ_col, Ψ_polar, P_pol, G_col]
          linear_combination R_al (r, θ) ^ 2 * Real.cos_sq_add_sin_sq (Θ_al (r, θ))
        rw [hsq]; nlinarith
      intro z_a hz_a z_b hz_b hEq
      by_cases ha_cl : z_a ∈ rbgClosedDisk2 r₁
      · by_cases hb_cl : z_b ∈ rbgClosedDisk2 r₁
        · rw [← hΨ_core z_a ha_cl, ← hΨ_core z_b hb_cl, hEq]
        · exfalso
          have h1 : (Ψ_col z_a).1 ^ 2 + (Ψ_col z_a).2 ^ 2 ≤ r₁ ^ 2 := by rw [hΨ_core z_a ha_cl]; exact ha_cl
          have h2 := hnorm_split z_b hz_b hb_cl
          rw [← hEq] at h2; linarith
      · by_cases hb_cl : z_b ∈ rbgClosedDisk2 r₁
        · exfalso
          have h1 : (Ψ_col z_b).1 ^ 2 + (Ψ_col z_b).2 ^ 2 ≤ r₁ ^ 2 := by rw [hΨ_core z_b hb_cl]; exact hb_cl
          have h2 := hnorm_split z_a hz_a ha_cl
          rw [hEq] at h2; linarith
        · have hza_gt : r₁ ^ 2 < z_a.1 ^ 2 + z_a.2 ^ 2 := not_le.mp ha_cl
          have hzb_gt : r₁ ^ 2 < z_b.1 ^ 2 + z_b.2 ^ 2 := not_le.mp hb_cl
          have hza_pos : 0 < z_a.1 ^ 2 + z_a.2 ^ 2 := by nlinarith
          have hzb_pos : 0 < z_b.1 ^ 2 + z_b.2 ^ 2 := by nlinarith
          let r_a := polarRadius z_a; let θ_a := polarAngle z_a
          let r_b := polarRadius z_b; let θ_b0 := polarAngle z_b
          have hra_pos : 0 < r_a := Real.sqrt_pos.mpr hza_pos
          have hrb_pos : 0 < r_b := Real.sqrt_pos.mpr hzb_pos
          have hra_lt : r_a < R_ext := by
            have hs := Real.sqrt_lt_sqrt (le_of_lt hza_pos) hz_a
            rwa [Real.sqrt_sq (by rw [hR_ext_val]; norm_num)] at hs
          have hrb_lt : r_b < R_ext := by
            have hs := Real.sqrt_lt_sqrt (le_of_lt hzb_pos) hz_b
            rwa [Real.sqrt_sq (by rw [hR_ext_val]; norm_num)] at hs
          have hra_in : r_a ∈ Set.Ioo (0 : ℝ) R_ext := ⟨hra_pos, hra_lt⟩
          have hrb_in : r_b ∈ Set.Ioo (0 : ℝ) R_ext := ⟨hrb_pos, hrb_lt⟩
          let k : ℤ := Int.floor ((θ_b0 - θ_a + Real.pi) / (2 * Real.pi))
          let θ_b : ℝ := θ_b0 - 2 * Real.pi * (k : ℝ)
          have hθ_diff_pi : |θ_b - θ_a| ≤ Real.pi := by
            have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
            have h1 : (k : ℝ) ≤ (θ_b0 - θ_a + Real.pi) / (2 * Real.pi) := Int.floor_le _
            have h2 : (θ_b0 - θ_a + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
            rw [le_div_iff₀ h2pi] at h1; rw [div_lt_iff₀ h2pi] at h2
            exact abs_le.mpr ⟨by dsimp only [θ_b]; linarith, by dsimp only [θ_b]; linarith⟩
          have hza_p : z_a = (r_a * Real.cos θ_a, r_a * Real.sin θ_a) :=
            polar_circle_eq z_a r_a hra_pos (Real.sq_sqrt (le_of_lt hza_pos)).symm
          have hzb_p0 : z_b = (r_b * Real.cos θ_b0, r_b * Real.sin θ_b0) :=
            polar_circle_eq z_b r_b hrb_pos (Real.sq_sqrt (le_of_lt hzb_pos)).symm
          have hzb_p : z_b = (r_b * Real.cos θ_b, r_b * Real.sin θ_b) := by
            have hsh : θ_b0 = θ_b + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ_b]; ring
            rw [hzb_p0, hsh, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
          have hΨ_eq : Ψ_polar (r_a, θ_a) = Ψ_polar (r_b, θ_b) := by
            rw [← hΨ_polar_eval r_a (le_of_lt hra_pos) θ_a,
                ← hΨ_polar_eval r_b (le_of_lt hrb_pos) θ_b, ← hza_p, ← hzb_p]
            exact hEq
          have hRa_pos : 0 < R_al (r_a, θ_a) := (hG_col_bounds r_a hra_in θ_a).1
          have hRb_pos : 0 < R_al (r_b, θ_b) := (hG_col_bounds r_b hrb_in θ_b).1
          have hR_sq_eq : R_al (r_a, θ_a) ^ 2 = R_al (r_b, θ_b) ^ 2 := by
            have e1 := congrArg Prod.fst hΨ_eq; have e2 := congrArg Prod.snd hΨ_eq
            dsimp only [Ψ_polar, P_pol, G_col] at e1 e2
            linear_combination
              (R_al (r_a, θ_a) * Real.cos (Θ_al (r_a, θ_a)) + R_al (r_b, θ_b) * Real.cos (Θ_al (r_b, θ_b))) * e1 +
              (R_al (r_a, θ_a) * Real.sin (Θ_al (r_a, θ_a)) + R_al (r_b, θ_b) * Real.sin (Θ_al (r_b, θ_b))) * e2 -
              R_al (r_a, θ_a) ^ 2 * Real.cos_sq_add_sin_sq (Θ_al (r_a, θ_a)) +
              R_al (r_b, θ_b) ^ 2 * Real.cos_sq_add_sin_sq (Θ_al (r_b, θ_b))
          have hR_eq : R_al (r_a, θ_a) = R_al (r_b, θ_b) := by nlinarith
          have hRa_ne : R_al (r_a, θ_a) ≠ 0 := ne_of_gt hRa_pos
          have hcosΘ : Real.cos (Θ_al (r_a, θ_a)) = Real.cos (Θ_al (r_b, θ_b)) := by
            have e1 := congrArg Prod.fst hΨ_eq; dsimp only [Ψ_polar, P_pol, G_col] at e1
            rw [← hR_eq] at e1; exact mul_left_cancel₀ hRa_ne e1
          have hsinΘ : Real.sin (Θ_al (r_a, θ_a)) = Real.sin (Θ_al (r_b, θ_b)) := by
            have e2 := congrArg Prod.snd hΨ_eq; dsimp only [Ψ_polar, P_pol, G_col] at e2
            rw [← hR_eq] at e2; exact mul_left_cancel₀ hRa_ne e2
          obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hcosΘ hsinΘ)
          have hΘ_diff_lt : |Θ_al (r_a, θ_a) - Θ_al (r_b, θ_b)| < 2 * Real.pi := by
            obtain ⟨hua_abs, hua_st, _⟩ := hu_in_strip r_a ⟨le_of_lt hra_pos, le_of_lt hra_lt⟩
            obtain ⟨hub_abs, hub_st, _⟩ := hu_in_strip r_b ⟨le_of_lt hrb_pos, le_of_lt hrb_lt⟩
            have hφa : |β_col r_a * φ_hat (θ_a, c₀ * (3 / 4 - r_a))| ≤ 1 / 4 := by
              rw [abs_mul, abs_of_nonneg (hβ_nonneg r_a)]
              have h1 := le_trans (hstrip_est θ_a _ hua_st).2.2.2.1
                (mul_le_mul_of_nonneg_left hua_abs (le_of_lt hM_pos))
              exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hβ_le_one r_a)) (le_trans h1 hMc₀_le4)
            have hφb : |β_col r_b * φ_hat (θ_b, c₀ * (3 / 4 - r_b))| ≤ 1 / 4 := by
              rw [abs_mul, abs_of_nonneg (hβ_nonneg r_b)]
              have h1 := le_trans (hstrip_est θ_b _ hub_st).2.2.2.1
                (mul_le_mul_of_nonneg_left hub_abs (le_of_lt hM_pos))
              exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hβ_le_one r_b)) (le_trans h1 hMc₀_le4)
            have hexp : Θ_al (r_a, θ_a) - Θ_al (r_b, θ_b) =
                -(θ_b - θ_a) + β_col r_a * φ_hat (θ_a, c₀ * (3 / 4 - r_a)) -
                  β_col r_b * φ_hat (θ_b, c₀ * (3 / 4 - r_b)) := by dsimp only [Θ_al]; ring
            rw [hexp]
            have ht1 := abs_sub (-(θ_b - θ_a) + β_col r_a * φ_hat (θ_a, c₀ * (3 / 4 - r_a)))
              (β_col r_b * φ_hat (θ_b, c₀ * (3 / 4 - r_b)))
            have ht2 := abs_add_le (-(θ_b - θ_a)) (β_col r_a * φ_hat (θ_a, c₀ * (3 / 4 - r_a)))
            rw [abs_neg] at ht2
            have hpi3 : 3 < Real.pi := Real.pi_gt_three
            linarith
          have hm0 : m = 0 := by
            rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hΘ_diff_lt
            have hlt1 : |(m : ℝ)| < 1 := (mul_lt_iff_lt_one_right Real.two_pi_pos).mp hΘ_diff_lt
            rw [← Int.cast_abs] at hlt1
            have : |m| < (1 : ℤ) := by exact_mod_cast hlt1
            have hnn : 0 ≤ |m| := abs_nonneg m
            have habs0 : |m| = 0 := by omega
            exact abs_eq_zero.mp habs0
          have hΘ_eq : Θ_al (r_a, θ_a) = Θ_al (r_b, θ_b) := by
            rw [hm0] at hm; simp at hm; exact sub_eq_zero.mp hm
          have hd_Θ_θ : ∀ ϑ ∈ (Set.univ : Set ℝ),
              HasDerivAt (fun s => Θ_al (r_b, s)) (dΘ_dθ (r_b, ϑ)) ϑ := by
            intro ϑ _
            have h := (hdG_col (r_b, ϑ)).comp_hasDerivAt ϑ ((hasDerivAt_const ϑ r_b).prodMk (hasDerivAt_id' ϑ))
            convert HasFDerivAt.comp_hasDerivAt ϑ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h using 1
            · ext s; rfl
            · simp
          have hd_Θ_r : ∀ r ∈ Set.Ioo (0 : ℝ) R_ext,
              HasDerivAt (fun s => Θ_al (s, θ_a)) (dΘ_dr (r, θ_a)) r := by
            intro r _
            have h := (hdG_col (r, θ_a)).comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ_a))
            convert HasFDerivAt.comp_hasDerivAt r (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h using 1
            · ext s; rfl
            · simp
          have hd_R_r : ∀ r ∈ Set.Ioo (0 : ℝ) R_ext,
              HasDerivAt (fun s => R_al (s, θ_a)) (dR_dr (r, θ_a)) r := by
            intro r _
            have h := (hdG_col (r, θ_a)).comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r θ_a))
            convert HasFDerivAt.comp_hasDerivAt r (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h using 1
            · ext s; rfl
            · simp
          have hd_R_θ : ∀ ϑ ∈ (Set.univ : Set ℝ),
              HasDerivAt (fun s => R_al (r_b, s)) (dR_dθ (r_b, ϑ)) ϑ := by
            intro ϑ _
            have h := (hdG_col (r_b, ϑ)).comp_hasDerivAt ϑ ((hasDerivAt_const ϑ r_b).prodMk (hasDerivAt_id' ϑ))
            convert HasFDerivAt.comp_hasDerivAt ϑ (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)) h using 1
            · ext s; rfl
            · simp
          have step1_lo := mvt_lower _ _ Set.univ (3 / 4) convex_univ hd_Θ_θ
            (fun ϑ _ => (hG_col_bounds r_b hrb_in ϑ).2.2.2.1) θ_a trivial θ_b trivial
          have step1_hi := mvt_upper _ _ (Set.Ioo (0 : ℝ) R_ext) (C_Θ * c₀) (convex_Ioo _ _) hd_Θ_r
            (fun r hr => (hG_col_bounds r hr θ_a).2.2.2.2.1) r_a hra_in r_b hrb_in
          have hΘ_swap : |Θ_al (r_b, θ_b) - Θ_al (r_b, θ_a)| = |Θ_al (r_b, θ_a) - Θ_al (r_a, θ_a)| := by
            rw [← hΘ_eq, abs_sub_comm]
          have step1 : (3 / 4 : ℝ) * |θ_b - θ_a| ≤ C_Θ * c₀ * |r_b - r_a| := by
            linarith [step1_lo, step1_hi, hΘ_swap]
          have step2_lo := mvt_lower _ _ (Set.Ioo (0 : ℝ) R_ext) (c₀ * m_r) (convex_Ioo _ _) hd_R_r
            (fun r hr => (hG_col_bounds r hr θ_a).2.1) r_a hra_in r_b hrb_in
          have step2_hi := mvt_upper _ _ Set.univ (M * c₀) convex_univ hd_R_θ
            (fun ϑ _ => (hG_col_bounds r_b hrb_in ϑ).2.2.1) θ_a trivial θ_b trivial
          have hR_swap : |R_al (r_b, θ_a) - R_al (r_a, θ_a)| = |R_al (r_b, θ_b) - R_al (r_b, θ_a)| := by
            rw [← hR_eq, abs_sub_comm]
          have step2 : c₀ * m_r * |r_b - r_a| ≤ M * c₀ * |θ_b - θ_a| := by
            linarith [step2_lo, step2_hi, hR_swap]
          have hcomb1 : (3 / 4 : ℝ) * (c₀ * m_r * |r_b - r_a|) ≤
              M * c₀ * ((3 / 4 : ℝ) * |θ_b - θ_a|) := by linarith [step2]
          have hcomb2 : M * c₀ * ((3 / 4 : ℝ) * |θ_b - θ_a|) ≤
              (M * C_Θ * c₀) * (c₀ * |r_b - r_a|) := by
            have hm := mul_le_mul_of_nonneg_left step1
              (mul_nonneg (le_of_lt hM_pos) (le_of_lt hc₀_pos))
            linarith
          have hcomb3 : (M * C_Θ * c₀) * (c₀ * |r_b - r_a|) ≤
              (3 / 16 : ℝ) * (c₀ * m_r * |r_b - r_a|) := by
            have hm := mul_le_mul_of_nonneg_right hMCΘc₀_le
              (mul_nonneg (le_of_lt hc₀_pos) (abs_nonneg (r_b - r_a)))
            linarith
          have hr_abs_zero : |r_b - r_a| = 0 := by
            have hchain : (3 / 4 : ℝ) * (c₀ * m_r * |r_b - r_a|) ≤
                (3 / 16 : ℝ) * (c₀ * m_r * |r_b - r_a|) :=
              le_trans hcomb1 (le_trans hcomb2 hcomb3)
            have hprod_le0 : c₀ * m_r * |r_b - r_a| ≤ 0 := by linarith
            have hprod_ge0 : 0 ≤ c₀ * m_r * |r_b - r_a| :=
              mul_nonneg (mul_pos hc₀_pos hm_r_pos).le (abs_nonneg _)
            have hprod0 : (c₀ * m_r) * |r_b - r_a| = 0 := le_antisymm hprod_le0 hprod_ge0
            exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (mul_pos hc₀_pos hm_r_pos))
          have hr_eq : r_a = r_b := (sub_eq_zero.mp (abs_eq_zero.mp hr_abs_zero)).symm
          rw [hr_eq, sub_self, abs_zero, mul_zero] at step1
          have hθ_abs_zero : |θ_b - θ_a| = 0 := le_antisymm (by linarith) (abs_nonneg _)
          have hθ_eq : θ_a = θ_b := (sub_eq_zero.mp (abs_eq_zero.mp hθ_abs_zero)).symm
          rw [hza_p, hzb_p, hr_eq, hθ_eq]

    
    have hΨ_bdry34 : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = (3 / 4 : ℝ) ^ 2 → Ψ_col z = z := by
      intro z hz
      have hrad : polarRadius z = 3 / 4 := by
        dsimp only [polarRadius]; rw [hz, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      have hb1 : β_col (3 / 4) = 1 := hβ_one (3 / 4) (le_of_lt hr_col_lt)
      have hu0 : c₀ * (3 / 4 - 3 / 4) = 0 := by ring
      dsimp only [Ψ_col, Ψ_polar, P_pol, G_col, R_al, Θ_al]
      rw [hrad, hb1, hu0, hr_hat_0, hφ_hat_0]
      simp only [sub_self, zero_mul, zero_add, one_mul, mul_zero, add_zero]
      exact (polar_circle_eq z (3 / 4) (by norm_num) hz).symm

    have hΨ_maps_open34 : ∀ z ∈ openDisk2 (3 / 4), Ψ_col z ∈ openDisk2 (3 / 4) := by
      intro z hz
      by_cases hz_cl : z ∈ rbgClosedDisk2 r₁
      · rw [hΨ_core z hz_cl]
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2 := hz_cl
        show z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2; nlinarith
      · have hz_gt : r₁ ^ 2 < z.1 ^ 2 + z.2 ^ 2 := not_le.mp hz_cl
        have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith
        let r := polarRadius z; let θ := polarAngle z
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
        have hr_lt34 : r < 3 / 4 := by
          have hs := Real.sqrt_lt_sqrt (le_of_lt hz_pos) hz
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hs
        have hr_in : r ∈ Set.Ioo (0 : ℝ) R_ext := ⟨hr_pos, by rw [hR_ext_val]; linarith⟩
        have h34_in : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) R_ext := ⟨by norm_num, by rw [hR_ext_val]; norm_num⟩
        have hR_34 : R_al (3 / 4, θ) = 3 / 4 := by
          have hu0 : c₀ * (3 / 4 - 3 / 4) = 0 := by ring
          dsimp only [R_al]; rw [hβ_one (3 / 4) (le_of_lt hr_col_lt), hu0, hr_hat_0]; ring
        have hR_lt : R_al (r, θ) < 3 / 4 := by rw [← hR_34]; exact hR_al_strictMono θ hr_in h34_in hr_lt34
        have hR_pos : 0 < R_al (r, θ) := (hG_col_bounds r hr_in θ).1
        show (Ψ_col z).1 ^ 2 + (Ψ_col z).2 ^ 2 < (3 / 4 : ℝ) ^ 2
        have hsq : (Ψ_col z).1 ^ 2 + (Ψ_col z).2 ^ 2 = R_al (r, θ) ^ 2 := by
          dsimp only [Ψ_col, Ψ_polar, P_pol, G_col]
          linear_combination R_al (r, θ) ^ 2 * Real.cos_sq_add_sin_sq (Θ_al (r, θ))
        rw [hsq]; nlinarith

    have hΨ_img34 : Ψ_col '' rbgClosedDisk2 (3 / 4) = rbgClosedDisk2 (3 / 4) := by
      let U₀ : Set (ℝ × ℝ) := Ψ_col '' openDisk2 (3 / 4)
      let K₀ : Set (ℝ × ℝ) := Ψ_col '' rbgClosedDisk2 (3 / 4)
      have hOpen34_sub_Cl34 : openDisk2 (3 / 4) ⊆ rbgClosedDisk2 (3 / 4) := by
        intro z hz; have hz' : z.1 ^ 2 + z.2 ^ 2 < (3 / 4 : ℝ) ^ 2 := hz; exact le_of_lt hz'
      have hOpen_34 : IsOpen (openDisk2 (3 / 4)) :=
        isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hCl34_sub_Dext : rbgClosedDisk2 (3 / 4) ⊆ D_ext := by
        intro z hz; have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hz
        show z.1 ^ 2 + z.2 ^ 2 < R_ext ^ 2; rw [hR_ext_val]; nlinarith
      have hU₀_open : IsOpen U₀ := by
        rw [isOpen_iff_forall_mem_open]
        rintro w ⟨z, hz_in, rfl⟩
        have hz_ext : z ∈ D_ext := hCl34_sub_Dext (hOpen34_sub_Cl34 hz_in)
        obtain ⟨L_eq, hL_eq⟩ := hCle (fderiv ℝ Ψ_col z) (hΨ_det z hz_ext)
        have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_col z := hΨ_contDiffAt z hz_ext
        have hf' : HasFDerivAt Ψ_col (L_eq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := by
          rw [hL_eq]; exact (hf_cd.differentiableAt (by simp)).hasFDerivAt
        have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
        let φ := ContDiffAt.toOpenPartialHomeomorph Ψ_col hf_cd hf' hn
        have hz_src : z ∈ φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hf_cd hf' hn
        have hφ_coe : (φ : ℝ × ℝ → ℝ × ℝ) = Ψ_col := ContDiffAt.toOpenPartialHomeomorph_coe hf_cd hf' hn
        let S := φ.source ∩ openDisk2 (3 / 4)
        have hS_open : IsOpen S := φ.open_source.inter hOpen_34
        have hV_open : IsOpen ((φ : ℝ × ℝ → ℝ × ℝ) '' S) :=
          φ.isOpen_image_of_subset_source hS_open Set.inter_subset_left
        rw [hφ_coe] at hV_open
        exact ⟨Ψ_col '' S, Set.image_mono Set.inter_subset_right, hV_open, ⟨z, ⟨hz_src, hz_in⟩, rfl⟩⟩
      have hComp_34 : IsCompact (rbgClosedDisk2 (3 / 4)) := by
        apply IsCompact.of_isClosed_subset
          (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)))
        · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
        · intro z hz; have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hz
          exact ⟨⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩,
                 ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩⟩
      have hK₀_closed : IsClosed K₀ :=
        (hComp_34.image_of_continuousOn (hΨ_sm.continuousOn.mono hCl34_sub_Dext)).isClosed
      have hConv_34 : Convex ℝ (openDisk2 (3 / 4)) := by
        intro x hx y hy a b ha _ hab
        have hx' : x.1 ^ 2 + x.2 ^ 2 < (3 / 4 : ℝ) ^ 2 := hx
        have hy' : y.1 ^ 2 + y.2 ^ 2 < (3 / 4 : ℝ) ^ 2 := hy
        have hb_eq : b = 1 - a := by linarith
        show (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < (3 / 4 : ℝ) ^ 2
        rw [hb_eq]
        have hid : (a * x.1 + (1 - a) * y.1) ^ 2 + (a * x.2 + (1 - a) * y.2) ^ 2 =
            a * (x.1 ^ 2 + x.2 ^ 2) + (1 - a) * (y.1 ^ 2 + y.2 ^ 2) -
              a * (1 - a) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
        rw [hid]
        have ha1 : 0 ≤ 1 - a := by linarith
        have hnonneg : 0 ≤ a * (1 - a) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · nlinarith
        · nlinarith
      have hCov : openDisk2 (3 / 4) ⊆ U₀ ∪ K₀ᶜ := by
        intro w hw
        by_cases hwK : w ∈ K₀
        · left
          rcases hwK with ⟨z, hz_cl, rfl⟩
          have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hz_cl
          rcases lt_or_eq_of_le hz' with hz_lt | hz_eq
          · exact ⟨z, hz_lt, rfl⟩
          · exfalso
            have hw' : (Ψ_col z).1 ^ 2 + (Ψ_col z).2 ^ 2 < (3 / 4 : ℝ) ^ 2 := hw
            rw [hΨ_bdry34 z hz_eq, hz_eq] at hw'
            exact lt_irrefl _ hw'
        · right; exact hwK
      have hDisj : openDisk2 (3 / 4) ∩ (U₀ ∩ K₀ᶜ) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨z, hz, rfl⟩, hnk⟩
        exact hnk ⟨z, hOpen34_sub_Cl34 hz, rfl⟩
      have hOr := (isPreconnected_iff_subset_of_disjoint.mp hConv_34.isPreconnected)
        U₀ K₀ᶜ hU₀_open hK₀_closed.isOpen_compl hCov hDisj
      have hOpen_sub_U₀ : openDisk2 (3 / 4) ⊆ U₀ := by
        rcases hOr with h1 | h2
        · exact h1
        · exfalso
          have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 (3 / 4) := by
            show (0 : ℝ) ^ 2 + 0 ^ 2 < (3 / 4) ^ 2; norm_num
          have h0_cl : ((0 : ℝ), (0 : ℝ)) ∈ rbgClosedDisk2 r₁ := by
            show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r₁ ^ 2; nlinarith
          have hΨ0 : Ψ_col (0, 0) = (0, 0) := hΨ_core (0, 0) h0_cl
          exact (h2 h0_in) ⟨(0, 0), hOpen34_sub_Cl34 h0_in, hΨ0⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz_cl, rfl⟩
        have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hz_cl
        rcases lt_or_eq_of_le hz' with hz_lt | hz_eq
        · exact hOpen34_sub_Cl34 (hΨ_maps_open34 z hz_lt)
        · rw [hΨ_bdry34 z hz_eq]; exact hz_cl
      · intro w hw
        have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
        rcases lt_or_eq_of_le hw' with hw_lt | hw_eq
        · rcases hOpen_sub_U₀ hw_lt with ⟨z, hz, rfl⟩
          exact ⟨z, hOpen34_sub_Cl34 hz, rfl⟩
        · exact ⟨w, hw, hΨ_bdry34 w hw_eq⟩

    exact ⟨c₀, Ψ_col, ⟨hc₀_pos, hc₀_lt_8⟩, hΨ_sm, hΨ_inj, hΨ_det, hΨ_img34, hΨ_core, hΨ_collar⟩

  
  intro U_DB Ω_DB γ_bdry F_disk K_in _ hΩ_sub hγ_sm hγ_per hγ_inj hγ_col hF_disk hF_img hK_comp hK_int
  obtain ⟨r₀, F_inv, α, hr₀_mem, hF_inv, hLeft, hRight, hr₀_K, hα_sm, hα_pos, hα_per, hg_lift⟩ :=
    h_s3 Ω_DB γ_bdry F_disk K_in hγ_sm hγ_per hγ_inj
      (fun θ t ht => ⟨(hγ_col θ t ht).2.1, (hγ_col θ t ht).2.2.1⟩)
      hF_disk hF_img hK_comp hK_int

  let r₁ : ℝ := (r₀ + 3 / 4) / 2
  let r_col : ℝ := (r₁ + 3 / 4) / 2
  have hr₀_pos : 0 < r₀ := by linarith [hr₀_mem.1]
  have hr₀₁ : r₀ < r₁ := by dsimp only [r₁]; linarith [hr₀_mem.2]
  have hr₁_mem : r₁ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) :=
    ⟨by dsimp only [r₁]; linarith [hr₀_mem.1], by dsimp only [r₁]; linarith [hr₀_mem.2]⟩
  have hr_col_mem : r_col ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) :=
    ⟨by dsimp only [r_col, r₁]; linarith [hr₀_mem.1], by dsimp only [r_col, r₁]; linarith [hr₀_mem.2]⟩

  obtain ⟨Ψ_ang, hΨ_ang, hΨ_ang_norm, hΨ_ang_core, hΨ_ang_outer⟩ :=
    h_s4 r₀ r₁ α hr₀_pos hr₀₁ hα_sm hα_pos hα_per

  have hΨ_ang_img34 : Ψ_ang '' rbgClosedDisk2 (3 / 4) = rbgClosedDisk2 (3 / 4) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hz
      show (Ψ_ang z).1 ^ 2 + (Ψ_ang z).2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2
      rw [hΨ_ang_norm z]; exact hz'
    · intro w hw
      have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
      obtain ⟨z, hz_eq⟩ := hΨ_ang.2.1.2 w
      refine ⟨z, ?_, hz_eq⟩
      show z.1 ^ 2 + z.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2
      rw [← hΨ_ang_norm z, hz_eq]; exact hw'

  let F_disk' : ℝ × ℝ → ℝ × ℝ := F_disk ∘ Ψ_ang
  have hF_disk' : IsGlobalPosDiffeo2 F_disk' := isGlobalPosDiffeo2_comp hΨ_ang hF_disk
  obtain ⟨F_disk'_inv, hF_disk'_inv, hLeft', hRight'⟩ := global_inv F_disk' hF_disk'

  let γ_pull : ℝ × ℝ → ℝ × ℝ := F_disk'_inv ∘ γ_bdry
  have hγ_pull_sm : ContDiff ℝ (⊤ : ℕ∞) γ_pull := hF_disk'_inv.1.comp hγ_sm
  have hγ_pull_per : ∀ θ t : ℝ, γ_pull (θ + 2 * Real.pi, t) = γ_pull (θ, t) :=
    fun θ t => congrArg F_disk'_inv (hγ_per θ t)
  have hγ_pull_0 : ∀ θ : ℝ, γ_pull (θ, 0) = ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ) := by
    intro θ
    have h1 : F_disk' ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ) = γ_bdry (θ, 0) := by
      change F_disk (Ψ_ang ((3 / 4) * Real.cos θ, (3 / 4) * Real.sin θ)) = γ_bdry (θ, 0)
      rw [hΨ_ang_outer (3 / 4) (le_of_lt hr₁_mem.2) θ, ← hg_lift θ, hRight]
    have h2 := congrArg F_disk'_inv h1
    rw [hLeft'] at h2
    exact h2.symm
  have hγ_pull_det : ∀ θ : ℝ, 0 < det2Linear (fderiv ℝ γ_pull (θ, 0)) := by
    intro θ
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := ⟨by norm_num, by norm_num⟩
    have hd1 : DifferentiableAt ℝ γ_bdry (θ, 0) := hγ_sm.contDiffAt.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ F_disk'_inv (γ_bdry (θ, 0)) :=
      hF_disk'_inv.1.contDiffAt.differentiableAt (by simp)
    dsimp only [γ_pull]
    rw [fderiv_comp (θ, 0) hd2 hd1, det2Linear_comp]
    exact mul_pos (hF_disk'_inv.2.2 _) (hγ_col θ 0 h0_mem).2.1

  obtain ⟨c₀, Ψ_col, hc₀_mem, hΨ_col_sm, hΨ_col_inj, hΨ_col_det, hΨ_col_img34, hΨ_col_core, hΨ_col_collar⟩ :=
    h_s5 r₁ γ_pull hr₁_mem hγ_pull_sm hγ_pull_per hγ_pull_0 hγ_pull_det

  let F_al : ℝ × ℝ → ℝ × ℝ := F_disk' ∘ Ψ_col
  let D_ext : Set (ℝ × ℝ) := openDisk2 ((3 / 4 + 7 / 8) / 2)
  have hD_ext_open : IsOpen D_ext :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have hFal_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_al D_ext :=
    hF_disk'.1.comp_contDiffOn hΨ_col_sm
  have hFal_inj : Set.InjOn F_al D_ext :=
    hF_disk'.2.1.1.comp_injOn hΨ_col_inj
  have hFal_img34 : F_al '' rbgClosedDisk2 (3 / 4) = Ω_DB := by
    change ((F_disk ∘ Ψ_ang) ∘ Ψ_col) '' rbgClosedDisk2 (3 / 4) = Ω_DB
    rw [Set.image_comp, hΨ_col_img34, Set.image_comp, hΨ_ang_img34, hF_img]
  have hFal_Kin : ∀ p ∈ K_in, ∃ z ∈ openDisk2 r_col, F_al z = p := by
    intro p hp
    let z := F_inv p
    have hz_r₀ : z.1 ^ 2 + z.2 ^ 2 < r₀ ^ 2 := hr₀_K p hp
    have hz_rcol : z ∈ openDisk2 r_col := by
      show z.1 ^ 2 + z.2 ^ 2 < r_col ^ 2
      have : r₀ < r_col := by dsimp only [r_col, r₁]; linarith [hr₀_mem.2]
      nlinarith
    have hz_cl₀ : z ∈ rbgClosedDisk2 r₀ := le_of_lt hz_r₀
    have hz_cl₁ : z ∈ rbgClosedDisk2 r₁ := by
      show z.1 ^ 2 + z.2 ^ 2 ≤ r₁ ^ 2
      nlinarith [hr₀₁]
    refine ⟨z, hz_rcol, ?_⟩
    change F_disk (Ψ_ang (Ψ_col z)) = p
    rw [hΨ_col_core z hz_cl₁, hΨ_ang_core z hz_cl₀, hRight p]
  have hFal_collar : ∀ r ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2), ∀ θ : ℝ,
      F_al (r * Real.cos θ, r * Real.sin θ) = γ_bdry (θ, c₀ * (3 / 4 - r)) := by
    intro r hr θ
    change F_disk' (Ψ_col (r * Real.cos θ, r * Real.sin θ)) = γ_bdry (θ, c₀ * (3 / 4 - r))
    rw [hΨ_col_collar r hr θ]
    exact hRight' (γ_bdry (θ, c₀ * (3 / 4 - r)))
  have hFal_det_U : ∀ z ∈ D_ext, 0 < det2Linear (fderiv ℝ F_al z) ∧ F_al z ∈ U_DB := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hd_col : DifferentiableAt ℝ Ψ_col z :=
        (hΨ_col_sm.contDiffAt (hD_ext_open.mem_nhds hz)).differentiableAt (by simp)
      have hd_d' : DifferentiableAt ℝ F_disk' (Ψ_col z) :=
        hF_disk'.1.contDiffAt.differentiableAt (by simp)
      dsimp only [F_al]
      rw [fderiv_comp z hd_d' hd_col, det2Linear_comp]
      exact mul_pos (hF_disk'.2.2 _) (hΨ_col_det z hz)
    · rcases le_or_gt (z.1 ^ 2 + z.2 ^ 2) ((3 / 4 : ℝ) ^ 2) with hz_le | hz_gt
      · apply hΩ_sub
        rw [← hFal_img34]
        exact ⟨z, hz_le, rfl⟩
      · have hz_ext : z.1 ^ 2 + z.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2 := hz
        have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith
        let r := polarRadius z
        let θ := polarAngle z
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_pos
        have hr_gt34 : 3 / 4 < r := by
          have hs := Real.sqrt_lt_sqrt (by norm_num) hz_gt
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hs
        have hr_lt_ext : r < (3 / 4 + 7 / 8) / 2 := by
          have hs := Real.sqrt_lt_sqrt (le_of_lt hz_pos) hz_ext
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (3 / 4 + 7 / 8) / 2)] at hs
        have hz_p : z = (r * Real.cos θ, r * Real.sin θ) :=
          polar_circle_eq z r hr_pos (Real.sq_sqrt (le_of_lt hz_pos)).symm
        have hr_mem : r ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2) :=
          ⟨lt_trans hr_col_mem.2 hr_gt34, hr_lt_ext⟩
        rw [hz_p, hFal_collar r hr_mem θ]
        have ht_mem : c₀ * (3 / 4 - r) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := by
          have hdiff_lo : -1 / 16 < 3 / 4 - r := by linarith
          have hdiff_hi : 3 / 4 - r < 0 := by linarith
          refine ⟨?_, ?_⟩
          · nlinarith [hc₀_mem.1, hc₀_mem.2]
          · nlinarith [hc₀_mem.1]
        exact (hγ_col θ (c₀ * (3 / 4 - r)) ht_mem).1

  exact ⟨r_col, c₀, F_al, hr_col_mem, hc₀_mem, hFal_sm, hFal_inj,
    hFal_det_U, hFal_img34, hFal_Kin, hFal_collar⟩


theorem rbg_planar_dogbone_disk_diffeo : ∀ (U_DB Ω_DB : Set (ℝ × ℝ))
      (R_R R_L R_bulb : ℝ → ℝ) (γ_bdry : ℝ × ℝ → ℝ × ℝ),
      IsPlanarDogBoneSpec U_DB Ω_DB R_R R_L R_bulb γ_bdry →
      ∀ K_in : Set (ℝ × ℝ), IsCompact K_in → K_in ⊆ interior Ω_DB →
      ∃ (r_col c₀ : ℝ) (F_al : ℝ × ℝ → ℝ × ℝ),
        r_col ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) ∧
        c₀ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) F_al (openDisk2 ((3 / 4 + 7 / 8) / 2)) ∧
        Set.InjOn F_al (openDisk2 ((3 / 4 + 7 / 8) / 2)) ∧
        (∀ z ∈ openDisk2 ((3 / 4 + 7 / 8) / 2),
          0 < det2Linear (fderiv ℝ F_al z) ∧ F_al z ∈ U_DB) ∧
        F_al '' rbgClosedDisk2 (3 / 4) = Ω_DB ∧
        (∀ p ∈ K_in, ∃ z ∈ openDisk2 r_col, F_al z = p) ∧
        (∀ r ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2), ∀ θ : ℝ,
          F_al (r * Real.cos θ, r * Real.sin θ) = γ_bdry (θ, c₀ * (3 / 4 - r))) :=
by
  intro U_DB Ω_DB R_R R_L R_bulb γ_bdry hSpec K_in hKin_comp hKin_int
  have det2Linear_comp :
      ∀ (L₁ L₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        det2Linear (L₂.comp L₁) = det2Linear L₂ * det2Linear L₁ := by
    intro L₁ L₂
    have hdecomp : ∀ p : ℝ × ℝ, p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      intro p
      ext <;> simp
    have h10 : L₂ (L₁ (1, 0)) = (L₁ (1, 0)).1 • L₂ (1, 0) + (L₁ (1, 0)).2 • L₂ (0, 1) := by
      conv_lhs => rw [hdecomp (L₁ (1, 0))]
      rw [map_add, map_smul, map_smul]
    have h01 : L₂ (L₁ (0, 1)) = (L₁ (0, 1)).1 • L₂ (1, 0) + (L₁ (0, 1)).2 • L₂ (0, 1) := by
      conv_lhs => rw [hdecomp (L₁ (0, 1))]
      rw [map_add, map_smul, map_smul]
    simp only [det2Linear, ContinuousLinearMap.comp_apply, h10, h01,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have isGlobalPosDiffeo2_comp :
      ∀ {F G : ℝ × ℝ → ℝ × ℝ},
        IsGlobalPosDiffeo2 F → IsGlobalPosDiffeo2 G → IsGlobalPosDiffeo2 (G ∘ F) := by
    rintro F G ⟨hF_sm, hF_bij, hF_det⟩ ⟨hG_sm, hG_bij, hG_det⟩
    refine ⟨hG_sm.comp hF_sm, hG_bij.comp hF_bij, fun z => ?_⟩
    have hdF : DifferentiableAt ℝ F z :=
      hF_sm.contDiffAt.differentiableAt (by simp)
    have hdG : DifferentiableAt ℝ G (F z) :=
      hG_sm.contDiffAt.differentiableAt (by simp)
    rw [fderiv_comp z hdG hdF, det2Linear_comp]
    exact mul_pos (hG_det (F z)) (hF_det z)
  obtain ⟨Φ_DB, R_R0, R_L0, R_bulb0, hΦ, hProf0, hΦ_img⟩ :=
    rbg_model_dogbone_global_diffeo
  obtain ⟨R_R_eff, R_L_eff, hProf1, hΩ_eq⟩ :=
    rbg_effective_waist_profiles_smooth U_DB Ω_DB R_R R_L R_bulb γ_bdry hSpec
  obtain ⟨hU_open, hΩ_sub, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hγ_smooth, hγ_per, hγ_inj, hγ_col⟩ := hSpec
  obtain ⟨W_all, hW, hW_img⟩ :=
    rbg_dogbone_profiles_isotopy R_R0 R_L0 R_bulb0 R_R_eff R_L_eff R_bulb hProf0 hProf1
  let F_disk : ℝ × ℝ → ℝ × ℝ := W_all ∘ Φ_DB
  have hF_disk_diffeo : IsGlobalPosDiffeo2 F_disk :=
    isGlobalPosDiffeo2_comp hΦ hW
  have hF_disk_img : F_disk '' rbgClosedDisk2 (3 / 4) = Ω_DB := by
    change (W_all ∘ Φ_DB) '' rbgClosedDisk2 (3 / 4) = Ω_DB
    rw [Set.image_comp, hΦ_img, hW_img, ← hΩ_eq]
  exact rbg_disk_collar_mvt_alignment U_DB Ω_DB γ_bdry F_disk K_in
    hU_open hΩ_sub hγ_smooth hγ_per hγ_inj hγ_col
    hF_disk_diffeo hF_disk_img hKin_comp hKin_int


theorem rbg_half4_open_and_lobe_chart_inv : IsOpen rbgHalf4 ∧
    ∀ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
      IsOpen V →
      ContDiffOn ℝ (⊤ : ℕ∞) ψ V →
      Set.BijOn ψ V (openDisk2 (7 / 4)) →
      (∀ z ∈ V, DifferentiableAt ℝ ψ z ∧ Function.Bijective (fderiv ℝ ψ z)) →
      ∃ g : ℝ × ℝ → ℝ × ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g (openDisk2 (7 / 4)) ∧
        Set.BijOn g (openDisk2 (7 / 4)) V ∧
        (∀ z ∈ V, g (ψ z) = z) ∧
        (∀ u ∈ openDisk2 (7 / 4), ψ (g u) = u) ∧
        (∀ u ∈ openDisk2 (7 / 4), DifferentiableAt ℝ g u ∧ Function.Bijective (fderiv ℝ g u)) ∧
        IsClosed {z ∈ V | ψ z ∈ rbgClosedDisk2 (3 / 2)} :=
by
  refine ⟨?_, ?_⟩
  · have hDisk_comp : IsCompact disk2 := by
      apply IsCompact.of_isClosed_subset
        (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)))
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro u hu
        have hu' : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
        refine ⟨⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩,
                ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩⟩
    let D_bowl : (R3 × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
      (p.1.1 0 - p.2.1) ^ 2 + (p.1.1 1 - p.2.2) ^ 2 + (p.1.1 2) ^ 2 +
        (p.1.2 + 64 * (1 - p.2.1 ^ 2 - p.2.2 ^ 2)) ^ 2
    let N_bowl : Set ((R3 × ℝ) × (ℝ × ℝ)) := {p | (1 / 256 : ℝ) < D_bowl p}
    have hc0 : Continuous (fun x : R3 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have hc1 : Continuous (fun x : R3 => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc2 : Continuous (fun x : R3 => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hq1 : Continuous (fun p : (R3 × ℝ) × (ℝ × ℝ) => p.1.1) := continuous_fst.comp continuous_fst
    have hq2 : Continuous (fun p : (R3 × ℝ) × (ℝ × ℝ) => p.1.2) := continuous_snd.comp continuous_fst
    have hu1 : Continuous (fun p : (R3 × ℝ) × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
    have hu2 : Continuous (fun p : (R3 × ℝ) × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
    have hCont_D : Continuous D_bowl :=
      ((((hc0.comp hq1).sub hu1).pow 2).add (((hc1.comp hq1).sub hu2).pow 2)).add
        ((hc2.comp hq1).pow 2) |>.add
        ((hq2.add (continuous_const.mul ((continuous_const.sub (hu1.pow 2)).sub (hu2.pow 2)))).pow 2)
    have hN_open : IsOpen N_bowl := isOpen_lt continuous_const hCont_D
    rw [isOpen_iff_forall_mem_open]
    intro q₀ hq₀
    have hSlice : ({q₀} : Set (R3 × ℝ)) ×ˢ disk2 ⊆ N_bowl := by
      rintro ⟨q, u⟩ ⟨hq, hu⟩
      have hq_eq : q = q₀ := hq
      rw [hq_eq]
      exact hq₀.2 u hu
    obtain ⟨U, V_u, hU_open, _, hq₀_U, hDisk_Vu, hProd_N⟩ :=
      generalized_tube_lemma isCompact_singleton hDisk_comp hN_open hSlice
    refine ⟨U ∩ {q : R3 × ℝ | q.2 < 0}, ?_,
      hU_open.inter (isOpen_lt continuous_snd continuous_const),
      ⟨hq₀_U (Set.mem_singleton q₀), hq₀.1⟩⟩
    intro q ⟨hqU, hq2⟩
    refine ⟨hq2, fun u hu => ?_⟩
    have h_mem : (q, u) ∈ N_bowl := hProd_N ⟨hqU, hDisk_Vu hu⟩
    exact h_mem
  · intro V ψ hV_open hψ_sm hψ_bij hψ_reg
    let g : ℝ × ℝ → ℝ × ℝ := Function.invFunOn ψ V
    have h_inv : Set.InvOn g ψ V (openDisk2 (7 / 4)) := hψ_bij.invOn_invFunOn
    have hg_left : ∀ z ∈ V, g (ψ z) = z := h_inv.1
    have hg_right : ∀ u ∈ openDisk2 (7 / 4), ψ (g u) = u := h_inv.2
    have hg_maps : Set.MapsTo g (openDisk2 (7 / 4)) V := hψ_bij.surjOn.mapsTo_invFunOn
    have hg_bij : Set.BijOn g (openDisk2 (7 / 4)) V :=
      h_inv.symm.bijOn hg_maps hψ_bij.mapsTo
    have hD74_open : IsOpen (openDisk2 (7 / 4)) :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hg_local : ∀ u₀ ∈ openDisk2 (7 / 4),
        ContDiffAt ℝ (⊤ : ℕ∞) g u₀ ∧
        DifferentiableAt ℝ g u₀ ∧
        Function.Bijective (fderiv ℝ g u₀) := by
      intro u₀ hu₀
      let z₀ : ℝ × ℝ := g u₀
      have hz₀ : z₀ ∈ V := hg_maps hu₀
      have hψ_z₀ : ψ z₀ = u₀ := hg_right u₀ hu₀
      have hψ_at : ContDiffAt ℝ (⊤ : ℕ∞) ψ z₀ := hψ_sm.contDiffAt (hV_open.mem_nhds hz₀)
      obtain ⟨hψ_diff, hψ_bij_fd⟩ := hψ_reg z₀ hz₀
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ ψ z₀
      have hinj_ker : LinearMap.ker (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ⊥ :=
        LinearMap.ker_eq_bot.mpr hψ_bij_fd.1
      have hsurj_rng : LinearMap.range (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ⊤ :=
        LinearMap.range_eq_top.mpr hψ_bij_fd.2
      let LEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        ContinuousLinearEquiv.ofBijective L hinj_ker hsurj_rng
      have hLEquiv_coe : (LEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L :=
        ContinuousLinearEquiv.coe_ofBijective L hinj_ker hsurj_rng
      have hψ_fd : HasFDerivAt ψ (LEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z₀ := by
        rw [hLEquiv_coe]
        exact hψ_diff.hasFDerivAt
      have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
      let e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
        ContDiffAt.toOpenPartialHomeomorph ψ hψ_at hψ_fd htop_ne
      have hz₀_src : z₀ ∈ e.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source hψ_at hψ_fd htop_ne
      have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = ψ :=
        ContDiffAt.toOpenPartialHomeomorph_coe hψ_at hψ_fd htop_ne
      have he_z₀ : e z₀ = u₀ := by
        rw [he_coe, hψ_z₀]
      have hu₀_tgt : u₀ ∈ e.target := by
        rw [← he_z₀]
        exact e.map_source hz₀_src
      have he_symm_u₀ : e.symm u₀ = z₀ := by
        rw [← he_z₀]
        exact e.left_inv hz₀_src
      have he_fd_symm :
          HasFDerivAt (e : ℝ × ℝ → ℝ × ℝ) (LEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm u₀) := by
        rw [he_coe, he_symm_u₀]
        exact hψ_fd
      have he_at_symm : ContDiffAt ℝ (⊤ : ℕ∞) (e : ℝ × ℝ → ℝ × ℝ) (e.symm u₀) := by
        rw [he_coe, he_symm_u₀]
        exact hψ_at
      have he_symm_sm : ContDiffAt ℝ (⊤ : ℕ∞) e.symm u₀ :=
        e.contDiffAt_symm hu₀_tgt he_fd_symm he_at_symm
      let W_u : Set (ℝ × ℝ) := e.target ∩ e.symm ⁻¹' V
      have hWu_open : IsOpen W_u := e.isOpen_inter_preimage_symm hV_open
      have hu₀_Wu : u₀ ∈ W_u := by
        refine ⟨hu₀_tgt, ?_⟩
        show e.symm u₀ ∈ V
        rw [he_symm_u₀]
        exact hz₀
      have h_ev : g =ᶠ[nhds u₀] e.symm := by
        refine Filter.eventuallyEq_of_mem (hWu_open.mem_nhds hu₀_Wu) ?_
        intro u ⟨hu_tgt, hu_pre⟩
        have hψ_esymm : ψ (e.symm u) = u := by
          rw [← he_coe]
          exact e.right_inv hu_tgt
        calc g u = g (ψ (e.symm u)) := by rw [hψ_esymm]
          _ = e.symm u := hg_left (e.symm u) hu_pre
      have hg_at : ContDiffAt ℝ (⊤ : ℕ∞) g u₀ := he_symm_sm.congr_of_eventuallyEq h_ev
      have h_ev_id : ∀ᶠ u in nhds u₀, ψ (g u) = u :=
        Filter.eventually_of_mem (hD74_open.mem_nhds hu₀) (fun u hu => hg_right u hu)
      have hg_fd : HasFDerivAt g (LEquiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) u₀ :=
        HasFDerivAt.of_local_left_inverse hg_at.continuousAt hψ_fd h_ev_id
      refine ⟨hg_at, hg_fd.differentiableAt, ?_⟩
      rw [hg_fd.fderiv]
      exact LEquiv.symm.bijective
    have hg_sm : ContDiffOn ℝ (⊤ : ℕ∞) g (openDisk2 (7 / 4)) :=
      hD74_open.contDiffOn_iff.mpr (fun u hu => (hg_local u hu).1)
    have hSub32 : rbgClosedDisk2 (3 / 2) ⊆ openDisk2 (7 / 4) := by
      intro u hu
      have hu' : u.1 ^ 2 + u.2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := hu
      show u.1 ^ 2 + u.2 ^ 2 < (7 / 4 : ℝ) ^ 2
      linarith
    have hEq_mid : {z ∈ V | ψ z ∈ rbgClosedDisk2 (3 / 2)} = g '' rbgClosedDisk2 (3 / 2) := by
      ext z
      constructor
      · rintro ⟨hzV, hψz⟩
        exact ⟨ψ z, hψz, hg_left z hzV⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hg_maps (hSub32 hu), by rw [hg_right u (hSub32 hu)]; exact hu⟩
    have hComp32 : IsCompact (rbgClosedDisk2 (3 / 2)) := by
      apply IsCompact.of_isClosed_subset
        (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Set.prod (Set.Icc (-3 / 2 : ℝ) (3 / 2)) (Set.Icc (-3 / 2 : ℝ) (3 / 2))))
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro u hu
        have hu' : u.1 ^ 2 + u.2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := hu
        refine ⟨⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩,
                ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩⟩
    have hClosed_mid : IsClosed {z ∈ V | ψ z ∈ rbgClosedDisk2 (3 / 2)} := by
      rw [hEq_mid]
      exact (hComp32.image_of_continuousOn (hg_sm.continuousOn.mono hSub32)).isClosed
    exact ⟨g, hg_sm, hg_bij, hg_left, hg_right,
      fun u hu => ⟨(hg_local u hu).2.1, (hg_local u hu).2.2⟩, hClosed_mid⟩


theorem rbg_gluing_elbow_A_annulus_diffeo : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 512),
      let domA : Set ((ℝ × ℝ) × ℝ) :=
        Set.prod {u : ℝ × ℝ | 1 < u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 < (7 / 4 : ℝ) ^ 2}
          (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
      ∃ Ψ_elbA : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) Ψ_elbA domA ∧
        Set.InjOn Ψ_elbA domA ∧
        (∀ q ∈ domA, DifferentiableAt ℝ Ψ_elbA q ∧ Function.Bijective (fderiv ℝ Ψ_elbA q)) ∧
        (∀ q ∈ domA,
          1 < (Ψ_elbA q).1.1 ^ 2 + (Ψ_elbA q).1.2 ^ 2 ∧
          (Ψ_elbA q).1.1 ^ 2 + (Ψ_elbA q).1.2 ^ 2 < (7 / 4 : ℝ) ^ 2 ∧
          (Ψ_elbA q).2 ∈ Set.Ioo (-1 : ℝ) 0) ∧
        (∀ r₁ ∈ Set.Ioo (1 : ℝ) (6 / 5), ∀ α : ℝ, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          let r_eff := 6 / 5 + 4 * η * w₁
          r_eff ∈ Set.Ioo (1 : ℝ) (7 / 4) ∧
          Ψ_elbA ((r₁ * Real.cos α, r₁ * Real.sin α), w₁) =
            ((r_eff * Real.cos α, r_eff * Real.sin α), 1 - r₁)) ∧
        (∀ u : ℝ × ℝ,
          (3 / 2 : ℝ) ^ 2 < u.1 ^ 2 + u.2 ^ 2 →
          u.1 ^ 2 + u.2 ^ 2 < (7 / 4 : ℝ) ^ 2 →
          ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            Ψ_elbA (u, w₁) = (u, -1 / 2 + η * w₁)) :=
by
  
  have h_ramp : ∃ τ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) τ ∧
      Monotone τ ∧
      (∀ x : ℝ, x ≤ 0 → τ x = 0 ∧ deriv τ x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → τ x = 1 ∧ deriv τ x = 0) ∧
      (∀ x : ℝ, 0 ≤ τ x ∧ τ x ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ deriv τ x ∧ deriv τ x ≤ 8 / 7) ∧
      1 / 5 ≤ τ (1 / 3) ∧
      τ (2 / 3) ≤ 4 / 5 := by
    let g₀ : ℝ → ℝ := fun u => Real.smoothTransition u - Real.smoothTransition (u - 7)
    let J₇ : ℝ → ℝ := fun y => (1 / 7 : ℝ) * ∫ u in (0 : ℝ)..y, g₀ u
    let τ : ℝ → ℝ := fun x => J₇ (8 * x)
    have hg₀_sm : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
      Real.smoothTransition.contDiff.sub
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    have hg₀_cont : Continuous g₀ := hg₀_sm.continuous
    have hg₀_nonneg : ∀ u : ℝ, 0 ≤ g₀ u := fun u =>
      sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
    have hg₀_le_one : ∀ u : ℝ, g₀ u ≤ 1 := fun u => by
      have h1 := Real.smoothTransition.le_one u
      have h2 := Real.smoothTransition.nonneg (u - 7)
      linarith
    have hg₀_nonpos : ∀ u : ℝ, u ≤ 0 → g₀ u = 0 := fun u hu => by
      dsimp only [g₀]
      rw [Real.smoothTransition.zero_of_nonpos hu,
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
    have hg₀_ge8 : ∀ u : ℝ, 8 ≤ u → g₀ u = 0 := fun u hu => by
      dsimp only [g₀]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    have hg₀_plat : ∀ u : ℝ, 1 ≤ u → u ≤ 7 → g₀ u = 1 := fun u hu1 hu7 => by
      dsimp only [g₀]
      rw [Real.smoothTransition.one_of_one_le hu1,
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    have hJ₇_hd : ∀ y : ℝ, HasDerivAt J₇ ((1 / 7 : ℝ) * g₀ y) y := fun y =>
      (intervalIntegral.integral_hasDerivAt_right
        (hg₀_cont.intervalIntegrable 0 y)
        (hg₀_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds y))
        hg₀_cont.continuousAt).const_mul (1 / 7 : ℝ)
    have hJ₇_diff : Differentiable ℝ J₇ := fun y => (hJ₇_hd y).differentiableAt
    have hJ₇_sm : ContDiff ℝ (⊤ : ℕ∞) J₇ := by
      have hderiv : deriv J₇ = fun y => (1 / 7 : ℝ) * g₀ y :=
        funext fun y => (hJ₇_hd y).deriv
      rw [contDiff_infty]
      intro m
      cases m with
      | zero => exact contDiff_zero.mpr hJ₇_diff.continuous
      | succ k =>
          change ContDiff ℝ ((k : WithTop ℕ∞) + 1) J₇
          rw [contDiff_succ_iff_deriv]
          refine ⟨hJ₇_diff, by simp, ?_⟩
          rw [hderiv]
          exact contDiff_const.mul (hg₀_sm.of_le (by simp))
    have hτ_sm : ContDiff ℝ (⊤ : ℕ∞) τ := hJ₇_sm.comp (contDiff_const.mul contDiff_id)
    have hτ_hd : ∀ x : ℝ, HasDerivAt τ ((8 / 7 : ℝ) * g₀ (8 * x)) x := by
      intro x
      have hx : HasDerivAt (fun y : ℝ => 8 * y) 8 x := by
        simpa using (hasDerivAt_id x).const_mul (8 : ℝ)
      have h : HasDerivAt τ ((1 / 7 : ℝ) * g₀ (8 * x) * 8) x :=
        (hJ₇_hd (8 * x)).comp x hx
      exact h.congr_deriv (by ring)
    have hτ_deriv : ∀ x : ℝ, deriv τ x = (8 / 7 : ℝ) * g₀ (8 * x) :=
      fun x => (hτ_hd x).deriv
    have hJ₇_mono : Monotone J₇ :=
      monotone_of_deriv_nonneg hJ₇_diff (fun y => by
        rw [(hJ₇_hd y).deriv]
        nlinarith [hg₀_nonneg y])
    have hτ_mono : Monotone τ := fun a b hab => hJ₇_mono (by linarith)
    have hJ₇_nonpos : ∀ y : ℝ, y ≤ 0 → J₇ y = 0 := by
      intro y hy
      have hc : (∫ u in (0 : ℝ)..y, g₀ u) = ∫ _u in (0 : ℝ)..y, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_ge hy] at hu
        exact hg₀_nonpos u hu.2
      dsimp only [J₇]
      rw [hc, intervalIntegral.integral_zero, mul_zero]
    have h_int8 : (∫ u in (0 : ℝ)..8, g₀ u) = 7 := by
      have hθ_cont : Continuous Real.smoothTransition :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous
      have hθ7_cont : Continuous (fun u : ℝ => Real.smoothTransition (u - 7)) :=
        hθ_cont.comp (continuous_id.sub continuous_const)
      have h_sub : (∫ u in (0 : ℝ)..8, g₀ u) =
          (∫ u in (0 : ℝ)..8, Real.smoothTransition u) -
          (∫ u in (0 : ℝ)..8, Real.smoothTransition (u - 7)) :=
        intervalIntegral.integral_sub
          (hθ_cont.intervalIntegrable 0 8) (hθ7_cont.intervalIntegrable 0 8)
      have h_shift : (∫ u in (0 : ℝ)..8, Real.smoothTransition (u - 7)) =
          ∫ u in (-7 : ℝ)..1, Real.smoothTransition u := by
        rw [intervalIntegral.integral_comp_sub_right]
        norm_num
      have h_sp1 : (∫ u in (0 : ℝ)..8, Real.smoothTransition u) =
          (∫ u in (0 : ℝ)..1, Real.smoothTransition u) +
          (∫ u in (1 : ℝ)..8, Real.smoothTransition u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hθ_cont.intervalIntegrable 0 1) (hθ_cont.intervalIntegrable 1 8)).symm
      have h_18 : (∫ u in (1 : ℝ)..8, Real.smoothTransition u) = 7 := by
        have hc : (∫ u in (1 : ℝ)..8, Real.smoothTransition u) =
            ∫ _u in (1 : ℝ)..8, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le (by norm_num)] at hu
          exact Real.smoothTransition.one_of_one_le hu.1
        rw [hc]
        simp [intervalIntegral.integral_const]
        norm_num
      have h_sp2 : (∫ u in (-7 : ℝ)..1, Real.smoothTransition u) =
          (∫ u in (-7 : ℝ)..0, Real.smoothTransition u) +
          (∫ u in (0 : ℝ)..1, Real.smoothTransition u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hθ_cont.intervalIntegrable (-7) 0) (hθ_cont.intervalIntegrable 0 1)).symm
      have h_n70 : (∫ u in (-7 : ℝ)..0, Real.smoothTransition u) = 0 := by
        have hc : (∫ u in (-7 : ℝ)..0, Real.smoothTransition u) =
            ∫ _u in (-7 : ℝ)..0, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le (by norm_num)] at hu
          exact Real.smoothTransition.zero_of_nonpos hu.2
        rw [hc, intervalIntegral.integral_zero]
      linarith
    have hJ₇_ge8 : ∀ y : ℝ, 8 ≤ y → J₇ y = 1 := by
      intro y hy
      have h_adj : (∫ u in (0 : ℝ)..y, g₀ u) =
          (∫ u in (0 : ℝ)..8, g₀ u) + (∫ u in (8 : ℝ)..y, g₀ u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg₀_cont.intervalIntegrable 0 8) (hg₀_cont.intervalIntegrable 8 y)).symm
      have h_tail : (∫ u in (8 : ℝ)..y, g₀ u) = 0 := by
        have hc : (∫ u in (8 : ℝ)..y, g₀ u) = ∫ _u in (8 : ℝ)..y, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le hy] at hu
          exact hg₀_ge8 u hu.1
        rw [hc, intervalIntegral.integral_zero]
      dsimp only [J₇]
      rw [h_adj, h_int8, h_tail]
      norm_num
    have hτ_le0 : ∀ x : ℝ, x ≤ 0 → τ x = 0 ∧ deriv τ x = 0 := by
      intro x hx
      refine ⟨hJ₇_nonpos (8 * x) (by linarith), ?_⟩
      rw [hτ_deriv x, hg₀_nonpos (8 * x) (by linarith), mul_zero]
    have hτ_ge1 : ∀ x : ℝ, 1 ≤ x → τ x = 1 ∧ deriv τ x = 0 := by
      intro x hx
      refine ⟨hJ₇_ge8 (8 * x) (by linarith), ?_⟩
      rw [hτ_deriv x, hg₀_ge8 (8 * x) (by linarith), mul_zero]
    have hτ_bounds : ∀ x : ℝ, 0 ≤ τ x ∧ τ x ≤ 1 := by
      intro x
      refine ⟨?_, ?_⟩
      · rcases le_total x 0 with hx | hx
        · rw [(hτ_le0 x hx).1]
        · calc (0 : ℝ) = τ 0 := ((hτ_le0 0 (le_refl 0)).1).symm
            _ ≤ τ x := hτ_mono hx
      · rcases le_total 1 x with hx | hx
        · rw [(hτ_ge1 x hx).1]
        · calc τ x ≤ τ 1 := hτ_mono hx
            _ = 1 := (hτ_ge1 1 (le_refl 1)).1
    have hτ_dbounds : ∀ x : ℝ, 0 ≤ deriv τ x ∧ deriv τ x ≤ 8 / 7 := by
      intro x
      rw [hτ_deriv x]
      exact ⟨by nlinarith [hg₀_nonneg (8 * x)], by nlinarith [hg₀_le_one (8 * x)]⟩
    have hτ_13 : 1 / 5 ≤ τ (1 / 3) := by
      have h_adj : (∫ u in (0 : ℝ)..(8 / 3 : ℝ), g₀ u) =
          (∫ u in (0 : ℝ)..1, g₀ u) + (∫ u in (1 : ℝ)..(8 / 3 : ℝ), g₀ u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg₀_cont.intervalIntegrable 0 1) (hg₀_cont.intervalIntegrable 1 (8 / 3))).symm
      have h_p : (∫ u in (1 : ℝ)..(8 / 3 : ℝ), g₀ u) = 5 / 3 := by
        have hc : (∫ u in (1 : ℝ)..(8 / 3 : ℝ), g₀ u) =
            ∫ _u in (1 : ℝ)..(8 / 3 : ℝ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le (by norm_num)] at hu
          exact hg₀_plat u hu.1 (by linarith [hu.2])
        rw [hc]
        simp [intervalIntegral.integral_const]
        norm_num
      have hJ1 : 0 ≤ J₇ 1 := by
        have h0 := hJ₇_nonpos 0 (le_refl 0)
        have hm := hJ₇_mono (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      have h83 : (8 : ℝ) * (1 / 3) = 8 / 3 := by ring
      dsimp only [τ, J₇] at hJ1 ⊢
      rw [h83, h_adj, h_p]
      linarith
    have hτ_23 : τ (2 / 3) ≤ 4 / 5 := by
      have h_adj : (∫ u in (0 : ℝ)..7, g₀ u) =
          (∫ u in (0 : ℝ)..(16 / 3 : ℝ), g₀ u) + (∫ u in (16 / 3 : ℝ)..7, g₀ u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg₀_cont.intervalIntegrable 0 (16 / 3)) (hg₀_cont.intervalIntegrable (16 / 3) 7)).symm
      have h_p : (∫ u in (16 / 3 : ℝ)..7, g₀ u) = 5 / 3 := by
        have hc : (∫ u in (16 / 3 : ℝ)..7, g₀ u) =
            ∫ _u in (16 / 3 : ℝ)..7, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le (by norm_num)] at hu
          exact hg₀_plat u (by linarith [hu.1]) hu.2
        rw [hc]
        simp [intervalIntegral.integral_const]
        norm_num
      have hJ7 : J₇ 7 ≤ 1 := by
        have h8 := hJ₇_ge8 8 (le_refl 8)
        have hm := hJ₇_mono (by norm_num : (7 : ℝ) ≤ 8)
        linarith
      have h163 : (8 : ℝ) * (2 / 3) = 16 / 3 := by ring
      dsimp only [τ, J₇] at hJ7 ⊢
      rw [h163]
      linarith
    exact ⟨τ, hτ_sm, hτ_mono, hτ_le0, hτ_ge1, hτ_bounds, hτ_dbounds, hτ_13, hτ_23⟩

  
  intro η ⟨hη_pos, hη_hi⟩ domA
  obtain ⟨τ, hτ_sm, hτ_mono, hτ_le0, hτ_ge1, hτ_bounds, hτ_dbounds, hτ_13, hτ_23⟩ := h_ramp

  
  let stripA : Set (ℝ × ℝ) := Set.prod (Set.Ioo (1 : ℝ) (7 / 4)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  let σ_A : ℝ → ℝ := fun r => τ ((10 / 3 : ℝ) * r - 4)
  let σ_N : ℝ → ℝ := fun r => τ (10 * r - 13)
  let γ_R : ℝ → ℝ := fun r => (6 / 5 : ℝ) + σ_A r * (r - 6 / 5)
  let γ_S : ℝ → ℝ := fun r => 1 - r + σ_A r * (r - 3 / 2)
  let R_A : ℝ × ℝ → ℝ := fun p => γ_R p.1 + 4 * (1 - σ_N p.1) * η * p.2
  let S_A : ℝ × ℝ → ℝ := fun p => γ_S p.1 + σ_N p.1 * η * p.2

  have hσA_sm : ContDiff ℝ (⊤ : ℕ∞) σ_A :=
    hτ_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσN_sm : ContDiff ℝ (⊤ : ℕ∞) σ_N :=
    hτ_sm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hγR_sm : ContDiff ℝ (⊤ : ℕ∞) γ_R :=
    contDiff_const.add (hσA_sm.mul (contDiff_id.sub contDiff_const))
  have hγS_sm : ContDiff ℝ (⊤ : ℕ∞) γ_S :=
    (contDiff_const.sub contDiff_id).add (hσA_sm.mul (contDiff_id.sub contDiff_const))
  have hRA_sm : ContDiff ℝ (⊤ : ℕ∞) R_A :=
    (hγR_sm.comp contDiff_fst).add
      (((contDiff_const.mul (contDiff_const.sub (hσN_sm.comp contDiff_fst))).mul
        contDiff_const).mul contDiff_snd)
  have hSA_sm : ContDiff ℝ (⊤ : ℕ∞) S_A :=
    (hγS_sm.comp contDiff_fst).add
      (((hσN_sm.comp contDiff_fst).mul contDiff_const).mul contDiff_snd)

  have h_strip_in : ∀ r₁ ∈ Set.Ioo (1 : ℝ) (6 / 5), ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      R_A (r₁, w₁) = 6 / 5 + 4 * η * w₁ ∧ S_A (r₁, w₁) = 1 - r₁ := by
    intro r₁ hr₁ w₁ _hw₁
    have h1 : σ_A r₁ = 0 := (hτ_le0 _ (by linarith [hr₁.2])).1
    have h2 : σ_N r₁ = 0 := (hτ_le0 _ (by linarith [hr₁.2])).1
    dsimp only [R_A, S_A, γ_R, γ_S]
    rw [h1, h2]
    exact ⟨by ring, by ring⟩

  have h_strip_out : ∀ r₁ ∈ Set.Ioo (3 / 2 : ℝ) (7 / 4), ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      R_A (r₁, w₁) = r₁ ∧ S_A (r₁, w₁) = -1 / 2 + η * w₁ := by
    intro r₁ hr₁ w₁ _hw₁
    have h1 : σ_A r₁ = 1 := (hτ_ge1 _ (by linarith [hr₁.1])).1
    have h2 : σ_N r₁ = 1 := (hτ_ge1 _ (by linarith [hr₁.1])).1
    dsimp only [R_A, S_A, γ_R, γ_S]
    rw [h1, h2]
    exact ⟨by ring, by ring⟩

  have h_eta_w : ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      -(1 / 1024 : ℝ) < η * w₁ ∧ η * w₁ < 1 / 1024 := by
    intro w₁ ⟨hw_lo, hw_hi⟩
    exact ⟨by nlinarith, by nlinarith⟩

  have h_strip_bounds : ∀ p ∈ stripA,
      R_A p ∈ Set.Ioo (1 : ℝ) (7 / 4) ∧ S_A p ∈ Set.Ioo (-1 : ℝ) 0 := by
    rintro ⟨r, w₁⟩ ⟨⟨hr_lo, hr_hi⟩, hw₁⟩
    obtain ⟨hηw_lo, hηw_hi⟩ := h_eta_w w₁ hw₁
    obtain ⟨hσA_lo, hσA_hi⟩ := hτ_bounds ((10 / 3 : ℝ) * r - 4)
    obtain ⟨hσN_lo, hσN_hi⟩ := hτ_bounds (10 * r - 13)
    change 0 ≤ σ_A r at hσA_lo
    change σ_A r ≤ 1 at hσA_hi
    change 0 ≤ σ_N r at hσN_lo
    change σ_N r ≤ 1 at hσN_hi
    have hγR_ge : (6 / 5 : ℝ) ≤ γ_R r := by
      dsimp only [γ_R]
      rcases le_or_gt r (6 / 5) with hr65 | hr65
      · have h0 : σ_A r = 0 := (hτ_le0 _ (by linarith)).1
        rw [h0]; linarith
      · nlinarith
    have hRA_gt1 : 1 < R_A (r, w₁) := by
      dsimp only [R_A]
      nlinarith
    have hRA_lt74 : R_A (r, w₁) < 7 / 4 := by
      dsimp only [R_A, γ_R]
      rcases lt_or_ge r (7 / 5) with hr75 | hr75
      · have hprod : σ_A r * (r - 6 / 5) ≤ 1 / 5 := by
          rcases le_or_gt r (6 / 5) with hr65 | hr65
          · have h0 : σ_A r = 0 := (hτ_le0 _ (by linarith)).1
            rw [h0]; norm_num
          · nlinarith
        nlinarith
      · have hN1 : σ_N r = 1 := (hτ_ge1 _ (by linarith)).1
        rw [hN1]
        nlinarith
    have hγS_rewrite : γ_S r = (1 - σ_A r) * (1 - r) + σ_A r * (-1 / 2) := by
      dsimp only [γ_S]; ring
    have hγS_ge : -(1 / 2 : ℝ) ≤ γ_S r := by
      rw [hγS_rewrite]
      rcases le_or_gt r (3 / 2) with hr32 | hr32
      · nlinarith
      · have h1 : σ_A r = 1 := (hτ_ge1 _ (by linarith)).1
        rw [h1]; norm_num
    have hSA_gt_neg1 : -1 < S_A (r, w₁) := by
      dsimp only [S_A]
      nlinarith
    have hSA_lt0 : S_A (r, w₁) < 0 := by
      dsimp only [S_A]
      rcases le_or_gt r (13 / 10) with hr13 | hr13
      · have hN0 : σ_N r = 0 := (hτ_le0 _ (by linarith)).1
        rw [hN0, hγS_rewrite]
        nlinarith
      · have hγS_le : γ_S r ≤ -1 / 5 := by
          rw [hγS_rewrite]
          rcases le_or_gt r (3 / 2) with hr32 | hr32
          · nlinarith
          · have h1 : σ_A r = 1 := (hτ_ge1 _ (by linarith)).1
            rw [h1]; norm_num
        nlinarith
    exact ⟨⟨hRA_gt1, hRA_lt74⟩, ⟨hSA_gt_neg1, hSA_lt0⟩⟩

  
  have hτ_diff : Differentiable ℝ τ := hτ_sm.differentiable (by simp)
  let dσ_A : ℝ → ℝ := fun r => deriv τ ((10 / 3 : ℝ) * r - 4) * (10 / 3)
  let dσ_N : ℝ → ℝ := fun r => deriv τ (10 * r - 13) * 10
  let dγ_R : ℝ → ℝ := fun r => dσ_A r * (r - 6 / 5) + σ_A r
  let dγ_S : ℝ → ℝ := fun r => -1 + dσ_A r * (r - 3 / 2) + σ_A r

  have hσA_hd : ∀ r : ℝ, HasDerivAt σ_A (dσ_A r) r := by
    intro r
    have hlin : HasDerivAt (fun x : ℝ => (10 / 3 : ℝ) * x - 4) (10 / 3) r := by
      simpa using ((hasDerivAt_id r).const_mul (10 / 3 : ℝ)).sub_const 4
    exact (hτ_diff ((10 / 3 : ℝ) * r - 4)).hasDerivAt.comp r hlin

  have hσN_hd : ∀ r : ℝ, HasDerivAt σ_N (dσ_N r) r := by
    intro r
    have hlin : HasDerivAt (fun x : ℝ => 10 * x - 13) 10 r := by
      simpa using ((hasDerivAt_id r).const_mul (10 : ℝ)).sub_const 13
    exact (hτ_diff (10 * r - 13)).hasDerivAt.comp r hlin

  have hγR_hd : ∀ r : ℝ, HasDerivAt γ_R (dγ_R r) r := by
    intro r
    have hsub : HasDerivAt (fun x : ℝ => x - 6 / 5) 1 r :=
      (hasDerivAt_id r).sub_const (6 / 5 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => σ_A x * (x - 6 / 5))
        (dσ_A r * (r - 6 / 5) + σ_A r * 1) r :=
      (hσA_hd r).mul hsub
    have h2 : HasDerivAt γ_R (dσ_A r * (r - 6 / 5) + σ_A r * 1) r :=
      h1.const_add (6 / 5 : ℝ)
    exact h2.congr_deriv (by dsimp only [dγ_R]; ring)

  have hγS_hd : ∀ r : ℝ, HasDerivAt γ_S (dγ_S r) r := by
    intro r
    have h0 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
    have hsub : HasDerivAt (fun x : ℝ => x - 3 / 2) 1 r :=
      (hasDerivAt_id r).sub_const (3 / 2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => σ_A x * (x - 3 / 2))
        (dσ_A r * (r - 3 / 2) + σ_A r * 1) r :=
      (hσA_hd r).mul hsub
    have h2 : HasDerivAt γ_S ((0 - 1) + (dσ_A r * (r - 3 / 2) + σ_A r * 1)) r :=
      h0.add h1
    exact h2.congr_deriv (by dsimp only [dγ_S]; ring)

  have hdσA_nn : ∀ r : ℝ, 0 ≤ dσ_A r := fun r => by
    dsimp only [dσ_A]; nlinarith [(hτ_dbounds ((10 / 3 : ℝ) * r - 4)).1]

  have hdσN_bounds : ∀ r : ℝ, 0 ≤ dσ_N r ∧ dσ_N r ≤ 80 / 7 := fun r => by
    dsimp only [dσ_N]
    have hb := hτ_dbounds (10 * r - 13)
    exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩

  have hdσN_le13 : ∀ r : ℝ, r ≤ 13 / 10 → dσ_N r = 0 := fun r hr => by
    dsimp only [dσ_N]
    rw [(hτ_le0 _ (by linarith)).2, zero_mul]

  have hdσN_ge75 : ∀ r : ℝ, 7 / 5 ≤ r → dσ_N r = 0 := fun r hr => by
    dsimp only [dσ_N]
    rw [(hτ_ge1 _ (by linarith)).2, zero_mul]

  have hdγR_nn : ∀ r : ℝ, 0 ≤ dγ_R r := by
    intro r
    dsimp only [dγ_R]
    rcases le_or_gt r (6 / 5) with hr | hr
    · have h1 : σ_A r = 0 := (hτ_le0 _ (by linarith)).1
      have h2 : dσ_A r = 0 := by
        dsimp only [dσ_A]; rw [(hτ_le0 _ (by linarith)).2, zero_mul]
      rw [h1, h2]; norm_num
    · nlinarith [hdσA_nn r, (hτ_bounds ((10 / 3 : ℝ) * r - 4)).1]

  have hdγR_ge13 : ∀ r : ℝ, 13 / 10 ≤ r → 1 / 5 ≤ dγ_R r := by
    intro r hr
    dsimp only [dγ_R]
    have hσ_ge : 1 / 5 ≤ σ_A r :=
      le_trans hτ_13 (hτ_mono (by linarith : (1 / 3 : ℝ) ≤ (10 / 3) * r - 4))
    nlinarith [hdσA_nn r]

  have h_neg_dγS_nn : ∀ r : ℝ, 0 ≤ -dγ_S r := by
    intro r
    dsimp only [dγ_S]
    rcases lt_or_ge r (3 / 2) with hr | hr
    · nlinarith [hdσA_nn r, (hτ_bounds ((10 / 3 : ℝ) * r - 4)).2]
    · have h1 : σ_A r = 1 := (hτ_ge1 _ (by linarith)).1
      have h2 : dσ_A r = 0 := by
        dsimp only [dσ_A]; rw [(hτ_ge1 _ (by linarith)).2, zero_mul]
      rw [h1, h2]; norm_num

  have h_neg_dγS_le75 : ∀ r : ℝ, r ≤ 7 / 5 → 1 / 5 ≤ -dγ_S r := by
    intro r hr
    dsimp only [dγ_S]
    have hσ_le : σ_A r ≤ 4 / 5 :=
      le_trans (hτ_mono (by linarith : (10 / 3 : ℝ) * r - 4 ≤ 2 / 3)) hτ_23
    nlinarith [hdσA_nn r]

  
  have partial_fst_eq : ∀ {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ},
      ContDiff ℝ (⊤ : ℕ∞) F →
      HasDerivAt (fun t : ℝ => F (t, p.2)) d p.1 →
      fderiv ℝ F p (1, 0) = d := by
    intro F p d hF hd
    have hF_diff : DifferentiableAt ℝ F p := hF.contDiffAt.differentiableAt (by simp)
    have hg : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp : HasDerivAt (fun t : ℝ => F (t, p.2)) (fderiv ℝ F p (1, 0)) p.1 :=
      hF_diff.hasFDerivAt.comp_hasDerivAt p.1 hg
    exact hcomp.unique hd

  have partial_snd_eq : ∀ {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ},
      ContDiff ℝ (⊤ : ℕ∞) F →
      HasDerivAt (fun t : ℝ => F (p.1, t)) d p.2 →
      fderiv ℝ F p (0, 1) = d := by
    intro F p d hF hd
    have hF_diff : DifferentiableAt ℝ F p := hF.contDiffAt.differentiableAt (by simp)
    have hg : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hcomp : HasDerivAt (fun t : ℝ => F (p.1, t)) (fderiv ℝ F p (0, 1)) p.2 :=
      hF_diff.hasFDerivAt.comp_hasDerivAt p.2 hg
    exact hcomp.unique hd

  have h_strip_det : ∀ p ∈ stripA,
      0 < (fderiv ℝ R_A p (1, 0)) * (fderiv ℝ S_A p (0, 1)) -
          (fderiv ℝ S_A p (1, 0)) * (fderiv ℝ R_A p (0, 1)) := by
    intro p ⟨⟨_hr_lo, _hr_hi⟩, hw₁⟩
    let r := p.1
    let w₁ := p.2
    obtain ⟨_hηw_lo, hηw_hi⟩ := h_eta_w w₁ hw₁
    have hR1 : fderiv ℝ R_A p (1, 0) = dγ_R r - 4 * dσ_N r * η * w₁ := by
      apply partial_fst_eq hRA_sm
      have h1 : HasDerivAt (fun t : ℝ => 4 * (1 - σ_N t) * η * w₁) (-4 * dσ_N r * η * w₁) r := by
        have hs := ((hasDerivAt_const r (1 : ℝ)).sub (hσN_hd r)).const_mul (4 : ℝ)
        convert (hs.mul_const η).mul_const w₁ using 1
        ring
      convert (hγR_hd r).add h1 using 1
      ring
    have hR2 : fderiv ℝ R_A p (0, 1) = 4 * (1 - σ_N r) * η := by
      apply partial_snd_eq hRA_sm
      have h1 : HasDerivAt (fun t : ℝ => R_A (p.1, t)) (4 * (1 - σ_N r) * η * 1) w₁ :=
        ((hasDerivAt_id w₁).const_mul (4 * (1 - σ_N r) * η)).const_add (γ_R r)
      exact h1.congr_deriv (by ring)
    have hS1 : fderiv ℝ S_A p (1, 0) = dγ_S r + dσ_N r * η * w₁ := by
      apply partial_fst_eq hSA_sm
      have h1 : HasDerivAt (fun t : ℝ => σ_N t * η * w₁) (dσ_N r * η * w₁) r :=
        ((hσN_hd r).mul_const η).mul_const w₁
      exact (hγS_hd r).add h1
    have hS2 : fderiv ℝ S_A p (0, 1) = σ_N r * η := by
      apply partial_snd_eq hSA_sm
      have h1 : HasDerivAt (fun t : ℝ => S_A (p.1, t)) (σ_N r * η * 1) w₁ :=
        ((hasDerivAt_id w₁).const_mul (σ_N r * η)).const_add (γ_S r)
      exact h1.congr_deriv (by ring)
    rw [hR1, hR2, hS1, hS2]
    have h_alg :
        (dγ_R r - 4 * dσ_N r * η * w₁) * (σ_N r * η) -
        (dγ_S r + dσ_N r * η * w₁) * (4 * (1 - σ_N r) * η) =
        η * (σ_N r * dγ_R r + 4 * (1 - σ_N r) * (-dγ_S r) - 4 * dσ_N r * (η * w₁)) := by
      ring
    rw [h_alg]
    obtain ⟨hσN_lo, hσN_hi⟩ := hτ_bounds (10 * r - 13)
    change 0 ≤ σ_N r at hσN_lo
    change σ_N r ≤ 1 at hσN_hi
    obtain ⟨hdN_lo, hdN_hi⟩ := hdσN_bounds r
    have h_brack : 0 < σ_N r * dγ_R r + 4 * (1 - σ_N r) * (-dγ_S r) - 4 * dσ_N r * (η * w₁) := by
      rcases le_or_gt r (13 / 10) with hr13 | hr13
      · have hN0 : σ_N r = 0 := (hτ_le0 _ (by linarith)).1
        have hd0 : dσ_N r = 0 := hdσN_le13 r hr13
        have hS_ge : 1 / 5 ≤ -dγ_S r := h_neg_dγS_le75 r (by linarith)
        rw [hN0, hd0]
        linarith
      · rcases le_or_gt (7 / 5) r with hr75 | hr75
        · have hN1 : σ_N r = 1 := (hτ_ge1 _ (by linarith)).1
          have hd0 : dσ_N r = 0 := hdσN_ge75 r hr75
          have hR_ge : 1 / 5 ≤ dγ_R r := hdγR_ge13 r (by linarith)
          rw [hN1, hd0]
          linarith
        · have hR_ge : 1 / 5 ≤ dγ_R r := hdγR_ge13 r (le_of_lt hr13)
          have hS_ge : 1 / 5 ≤ -dγ_S r := h_neg_dγS_le75 r (le_of_lt hr75)
          have h_err : 4 * dσ_N r * (η * w₁) ≤ 5 / 112 := by nlinarith
          nlinarith
    exact mul_pos hη_pos h_brack

  
  have strict_lt_of_pos_deriv : ∀ (f : ℝ → ℝ) (a b : ℝ),
      Differentiable ℝ f → a < b → (∀ x ∈ Set.Ioo a b, 0 < deriv f x) → f a < f b := by
    intro f a b hf hab hpos
    have hsm : StrictMonoOn f (Set.Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuous.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact hpos x hx
    exact hsm (Set.left_mem_Icc.mpr (le_of_lt hab)) (Set.right_mem_Icc.mpr (le_of_lt hab)) hab

  have refute_lt_strip : ∀ {pa pb : ℝ × ℝ},
      pa ∈ stripA → pb ∈ stripA → R_A pa = R_A pb → S_A pa = S_A pb → pa.1 < pb.1 → False := by
    rintro ⟨ra, wa⟩ ⟨rb, wb⟩ ⟨_hra, hwa⟩ ⟨_hrb, _hwb⟩ hReq hSeq hlt
    dsimp only at hlt hReq hSeq
    let sb := σ_N rb
    obtain ⟨hsb_lo, hsb_hi⟩ := hτ_bounds (10 * rb - 13)
    change 0 ≤ sb at hsb_lo
    change sb ≤ 1 at hsb_hi
    obtain ⟨_hηwa_lo, hηwa_hi⟩ := h_eta_w wa hwa
    let Φ : ℝ → ℝ := fun r => sb * R_A (r, wa) - 4 * (1 - sb) * S_A (r, wa)
    have hΦ_eq_endpoints : Φ ra = Φ rb := by
      dsimp only [Φ]
      rw [hReq, hSeq]
      dsimp only [R_A, S_A, sb]
      ring
    have hΦ_simp : ∀ r : ℝ,
        Φ r = sb * γ_R r - 4 * (1 - sb) * γ_S r + 4 * (sb - σ_N r) * η * wa := by
      intro r; dsimp only [Φ, R_A, S_A]; ring
    let dΦ : ℝ → ℝ := fun r => sb * dγ_R r + 4 * (1 - sb) * (-dγ_S r) - 4 * dσ_N r * (η * wa)
    have hΦ_hd : ∀ r : ℝ, HasDerivAt Φ (dΦ r) r := by
      intro r
      have h_eq : Φ = fun t => sb * γ_R t - 4 * (1 - sb) * γ_S t + 4 * (sb - σ_N t) * η * wa :=
        funext hΦ_simp
      rw [h_eq]
      have h1 := (hγR_hd r).const_mul sb
      have h2 := (hγS_hd r).const_mul (4 * (1 - sb))
      have h3 := ((((hasDerivAt_const r sb).sub (hσN_hd r)).const_mul 4).mul_const η).mul_const wa
      convert (h1.sub h2).add h3 using 1
      dsimp only [dΦ]
      ring
    have hΦ_diff : Differentiable ℝ Φ := fun r => (hΦ_hd r).differentiableAt
    have hΦ_deriv : ∀ r : ℝ, deriv Φ r = dΦ r := fun r => (hΦ_hd r).deriv
    have hdΦ_mid : ∀ r : ℝ, 13 / 10 < r → r < 7 / 5 → 87 / 560 ≤ dΦ r := by
      intro r hr13 hr75
      dsimp only [dΦ]
      have hR_ge : 1 / 5 ≤ dγ_R r := hdγR_ge13 r (le_of_lt hr13)
      have hS_ge : 1 / 5 ≤ -dγ_S r := h_neg_dγS_le75 r (le_of_lt hr75)
      obtain ⟨hdN_lo, hdN_hi⟩ := hdσN_bounds r
      have h_err : 4 * dσ_N r * (η * wa) ≤ 5 / 112 := by nlinarith
      nlinarith
    have hdΦ_nn : ∀ r : ℝ, 0 ≤ dΦ r := by
      intro r
      rcases le_or_gt r (13 / 10) with hr13 | hr13
      · dsimp only [dΦ]
        rw [hdσN_le13 r hr13]
        nlinarith [hdγR_nn r, h_neg_dγS_nn r]
      · rcases le_or_gt (7 / 5) r with hr75 | hr75
        · dsimp only [dΦ]
          rw [hdσN_ge75 r hr75]
          nlinarith [hdγR_nn r, h_neg_dγS_nn r]
        · linarith [hdΦ_mid r hr13 hr75]
    have hΦ_mono : Monotone Φ :=
      monotone_of_deriv_nonneg hΦ_diff (fun r => by rw [hΦ_deriv r]; exact hdΦ_nn r)
    rcases le_or_gt rb (13 / 10) with hrb13 | hrb13
    · have hsb0 : sb = 0 := (hτ_le0 _ (by linarith)).1
      have h_lt : Φ ra < Φ rb := by
        apply strict_lt_of_pos_deriv Φ ra rb hΦ_diff hlt
        intro r ⟨hr_gt, hr_lt⟩
        rw [hΦ_deriv r]
        dsimp only [dΦ]
        rw [hsb0, hdσN_le13 r (by linarith)]
        have hS_ge : 1 / 5 ≤ -dγ_S r := h_neg_dγS_le75 r (by linarith)
        linarith
      linarith
    · rcases le_or_gt (7 / 5) ra with hra75 | hra75
      · have hsb1 : sb = 1 := (hτ_ge1 _ (by linarith)).1
        have h_lt : Φ ra < Φ rb := by
          apply strict_lt_of_pos_deriv Φ ra rb hΦ_diff hlt
          intro r ⟨hr_gt, hr_lt⟩
          rw [hΦ_deriv r]
          dsimp only [dΦ]
          rw [hsb1, hdσN_ge75 r (by linarith)]
          have hR_ge : 1 / 5 ≤ dγ_R r := hdγR_ge13 r (by linarith)
          linarith
        linarith
      · let c₁ := max ra (13 / 10)
        let c₂ := min rb (7 / 5)
        have hc_lt : c₁ < c₂ :=
          lt_min (max_lt hlt hrb13) (max_lt hra75 (by norm_num))
        have h_c12 : Φ c₁ < Φ c₂ := by
          apply strict_lt_of_pos_deriv Φ c₁ c₂ hΦ_diff hc_lt
          intro r ⟨hr1, hr2⟩
          rw [hΦ_deriv r]
          have h13 : 13 / 10 < r := lt_of_le_of_lt (le_max_right ra (13 / 10)) hr1
          have h75 : r < 7 / 5 := lt_of_lt_of_le hr2 (min_le_right rb (7 / 5))
          linarith [hdΦ_mid r h13 h75]
        have h_le1 : Φ ra ≤ Φ c₁ := hΦ_mono (le_max_left ra (13 / 10))
        have h_le2 : Φ c₂ ≤ Φ rb := hΦ_mono (min_le_left rb (7 / 5))
        linarith

  have h_strip_inj : Set.InjOn (fun p => (R_A p, S_A p)) stripA := by
    intro pa hpa pb hpb hEq
    have hReq : R_A pa = R_A pb := (Prod.mk.inj hEq).1
    have hSeq : S_A pa = S_A pb := (Prod.mk.inj hEq).2
    rcases lt_trichotomy pa.1 pb.1 with hlt | hr_eq | hgt
    · exact False.elim (refute_lt_strip hpa hpb hReq hSeq hlt)
    · have h_lin : R_A pa + 4 * S_A pa = R_A pb + 4 * S_A pb := by rw [hReq, hSeq]
      have h_simp : ∀ r w : ℝ, R_A (r, w) + 4 * S_A (r, w) = γ_R r + 4 * γ_S r + 4 * η * w := by
        intro r w; dsimp only [R_A, S_A]; ring
      have h_pa : R_A pa + 4 * S_A pa = γ_R pa.1 + 4 * γ_S pa.1 + 4 * η * pa.2 := h_simp pa.1 pa.2
      have h_pb : R_A pb + 4 * S_A pb = γ_R pb.1 + 4 * γ_S pb.1 + 4 * η * pb.2 := h_simp pb.1 pb.2
      rw [h_pa, h_pb, hr_eq] at h_lin
      have hη_mul : η * pa.2 = η * pb.2 := by linarith
      exact Prod.ext hr_eq (mul_left_cancel₀ (ne_of_gt hη_pos) hη_mul)
    · exact False.elim (refute_lt_strip hpb hpa hReq.symm hSeq.symm hgt)

  
  let Ψ_elbA : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q =>
    let r := Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2)
    let r' := R_A (r, q.2)
    (((r' / r) * q.1.1, (r' / r) * q.1.2), S_A (r, q.2))

  have hDomA_open : IsOpen domA :=
    ((isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)).prod
      isOpen_Ioo

  have domA_rad_props : ∀ q ∈ domA,
      let r := Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2)
      0 < r ∧ r ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 ∧ (r, q.2) ∈ stripA := by
    intro q ⟨⟨hu_lo, hu_hi⟩, hw₁⟩ r
    have hsq_pos : 0 < q.1.1 ^ 2 + q.1.2 ^ 2 := by linarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    have hr_sq : r ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
    have hr_gt1 : 1 < r := by
      have h1 := Real.sqrt_lt_sqrt (by norm_num) hu_lo
      rwa [Real.sqrt_one] at h1
    have hr_lt74 : r < 7 / 4 := by
      have h2 := Real.sqrt_lt_sqrt (le_of_lt hsq_pos) hu_hi
      rwa [Real.sqrt_sq (by norm_num)] at h2
    exact ⟨hr_pos, hr_sq, ⟨⟨hr_gt1, hr_lt74⟩, hw₁⟩⟩

  have hΨ_maps : ∀ q ∈ domA,
      1 < (Ψ_elbA q).1.1 ^ 2 + (Ψ_elbA q).1.2 ^ 2 ∧
      (Ψ_elbA q).1.1 ^ 2 + (Ψ_elbA q).1.2 ^ 2 < (7 / 4 : ℝ) ^ 2 ∧
      (Ψ_elbA q).2 ∈ Set.Ioo (-1 : ℝ) 0 := by
    intro q hq
    obtain ⟨hr_pos, hr_sq, hp_mem⟩ := domA_rad_props q hq
    let r := Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2)
    let r' := R_A (r, q.2)
    obtain ⟨⟨hr'_lo, hr'_hi⟩, hs'_mem⟩ := h_strip_bounds (r, q.2) hp_mem
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have h_norm_eq : (Ψ_elbA q).1.1 ^ 2 + (Ψ_elbA q).1.2 ^ 2 = r' ^ 2 := by
      dsimp only [Ψ_elbA]
      calc ((r' / r) * q.1.1) ^ 2 + ((r' / r) * q.1.2) ^ 2
          = (r' / r) ^ 2 * (q.1.1 ^ 2 + q.1.2 ^ 2) := by ring
        _ = (r' / r) ^ 2 * r ^ 2 := by rw [← hr_sq]
        _ = r' ^ 2 := by field_simp [hr_ne]
    rw [h_norm_eq]
    exact ⟨by nlinarith, by nlinarith, hs'_mem⟩

  have hΨ_at : ∀ q ∈ domA, ContDiffAt ℝ (⊤ : ℕ∞) Ψ_elbA q := by
    intro q hq
    obtain ⟨hr_pos, _, _⟩ := domA_rad_props q hq
    have hsq_pos : 0 < q.1.1 ^ 2 + q.1.2 ^ 2 := by linarith [hq.1.1]
    have h11 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => x.1.1) q :=
      contDiffAt_fst.comp q contDiffAt_fst
    have h12 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => x.1.2) q :=
      contDiffAt_snd.comp q contDiffAt_fst
    have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2) q :=
      (h11.pow 2).add (h12.pow 2)
    have hρ : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × ℝ => Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2)) q :=
      hsq.sqrt (ne_of_gt hsq_pos)
    have hpair : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × ℝ => (Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2), x.2)) q :=
      hρ.prodMk contDiffAt_snd
    have hR : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × ℝ => R_A (Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2), x.2)) q :=
      hRA_sm.contDiffAt.comp q hpair
    have hS : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × ℝ => S_A (Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2), x.2)) q :=
      hSA_sm.contDiffAt.comp q hpair
    have hdiv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × ℝ =>
          R_A (Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2), x.2) /
          Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2)) q :=
      hR.div hρ (ne_of_gt hr_pos)
    exact ((hdiv.mul h11).prodMk (hdiv.mul h12)).prodMk hS

  have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_elbA domA :=
    hDomA_open.contDiffOn_iff.mpr hΨ_at

  have hΨ_inj : Set.InjOn Ψ_elbA domA := by
    intro qa hqa qb hqb hEq
    obtain ⟨hra_pos, hra_sq, hpa_mem⟩ := domA_rad_props qa hqa
    obtain ⟨hrb_pos, hrb_sq, hpb_mem⟩ := domA_rad_props qb hqb
    let ra := Real.sqrt (qa.1.1 ^ 2 + qa.1.2 ^ 2)
    let rb := Real.sqrt (qb.1.1 ^ 2 + qb.1.2 ^ 2)
    let ra' := R_A (ra, qa.2)
    let rb' := R_A (rb, qb.2)
    obtain ⟨⟨hra'_lo, _⟩, _⟩ := h_strip_bounds (ra, qa.2) hpa_mem
    obtain ⟨⟨hrb'_lo, _⟩, _⟩ := h_strip_bounds (rb, qb.2) hpb_mem
    have h1_eq : (Ψ_elbA qa).1 = (Ψ_elbA qb).1 := congrArg Prod.fst hEq
    have h2_eq : S_A (ra, qa.2) = S_A (rb, qb.2) := congrArg Prod.snd hEq
    have hra_ne : ra ≠ 0 := ne_of_gt hra_pos
    have hrb_ne : rb ≠ 0 := ne_of_gt hrb_pos
    have h_norm_a : (Ψ_elbA qa).1.1 ^ 2 + (Ψ_elbA qa).1.2 ^ 2 = ra' ^ 2 := by
      dsimp only [Ψ_elbA]
      calc ((ra' / ra) * qa.1.1) ^ 2 + ((ra' / ra) * qa.1.2) ^ 2
          = (ra' / ra) ^ 2 * (qa.1.1 ^ 2 + qa.1.2 ^ 2) := by ring
        _ = (ra' / ra) ^ 2 * ra ^ 2 := by rw [← hra_sq]
        _ = ra' ^ 2 := by field_simp [hra_ne]
    have h_norm_b : (Ψ_elbA qb).1.1 ^ 2 + (Ψ_elbA qb).1.2 ^ 2 = rb' ^ 2 := by
      dsimp only [Ψ_elbA]
      calc ((rb' / rb) * qb.1.1) ^ 2 + ((rb' / rb) * qb.1.2) ^ 2
          = (rb' / rb) ^ 2 * (qb.1.1 ^ 2 + qb.1.2 ^ 2) := by ring
        _ = (rb' / rb) ^ 2 * rb ^ 2 := by rw [← hrb_sq]
        _ = rb' ^ 2 := by field_simp [hrb_ne]
    have h_sq_eq : ra' ^ 2 = rb' ^ 2 := by
      rw [← h_norm_a, ← h_norm_b, h1_eq]
    have hr'_eq : ra' = rb' := by nlinarith
    have hp_eq : (ra, qa.2) = (rb, qb.2) :=
      h_strip_inj hpa_mem hpb_mem (Prod.ext hr'_eq h2_eq)
    have hr_eq : ra = rb := (Prod.mk.inj hp_eq).1
    have hw_eq : qa.2 = qb.2 := (Prod.mk.inj hp_eq).2
    have hscale_ne : ra' / ra ≠ 0 := ne_of_gt (div_pos (by linarith) hra_pos)
    have hx1 : (ra' / ra) * qa.1.1 = (rb' / rb) * qb.1.1 := (Prod.mk.inj h1_eq).1
    have hx2 : (ra' / ra) * qa.1.2 = (rb' / rb) * qb.1.2 := (Prod.mk.inj h1_eq).2
    rw [← hr'_eq, ← hr_eq] at hx1 hx2
    exact Prod.ext
      (Prod.ext (mul_left_cancel₀ hscale_ne hx1) (mul_left_cancel₀ hscale_ne hx2))
      hw_eq

  
  have clm2_decomp : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ),
      L (a, b) = a * L (1, 0) + b * L (0, 1) := by
    intro L a b
    have hab : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hab]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

  have hΨ_reg : ∀ q ∈ domA,
      DifferentiableAt ℝ Ψ_elbA q ∧ Function.Bijective (fderiv ℝ Ψ_elbA q) := by
    intro q hq
    have hΨ_diff : DifferentiableAt ℝ Ψ_elbA q := (hΨ_at q hq).differentiableAt (by simp)
    refine ⟨hΨ_diff, ?_⟩
    obtain ⟨hr_pos, hr_sq, hp_mem⟩ := domA_rad_props q hq
    have hsq_pos : 0 < q.1.1 ^ 2 + q.1.2 ^ 2 := by linarith [hq.1.1]
    let r := Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2)
    let p : ℝ × ℝ := (r, q.2)
    let r' := R_A p
    obtain ⟨⟨hr'_lo, _⟩, _⟩ := h_strip_bounds p hp_mem
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr'_ne : r' ≠ 0 := by linarith
    let lam := r' / r
    have hlam_ne : lam ≠ 0 := div_ne_zero hr'_ne hr_ne
    let c := q.1.1 / r
    let s := q.1.2 / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]
      field_simp [hr_ne]
      linarith [hr_sq]
    let R_r := fderiv ℝ R_A p (1, 0)
    let R_w := fderiv ℝ R_A p (0, 1)
    let S_r := fderiv ℝ S_A p (1, 0)
    let S_w := fderiv ℝ S_A p (0, 1)
    let Δ := R_r * S_w - S_r * R_w
    have hΔ_pos : 0 < Δ := h_strip_det p hp_mem
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos

    have hLq_eq : ∀ δ : (ℝ × ℝ) × ℝ,
        let dr := c * δ.1.1 + s * δ.1.2
        let dθ := -s * δ.1.1 + c * δ.1.2
        fderiv ℝ Ψ_elbA q δ =
          (((dr * R_r + δ.2 * R_w) * c - lam * dθ * s,
            (dr * R_r + δ.2 * R_w) * s + lam * dθ * c),
           dr * S_r + δ.2 * S_w) := by
      intro δ dr dθ
      have hu1 : HasDerivAt (fun t : ℝ => q.1.1 + t * δ.1.1) δ.1.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ.1.1).const_add q.1.1
      have hu2 : HasDerivAt (fun t : ℝ => q.1.2 + t * δ.1.2) δ.1.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ.1.2).const_add q.1.2
      have hw : HasDerivAt (fun t : ℝ => q.2 + t * δ.2) δ.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ.2).const_add q.2
      have hg := (hu1.prodMk hu2).prodMk hw
      have hq0 : ((q.1.1 + (0 : ℝ) * δ.1.1, q.1.2 + (0 : ℝ) * δ.1.2), q.2 + (0 : ℝ) * δ.2) = q := by
        ext <;> simp
      have hΨ0 : HasFDerivAt Ψ_elbA (fderiv ℝ Ψ_elbA q)
          ((q.1.1 + (0 : ℝ) * δ.1.1, q.1.2 + (0 : ℝ) * δ.1.2), q.2 + (0 : ℝ) * δ.2) := by
        rw [hq0]; exact hΨ_diff.hasFDerivAt
      have hcomp_lhs : HasDerivAt
          (fun t : ℝ => Ψ_elbA ((q.1.1 + t * δ.1.1, q.1.2 + t * δ.1.2), q.2 + t * δ.2))
          (fderiv ℝ Ψ_elbA q δ) 0 :=
        hΨ0.comp_hasDerivAt 0 hg
      have hsq : HasDerivAt (fun t : ℝ => (q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2)
          (2 * q.1.1 * δ.1.1 + 2 * q.1.2 * δ.1.2) 0 := by
        convert (hu1.pow 2).add (hu2.pow 2) using 1
        ring
      have hrt : HasDerivAt
          (fun t : ℝ => Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2)) dr 0 := by
        have hs_rt := hsq.sqrt (by simpa using ne_of_gt hsq_pos)
        convert hs_rt using 1
        dsimp only [dr, c, s, r]
        simp only [zero_mul, add_zero]
        ring
      have hp0 : (Real.sqrt ((q.1.1 + (0 : ℝ) * δ.1.1) ^ 2 + (q.1.2 + (0 : ℝ) * δ.1.2) ^ 2),
          q.2 + (0 : ℝ) * δ.2) = p := by
        ext <;> simp [p, r]
      have hRA_fd : HasFDerivAt R_A (fderiv ℝ R_A p)
          (Real.sqrt ((q.1.1 + (0 : ℝ) * δ.1.1) ^ 2 + (q.1.2 + (0 : ℝ) * δ.1.2) ^ 2),
            q.2 + (0 : ℝ) * δ.2) := by
        rw [hp0]; exact (hRA_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hSA_fd : HasFDerivAt S_A (fderiv ℝ S_A p)
          (Real.sqrt ((q.1.1 + (0 : ℝ) * δ.1.1) ^ 2 + (q.1.2 + (0 : ℝ) * δ.1.2) ^ 2),
            q.2 + (0 : ℝ) * δ.2) := by
        rw [hp0]; exact (hSA_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      let R_d := fderiv ℝ R_A p (dr, δ.2)
      let S_d := fderiv ℝ S_A p (dr, δ.2)
      have hr't : HasDerivAt
          (fun t : ℝ => R_A (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2))
          R_d 0 := by
        show HasDerivAt
          (R_A ∘ fun t : ℝ => (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2))
          R_d 0
        exact hRA_fd.comp_hasDerivAt 0 (hrt.prodMk hw)
      have hst : HasDerivAt
          (fun t : ℝ => S_A (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2))
          S_d 0 := by
        show HasDerivAt
          (S_A ∘ fun t : ℝ => (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2))
          S_d 0
        exact hSA_fd.comp_hasDerivAt 0 (hrt.prodMk hw)
      have hdiv : HasDerivAt
          (fun t : ℝ => R_A (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2) /
            Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2))
          ((R_d * r - r' * dr) / r ^ 2) 0 := by
        convert hr't.div hrt (by simpa [r] using hr_ne) using 1
        simp [r', p, r]
      have hm1 : HasDerivAt
          (fun t : ℝ => (R_A (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2) /
            Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2)) * (q.1.1 + t * δ.1.1))
          (((R_d * r - r' * dr) / r ^ 2) * q.1.1 + (r' / r) * δ.1.1) 0 := by
        convert hdiv.mul hu1 using 1
        simp [r', p, r]
      have hm2 : HasDerivAt
          (fun t : ℝ => (R_A (Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2), q.2 + t * δ.2) /
            Real.sqrt ((q.1.1 + t * δ.1.1) ^ 2 + (q.1.2 + t * δ.1.2) ^ 2)) * (q.1.2 + t * δ.1.2))
          (((R_d * r - r' * dr) / r ^ 2) * q.1.2 + (r' / r) * δ.1.2) 0 := by
        convert hdiv.mul hu2 using 1
        simp [r', p, r]
      have hcomp_rhs : HasDerivAt
          (fun t : ℝ => Ψ_elbA ((q.1.1 + t * δ.1.1, q.1.2 + t * δ.1.2), q.2 + t * δ.2))
          ((((R_d * r - r' * dr) / r ^ 2) * q.1.1 + (r' / r) * δ.1.1,
            ((R_d * r - r' * dr) / r ^ 2) * q.1.2 + (r' / r) * δ.1.2), S_d) 0 :=
        (hm1.prodMk hm2).prodMk hst
      have h_raw := hcomp_lhs.unique hcomp_rhs
      have hRd_eq : R_d = dr * R_r + δ.2 * R_w := clm2_decomp (fderiv ℝ R_A p) dr δ.2
      have hSd_eq : S_d = dr * S_r + δ.2 * S_w := clm2_decomp (fderiv ℝ S_A p) dr δ.2
      have hr_sq' : r ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 := hr_sq
      rw [h_raw, hRd_eq, hSd_eq]
      ext
      · dsimp only [dr, dθ, lam, c, s]
        field_simp [hr_ne]
        rw [hr_sq']
        ring
      · dsimp only [dr, dθ, lam, c, s]
        field_simp [hr_ne]
        rw [hr_sq']
        ring
      · rfl

    let M_q : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun y =>
      let yr := c * y.1.1 + s * y.1.2
      let yθ := -s * y.1.1 + c * y.1.2
      let dr_hat := Δ⁻¹ * (S_w * yr - R_w * y.2)
      let dw_hat := Δ⁻¹ * (-S_r * yr + R_r * y.2)
      let dθ_hat := lam⁻¹ * yθ
      ((dr_hat * c - dθ_hat * s, dr_hat * s + dθ_hat * c), dw_hat)

    have hLeft : Function.LeftInverse M_q (fderiv ℝ Ψ_elbA q) := by
      intro δ
      rw [hLq_eq δ]
      let dr := c * δ.1.1 + s * δ.1.2
      let dθ := -s * δ.1.1 + c * δ.1.2
      have hyr : c * (((dr * R_r + δ.2 * R_w) * c - lam * dθ * s)) +
          s * (((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)) =
          dr * R_r + δ.2 * R_w := by
        calc c * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
              s * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)
            = (dr * R_r + δ.2 * R_w) * (c ^ 2 + s ^ 2) := by ring
          _ = dr * R_r + δ.2 * R_w := by rw [hcs, mul_one]
      have hyθ : -s * (((dr * R_r + δ.2 * R_w) * c - lam * dθ * s)) +
          c * (((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)) =
          lam * dθ := by
        calc -s * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
              c * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)
            = lam * dθ * (c ^ 2 + s ^ 2) := by ring
          _ = lam * dθ := by rw [hcs, mul_one]
      have hdr_hat : Δ⁻¹ * (S_w * (dr * R_r + δ.2 * R_w) - R_w * (dr * S_r + δ.2 * S_w)) = dr := by
        have h1 : S_w * (dr * R_r + δ.2 * R_w) - R_w * (dr * S_r + δ.2 * S_w) = Δ * dr := by
          dsimp only [Δ]; ring
        rw [h1, inv_mul_cancel_left₀ hΔ_ne]
      have hdw_hat : Δ⁻¹ * (-S_r * (dr * R_r + δ.2 * R_w) + R_r * (dr * S_r + δ.2 * S_w)) = δ.2 := by
        have h1 : -S_r * (dr * R_r + δ.2 * R_w) + R_r * (dr * S_r + δ.2 * S_w) = Δ * δ.2 := by
          dsimp only [Δ]; ring
        rw [h1, inv_mul_cancel_left₀ hΔ_ne]
      have hdθ_hat : lam⁻¹ * (lam * dθ) = dθ := inv_mul_cancel_left₀ hlam_ne dθ
      dsimp only [M_q]
      change (((Δ⁻¹ * (S_w * (c * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
          s * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)) - R_w * (dr * S_r + δ.2 * S_w))) * c -
          (lam⁻¹ * (-s * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
          c * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c))) * s,
        (Δ⁻¹ * (S_w * (c * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
          s * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)) - R_w * (dr * S_r + δ.2 * S_w))) * s +
          (lam⁻¹ * (-s * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
          c * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c))) * c),
        Δ⁻¹ * (-S_r * (c * ((dr * R_r + δ.2 * R_w) * c - lam * dθ * s) +
          s * ((dr * R_r + δ.2 * R_w) * s + lam * dθ * c)) + R_r * (dr * S_r + δ.2 * S_w))) = δ
      rw [hyr, hyθ, hdr_hat, hdθ_hat, hdw_hat]
      ext
      · calc dr * c - dθ * s = δ.1.1 * (c ^ 2 + s ^ 2) := by dsimp only [dr, dθ]; ring
          _ = δ.1.1 := by rw [hcs, mul_one]
      · calc dr * s + dθ * c = δ.1.2 * (c ^ 2 + s ^ 2) := by dsimp only [dr, dθ]; ring
          _ = δ.1.2 := by rw [hcs, mul_one]
      · rfl

    have hRight : Function.RightInverse M_q (fderiv ℝ Ψ_elbA q) := by
      intro y
      rw [hLq_eq (M_q y)]
      let yr := c * y.1.1 + s * y.1.2
      let yθ := -s * y.1.1 + c * y.1.2
      let dr_hat := Δ⁻¹ * (S_w * yr - R_w * y.2)
      let dw_hat := Δ⁻¹ * (-S_r * yr + R_r * y.2)
      let dθ_hat := lam⁻¹ * yθ
      have hdr : c * (dr_hat * c - dθ_hat * s) + s * (dr_hat * s + dθ_hat * c) = dr_hat := by
        calc c * (dr_hat * c - dθ_hat * s) + s * (dr_hat * s + dθ_hat * c)
            = dr_hat * (c ^ 2 + s ^ 2) := by ring
          _ = dr_hat := by rw [hcs, mul_one]
      have hdθ : -s * (dr_hat * c - dθ_hat * s) + c * (dr_hat * s + dθ_hat * c) = dθ_hat := by
        calc -s * (dr_hat * c - dθ_hat * s) + c * (dr_hat * s + dθ_hat * c)
            = dθ_hat * (c ^ 2 + s ^ 2) := by ring
          _ = dθ_hat := by rw [hcs, mul_one]
      have hR_comb : dr_hat * R_r + dw_hat * R_w = yr := by
        dsimp only [dr_hat, dw_hat]
        have h1 : Δ⁻¹ * (S_w * yr - R_w * y.2) * R_r + Δ⁻¹ * (-S_r * yr + R_r * y.2) * R_w =
            Δ * (Δ⁻¹ * yr) := by
          dsimp only [Δ]; ring
        rw [h1, mul_inv_cancel_left₀ hΔ_ne]
      have hS_comb : dr_hat * S_r + dw_hat * S_w = y.2 := by
        dsimp only [dr_hat, dw_hat]
        have h1 : Δ⁻¹ * (S_w * yr - R_w * y.2) * S_r + Δ⁻¹ * (-S_r * yr + R_r * y.2) * S_w =
            Δ * (Δ⁻¹ * y.2) := by
          dsimp only [Δ]; ring
        rw [h1, mul_inv_cancel_left₀ hΔ_ne]
      have hlam_comb : lam * dθ_hat = yθ := mul_inv_cancel_left₀ hlam_ne yθ
      change ((((c * (dr_hat * c - dθ_hat * s) + s * (dr_hat * s + dθ_hat * c)) * R_r +
          dw_hat * R_w) * c -
          lam * (-s * (dr_hat * c - dθ_hat * s) + c * (dr_hat * s + dθ_hat * c)) * s,
        ((c * (dr_hat * c - dθ_hat * s) + s * (dr_hat * s + dθ_hat * c)) * R_r +
          dw_hat * R_w) * s +
          lam * (-s * (dr_hat * c - dθ_hat * s) + c * (dr_hat * s + dθ_hat * c)) * c),
        (c * (dr_hat * c - dθ_hat * s) + s * (dr_hat * s + dθ_hat * c)) * S_r + dw_hat * S_w) = y
      rw [hdr, hdθ, hR_comb, hS_comb, hlam_comb]
      ext
      · calc yr * c - yθ * s = y.1.1 * (c ^ 2 + s ^ 2) := by dsimp only [yr, yθ]; ring
          _ = y.1.1 := by rw [hcs, mul_one]
      · calc yr * s + yθ * c = y.1.2 * (c ^ 2 + s ^ 2) := by dsimp only [yr, yθ]; ring
          _ = y.1.2 := by rw [hcs, mul_one]
      · rfl

    exact ⟨hLeft.injective, hRight.surjective⟩

  
  have hΨ_in : ∀ r₁ ∈ Set.Ioo (1 : ℝ) (6 / 5), ∀ α : ℝ, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      let r_eff := 6 / 5 + 4 * η * w₁
      r_eff ∈ Set.Ioo (1 : ℝ) (7 / 4) ∧
      Ψ_elbA ((r₁ * Real.cos α, r₁ * Real.sin α), w₁) =
        ((r_eff * Real.cos α, r_eff * Real.sin α), 1 - r₁) := by
    intro r₁ hr₁ α w₁ hw₁ r_eff
    have hp_mem : (r₁, w₁) ∈ stripA := ⟨⟨hr₁.1, by linarith [hr₁.2]⟩, hw₁⟩
    obtain ⟨hR_in, hS_in⟩ := h_strip_in r₁ hr₁ w₁ hw₁
    have hr_eff_mem : r_eff ∈ Set.Ioo (1 : ℝ) (7 / 4) := by
      change 6 / 5 + 4 * η * w₁ ∈ Set.Ioo (1 : ℝ) (7 / 4)
      rw [← hR_in]
      exact (h_strip_bounds (r₁, w₁) hp_mem).1
    refine ⟨hr_eff_mem, ?_⟩
    have h_norm : (r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2 = r₁ ^ 2 := by
      calc (r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2
          = r₁ ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = r₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have h_sqrt : Real.sqrt ((r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2) = r₁ := by
      rw [h_norm]
      exact Real.sqrt_sq (by linarith [hr₁.1])
    have hr₁_ne : r₁ ≠ 0 := by linarith [hr₁.1]
    dsimp only [Ψ_elbA]
    rw [h_sqrt, hR_in, hS_in]
    ext
    · dsimp only [r_eff]; field_simp [hr₁_ne]
    · dsimp only [r_eff]; field_simp [hr₁_ne]
    · rfl

  have hΨ_out : ∀ u : ℝ × ℝ,
      (3 / 2 : ℝ) ^ 2 < u.1 ^ 2 + u.2 ^ 2 →
      u.1 ^ 2 + u.2 ^ 2 < (7 / 4 : ℝ) ^ 2 →
      ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Ψ_elbA (u, w₁) = (u, -1 / 2 + η * w₁) := by
    intro u hu_lo hu_hi w₁ hw₁
    have hsq_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by linarith
    let r := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
    have hr_lo : 3 / 2 < r := by
      have h1 := Real.sqrt_lt_sqrt (by norm_num) hu_lo
      rwa [Real.sqrt_sq (by norm_num)] at h1
    have hr_hi : r < 7 / 4 := by
      have h2 := Real.sqrt_lt_sqrt (le_of_lt hsq_pos) hu_hi
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hr_ne : r ≠ 0 := by linarith
    obtain ⟨hR_out, hS_out⟩ := h_strip_out r ⟨hr_lo, hr_hi⟩ w₁ hw₁
    dsimp only [Ψ_elbA]
    change (((R_A (r, w₁) / r) * u.1, (R_A (r, w₁) / r) * u.2), S_A (r, w₁)) =
      (u, -1 / 2 + η * w₁)
    rw [hR_out, hS_out, div_self hr_ne, one_mul, one_mul]

  exact ⟨Ψ_elbA, hΨ_sm, hΨ_inj, hΨ_reg, hΨ_maps, hΨ_in, hΨ_out⟩


theorem rbg_gluing_elbow_B_annulus_diffeo : ∀ (r_col c₀ η : ℝ),
      r_col ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) →
      c₀ ∈ Set.Ioo (0 : ℝ) (1 / 8) →
      0 < η →
      η < 1 / 512 →
      η ≤ c₀ * ((3 / 4 - r_col) / 8) / 32 →
      let δ_r : ℝ := (3 / 4 - r_col) / 8
      let domB : Set ((ℝ × ℝ) × ℝ) :=
        Set.prod {z : ℝ × ℝ | r_col ^ 2 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2}
          (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
      ∃ Ψ_elbB : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) Ψ_elbB domB ∧
        Set.InjOn Ψ_elbB domB ∧
        (∀ q ∈ domB, DifferentiableAt ℝ Ψ_elbB q ∧ Function.Bijective (fderiv ℝ Ψ_elbB q)) ∧
        (∀ q ∈ domB,
          r_col ^ 2 < (Ψ_elbB q).1.1 ^ 2 + (Ψ_elbB q).1.2 ^ 2 ∧
          (Ψ_elbB q).1.1 ^ 2 + (Ψ_elbB q).1.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2 ∧
          (Ψ_elbB q).2 ∈ Set.Ioo (-7 : ℝ) 0) ∧
        (∀ q ∈ domB, q.1.1 ^ 2 + q.1.2 ^ 2 ≤ 1 → (Ψ_elbB q).2 ∈ Set.Ico (-2 : ℝ) 0) ∧
        (∀ z : ℝ × ℝ,
          r_col ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
          z.1 ^ 2 + z.2 ^ 2 < (r_col + 2 * δ_r) ^ 2 →
          ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            Ψ_elbB (z, w₁) = (z, -1 / 2 + η * w₁)) ∧
        (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          let r_eff := 3 / 4 + (η / c₀) * w₁
          r_eff ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2) ∧
          Ψ_elbB ((r * Real.cos θ, r * Real.sin θ), w₁) =
            ((r_eff * Real.cos θ, r_eff * Real.sin θ), -1 - r)) :=
by
  intro r_col c₀ η hr_col hc₀ hη_pos hη_lt512 hη_le δ_r domB

  
  
  
  have hST_sm : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hSymm_sm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ => (Real.smoothTransition x + 1 - Real.smoothTransition (1 - x)) / 2)
    exact ((hST_sm.add contDiff_const).sub (hST_sm.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymm_cont : Continuous symmStep := hSymm_sm.continuous
  have hSymm_bd : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    unfold symmStep
    exact ⟨by linarith, by linarith⟩
  have hSymm_le0 : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hSymm_ge1 : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have hSymm_refl : ∀ x : ℝ, symmStep (1 - x) + symmStep x = 1 := by
    intro x
    unfold symmStep
    have hsub : 1 - (1 - x) = x := by ring
    rw [hsub]
    ring
  have hSymm_int : ∫ u in (0 : ℝ)..1, symmStep u = 1 / 2 := by
    have hsub : ∫ u in (0 : ℝ)..1, symmStep (1 - u) = ∫ u in (0 : ℝ)..1, symmStep u := by
      rw [intervalIntegral.integral_comp_sub_left symmStep (1 : ℝ)]
      norm_num
    have hadd : (∫ u in (0 : ℝ)..1, symmStep (1 - u)) + (∫ u in (0 : ℝ)..1, symmStep u) = 1 := by
      have hi1 : IntervalIntegrable (fun u => symmStep (1 - u)) MeasureTheory.volume 0 1 :=
        (hSymm_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable symmStep MeasureTheory.volume 0 1 :=
        hSymm_cont.intervalIntegrable 0 1
      rw [← intervalIntegral.integral_add hi1 hi2]
      simp_rw [hSymm_refl, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith

  let gTrap : ℝ → ℝ := fun t => symmStep (8 * t) * symmStep (8 * (1 - t))
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) gTrap :=
    (hSymm_sm.comp (contDiff_const.mul contDiff_id)).mul
      (hSymm_sm.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hg_cont : Continuous gTrap := hg_sm.continuous
  have hg_bd : ∀ t : ℝ, 0 ≤ gTrap t ∧ gTrap t ≤ 1 := by
    intro t
    obtain ⟨ha0, ha1⟩ := hSymm_bd (8 * t)
    obtain ⟨hb0, hb1⟩ := hSymm_bd (8 * (1 - t))
    exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩
  have hg_symm : ∀ t : ℝ, gTrap (1 - t) = gTrap t := by
    intro t
    dsimp only [gTrap]
    have h1 : 8 * (1 - (1 - t)) = 8 * t := by ring
    rw [h1, mul_comm]
  have hg_le0 : ∀ t : ℝ, t ≤ 0 → gTrap t = 0 := by
    intro t ht
    dsimp only [gTrap]
    rw [hSymm_le0 (8 * t) (by linarith), zero_mul]
  have hg_ge1 : ∀ t : ℝ, 1 ≤ t → gTrap t = 0 := by
    intro t ht
    dsimp only [gTrap]
    rw [hSymm_le0 (8 * (1 - t)) (by linarith), mul_zero]
  have hg_plat : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 7 / 8 → gTrap t = 1 := by
    intro t ht1 ht2
    dsimp only [gTrap]
    rw [hSymm_ge1 (8 * t) (by linarith), hSymm_ge1 (8 * (1 - t)) (by linarith), mul_one]

  have hTrap_hasDeriv : ∀ x : ℝ, HasDerivAt rbgTrap ((8 / 7 : ℝ) * gTrap x) x := by
    intro x
    unfold rbgTrap
    exact (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
      hg_cont.continuousAt).const_mul (8 / 7 : ℝ)
  have hTrap_diff : Differentiable ℝ rbgTrap := fun x => (hTrap_hasDeriv x).differentiableAt
  have hTrap_deriv_app : ∀ x : ℝ, deriv rbgTrap x = (8 / 7 : ℝ) * gTrap x :=
    fun x => (hTrap_hasDeriv x).deriv
  have hTrap_deriv_eq : deriv rbgTrap = fun x => (8 / 7 : ℝ) * gTrap x :=
    funext hTrap_deriv_app
  have hTrap_sm : ContDiff ℝ (⊤ : ℕ∞) rbgTrap := by
    rw [contDiff_infty]
    intro n
    induction n with
    | zero =>
        push_cast
        exact contDiff_zero.mpr hTrap_diff.continuous
    | succ m _ =>
        push_cast
        rw [contDiff_succ_iff_deriv]
        refine ⟨hTrap_diff, by simp, ?_⟩
        rw [hTrap_deriv_eq]
        exact (contDiff_const.mul hg_sm).of_le (by simp)
  have hTrap_deriv_bd : ∀ x : ℝ, 0 ≤ deriv rbgTrap x ∧ deriv rbgTrap x ≤ 8 / 7 := by
    intro x
    rw [hTrap_deriv_app x]
    obtain ⟨h0, h1⟩ := hg_bd x
    exact ⟨by linarith, by linarith⟩
  have hTrap_mono : Monotone rbgTrap :=
    monotone_of_deriv_nonneg hTrap_diff (fun x => (hTrap_deriv_bd x).1)
  have hTrap_le0 : ∀ x : ℝ, x ≤ 0 → rbgTrap x = 0 ∧ deriv rbgTrap x = 0 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · unfold rbgTrap
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, gTrap t = 0
      have h0 : ∫ t in (0 : ℝ)..x, gTrap t = ∫ t in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        exact hg_le0 t ht.2
      rw [h0, intervalIntegral.integral_zero, mul_zero]
    · rw [hTrap_deriv_app x, hg_le0 x hx, mul_zero]
  have hg_int_18 : ∫ t in (0 : ℝ)..(1 / 8), gTrap t = 1 / 16 := by
    have h_eq : ∫ t in (0 : ℝ)..(1 / 8), gTrap t = ∫ t in (0 : ℝ)..(1 / 8), symmStep (8 * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht
      dsimp only [gTrap]
      rw [hSymm_ge1 (8 * (1 - t)) (by linarith [ht.2]), mul_one]
    rw [h_eq, intervalIntegral.integral_comp_mul_left symmStep (by norm_num : (8 : ℝ) ≠ 0)]
    have hb : (8 : ℝ) * (1 / 8) = 1 := by norm_num
    have ha : (8 : ℝ) * 0 = 0 := by norm_num
    rw [ha, hb, smul_eq_mul, hSymm_int]
    norm_num
  have hTrap_plat : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), rbgTrap x = (8 * x - 1 / 2) / 7 := by
    rintro x ⟨hx1, hx2⟩
    unfold rbgTrap
    change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, gTrap t = (8 * x - 1 / 2) / 7
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / 8))
      (hg_cont.intervalIntegrable (1 / 8) x), hg_int_18]
    have h_mid : ∫ t in (1 / 8 : ℝ)..x, gTrap t = ∫ t in (1 / 8 : ℝ)..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx1] at ht
      exact hg_plat t ht.1 (le_trans ht.2 hx2)
    rw [h_mid, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hg_int_01 : ∫ t in (0 : ℝ)..1, gTrap t = 7 / 8 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (7 / 8))
      (hg_cont.intervalIntegrable (7 / 8) 1)]
    have h078 : ∫ t in (0 : ℝ)..(7 / 8), gTrap t = 13 / 16 := by
      have hp := hTrap_plat (7 / 8) ⟨by norm_num, by norm_num⟩
      unfold rbgTrap at hp
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..(7 / 8), gTrap t = (8 * (7 / 8 : ℝ) - 1 / 2) / 7 at hp
      linarith
    have h781 : ∫ t in (7 / 8 : ℝ)..1, gTrap t = 1 / 16 := by
      have hsym : ∫ t in (7 / 8 : ℝ)..1, gTrap t = ∫ t in (7 / 8 : ℝ)..1, gTrap (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact (hg_symm t).symm
      rw [hsym, intervalIntegral.integral_comp_sub_left gTrap (1 : ℝ)]
      have ha : (1 : ℝ) - 1 = 0 := by norm_num
      have hb : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
      rw [ha, hb, hg_int_18]
    linarith
  have hTrap_ge1 : ∀ x : ℝ, 1 ≤ x → rbgTrap x = 1 ∧ deriv rbgTrap x = 0 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · unfold rbgTrap
      change (8 / 7 : ℝ) * ∫ t in (0 : ℝ)..x, gTrap t = 1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 1)
        (hg_cont.intervalIntegrable 1 x), hg_int_01]
      have h1x : ∫ t in (1 : ℝ)..x, gTrap t = ∫ t in (1 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hx] at ht
        exact hg_ge1 t ht.1
      rw [h1x, intervalIntegral.integral_zero]
      norm_num
    · rw [hTrap_deriv_app x, hg_ge1 x hx, mul_zero]
  have hTrap_bd : ∀ x : ℝ, 0 ≤ rbgTrap x ∧ rbgTrap x ≤ 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · rcases le_or_gt x 0 with hx | hx
      · rw [(hTrap_le0 x hx).1]
      · have h0 : rbgTrap 0 = 0 := (hTrap_le0 0 le_rfl).1
        linarith [hTrap_mono (le_of_lt hx)]
    · rcases le_or_gt 1 x with hx | hx
      · rw [(hTrap_ge1 x hx).1]
      · have h1 : rbgTrap 1 = 1 := (hTrap_ge1 1 le_rfl).1
        linarith [hTrap_mono (le_of_lt hx)]

  
  
  
  have hδ_eq : δ_r = (3 / 4 - r_col) / 8 := rfl
  have hδ_pos : 0 < δ_r := by linarith [hr_col.2, hδ_eq]
  have hδ_lt : δ_r < 1 / 32 := by linarith [hr_col.1, hδ_eq]
  have hδ_ne : δ_r ≠ 0 := ne_of_gt hδ_pos
  have hc₀_pos : 0 < c₀ := hc₀.1
  have hc₀_lt : c₀ < 1 / 8 := hc₀.2
  have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hr_col_pos : 0 < r_col := by linarith [hr_col.1]
  have h8δ : r_col + 8 * δ_r = 3 / 4 := by linarith [hδ_eq]

  let rectB : Set (ℝ × ℝ) := Set.prod (Set.Ioo r_col 2) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  let u_W : ℝ → ℝ := fun r => (r - (r_col + 2 * δ_r)) / (6 * δ_r)
  let u_S : ℝ → ℝ := fun r => (r - (r_col + 3 * δ_r)) / (4 * δ_r)
  let u_N : ℝ → ℝ := fun r => (r - (r_col + 4 * δ_r)) / (2 * δ_r)
  let σ_W : ℝ → ℝ := fun r => rbgTrap (u_W r)
  let σ_S : ℝ → ℝ := fun r => rbgTrap (u_S r)
  let σ_N : ℝ → ℝ := fun r => rbgTrap (u_N r)
  let γ_W : ℝ → ℝ := fun r => (1 - σ_W r) * (c₀ * (r - 3 / 4))
  let γ_S : ℝ → ℝ := fun r => -1 / 2 - σ_S r * (r + 1 / 2)
  let W_B : ℝ × ℝ → ℝ := fun p => γ_W p.1 + σ_N p.1 * (η * p.2)
  let S_B : ℝ × ℝ → ℝ := fun p => γ_S p.1 + (1 - σ_N p.1) * (η * p.2)
  let R_B : ℝ × ℝ → ℝ := fun p => 3 / 4 + W_B p / c₀
  let G_B : ℝ × ℝ → ℝ × ℝ := fun p => (R_B p, S_B p)

  have hσW_sm : ContDiff ℝ (⊤ : ℕ∞) σ_W :=
    hTrap_sm.comp ((contDiff_id.sub contDiff_const).div_const (6 * δ_r))
  have hσS_sm : ContDiff ℝ (⊤ : ℕ∞) σ_S :=
    hTrap_sm.comp ((contDiff_id.sub contDiff_const).div_const (4 * δ_r))
  have hσN_sm : ContDiff ℝ (⊤ : ℕ∞) σ_N :=
    hTrap_sm.comp ((contDiff_id.sub contDiff_const).div_const (2 * δ_r))
  have hγW_sm : ContDiff ℝ (⊤ : ℕ∞) γ_W :=
    (contDiff_const.sub hσW_sm).mul (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hγS_sm : ContDiff ℝ (⊤ : ℕ∞) γ_S :=
    contDiff_const.sub (hσS_sm.mul (contDiff_id.add contDiff_const))
  have hWB_sm : ContDiff ℝ (⊤ : ℕ∞) W_B :=
    (hγW_sm.comp contDiff_fst).add ((hσN_sm.comp contDiff_fst).mul (contDiff_const.mul contDiff_snd))
  have hSB_sm : ContDiff ℝ (⊤ : ℕ∞) S_B :=
    (hγS_sm.comp contDiff_fst).add
      ((contDiff_const.sub (hσN_sm.comp contDiff_fst)).mul (contDiff_const.mul contDiff_snd))
  have hRB_sm : ContDiff ℝ (⊤ : ℕ∞) R_B := contDiff_const.add (hWB_sm.div_const c₀)

  let dσ_W : ℝ → ℝ := fun r => deriv rbgTrap (u_W r) / (6 * δ_r)
  let dσ_S : ℝ → ℝ := fun r => deriv rbgTrap (u_S r) / (4 * δ_r)
  let dσ_N : ℝ → ℝ := fun r => deriv rbgTrap (u_N r) / (2 * δ_r)
  let dγ_W : ℝ → ℝ := fun r => c₀ * ((1 - σ_W r) + dσ_W r * (3 / 4 - r))
  let dγ_S : ℝ → ℝ := fun r => -(dσ_S r * (r + 1 / 2) + σ_S r)

  have hdσW : ∀ r : ℝ, HasDerivAt σ_W (dσ_W r) r := by
    intro r
    have hu : HasDerivAt u_W (1 / (6 * δ_r)) r := by
      simpa [u_W, sub_div] using ((hasDerivAt_id r).sub_const (r_col + 2 * δ_r)).div_const (6 * δ_r)
    change HasDerivAt (rbgTrap ∘ u_W) (dσ_W r) r
    rw [show dσ_W r = deriv rbgTrap (u_W r) * (1 / (6 * δ_r)) from
      (mul_one_div (deriv rbgTrap (u_W r)) (6 * δ_r)).symm]
    exact (hTrap_diff (u_W r)).hasDerivAt.comp r hu
  have hdσS : ∀ r : ℝ, HasDerivAt σ_S (dσ_S r) r := by
    intro r
    have hu : HasDerivAt u_S (1 / (4 * δ_r)) r := by
      simpa [u_S, sub_div] using ((hasDerivAt_id r).sub_const (r_col + 3 * δ_r)).div_const (4 * δ_r)
    change HasDerivAt (rbgTrap ∘ u_S) (dσ_S r) r
    rw [show dσ_S r = deriv rbgTrap (u_S r) * (1 / (4 * δ_r)) from
      (mul_one_div (deriv rbgTrap (u_S r)) (4 * δ_r)).symm]
    exact (hTrap_diff (u_S r)).hasDerivAt.comp r hu
  have hdσN : ∀ r : ℝ, HasDerivAt σ_N (dσ_N r) r := by
    intro r
    have hu : HasDerivAt u_N (1 / (2 * δ_r)) r := by
      simpa [u_N, sub_div] using ((hasDerivAt_id r).sub_const (r_col + 4 * δ_r)).div_const (2 * δ_r)
    change HasDerivAt (rbgTrap ∘ u_N) (dσ_N r) r
    rw [show dσ_N r = deriv rbgTrap (u_N r) * (1 / (2 * δ_r)) from
      (mul_one_div (deriv rbgTrap (u_N r)) (2 * δ_r)).symm]
    exact (hTrap_diff (u_N r)).hasDerivAt.comp r hu
  have hdγW : ∀ r : ℝ, HasDerivAt γ_W (dγ_W r) r := by
    intro r
    have h1 : HasDerivAt (fun x => 1 - σ_W x) (-dσ_W r) r := by
      simpa using (hdσW r).const_sub 1
    have h2 : HasDerivAt (fun x => c₀ * (x - 3 / 4)) c₀ r := by
      simpa using ((hasDerivAt_id r).sub_const (3 / 4 : ℝ)).const_mul c₀
    convert h1.mul h2 using 1
    dsimp only [dγ_W]
    ring
  have hdγS : ∀ r : ℝ, HasDerivAt γ_S (dγ_S r) r := by
    intro r
    have h2 : HasDerivAt (fun x => x + 1 / 2) 1 r := by
      simpa using (hasDerivAt_id r).add_const (1 / 2 : ℝ)
    have hprod := (hdσS r).mul h2
    convert hprod.const_sub (-1 / 2 : ℝ) using 1
    dsimp only [dγ_S]
    ring

  have hdσW_nonneg : ∀ r : ℝ, 0 ≤ dσ_W r := fun r =>
    div_nonneg (hTrap_deriv_bd (u_W r)).1 (by linarith)
  have hdσS_nonneg : ∀ r : ℝ, 0 ≤ dσ_S r := fun r =>
    div_nonneg (hTrap_deriv_bd (u_S r)).1 (by linarith)
  have hdσN_nonneg : ∀ r : ℝ, 0 ≤ dσ_N r := fun r =>
    div_nonneg (hTrap_deriv_bd (u_N r)).1 (by linarith)

  have hdγW_nonneg : ∀ r : ℝ, 0 ≤ dγ_W r := by
    intro r
    rcases lt_or_ge r (3 / 4) with hr | hr
    · have h1 : 0 ≤ 1 - σ_W r := by linarith [(hTrap_bd (u_W r)).2]
      have h2 : 0 ≤ dσ_W r * (3 / 4 - r) := mul_nonneg (hdσW_nonneg r) (by linarith)
      dsimp only [dγ_W]
      exact mul_nonneg (le_of_lt hc₀_pos) (by linarith)
    · have hu1 : 1 ≤ u_W r := by
        dsimp only [u_W]
        rw [le_div_iff₀ (by linarith : 0 < 6 * δ_r)]
        linarith
      obtain ⟨hσ1, hd0⟩ := hTrap_ge1 (u_W r) hu1
      dsimp only [dγ_W, σ_W, dσ_W]
      rw [hσ1, hd0]
      ring_nf
      exact le_rfl

  have hdγW_lo : ∀ r : ℝ, r ≤ r_col + 6 * δ_r → (13 / 42 : ℝ) * c₀ ≤ dγ_W r := by
    intro r hr
    have hu_le : u_W r ≤ 2 / 3 := by
      dsimp only [u_W]
      rw [div_le_iff₀ (by linarith : 0 < 6 * δ_r)]
      linarith
    have hσ_le : σ_W r ≤ 29 / 42 := by
      have hmono := hTrap_mono hu_le
      have hp := hTrap_plat (2 / 3) ⟨by norm_num, by norm_num⟩
      dsimp only [σ_W]
      linarith
    have h2 : 0 ≤ dσ_W r * (3 / 4 - r) := mul_nonneg (hdσW_nonneg r) (by linarith)
    dsimp only [dγ_W]
    nlinarith [hc₀_pos]

  have hdγS_nonpos : ∀ r : ℝ, dγ_S r ≤ 0 := by
    intro r
    rcases le_or_gt r (r_col + 3 * δ_r) with hr | hr
    · have hu0 : u_S r ≤ 0 := by
        dsimp only [u_S]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      obtain ⟨hσ0, hd0⟩ := hTrap_le0 (u_S r) hu0
      dsimp only [dγ_S, σ_S, dσ_S]
      rw [hσ0, hd0]
      ring_nf
      exact le_rfl
    · have h1 : 0 ≤ dσ_S r * (r + 1 / 2) := mul_nonneg (hdσS_nonneg r) (by linarith [hr_col.1])
      have h2 : 0 ≤ σ_S r := (hTrap_bd (u_S r)).1
      dsimp only [dγ_S]
      linarith

  have hγS_anti : Antitone γ_S :=
    antitone_of_deriv_nonpos
      (fun r => (hdγS r).differentiableAt)
      (fun r => by rw [(hdγS r).deriv]; exact hdγS_nonpos r)

  have hdγS_lo : ∀ r : ℝ, r_col + 4 * δ_r ≤ r → (3 / 14 : ℝ) ≤ -dγ_S r := by
    intro r hr
    have hu_ge : 1 / 4 ≤ u_S r := by
      dsimp only [u_S]
      rw [le_div_iff₀ (by linarith : 0 < 4 * δ_r)]
      linarith
    have hσ_ge : 3 / 14 ≤ σ_S r := by
      have hmono := hTrap_mono hu_ge
      have hp := hTrap_plat (1 / 4) ⟨by norm_num, by norm_num⟩
      dsimp only [σ_S]
      linarith
    have h1 : 0 ≤ dσ_S r * (r + 1 / 2) :=
      mul_nonneg (hdσS_nonneg r) (by linarith [hr_col.1, hδ_pos])
    dsimp only [dγ_S]
    linarith

  let D_comb : ℝ → ℝ → ℝ → ℝ :=
    fun lam w r => (1 - lam) * dγ_W r + lam * (-dγ_S r) + η * dσ_N r * w

  have hσN_le4 : ∀ r : ℝ, r ≤ r_col + 4 * δ_r → σ_N r = 0 ∧ dσ_N r = 0 := by
    intro r hr
    have hu0 : u_N r ≤ 0 := by
      dsimp only [u_N]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    obtain ⟨h0, hd0⟩ := hTrap_le0 (u_N r) hu0
    exact ⟨h0, by dsimp only [dσ_N]; rw [hd0, zero_div]⟩

  have hσN_ge6 : ∀ r : ℝ, r_col + 6 * δ_r ≤ r → σ_N r = 1 ∧ dσ_N r = 0 := by
    intro r hr
    have hu1 : 1 ≤ u_N r := by
      dsimp only [u_N]
      rw [le_div_iff₀ (by linarith : 0 < 2 * δ_r)]
      linarith
    obtain ⟨h1, hd0⟩ := hTrap_ge1 (u_N r) hu1
    exact ⟨h1, by dsimp only [dσ_N]; rw [hd0, zero_div]⟩

  have hD_win :
      ∀ (lam w r : ℝ), 0 ≤ lam → lam ≤ 1 → w ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        r_col + 4 * δ_r ≤ r → r ≤ r_col + 6 * δ_r →
        (101 / 336 : ℝ) * c₀ ≤ D_comb lam w r := by
    intro lam w r hlam0 hlam1 hw hr4 hr6
    have hw_lo := hdγW_lo r hr6
    have hs_lo := hdγS_lo r hr4
    have hs_c0 : (13 / 42 : ℝ) * c₀ ≤ -dγ_S r := by linarith [hc₀_lt]
    have h_conv : (13 / 42 : ℝ) * c₀ ≤ (1 - lam) * dγ_W r + lam * (-dγ_S r) := by
      nlinarith
    have h_eta_δ : η ≤ c₀ * δ_r / 32 := hη_le
    have hd_ub : deriv rbgTrap (u_N r) ≤ 8 / 7 := (hTrap_deriv_bd (u_N r)).2
    have hd_lb : 0 ≤ deriv rbgTrap (u_N r) := (hTrap_deriv_bd (u_N r)).1
    have h_prod_ub : η * dσ_N r ≤ c₀ / 56 := by
      dsimp only [dσ_N]
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2 * δ_r)]
      nlinarith [h_eta_δ, hd_ub, hd_lb, hη_pos, hc₀_pos, hδ_pos]
    have h_prod_lb : 0 ≤ η * dσ_N r := mul_nonneg (le_of_lt hη_pos) (hdσN_nonneg r)
    have h_pert : -(c₀ / 112) ≤ η * dσ_N r * w := by
      nlinarith [hw.1, h_prod_ub, h_prod_lb]
    dsimp only [D_comb]
    linarith

  have hD_nonneg :
      ∀ (lam w r : ℝ), 0 ≤ lam → lam ≤ 1 → w ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
        0 ≤ D_comb lam w r := by
    intro lam w r hlam0 hlam1 hw
    rcases le_or_gt r (r_col + 4 * δ_r) with hr4 | hr4
    · obtain ⟨_, hd0⟩ := hσN_le4 r hr4
      dsimp only [D_comb]
      rw [hd0]
      have h1 := hdγW_nonneg r
      have h2 := hdγS_nonpos r
      nlinarith
    · rcases le_or_gt (r_col + 6 * δ_r) r with hr6 | hr6
      · obtain ⟨_, hd0⟩ := hσN_ge6 r hr6
        dsimp only [D_comb]
        rw [hd0]
        have h1 := hdγW_nonneg r
        have h2 := hdγS_nonpos r
        nlinarith
      · have hpos := hD_win lam w r hlam0 hlam1 hw (le_of_lt hr4) (le_of_lt hr6)
        linarith [hc₀_pos]

  
  let L_RB : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p =>
    ((dγ_W p.1 + dσ_N p.1 * (η * p.2)) / c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (σ_N p.1 * η / c₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L_SB : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p =>
    (dγ_S p.1 - dσ_N p.1 * (η * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((1 - σ_N p.1) * η) • ContinuousLinearMap.snd ℝ ℝ ℝ

  have hRB_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt R_B (L_RB p) p := by
    intro p
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => γ_W x.1)
        (dγ_W p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := γ_W) (f := Prod.fst) p (hdγW p.1) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => σ_N x.1)
        (dσ_N p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := σ_N) (f := Prod.fst) p (hdσN p.1) hasFDerivAt_fst
    have h3 : HasFDerivAt (fun x : ℝ × ℝ => η * x.2)
        (η • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa using hasFDerivAt_snd.const_mul η
    have hW : HasFDerivAt W_B
        (dγ_W p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (σ_N p.1 • (η • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (η * p.2) • (dσ_N p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
      h1.add (h2.mul h3)
    have hR : HasFDerivAt (fun x : ℝ × ℝ => 3 / 4 + c₀⁻¹ * W_B x)
        (c₀⁻¹ • (dγ_W p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (σ_N p.1 • (η • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (η * p.2) • (dσ_N p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)))) p := by
      simpa using (hW.const_mul c₀⁻¹).const_add (3 / 4 : ℝ)
    have hfun : (fun x : ℝ × ℝ => 3 / 4 + c₀⁻¹ * W_B x) = R_B := by
      funext x
      dsimp only [R_B]
      ring
    rw [hfun] at hR
    convert hR using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [L_RB]
    field_simp [hc₀_ne]
    ring

  have hSB_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt S_B (L_SB p) p := by
    intro p
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => γ_S x.1)
        (dγ_S p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := γ_S) (f := Prod.fst) p (hdγS p.1) hasFDerivAt_fst
    have h20 : HasFDerivAt (fun x : ℝ × ℝ => σ_N x.1)
        (dσ_N p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := σ_N) (f := Prod.fst) p (hdσN p.1) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => 1 - σ_N x.1)
        ((-dσ_N p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      convert h20.const_sub (1 : ℝ) using 1
      apply ContinuousLinearMap.ext
      intro v
      simp
    have h3 : HasFDerivAt (fun x : ℝ × ℝ => η * x.2)
        (η • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa using hasFDerivAt_snd.const_mul η
    have hS := h1.add (h2.mul h3)
    change HasFDerivAt S_B _ p at hS
    convert hS using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [L_SB]
    ring

  have hGB_det_pos : ∀ p ∈ rectB, 0 < det2Linear ((L_RB p).prod (L_SB p)) := by
    rintro ⟨r, w₁⟩ ⟨hr, hw₁⟩
    have hdet_eq :
        det2Linear ((L_RB (r, w₁)).prod (L_SB (r, w₁))) =
          (η / c₀) * D_comb (σ_N r) w₁ r := by
      unfold det2Linear
      simp [L_RB, L_SB, D_comb]
      field_simp [hc₀_ne]
      ring
    rw [hdet_eq]
    apply mul_pos (div_pos hη_pos hc₀_pos)
    rcases le_or_gt r (r_col + 4 * δ_r) with hr4 | hr4
    · obtain ⟨h0, hd0⟩ := hσN_le4 r hr4
      dsimp only [D_comb]
      rw [h0, hd0]
      have hlo := hdγW_lo r (by linarith)
      nlinarith [hc₀_pos]
    · rcases le_or_gt (r_col + 6 * δ_r) r with hr6 | hr6
      · obtain ⟨h1, hd0⟩ := hσN_ge6 r hr6
        dsimp only [D_comb]
        rw [h1, hd0]
        have hlo := hdγS_lo r (by linarith)
        linarith
      · have hlo := hD_win (σ_N r) w₁ r (hTrap_bd (u_N r)).1 (hTrap_bd (u_N r)).2 hw₁
          (le_of_lt hr4) (le_of_lt hr6)
        nlinarith [hc₀_pos]

  
  have hGB_no_lt :
      ∀ p_a ∈ rectB, ∀ p_b ∈ rectB, p_a.1 < p_b.1 → G_B p_a = G_B p_b → False := by
    rintro ⟨r_a, w_a⟩ ⟨hra, hwa⟩ ⟨r_b, w_b⟩ ⟨hrb, hwb⟩ hlt hEq
    have hR_eq : R_B (r_a, w_a) = R_B (r_b, w_b) := (Prod.mk.inj hEq).1
    have hS_eq : S_B (r_a, w_a) = S_B (r_b, w_b) := (Prod.mk.inj hEq).2
    have hW_eq : W_B (r_a, w_a) = W_B (r_b, w_b) := by
      dsimp only [R_B] at hR_eq
      have hdiv : W_B (r_a, w_a) / c₀ = W_B (r_b, w_b) / c₀ := by linarith
      exact (div_left_inj' hc₀_ne).mp hdiv
    let lam : ℝ := σ_N r_b
    have hlam0 : 0 ≤ lam := (hTrap_bd (u_N r_b)).1
    have hlam1 : lam ≤ 1 := (hTrap_bd (u_N r_b)).2
    let Φ_B : ℝ → ℝ := fun r => (1 - lam) * W_B (r, w_a) - lam * S_B (r, w_a)
    have hΦ_eq : Φ_B r_a = Φ_B r_b := by
      dsimp only [Φ_B]
      rw [hW_eq, hS_eq]
      dsimp only [W_B, S_B, lam]
      ring
    have hΦ_deriv : ∀ r : ℝ, HasDerivAt Φ_B (D_comb lam w_a r) r := by
      intro r
      have hW_d : HasDerivAt (fun x => W_B (x, w_a)) (dγ_W r + dσ_N r * (η * w_a)) r := by
        dsimp only [W_B]
        exact (hdγW r).add ((hdσN r).mul_const (η * w_a))
      have hS_d : HasDerivAt (fun x => S_B (x, w_a)) (dγ_S r + (-dσ_N r) * (η * w_a)) r := by
        dsimp only [S_B]
        have hsub : HasDerivAt (fun x => 1 - σ_N x) (-dσ_N r) r := by
          simpa using (hdσN r).const_sub 1
        exact (hdγS r).add (hsub.mul_const (η * w_a))
      convert (hW_d.const_mul (1 - lam)).sub (hS_d.const_mul lam) using 1
      dsimp only [D_comb]
      ring
    have hΦ_diff : Differentiable ℝ Φ_B := fun r => (hΦ_deriv r).differentiableAt
    have hΦ_mono : Monotone Φ_B :=
      monotone_of_deriv_nonneg hΦ_diff (fun r => by
        rw [(hΦ_deriv r).deriv]
        exact hD_nonneg lam w_a r hlam0 hlam1 hwa)
    have hΦ_lt : Φ_B r_a < Φ_B r_b := by
      rcases le_or_gt r_b (r_col + 4 * δ_r) with hrb4 | hrb4
      · have hlam_z : lam = 0 := (hσN_le4 r_b hrb4).1
        have hstrict : StrictMonoOn Φ_B (Set.Icc r_a r_b) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc r_a r_b) hΦ_diff.continuous.continuousOn
          intro r hr_in
          rw [interior_Icc] at hr_in
          rw [(hΦ_deriv r).deriv]
          obtain ⟨_, hd0⟩ := hσN_le4 r (by linarith [hr_in.2])
          dsimp only [D_comb]
          rw [hlam_z, hd0]
          have hlo := hdγW_lo r (by linarith [hr_in.2])
          nlinarith [hc₀_pos]
        exact hstrict ⟨le_rfl, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_rfl⟩ hlt
      · rcases le_or_gt (r_col + 6 * δ_r) r_a with hra6 | hra6
        · have hlam_o : lam = 1 := (hσN_ge6 r_b (by linarith)).1
          have hstrict : StrictMonoOn Φ_B (Set.Icc r_a r_b) := by
            apply strictMonoOn_of_deriv_pos (convex_Icc r_a r_b) hΦ_diff.continuous.continuousOn
            intro r hr_in
            rw [interior_Icc] at hr_in
            rw [(hΦ_deriv r).deriv]
            obtain ⟨_, hd0⟩ := hσN_ge6 r (by linarith [hr_in.1])
            dsimp only [D_comb]
            rw [hlam_o, hd0]
            have hlo := hdγS_lo r (by linarith [hr_in.1])
            linarith
          exact hstrict ⟨le_rfl, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_rfl⟩ hlt
        · let u := max r_a (r_col + 4 * δ_r)
          let v := min r_b (r_col + 6 * δ_r)
          have huv : u < v :=
            max_lt (lt_min hlt hra6) (lt_min hrb4 (by linarith))
          have hau : r_a ≤ u := le_max_left _ _
          have hvb : v ≤ r_b := min_le_left _ _
          have hstrict : StrictMonoOn Φ_B (Set.Icc u v) := by
            apply strictMonoOn_of_deriv_pos (convex_Icc u v) hΦ_diff.continuous.continuousOn
            intro r hr_in
            rw [interior_Icc] at hr_in
            rw [(hΦ_deriv r).deriv]
            have hr4' : r_col + 4 * δ_r ≤ r := le_trans (le_max_right _ _) (le_of_lt hr_in.1)
            have hr6' : r ≤ r_col + 6 * δ_r := le_trans (le_of_lt hr_in.2) (min_le_right _ _)
            have hlo := hD_win lam w_a r hlam0 hlam1 hwa hr4' hr6'
            nlinarith [hc₀_pos]
          have huv_lt : Φ_B u < Φ_B v :=
            hstrict ⟨le_rfl, le_of_lt huv⟩ ⟨le_of_lt huv, le_rfl⟩ huv
          exact lt_of_le_of_lt (hΦ_mono hau) (lt_of_lt_of_le huv_lt (hΦ_mono hvb))
    linarith

  have hGB_inj : Set.InjOn G_B rectB := by
    rintro ⟨r_a, w_a⟩ ha ⟨r_b, w_b⟩ hb hEq
    have hr_eq : r_a = r_b := by
      rcases lt_trichotomy r_a r_b with hlt | heq | hgt
      · exact False.elim (hGB_no_lt (r_a, w_a) ha (r_b, w_b) hb hlt hEq)
      · exact heq
      · exact False.elim (hGB_no_lt (r_b, w_b) hb (r_a, w_a) ha hgt hEq.symm)
    subst hr_eq
    have hR_eq : R_B (r_a, w_a) = R_B (r_a, w_b) := (Prod.mk.inj hEq).1
    have hS_eq : S_B (r_a, w_a) = S_B (r_a, w_b) := (Prod.mk.inj hEq).2
    have hW_eq : W_B (r_a, w_a) = W_B (r_a, w_b) := by
      dsimp only [R_B] at hR_eq
      exact (div_left_inj' hc₀_ne).mp (by linarith)
    have hsum : W_B (r_a, w_a) + S_B (r_a, w_a) = W_B (r_a, w_b) + S_B (r_a, w_b) := by
      rw [hW_eq, hS_eq]
    have hdiff : η * (w_a - w_b) = 0 := by
      dsimp only [W_B, S_B] at hsum
      linarith
    have hw_eq : w_a = w_b := by
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact False.elim (hη_ne h0)
      · linarith
    exact Prod.ext rfl hw_eq

  
  have hRB_alt :
      ∀ r w₁ : ℝ, R_B (r, w₁) = 3 / 4 + (1 - σ_W r) * (r - 3 / 4) + σ_N r * (η / c₀) * w₁ := by
    intro r w₁
    dsimp only [R_B, W_B, γ_W]
    field_simp [hc₀_ne]
    ring

  have hγS_ge34 : ∀ s : ℝ, 3 / 4 ≤ s → γ_S s = -1 - s := by
    intro s hs
    have hu1 : 1 ≤ u_S s := by
      dsimp only [u_S]
      rw [le_div_iff₀ (by linarith : 0 < 4 * δ_r)]
      linarith
    dsimp only [γ_S, σ_S]
    rw [(hTrap_ge1 (u_S s) hu1).1]
    ring

  have hγS_rcol : γ_S r_col = -1 / 2 := by
    have hu0 : u_S r_col ≤ 0 := by
      dsimp only [u_S]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    dsimp only [γ_S, σ_S]
    rw [(hTrap_le0 (u_S r_col) hu0).1]
    ring

  have h_pert_R : ∀ r : ℝ, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      -(δ_r / 64) < σ_N r * (η / c₀) * w₁ ∧ σ_N r * (η / c₀) * w₁ < δ_r / 64 := by
    intro r w₁ hw₁
    have h_ec : η / c₀ ≤ δ_r / 32 := by
      rw [div_le_iff₀ hc₀_pos]
      have h_eta_δ : η ≤ c₀ * δ_r / 32 := hη_le
      linarith
    have h_ec_pos : 0 < η / c₀ := div_pos hη_pos hc₀_pos
    obtain ⟨hσ0, hσ1⟩ := hTrap_bd (u_N r)
    have h_prod_ub : σ_N r * (η / c₀) ≤ δ_r / 32 := by nlinarith
    have h_prod_lb : 0 ≤ σ_N r * (η / c₀) := mul_nonneg hσ0 (le_of_lt h_ec_pos)
    rcases eq_or_lt_of_le h_prod_lb with hzero | hpos
    · rw [← hzero, zero_mul]
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by nlinarith [hw₁.1], by nlinarith [hw₁.2]⟩

  have h_pert_S : ∀ r : ℝ, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      -(1 / 1024 : ℝ) < (1 - σ_N r) * (η * w₁) ∧ (1 - σ_N r) * (η * w₁) < 1 / 1024 := by
    intro r w₁ hw₁
    obtain ⟨hσ0, hσ1⟩ := hTrap_bd (u_N r)
    have h1_lb : 0 ≤ 1 - σ_N r := by linarith
    have h1_ub : 1 - σ_N r ≤ 1 := by linarith
    have hew_lo : -(1 / 1024 : ℝ) < η * w₁ := by nlinarith [hw₁.1, hη_pos, hη_lt512]
    have hew_hi : η * w₁ < 1 / 1024 := by nlinarith [hw₁.2, hη_pos, hη_lt512]
    exact ⟨by nlinarith, by nlinarith⟩

  have hGB_maps : ∀ p ∈ rectB,
      r_col < R_B p ∧ R_B p < (3 / 4 + 7 / 8) / 2 ∧ S_B p ∈ Set.Ioo (-7 : ℝ) 0 := by
    rintro ⟨r, w₁⟩ ⟨hr, hw₁⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hRB_alt]
      obtain ⟨hσW0, hσW1⟩ := hTrap_bd (u_W r)
      obtain ⟨hp_lo, _⟩ := h_pert_R r w₁ hw₁
      rcases le_or_gt r (r_col + 4 * δ_r) with hr4 | hr4
      · rw [(hσN_le4 r hr4).1]
        have h_term : r - 3 / 4 ≤ (1 - σ_W r) * (r - 3 / 4) := by nlinarith
        linarith [hr.1]
      · rcases lt_or_ge r (3 / 4) with hr34 | hr34
        · have h_term : -4 * δ_r ≤ (1 - σ_W r) * (r - 3 / 4) := by nlinarith
          linarith
        · have hu1 : 1 ≤ u_W r := by
            dsimp only [u_W]
            rw [le_div_iff₀ (by linarith : 0 < 6 * δ_r)]
            linarith
          have hσW_eq1 : σ_W r = 1 := (hTrap_ge1 (u_W r) hu1).1
          rw [hσW_eq1]
          linarith
    · rw [hRB_alt]
      obtain ⟨hσW0, hσW1⟩ := hTrap_bd (u_W r)
      obtain ⟨_, hp_hi⟩ := h_pert_R r w₁ hw₁
      rcases lt_or_ge r (3 / 4) with hr34 | hr34
      · have h_term : (1 - σ_W r) * (r - 3 / 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      · have hu1 : 1 ≤ u_W r := by
          dsimp only [u_W]
          rw [le_div_iff₀ (by linarith : 0 < 6 * δ_r)]
          linarith
        have hσW_eq1 : σ_W r = 1 := (hTrap_ge1 (u_W r) hu1).1
        rw [hσW_eq1]
        linarith
    · obtain ⟨hs_lo, hs_hi⟩ := h_pert_S r w₁ hw₁
      have hγ_lo : -3 ≤ γ_S r := by
        have h2 := hγS_ge34 2 (by norm_num)
        have hm := hγS_anti (le_of_lt hr.2)
        linarith
      have hγ_hi : γ_S r ≤ -1 / 2 := by
        have hm := hγS_anti (le_of_lt hr.1)
        linarith [hγS_rcol]
      dsimp only [S_B]
      exact ⟨by linarith, by linarith⟩

  have hSB_le1 : ∀ p ∈ rectB, p.1 ≤ 1 → S_B p ∈ Set.Ico (-2 : ℝ) 0 := by
    rintro ⟨r, w₁⟩ hp hr1
    have h_lt0 : S_B (r, w₁) < 0 := (hGB_maps (r, w₁) hp).2.2.2
    refine ⟨?_, h_lt0⟩
    rcases lt_or_ge r (r_col + 6 * δ_r) with hr6 | hr6
    · have hγ_lo : -7 / 4 ≤ γ_S r := by
        have h34 := hγS_ge34 (3 / 4) le_rfl
        have hm := hγS_anti (show r ≤ 3 / 4 by linarith)
        linarith
      obtain ⟨hs_lo, _⟩ := h_pert_S r w₁ hp.2
      dsimp only [S_B]
      linarith
    · obtain ⟨hσ1, _⟩ := hσN_ge6 r hr6
      have hγ_lo : -2 ≤ γ_S r := by
        have h1 := hγS_ge34 1 (by norm_num)
        have hm := hγS_anti hr1
        linarith
      dsimp only [S_B]
      rw [hσ1]
      linarith

  have hGB_in : ∀ r ∈ Set.Ioo r_col (r_col + 2 * δ_r), ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      R_B (r, w₁) = r ∧ S_B (r, w₁) = -1 / 2 + η * w₁ := by
    intro r hr w₁ _
    have huW : u_W r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) (by linarith)
    have huS : u_S r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) (by linarith)
    have hσW0 : σ_W r = 0 := (hTrap_le0 (u_W r) huW).1
    have hσS0 : σ_S r = 0 := (hTrap_le0 (u_S r) huS).1
    have hσN0 : σ_N r = 0 := (hσN_le4 r (by linarith [hr.2])).1
    refine ⟨?_, ?_⟩
    · rw [hRB_alt, hσW0, hσN0]
      ring
    · dsimp only [S_B, γ_S]
      rw [hσS0, hσN0]
      ring

  have hGB_out : ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      R_B (r, w₁) = 3 / 4 + (η / c₀) * w₁ ∧ S_B (r, w₁) = -1 - r := by
    intro r hr w₁ _
    have huW : 1 ≤ u_W r := by
      dsimp only [u_W]
      rw [le_div_iff₀ (by linarith : 0 < 6 * δ_r)]
      linarith [hr.1]
    have hσW1 : σ_W r = 1 := (hTrap_ge1 (u_W r) huW).1
    have hσN1 : σ_N r = 1 := (hσN_ge6 r (by linarith [hr.1])).1
    have hγS_eq : γ_S r = -1 - r := hγS_ge34 r (by linarith [hr.1])
    refine ⟨?_, ?_⟩
    · rw [hRB_alt, hσW1, hσN1]
      ring
    · dsimp only [S_B]
      rw [hγS_eq, hσN1]
      ring

  
  
  
  let Ψ_elbB : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q =>
    (((R_B (polarRadius q.1, q.2) / polarRadius q.1) * q.1.1,
      (R_B (polarRadius q.1, q.2) / polarRadius q.1) * q.1.2),
     S_B (polarRadius q.1, q.2))

  have hPolar_ann :
      ∀ (z : ℝ × ℝ) (a b : ℝ), 0 < a → a < b →
        a ^ 2 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 < b ^ 2 →
        0 < polarRadius z ∧ polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 ∧
        polarRadius z ∈ Set.Ioo a b := by
    intro z a b ha hab hlo hhi
    have hz_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := lt_trans (pow_pos ha 2) hlo
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hz_pos
    have hr_sq : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
      Real.sq_sqrt (le_of_lt hz_pos)
    have hb_pos : 0 < b := lt_trans ha hab
    refine ⟨hr_pos, hr_sq, ⟨by nlinarith, by nlinarith⟩⟩

  have hDom_rect : ∀ q ∈ domB,
      0 < polarRadius q.1 ∧ polarRadius q.1 ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 ∧
      (polarRadius q.1, q.2) ∈ rectB := by
    rintro ⟨z, w₁⟩ ⟨⟨hlo, hhi⟩, hw₁⟩
    obtain ⟨hr_pos, hr_sq, hr_Ioo⟩ :=
      hPolar_ann z r_col 2 hr_col_pos (by linarith [hr_col.2]) hlo hhi
    exact ⟨hr_pos, hr_sq, ⟨hr_Ioo, hw₁⟩⟩

  have hNorm_eq : ∀ q ∈ domB,
      (Ψ_elbB q).1.1 ^ 2 + (Ψ_elbB q).1.2 ^ 2 = (R_B (polarRadius q.1, q.2)) ^ 2 := by
    intro q hq
    obtain ⟨hr_pos, hr_sq, _⟩ := hDom_rect q hq
    have hr_ne : polarRadius q.1 ≠ 0 := ne_of_gt hr_pos
    dsimp only [Ψ_elbB]
    calc ((R_B (polarRadius q.1, q.2) / polarRadius q.1) * q.1.1) ^ 2 +
          ((R_B (polarRadius q.1, q.2) / polarRadius q.1) * q.1.2) ^ 2
      _ = (R_B (polarRadius q.1, q.2) / polarRadius q.1) ^ 2 * (q.1.1 ^ 2 + q.1.2 ^ 2) := by ring
      _ = (R_B (polarRadius q.1, q.2) / polarRadius q.1) ^ 2 * polarRadius q.1 ^ 2 := by rw [hr_sq]
      _ = (R_B (polarRadius q.1, q.2)) ^ 2 := by
          field_simp [hr_ne]

  
  have hDom_open : IsOpen domB := by
    have hAnn : IsOpen {z : ℝ × ℝ | r_col ^ 2 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2} :=
      (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
    exact hAnn.prod isOpen_Ioo

  have hΨ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_elbB domB := by
    rw [hDom_open.contDiffOn_iff]
    intro q hq
    obtain ⟨hr_pos, _, _⟩ := hDom_rect q hq
    have hr_ne : polarRadius q.1 ≠ 0 := ne_of_gt hr_pos
    have hsq_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2) :=
      ((contDiff_fst.comp contDiff_fst).pow 2).add ((contDiff_snd.comp contDiff_fst).pow 2)
    have hsq_ne : q.1.1 ^ 2 + q.1.2 ^ 2 ≠ 0 := ne_of_gt (lt_trans (pow_pos hr_col_pos 2) hq.1.1)
    have hrad_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => polarRadius x.1) q :=
      hsq_sm.contDiffAt.sqrt hsq_ne
    have hp_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => (polarRadius x.1, x.2)) q :=
      hrad_at.prodMk contDiff_snd.contDiffAt
    have hR_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2)) q :=
      hRB_sm.contDiffAt.comp q hp_at
    have hS_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => S_B (polarRadius x.1, x.2)) q :=
      hSB_sm.contDiffAt.comp q hp_at
    have hdiv_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2) / polarRadius x.1) q :=
      hR_at.div hrad_at hr_ne
    have hx1_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => x.1.1) q :=
      (contDiff_fst.comp contDiff_fst).contDiffAt
    have hx2_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => x.1.2) q :=
      (contDiff_snd.comp contDiff_fst).contDiffAt
    exact ((hdiv_at.mul hx1_at).prodMk (hdiv_at.mul hx2_at)).prodMk hS_at

  
  have hΨ_inj : Set.InjOn Ψ_elbB domB := by
    intro q hq q' hq' hEq
    obtain ⟨hr_pos, _, hp_mem⟩ := hDom_rect q hq
    obtain ⟨hr'_pos, _, hp'_mem⟩ := hDom_rect q' hq'
    have hR_pos : 0 < R_B (polarRadius q.1, q.2) :=
      lt_trans hr_col_pos (hGB_maps _ hp_mem).1
    have hR'_pos : 0 < R_B (polarRadius q'.1, q'.2) :=
      lt_trans hr_col_pos (hGB_maps _ hp'_mem).1
    have h1_eq : (Ψ_elbB q).1 = (Ψ_elbB q').1 := (Prod.mk.inj hEq).1
    have hS_eq : S_B (polarRadius q.1, q.2) = S_B (polarRadius q'.1, q'.2) := (Prod.mk.inj hEq).2
    have hsq_eq : (R_B (polarRadius q.1, q.2)) ^ 2 = (R_B (polarRadius q'.1, q'.2)) ^ 2 := by
      rw [← hNorm_eq q hq, ← hNorm_eq q' hq', h1_eq]
    have hR_eq : R_B (polarRadius q.1, q.2) = R_B (polarRadius q'.1, q'.2) := by
      nlinarith
    have hp_eq : (polarRadius q.1, q.2) = (polarRadius q'.1, q'.2) :=
      hGB_inj hp_mem hp'_mem (Prod.ext hR_eq hS_eq)
    have hrad_eq : polarRadius q.1 = polarRadius q'.1 := (Prod.mk.inj hp_eq).1
    have hw_eq : q.2 = q'.2 := (Prod.mk.inj hp_eq).2
    let c := R_B (polarRadius q.1, q.2) / polarRadius q.1
    have hc_ne : c ≠ 0 := ne_of_gt (div_pos hR_pos hr_pos)
    have h11 : c * q.1.1 = c * q'.1.1 := by
      have h : (R_B (polarRadius q.1, q.2) / polarRadius q.1) * q.1.1 =
          (R_B (polarRadius q'.1, q'.2) / polarRadius q'.1) * q'.1.1 := (Prod.mk.inj h1_eq).1
      rw [← hp_eq, ← hrad_eq] at h
      exact h
    have h12 : c * q.1.2 = c * q'.1.2 := by
      have h : (R_B (polarRadius q.1, q.2) / polarRadius q.1) * q.1.2 =
          (R_B (polarRadius q'.1, q'.2) / polarRadius q'.1) * q'.1.2 := (Prod.mk.inj h1_eq).2
      rw [← hp_eq, ← hrad_eq] at h
      exact h
    exact Prod.ext (Prod.ext (mul_left_cancel₀ hc_ne h11) (mul_left_cancel₀ hc_ne h12)) hw_eq

  
  have hΨ_reg : ∀ q ∈ domB, DifferentiableAt ℝ Ψ_elbB q ∧ Function.Bijective (fderiv ℝ Ψ_elbB q) := by
    intro q hq
    obtain ⟨hr_pos, hr_sq, hp_mem⟩ := hDom_rect q hq
    let z := q.1
    let w₁ := q.2
    let r := polarRadius z
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    let p : ℝ × ℝ := (r, w₁)
    let R₀ := R_B p
    have hR₀_pos : 0 < R₀ := lt_trans hr_col_pos (hGB_maps p hp_mem).1
    have hR₀_ne : R₀ ≠ 0 := ne_of_gt hR₀_pos

    let L₁ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let L₂ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let L₃ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ

    have hf₁ : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.1.1) L₁ q :=
      hasFDerivAt_fst.comp q hasFDerivAt_fst
    have hf₂ : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.1.2) L₂ q :=
      hasFDerivAt_snd.comp q hasFDerivAt_fst
    have hf₃ : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.2) L₃ q :=
      hasFDerivAt_snd

    have hsq_fd : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2)
        ((2 * z.1) • L₁ + (2 * z.2) • L₂) q := by
      have hm1 := hf₁.mul hf₁
      have hm2 := hf₂.mul hf₂
      have hsum : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.1.1 * x.1.1 + x.1.2 * x.1.2)
          ((q.1.1 • L₁ + q.1.1 • L₁) + (q.1.2 • L₂ + q.1.2 • L₂)) q := hm1.add hm2
      have hfun : (fun x : (ℝ × ℝ) × ℝ => x.1.1 * x.1.1 + x.1.2 * x.1.2) =
          (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2) := by
        funext x
        ring
      rw [hfun] at hsum
      convert hsum using 1
      apply ContinuousLinearMap.ext
      intro v
      simp [L₁, L₂, z]
      ring

    have hsq_ne : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := ne_of_gt (lt_trans (pow_pos hr_col_pos 2) hq.1.1)
    let L_r : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (z.1 / r) • L₁ + (z.2 / r) • L₂
    have hr_fd : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => polarRadius x.1) L_r q := by
      have hs := hsq_fd.sqrt hsq_ne
      change HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => polarRadius x.1) _ q at hs
      convert hs using 1
      apply ContinuousLinearMap.ext
      intro v
      have hr_def : √(q.1.1 ^ 2 + q.1.2 ^ 2) = r := rfl
      rw [hr_def]
      simp [L_r, L₁, L₂, z]
      field_simp [hr_ne]

    have hp_fd : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => (polarRadius x.1, x.2)) (L_r.prod L₃) q :=
      hr_fd.prodMk hf₃
    have hR_comp : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2))
        ((L_RB p).comp (L_r.prod L₃)) q :=
      HasFDerivAt.comp (g := R_B) q (hRB_fderiv p) hp_fd
    have hS_comp : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => S_B (polarRadius x.1, x.2))
        ((L_SB p).comp (L_r.prod L₃)) q :=
      HasFDerivAt.comp (g := S_B) q (hSB_fderiv p) hp_fd
    have hrinv_fd : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => (polarRadius x.1)⁻¹)
        ((-(r ^ 2)⁻¹) • L_r) q :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) q (hasDerivAt_inv hr_ne) hr_fd
    have hdiv_fd : HasFDerivAt
        (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2) / polarRadius x.1)
        (R₀ • ((-(r ^ 2)⁻¹) • L_r) + r⁻¹ • ((L_RB p).comp (L_r.prod L₃))) q := by
      have hm : HasFDerivAt
          (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2) * (polarRadius x.1)⁻¹)
          (R₀ • ((-(r ^ 2)⁻¹) • L_r) + r⁻¹ • ((L_RB p).comp (L_r.prod L₃))) q :=
        hR_comp.mul hrinv_fd
      have hfun : (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2) * (polarRadius x.1)⁻¹) =
          (fun x : (ℝ × ℝ) × ℝ => R_B (polarRadius x.1, x.2) / polarRadius x.1) := by
        funext x
        exact (div_eq_mul_inv _ _).symm
      rwa [hfun] at hm

    let L_c := R₀ • ((-(r ^ 2)⁻¹) • L_r) + r⁻¹ • ((L_RB p).comp (L_r.prod L₃))
    let L_Ψ := (((R₀ / r) • L₁ + z.1 • L_c).prod ((R₀ / r) • L₂ + z.2 • L_c)).prod
      ((L_SB p).comp (L_r.prod L₃))
    have hΨ_fd : HasFDerivAt Ψ_elbB L_Ψ q :=
      (((hdiv_fd.mul hf₁).prodMk (hdiv_fd.mul hf₂)).prodMk hS_comp)

    refine ⟨hΨ_fd.differentiableAt, ?_⟩
    rw [hΨ_fd.fderiv]

    let R_r : ℝ := (dγ_W r + dσ_N r * (η * w₁)) / c₀
    let R_w : ℝ := σ_N r * η / c₀
    let S_r : ℝ := dγ_S r - dσ_N r * (η * w₁)
    let S_w : ℝ := (1 - σ_N r) * η
    let Δ : ℝ := R_r * S_w - S_r * R_w
    have hΔ_eq : Δ = det2Linear ((L_RB p).prod (L_SB p)) := by
      unfold det2Linear
      simp [Δ, R_r, R_w, S_r, S_w, p, L_RB, L_SB]
    have hΔ_pos : 0 < Δ := hΔ_eq ▸ hGB_det_pos p hp_mem
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos

    have hLΨ_eval : ∀ v : (ℝ × ℝ) × ℝ,
        let dr := (z.1 * v.1.1 + z.2 * v.1.2) / r
        L_Ψ v =
          (((((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.1 + (R₀ / r) * v.1.1,
            (((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.2 + (R₀ / r) * v.1.2),
           S_r * dr + S_w * v.2) := by
      intro v
      have hLr_v : L_r v = (z.1 * v.1.1 + z.2 * v.1.2) / r := by
        simp [L_r, L₁, L₂]
        ring
      have hLRB_v : ((L_RB p).comp (L_r.prod L₃)) v = R_r * L_r v + R_w * v.2 := by
        simp [L_RB, L₃, p, R_r, R_w]
      have hLSB_v : ((L_SB p).comp (L_r.prod L₃)) v = S_r * L_r v + S_w * v.2 := by
        simp [L_SB, L₃, p, S_r, S_w]
      have hL1_v : L₁ v = v.1.1 := rfl
      have hL2_v : L₂ v = v.1.2 := rfl
      ext
      · simp only [L_Ψ, L_c, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          smul_eq_mul, hLRB_v, hLr_v, hL1_v]
        field_simp [hr_ne]
        ring
      · simp only [L_Ψ, L_c, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          smul_eq_mul, hLRB_v, hLr_v, hL2_v]
        field_simp [hr_ne]
        ring
      · simp only [L_Ψ, ContinuousLinearMap.prod_apply, hLSB_v, hLr_v]

    let M_inv : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun y =>
      let y_r := (z.1 * y.1.1 + z.2 * y.1.2) / r
      let y_θ := (-z.2 * y.1.1 + z.1 * y.1.2) / r
      let dr_rec := (S_w * y_r - R_w * y.2) / Δ
      let dw_rec := (-S_r * y_r + R_r * y.2) / Δ
      let dθ_rec := (r / R₀) * y_θ
      ((dr_rec * (z.1 / r) - dθ_rec * (z.2 / r),
        dr_rec * (z.2 / r) + dθ_rec * (z.1 / r)),
       dw_rec)

    have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := hr_sq.symm

    have hLeft : Function.LeftInverse M_inv L_Ψ := by
      intro v
      let dr := (z.1 * v.1.1 + z.2 * v.1.2) / r
      let dθ := (-z.2 * v.1.1 + z.1 * v.1.2) / r
      let y := L_Ψ v
      have hy_eq : y =
          (((((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.1 + (R₀ / r) * v.1.1,
            (((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.2 + (R₀ / r) * v.1.2),
           S_r * dr + S_w * v.2) := hLΨ_eval v
      have hdr_dot : z.1 * v.1.1 + z.2 * v.1.2 = r * dr := by
        dsimp only [dr]
        field_simp [hr_ne]
      have hdθ_dot : -z.2 * v.1.1 + z.1 * v.1.2 = r * dθ := by
        dsimp only [dθ]
        field_simp [hr_ne]
      have hy_r : (z.1 * y.1.1 + z.2 * y.1.2) / r = R_r * dr + R_w * v.2 := by
        rw [hy_eq]
        dsimp only
        have hdot :
            z.1 * ((((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.1 + (R₀ / r) * v.1.1) +
            z.2 * ((((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.2 + (R₀ / r) * v.1.2) =
              (((R_r - R₀ / r) * dr + R_w * v.2) / r) * (z.1 ^ 2 + z.2 ^ 2) +
              (R₀ / r) * (z.1 * v.1.1 + z.2 * v.1.2) := by ring
        rw [hdot, hz_sq, hdr_dot]
        field_simp [hr_ne]
        ring
      have hy_θ : (-z.2 * y.1.1 + z.1 * y.1.2) / r = (R₀ / r) * dθ := by
        rw [hy_eq]
        dsimp only
        have hdot :
            -z.2 * ((((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.1 + (R₀ / r) * v.1.1) +
            z.1 * ((((R_r - R₀ / r) * dr + R_w * v.2) / r) * z.2 + (R₀ / r) * v.1.2) =
              (R₀ / r) * (-z.2 * v.1.1 + z.1 * v.1.2) := by ring
        rw [hdot, hdθ_dot]
        field_simp [hr_ne]
      have hy_s : y.2 = S_r * dr + S_w * v.2 := by
        rw [hy_eq]
      have hdr_rec : (S_w * ((z.1 * y.1.1 + z.2 * y.1.2) / r) - R_w * y.2) / Δ = dr := by
        rw [hy_r, hy_s, div_eq_iff hΔ_ne]
        dsimp only [Δ]
        ring
      have hdw_rec : (-S_r * ((z.1 * y.1.1 + z.2 * y.1.2) / r) + R_r * y.2) / Δ = v.2 := by
        rw [hy_r, hy_s, div_eq_iff hΔ_ne]
        dsimp only [Δ]
        ring
      have hdθ_rec : (r / R₀) * ((-z.2 * y.1.1 + z.1 * y.1.2) / r) = dθ := by
        rw [hy_θ]
        field_simp [hr_ne, hR₀_ne]
      show M_inv y = v
      dsimp only [M_inv]
      rw [hdr_rec, hdw_rec, hdθ_rec]
      ext
      · dsimp only [dr, dθ]
        have hnum :
            ((z.1 * v.1.1 + z.2 * v.1.2) / r) * (z.1 / r) -
            ((-z.2 * v.1.1 + z.1 * v.1.2) / r) * (z.2 / r) =
              ((z.1 ^ 2 + z.2 ^ 2) * v.1.1) / r ^ 2 := by ring
        rw [hnum, hz_sq]
        field_simp [hr_ne]
      · dsimp only [dr, dθ]
        have hnum :
            ((z.1 * v.1.1 + z.2 * v.1.2) / r) * (z.2 / r) +
            ((-z.2 * v.1.1 + z.1 * v.1.2) / r) * (z.1 / r) =
              ((z.1 ^ 2 + z.2 ^ 2) * v.1.2) / r ^ 2 := by ring
        rw [hnum, hz_sq]
        field_simp [hr_ne]
      · rfl

    have hRight : Function.RightInverse M_inv L_Ψ := by
      intro y
      let y_r := (z.1 * y.1.1 + z.2 * y.1.2) / r
      let y_θ := (-z.2 * y.1.1 + z.1 * y.1.2) / r
      let dr_rec := (S_w * y_r - R_w * y.2) / Δ
      let dw_rec := (-S_r * y_r + R_r * y.2) / Δ
      let dθ_rec := (r / R₀) * y_θ
      let v := M_inv y
      have hv_dr : (z.1 * v.1.1 + z.2 * v.1.2) / r = dr_rec := by
        dsimp only [v, M_inv]
        have hdot :
            z.1 * (dr_rec * (z.1 / r) - dθ_rec * (z.2 / r)) +
            z.2 * (dr_rec * (z.2 / r) + dθ_rec * (z.1 / r)) =
              dr_rec * (z.1 ^ 2 + z.2 ^ 2) / r := by ring
        rw [hdot, hz_sq]
        field_simp [hr_ne]
      have hv_2 : v.2 = dw_rec := rfl
      have hR_sys : R_r * dr_rec + R_w * dw_rec = y_r := by
        have hcomb : R_r * dr_rec + R_w * dw_rec =
            (R_r * (S_w * y_r - R_w * y.2) + R_w * (-S_r * y_r + R_r * y.2)) / Δ := by
          dsimp only [dr_rec, dw_rec]
          ring
        rw [hcomb, div_eq_iff hΔ_ne]
        dsimp only [Δ]
        ring
      have hS_sys : S_r * dr_rec + S_w * dw_rec = y.2 := by
        have hcomb : S_r * dr_rec + S_w * dw_rec =
            (S_r * (S_w * y_r - R_w * y.2) + S_w * (-S_r * y_r + R_r * y.2)) / Δ := by
          dsimp only [dr_rec, dw_rec]
          ring
        rw [hcomb, div_eq_iff hΔ_ne]
        dsimp only [Δ]
        ring
      show L_Ψ v = y
      rw [hLΨ_eval v, hv_dr, hv_2]
      have h_rad_part : (R_r - R₀ / r) * dr_rec + R_w * dw_rec = y_r - (R₀ / r) * dr_rec := by
        linarith [hR_sys]
      rw [h_rad_part, hS_sys]
      ext
      · dsimp only [v, M_inv, dθ_rec]
        have hsimp :
            ((y_r - R₀ / r * dr_rec) / r) * z.1 +
            (R₀ / r) * (dr_rec * (z.1 / r) - (r / R₀) * y_θ * (z.2 / r)) =
              (y_r * z.1 - y_θ * z.2) / r := by
          field_simp [hr_ne, hR₀_ne]
          ring
        rw [hsimp]
        dsimp only [y_r, y_θ]
        have hnum :
            (((z.1 * y.1.1 + z.2 * y.1.2) / r) * z.1 -
             ((-z.2 * y.1.1 + z.1 * y.1.2) / r) * z.2) / r =
              ((z.1 ^ 2 + z.2 ^ 2) * y.1.1) / r ^ 2 := by ring
        rw [hnum, hz_sq]
        field_simp [hr_ne]
      · dsimp only [v, M_inv, dθ_rec]
        have hsimp :
            ((y_r - R₀ / r * dr_rec) / r) * z.2 +
            (R₀ / r) * (dr_rec * (z.2 / r) + (r / R₀) * y_θ * (z.1 / r)) =
              (y_r * z.2 + y_θ * z.1) / r := by
          field_simp [hr_ne, hR₀_ne]
          ring
        rw [hsimp]
        dsimp only [y_r, y_θ]
        have hnum :
            (((z.1 * y.1.1 + z.2 * y.1.2) / r) * z.2 +
             ((-z.2 * y.1.1 + z.1 * y.1.2) / r) * z.1) / r =
              ((z.1 ^ 2 + z.2 ^ 2) * y.1.2) / r ^ 2 := by ring
        rw [hnum, hz_sq]
        field_simp [hr_ne]
      · rfl

    exact ⟨hLeft.injective, hRight.surjective⟩

  
  have hΨ_maps : ∀ q ∈ domB,
      r_col ^ 2 < (Ψ_elbB q).1.1 ^ 2 + (Ψ_elbB q).1.2 ^ 2 ∧
      (Ψ_elbB q).1.1 ^ 2 + (Ψ_elbB q).1.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2 ∧
      (Ψ_elbB q).2 ∈ Set.Ioo (-7 : ℝ) 0 := by
    intro q hq
    obtain ⟨_, _, hp_mem⟩ := hDom_rect q hq
    obtain ⟨hR_lo, hR_hi, hS_mem⟩ := hGB_maps _ hp_mem
    rw [hNorm_eq q hq]
    exact ⟨by nlinarith [hr_col_pos], by nlinarith [hr_col_pos], hS_mem⟩

  have hΨ_quot : ∀ q ∈ domB, q.1.1 ^ 2 + q.1.2 ^ 2 ≤ 1 → (Ψ_elbB q).2 ∈ Set.Ico (-2 : ℝ) 0 := by
    intro q hq hle1
    obtain ⟨hr_pos, hr_sq, hp_mem⟩ := hDom_rect q hq
    have hr_le1 : polarRadius q.1 ≤ 1 := by nlinarith
    exact hSB_le1 _ hp_mem hr_le1

  have hΨ_in : ∀ z : ℝ × ℝ,
      r_col ^ 2 < z.1 ^ 2 + z.2 ^ 2 →
      z.1 ^ 2 + z.2 ^ 2 < (r_col + 2 * δ_r) ^ 2 →
      ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Ψ_elbB (z, w₁) = (z, -1 / 2 + η * w₁) := by
    intro z hlo hhi w₁ hw₁
    obtain ⟨hr_pos, _, hr_Ioo⟩ :=
      hPolar_ann z r_col (r_col + 2 * δ_r) hr_col_pos (by linarith) hlo hhi
    have hr_ne : polarRadius z ≠ 0 := ne_of_gt hr_pos
    obtain ⟨hR_eq, hS_eq⟩ := hGB_in (polarRadius z) hr_Ioo w₁ hw₁
    dsimp only [Ψ_elbB]
    rw [hR_eq, hS_eq, div_self hr_ne, one_mul, one_mul]

  have hΨ_out : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      let r_eff := 3 / 4 + (η / c₀) * w₁
      r_eff ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2) ∧
      Ψ_elbB ((r * Real.cos θ, r * Real.sin θ), w₁) =
        ((r_eff * Real.cos θ, r_eff * Real.sin θ), -1 - r) := by
    intro θ r hr w₁ hw₁
    dsimp only
    let r_eff := 3 / 4 + (η / c₀) * w₁
    have hp_mem : (r, w₁) ∈ rectB := ⟨⟨by linarith [hr_col.2, hr.1], hr.2⟩, hw₁⟩
    obtain ⟨hR_eq, hS_eq⟩ := hGB_out r hr w₁ hw₁
    obtain ⟨hR_lo, hR_hi, _⟩ := hGB_maps (r, w₁) hp_mem
    have hr_eff_mem : r_eff ∈ Set.Ioo r_col ((3 / 4 + 7 / 8) / 2) := by
      dsimp only [r_eff]
      exact ⟨by linarith, by linarith⟩
    refine ⟨hr_eff_mem, ?_⟩
    let z : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
    have hrad_eq : polarRadius z = r := by
      unfold polarRadius
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
        dsimp only [z]
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hz_sq]
      exact Real.sqrt_sq (by linarith [hr.1])
    have hr_ne : r ≠ 0 := by linarith [hr.1]
    change Ψ_elbB (z, w₁) = ((r_eff * Real.cos θ, r_eff * Real.sin θ), -1 - r)
    dsimp only [Ψ_elbB]
    rw [hrad_eq, hR_eq, hS_eq]
    dsimp only [z, r_eff]
    ext
    · field_simp [hr_ne]
    · field_simp [hr_ne]
    · rfl

  exact ⟨Ψ_elbB, hΨ_sm, hΨ_inj, hΨ_reg, hΨ_maps, hΨ_quot, hΨ_in, hΨ_out⟩

